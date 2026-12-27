import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s38427 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3228009) (lf 8781505944386189901844) (lf 90117)) (node (lf 123705863905425) (lf 116558433779736) (lf 8781695125257353756746) (lf 123705863905425)) (node (lf 99740291233317385788735498) (lf 1144050653250650156) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194661) (lf 1117024657037197412) (lf 7584194661) (lf 7584194661))) (node (node (lf 92919001391241) (lf 1080947482513244184) (lf 7010483408616565243930) (lf 92919001391241)) (node (lf 7046832169) (lf 123151745237020) (lf 7046832169) (lf 7046832169)) (node (lf 101553901350691461298454544) (lf 1008918473160097850) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147495) (lf 7231844327605877866504) (lf 8121147495) (lf 8121147495))) (node (node (lf 936836693155217544) (lf 131950455947336) (lf 972867685371478052) (lf 936836693155217544)) (node (lf 417829) (lf 819747498003709992) (lf 417829) (lf 417829)) (node (lf 12765696389844703002698) (lf 1080983764853276744) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326223) (lf 5682263784414951669772) (lf 3326223) (lf 3326223))) (node (node (lf 119307817394327) (lf 756688304174596120) (lf 7969903260431649685546) (lf 119307817394327)) (node (lf 14161584323) (lf 116553870164012) (lf 14161584323) (lf 14161584323)) (node (lf 13134568226422340206628) (lf 116555078467668) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3211583) (lf 7969876222341210996748) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1204359) (lf 3506545) (lf 8781650059574266019860) (lf 1204359)) (node (lf 12013887651) (lf 981868288496320536) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 1008906378532159542) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361578709332299202606) (lf 909815093914058784) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 80999653353768227677749252) (lf 11275395112) (lf 8191120065332397817882) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 116554944118812) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933443) (lf 16107044922) (lf 5704933443) (lf 5704933443)) (node (lf 16712122600) (lf 7010510420318724866056) (lf 16712122600) (lf 16712122600))) (node (node (lf 1946329107) (lf 15033491552) (lf 8560289139485441769508) (lf 1946329107)) (node (lf 135802505322663) (lf 1116985074618269736) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364451407) (lf 1080992560946430024) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440925) (lf 6051207673089068548108) (lf 3440925) (lf 3440925))) (node (node (lf 85231410240267290920763402) (lf 10200907800) (lf 999910174259494960) (lf 85231410240267290920763402)) (node (lf 117111747289221) (lf 131948912115756) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755045) (lf 14630551642) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490121) (lf 7674521155976508391444) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 7674593214670058078230) (lf 2483134469)) (node (lf 56628540153895) (lf 9150666008041444212760) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 123157516910646) (lf 5436465223) (lf 5436465223)) (node (lf 62129856946257) (lf 7453115184498247565320) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1187979) (lf 131950724382764) (lf 8781650062872800903194) (lf 1187979)) (node (lf 59926672416781) (lf 1053965465221333020) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311307530437) (lf 1144042956669141050) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310388959) (lf 1044909887320358920) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10256524826167014998022) (lf 1117012563684425818) (lf 7674728331454972461094) (lf 10256524826167014998022)) (node (lf 34638576050203) (lf 139649252048936) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621381278) (lf 139651667968076) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162411) (lf 8559982881516640485388) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 819738701776470040) (lf 7969903271426765963326) (lf 1302559)) (node (lf 113263053914246) (lf 116554944118828) (lf 113263053914246) (lf 113263053914246)) (node (lf 66528037642281) (lf 16643981414) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391829) (lf 6125039689778361270292) (lf 3391829) (lf 3391829)))) (node (node (node (lf 319495) (lf 756688309341978648) (lf 8560172038198548529174) (lf 319495)) (node (lf 2751782949) (lf 112155286667292) (lf 2751782949) (lf 2751782949)) (node (lf 16040714443) (lf 1116992771199893558) (lf 16040714443) (lf 16040714443)) (node (lf 1007715) (lf 5682272789415183171592) (lf 1007715) (lf 1007715))) (node (node (lf 1140957193) (lf 128652189450298) (lf 8191264183819008819232) (lf 1140957193)) (node (lf 16040452267) (lf 981877083783659560) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769369) (lf 116555078336584) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178761) (lf 8191246156226359771144) (lf 3178761) (lf 3178761))) (node (node (lf 2214797335) (lf 756688302966538264) (lf 8560289140584953397286) (lf 2214797335)) (node (lf 17114325175) (lf 9372062974519473537064) (lf 17114325175) (lf 17114325175)) (node (lf 123709957996704) (lf 9372026965513663807564) (lf 123709957996704) (lf 123709957996704)) (node (lf 3424565) (lf 7231871351402665394188) (lf 3424565) (lf 3424565))) (node (node (lf 12819095707) (lf 954846689523990552) (lf 8560289157077627813956) (lf 12819095707)) (node (lf 57729796874309) (lf 123152148201516) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288176133265261609034) (lf 123152148234336) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408225) (lf 8191093040436098662420) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3391851) (lf 7969876226739257507860) (lf 155659)) (node (lf 1335331) (lf 954846690732048408) (lf 8781650092559614853200) (lf 1335331)) (node (lf 120410282221763) (lf 12214288438) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315693613) (lf 1117024657037197414) (lf 7315693613) (lf 7315693613))) (node (node (lf 756688309476966532) (lf 9060286492) (lf 7674566195271317061658) (lf 756688309476966532)) (node (lf 128104447402149) (lf 116553870278684) (lf 128104447402149) (lf 128104447402149)) (node (lf 132506252353741) (lf 14227767354) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986798647) (lf 7969714090555602108424) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 112159246549068) (lf 8781505953182282924068) (lf 1812127763)) (node (lf 1499191) (lf 981877083783774248) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 1053965465221333064) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 6272559594774731063308) (lf 3211543) (lf 3211543))) (node (node (lf 119307280490633) (lf 8043537104443686584344) (lf 8191291210914331230250) (lf 119307280490633)) (node (lf 15235342531) (lf 6711361580) (lf 15235342531) (lf 15235342531)) (node (lf 57731273482311) (lf 1144030862041186388) (lf 57731273482311) (lf 57731273482311)) (node (lf 3350935) (lf 7969903243938975268876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3473779) (lf 7453178242589612261398) (lf 1335435)) (node (lf 6778298403) (lf 8634085116382599184408) (lf 6778298403) (lf 6778298403)) (node (lf 12249124496039062568972) (lf 1080963973643829302) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507192090799) (lf 909831586588475454) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 79174300680324) (lf 1080956277062172679) (lf 7453367395972985421850) (lf 79174300680324)) (node (lf 95668988559498) (lf 1144030862041055260) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916739) (lf 1117012562409111610) (lf 14295916739) (lf 14295916739)) (node (lf 1040507) (lf 7674593206973476683784) (lf 1040507) (lf 1040507))) (node (node (lf 5704491029) (lf 819211) (lf 7453250308979743342630) (lf 5704491029)) (node (lf 1107989974220161190) (lf 918826689806041128) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12913288357382577569822) (lf 1144046255204073544) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211553) (lf 7453160222693544607756) (lf 3211553) (lf 3211553))) (node (node (lf 86871821664394) (lf 83569729175576) (lf 999917870841004080) (lf 86871821664394)) (node (lf 116561454579844) (lf 13690830892) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129454243913) (lf 139652607492186) (lf 62129454243913) (lf 62129454243913)) (node (lf 3342667) (lf 6051225691885624573972) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9463472261) (lf 3473789) (lf 7010528442413815775254) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 819747494782369820) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6375989323) (lf 131953610063926) (lf 6375989323) (lf 6375989323)) (node (lf 62129454063665) (lf 5682263782215928414216) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695889) (lf 954863185621057590) (lf 7305649331493499338784) (lf 1695889)) (node (lf 3288719403) (lf 136347495727132) (lf 3288719403) (lf 3288719403)) (node (lf 118761551708308) (lf 13690830920) (lf 118761551708308) (lf 118761551708308)) (node (lf 140204243271902) (lf 7453340364479616499720) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 100615582834835) (lf 1117015862219309152) (lf 7453376409769309945894) (lf 100615582834835)) (node (lf 11585104751532957843482) (lf 1008898682219397160) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690018337) (lf 9150593979034708475980) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309867) (lf 7010483400919983849484) (lf 3309867) (lf 3309867))) (node (node (lf 6375612447) (lf 9150404799263056248856) (lf 7969885260326791331908) (lf 6375612447)) (node (lf 113263053914246) (lf 1144030862041055276) (lf 113263053914246) (lf 113263053914246)) (node (lf 108807456308923179341512744) (lf 136355548954736) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3539285) (lf 7231844334202947633172) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1368199) (lf 83572212318232) (lf 8191246163922941165590) (lf 1368199)) (node (lf 26940786663433) (lf 6711246876) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125297862) (lf 9372026953419035902006) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811059) (lf 7231799291609604079624) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 116557292929096) (lf 6272640672762163413028) (lf 2214731785)) (node (lf 62125695672361) (lf 1053934678895329320) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709622493337) (lf 1144030862041055304) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293449) (lf 7969903241739952013320) (lf 3293449) (lf 3293449))) (node (node (lf 5972893719) (lf 83567715778584) (lf 972870983906361386) (lf 5972893719)) (node (lf 140200551833759) (lf 954863182198259756) (lf 140200551833759) (lf 140200551833759)) (node (lf 6913040483) (lf 14227898452) (lf 6913040483) (lf 6913040483)) (node (lf 3178809) (lf 7453250294686092181516) (lf 3178809) (lf 3178809))) (node (node (lf 14966841503) (lf 83569595187224) (lf 7969930297422576746566) (lf 14966841503)) (node (lf 57729259970569) (lf 128649974808620) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411962027) (lf 1080987063388258400) (lf 131407411962027) (lf 131407411962027)) (node (lf 3514795) (lf 7010528441314304147476) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 8191246162823429537812) (lf 548883)) (node (lf 6644097059) (lf 9371900836136794882072) (lf 8781695136252470034526) (lf 6644097059)) (node (lf 129207314768067) (lf 1053942375476838454) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574827) (lf 9372063010803357253738) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 352267) (lf 1105948) (lf 7453223280784909303834) (lf 352267)) (node (lf 127554691580068) (lf 6711476252) (lf 127554691580068) (lf 127554691580068)) (node (lf 1080987069898670284) (lf 116555078336570) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 139654621749430) (lf 738665108900970504) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 14161191059) (lf 1117004867103031372) (lf 8560172045895129923620) (lf 14161191059)) (node (lf 3691307031) (lf 918826688061177896) (lf 3691307031) (lf 3691307031)) (node (lf 122060489244874) (lf 128649974808648) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326231) (lf 7305577262904345001996) (lf 3326231) (lf 3326231))) (node (node (lf 972861642219094152) (lf 8855193843688383250456) (lf 1071961172301299760) (lf 972861642219094152)) (node (lf 1613893) (lf 112155286896684) (lf 1613893) (lf 1613893)) (node (lf 65427989127207) (lf 1144030862041202772) (lf 65427989127207) (lf 65427989127207)) (node (lf 3227973) (lf 8191327223218675843084) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597603) (lf 3375481) (lf 7674566193072293806102) (lf 1597603)) (node (lf 6778363941) (lf 1053925882802765848) (lf 6778363941) (lf 6778363941)) (node (lf 114912724033677) (lf 8265060179407863906358) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485231) (lf 1044953869060997208) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 253969) (lf 1116985074618007563) (lf 8191246166121964421146) (lf 253969)) (node (lf 26941055131685) (lf 835612) (lf 26941055131685) (lf 26941055131685)) (node (lf 981901281160872082) (lf 1117015860944044090) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007725) (lf 765686706665242632) (lf 1007725) (lf 1007725))) (node (node (lf 83572884127876) (lf 15704612970) (lf 999890383049981990) (lf 83572884127876)) (node (lf 450601) (lf 954855486825070632) (lf 450601) (lf 450601)) (node (lf 140202833862863) (lf 954875278034370636) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326241) (lf 6125012663782550487052) (lf 3326241) (lf 3326241))) (node (node (lf 981871590588432522) (lf 1143997876691894296) (lf 7305793463174249873470) (lf 981871590588432522)) (node (lf 43435608825923) (lf 112157031759916) (lf 43435608825923) (lf 43435608825923)) (node (lf 57731273269289) (lf 136354475212896) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490125) (lf 7231817312605183361044) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 7453340372176197894166) (lf 10000375941)) (node (lf 100617059377319) (lf 954855485616750620) (lf 100617059377319) (lf 100617059377319)) (node (lf 7449862223) (lf 1008906378800791606) (lf 7449862223) (lf 7449862223)) (node (lf 132507192074449) (lf 7010429355525432049672) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302663) (lf 100064618643510) (lf 7453232291282698944544) (lf 1302663)) (node (lf 3154468903) (lf 1117024657037197340) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332425) (lf 112157031759944) (lf 53332287332425) (lf 53332287332425)) (node (lf 1148553160883421374) (lf 7453367386077380771848) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 819738705199775878) (lf 131950724382820) (lf 7969903258232626429990) (lf 819738705199775878)) (node (lf 69823216705591) (lf 1053934678895788072) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457315872) (lf 1080976068271964236) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178801) (lf 7674566187574735667212) (lf 3178801) (lf 3178801))) (node (node (lf 4228112407) (lf 954846689523875864) (lf 7674755369545411149892) (lf 4228112407)) (node (lf 40136939708425) (lf 835628) (lf 40136939708425) (lf 40136939708425)) (node (lf 16644964585) (lf 1008926170144309338) (lf 16644964585) (lf 16644964585)) (node (lf 3440987) (lf 7969714097152671875092) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79790579942186610048679940) (lf 954846693215076376) (lf 8560226081394077073430) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 918834384642424860) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192783) (lf 119852807815226) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023635) (lf 7969669054559328321544) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 119856096297032) (lf 7231889378995314442276) (lf 5436088337)) (node (lf 11216124826914795094032) (lf 819747495050919976) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123159866671256) (lf 835656) (lf 123159866671256) (lf 123159866671256)) (node (lf 3244301) (lf 8191291192222633558024) (lf 3244301) (lf 3244301))) (node (node (lf 5972893717) (lf 83569594826776) (lf 7305793452179133595690) (lf 5972893717)) (node (lf 1597507) (lf 100062269456428) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 136353669906516) (lf 7181492323) (lf 7181492323)) (node (lf 3309881) (lf 936825693676109836) (lf 3309881) (lf 3309881))) (node (node (lf 10625473221738958618640) (lf 1143997876692123672) (lf 8560262136579375169606) (lf 10625473221738958618640)) (node (lf 57730333745161) (lf 128649974825004) (lf 57730333745161) (lf 57730333745161)) (node (lf 130857656139946) (lf 9372026976508780085344) (lf 130857656139946) (lf 130857656139946)) (node (lf 3457381) (lf 8781415872393642328084) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 8560226080294565445652) (lf 1138821)) (node (lf 15235063971) (lf 10201382936) (lf 15235063971) (lf 15235063971)) (node (lf 8634058123378647646346) (lf 918834384642572342) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826438324327) (lf 909804098797781004) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1400971) (lf 136348770959388) (lf 7453232287984164061210) (lf 1400971)) (node (lf 1400875) (lf 136347495497756) (lf 1400875) (lf 1400875)) (node (lf 1080987069898670224) (lf 14630469690) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121032793) (lf 7674584199774221926408) (lf 8121032793) (lf 8121032793))) (node (node (lf 12013756563) (lf 116557293076564) (lf 8191291207615796346916) (lf 12013756563)) (node (lf 105015642841255) (lf 1008898681950765096) (lf 105015642841255) (lf 105015642841255)) (node (lf 999919527894007962) (lf 128649974825032) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277083) (lf 8191020978444014092300) (lf 3277083) (lf 3277083))) (node (node (lf 32437673631771) (lf 83566776385560) (lf 909835981346619440) (lf 32437673631771)) (node (lf 55531042086981) (lf 123151745351724) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 9150666041026793046100) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260743) (lf 7010438369321756573716) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 738672805482364950) (lf 1409359877)) (node (lf 92370051022980) (lf 1053925882802782232) (lf 92370051022980) (lf 92370051022980)) (node (lf 112713499443340) (lf 116560447045686) (lf 112713499443340) (lf 112713499443340)) (node (lf 9372026984762365821102) (lf 6051162634893771505672) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 385055) (lf 1138732) (lf 8560199061995336056858) (lf 385055)) (node (lf 59926403964965) (lf 1053962166686400540) (lf 59926403964965) (lf 59926403964965)) (node (lf 1531272257522516036) (lf 136347495727162) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 14093884496544902529118) (lf 891787497708060680) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 116558232961156) (lf 17046757502) (lf 8191210143922015158310) (lf 116558232961156)) (node (lf 991273) (lf 123156577386536) (lf 991273) (lf 991273)) (node (lf 1144037465621479630) (lf 123158993305676) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227943) (lf 7231817308207136849932) (lf 3227943) (lf 3227943))) (node (node (lf 18143888187405) (lf 7822239225953552613400) (lf 8560172060188781084734) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 1144026463994478636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 16107044964) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244369) (lf 8191048004439824875540) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 7305793441184017317910) (lf 13221666949)) (node (lf 819750800968704134) (lf 1116985074618007580) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14966989007) (lf 9150593966940080570422) (lf 14966989007) (lf 14966989007)) (node (lf 16175136976) (lf 7674512142180183867400) (lf 16175136976) (lf 16175136976))) (node (node (lf 1695903) (lf 1105978) (lf 7453367399271520305184) (lf 1695903)) (node (lf 7449468967) (lf 92363808931880) (lf 7449468967) (lf 7449468967)) (node (lf 48933972287513) (lf 14227767368) (lf 48933972287513) (lf 48933972287513)) (node (lf 3252619) (lf 8560172030501967134728) (lf 3252619) (lf 3252619))) (node (node (lf 13745439023113) (lf 1080992562758418538) (lf 8191291208715307974694) (lf 13745439023113)) (node (lf 11732696719070564040734) (lf 1080956277062680616) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025113761) (lf 1144026463994691660) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309873) (lf 7453223273088327909388) (lf 3309873) (lf 3309873))) (node (node (lf 10805829783) (lf 83569595072536) (lf 8191291225207982391364) (lf 10805829783)) (node (lf 57730333745223) (lf 17046683692) (lf 57730333745223) (lf 57730333745223)) (node (lf 136355549880488) (lf 1080983764853375066) (lf 136355549880488) (lf 136355549880488)) (node (lf 3277151) (lf 738671705970737172) (lf 3277151) (lf 3277151)))) (node (node (node (lf 79791760605869320014209030) (lf 83571944226840) (lf 8781650060673777647638) (lf 79791760605869320014209030)) (node (lf 2751766537) (lf 1116992771199516700) (lf 2751766537) (lf 2751766537)) (node (lf 62128917192777) (lf 128649974579258) (lf 62128917192777) (lf 62128917192777)) (node (lf 1728691) (lf 8191047997842755108872) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 9328951368) (lf 8560054952304818077732) (lf 14026940557)) (node (lf 3959873587) (lf 100066832859176) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454554264) (lf 17046683720) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3211535) (lf 8781623031379431981064) (lf 3211535) (lf 3211535))) (node (node (lf 88520954929301) (lf 1116976278524887064) (lf 8781532978078582079530) (lf 88520954929301)) (node (lf 5570617411) (lf 1116992771199516716) (lf 5570617411) (lf 5570617411)) (node (lf 128658095751330) (lf 8855419056655101018196) (lf 128658095751330) (lf 128658095751330)) (node (lf 3473723) (lf 7453340366678639755276) (lf 3473723) (lf 3473723))) (node (node (lf 10805829785) (lf 918817893578801176) (lf 8781695123058330501190) (lf 10805829785)) (node (lf 58829979623499) (lf 1117021358502264876) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194667) (lf 139646433280100) (lf 7584194667) (lf 7584194667)) (node (lf 3408231) (lf 7231979442191768993812) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 7305793440084505690132) (lf 155653)) (node (lf 15100813465) (lf 8043735262827291246616) (lf 8191327260602071187536) (lf 15100813465)) (node (lf 113813212455107) (lf 100060390441014) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584194637) (lf 1144046255204073572) (lf 7584194637) (lf 7584194637))) (node (node (lf 6198790635083801870468) (lf 1116976279532273688) (lf 7231844337501482516506) (lf 6198790635083801870468)) (node (lf 57727649128457) (lf 6711361564) (lf 57727649128457) (lf 57727649128457)) (node (lf 123709085573325) (lf 112156897542202) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147447) (lf 7305631303900850290696) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 136348770959432) (lf 999889283538354212) (lf 1204243)) (node (lf 417813) (lf 9150404808059149271080) (lf 417813) (lf 417813)) (node (lf 12765696389844703002650) (lf 1117012562409111624) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195157) (lf 5903624713299868942348) (lf 3195157) (lf 3195157))) (node (node (lf 119307280507017) (lf 756688305114120216) (lf 8191264189316566958122) (lf 119307280507017)) (node (lf 15235326147) (lf 475180) (lf 15235326147) (lf 15235326147)) (node (lf 13134550210374361710628) (lf 1053958868151599188) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3244351) (lf 8560172032700990390284) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335431) (lf 3359091) (lf 5903651740395191353366) (lf 1335431)) (node (lf 15235113123) (lf 8855419023669752184856) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 100062269603894) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361574202983892762670) (lf 1044925281758674980) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 81000833945388945089052676) (lf 11275427880) (lf 909811792090628122) (lf 81000833945388945089052676)) (node (lf 90068884532267570048622602) (lf 116555078336540) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107586627) (lf 16643981370) (lf 6107586627) (lf 6107586627)) (node (lf 16712122584) (lf 7231871349203642138632) (lf 16712122584) (lf 16712122584))) (node (node (lf 1946361877) (lf 15033524320) (lf 8781650068370359042084) (lf 1946361877)) (node (lf 135802505322647) (lf 7822338313941447966760) (lf 135802505322647) (lf 135802505322647)) (node (lf 12913153249393756454942) (lf 1117021358502264904) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3490077) (lf 6272568601973985820684) (lf 3490077) (lf 3490077))) (node (node (lf 85232590831888008332066826) (lf 981868287690637336) (lf 1044946171204288560) (lf 85232590831888008332066826)) (node (lf 116561924366530) (lf 136347495497772) (lf 116561924366530) (lf 116561924366530)) (node (lf 57731273498697) (lf 14630568026) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162443) (lf 7969669061156398088212) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 8191102048734865047574) (lf 4630618117)) (node (lf 56628540137507) (lf 9372026936926361485336) (lf 56628540137507) (lf 56628540137507)) (node (lf 6376005711) (lf 12214632502) (lf 6376005711) (lf 6376005711)) (node (lf 62129856913489) (lf 7674476113383164837896) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187975) (lf 136348770959404) (lf 6125057710773940551712) (lf 1187975)) (node (lf 11068532859376786292772) (lf 6845923356) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119311307530389) (lf 1117024657037197370) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204310388927) (lf 1071931485487235080) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10256632912558071889926) (lf 1144034160575987719) (lf 7969876236634862157862) (lf 10256632912558071889926)) (node (lf 32439015923739) (lf 981877084455125032) (lf 32439015923739) (lf 32439015923739)) (node (lf 1144036915530023070) (lf 1008918473428697164) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195179) (lf 6051252709085342334988) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 819738701910687768) (lf 8560226103384309628990) (lf 2214846491)) (node (lf 113263053914246) (lf 116555078336556) (lf 113263053914246) (lf 113263053914246)) (node (lf 62129453998121) (lf 17046683750) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424597) (lf 6272613642368306118676) (lf 3424597) (lf 3424597)))) (node (node (node (lf 581639) (lf 83571943768088) (lf 8781532967083465801750) (lf 581639)) (node (lf 22542605918217) (lf 116553870049308) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972615) (lf 1144014369366786102) (lf 14966972615) (lf 14966972615)) (node (lf 1007699) (lf 5903633718300100444168) (lf 1007699) (lf 1007699))) (node (node (lf 2214731789) (lf 136348770959418) (lf 8781559994178788212768) (lf 2214731789)) (node (lf 12819226791) (lf 1008898681950535720) (lf 12819226791) (lf 12819226791)) (node (lf 66526426767385) (lf 1053958868151468104) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211529) (lf 8560181037701221892104) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233367) (lf 83565836730392) (lf 8781650069469870669862) (lf 48930482233367)) (node (lf 17114325167) (lf 100059450884140) (lf 17114325167) (lf 17114325167)) (node (lf 1013431976446263456) (lf 9372062994310682837068) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3473717) (lf 7453232280287582666764) (lf 3473717) (lf 3473717))) (node (node (lf 14966579355) (lf 10201137176) (lf 8781695121958818873412) (lf 14966579355)) (node (lf 44535120437257) (lf 1080987063388209196) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261609002) (lf 1053965465221365856) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3440993) (lf 7453232284685629177876) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286731) (lf 3441003) (lf 8191237155624174780436) (lf 286731)) (node (lf 2617548835) (lf 8634031073187070640152) (lf 8781695128555888640080) (lf 2617548835)) (node (lf 129206375243971) (lf 981884780365168694) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315497005) (lf 1144046255204073574) (lf 7315497005) (lf 7315497005))) (node (node (lf 756688309946753158) (lf 9328721948) (lf 8560009910810986151962) (lf 756688309946753158)) (node (lf 128104447402121) (lf 589852) (lf 128104447402121) (lf 128104447402121)) (node (lf 123709085556881) (lf 981901273039798330) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114800375) (lf 8191075019440519381000) (lf 17114800375) (lf 17114800375))) (node (node (lf 10134659219) (lf 112159514984524) (lf 7305793448880598712356) (lf 10134659219)) (node (lf 3691405351) (lf 1053934678895444008) (lf 3691405351) (lf 3691405351)) (node (lf 122610245066907) (lf 1117015860944044104) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227927) (lf 666609713886167052) (lf 3227927) (lf 3227927))) (node (node (lf 119307817394313) (lf 756688306993168408) (lf 8560226092389193351210) (lf 119307817394313)) (node (lf 14161633475) (lf 128649974464556) (lf 14161633475) (lf 14161633475)) (node (lf 65428391796839) (lf 1053958868151615572) (lf 65428391796839) (lf 65428391796839)) (node (lf 3547567) (lf 8191264172823892541452) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3506547) (lf 8191048005539336503318) (lf 1597579)) (node (lf 3020234789) (lf 8855446045267516456984) (lf 3020234789) (lf 3020234789)) (node (lf 12249124497688531337228) (lf 1116992771199664182) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 140203907735759) (lf 936856482887630916) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 918813498284261508) (lf 1080956277062172683) (lf 8191237158922709663770) (lf 918813498284261508)) (node (lf 1053937981793255562) (lf 14630469660) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295916691) (lf 1144034160575987770) (lf 14295916691) (lf 14295916691)) (node (lf 1007723) (lf 7969741112153366380552) (lf 1007723) (lf 1007723))) (node (node (lf 83418980732527781374738436) (lf 1138788) (lf 882796790993518630) (lf 83418980732527781374738436)) (node (lf 1107989974220161174) (lf 9150503887250951602216) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123710025195727) (lf 1144050653250650184) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 7674521151578461880332) (lf 3244321) (lf 3244321))) (node (node (lf 981871590588432522) (lf 1053925882802307096) (lf 1044957166320730160) (lf 981871590588432522)) (node (lf 954875284410613892) (lf 981896874993221676) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129454243881) (lf 15033204832) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391821) (lf 6125012668180596998164) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 7453250300183650320406) (lf 10000343173)) (node (lf 88859811120685952419553286) (lf 92362869375004) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731147) (lf 136351656640566) (lf 7449731147) (lf 7449731147)) (node (lf 13577312605488510992464) (lf 5903624711100845686792) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1302667) (lf 12214919222) (lf 7453223284083444187168) (lf 1302667)) (node (lf 3288719399) (lf 139646433263644) (lf 3288719399) (lf 3288719399)) (node (lf 117112082825364) (lf 981896874993221704) (lf 117112082825364) (lf 117112082825364)) (node (lf 140204243271870) (lf 7674701293364533772296) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 100615985504407) (lf 9060532324) (lf 7674737338654227218470) (lf 100615985504407)) (node (lf 11585104749883086422042) (lf 1008898682353614888) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332689952801) (lf 9371954907919625748556) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440941) (lf 7231844329804901122060) (lf 3440941) (lf 3440941))) (node (node (lf 2080595991) (lf 9371765728147973521432) (lf 8191246189211708604484) (lf 2080595991)) (node (lf 44535120453701) (lf 14630469676) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751488355205487591464) (lf 139654083887216) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277145) (lf 7305631310497920057364) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1630343) (lf 83571943997464) (lf 7674755344256643710998) (lf 1630343)) (node (lf 57727649128487) (lf 131948911886364) (lf 57727649128487) (lf 57727649128487)) (node (lf 1712209) (lf 112155286896698) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 7305586267904576503816) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 116557561364552) (lf 747687701318516772) (lf 3288473609)) (node (lf 11215841098488869093392) (lf 1080956277062205480) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136903762026649) (lf 14630469704) (lf 136903762026649) (lf 136903762026649)) (node (lf 3326217) (lf 8191264170624869285896) (lf 3326217) (lf 3326217))) (node (node (lf 18143619751945) (lf 954846689523630104) (lf 1044928579018031146) (lf 18143619751945)) (node (lf 1144019320927797406) (lf 12214255660) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7181475939) (lf 14227914836) (lf 7181475939) (lf 7181475939)) (node (lf 3211577) (lf 7969759128750899150860) (lf 3211577) (lf 3211577))) (node (node (lf 1318945) (lf 83569729404952) (lf 8191291226307494019142) (lf 1318945)) (node (lf 57730333810761) (lf 131948912345132) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407411765419) (lf 1117015860944093280) (lf 131407411765419) (lf 131407411765419)) (node (lf 3375461) (lf 7453250299084138692628) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 8781541973183208931348) (lf 548899)) (node (lf 11208532131) (lf 119856968712216) (lf 11208532131) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 1080963973643714614) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574823) (lf 9372063014101892137072) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 614411) (lf 1138716) (lf 8191093043734633545754) (lf 614411)) (node (lf 1044928033423917192) (lf 6845693980) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1008921229322190992) (lf 1053958868151468090) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2039929) (lf 7231862342004387381256) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 14228185172) (lf 7674737337554715590692) (lf 10403111059)) (node (lf 34638307680295) (lf 954855485617012776) (lf 34638307680295) (lf 34638307680295)) (node (lf 122060489244826) (lf 131948912345160) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162395) (lf 7453151215494289850380) (lf 3162395) (lf 3162395))) (node (node (lf 972865490711134344) (lf 9150341748868272947224) (lf 891820483057057840) (lf 972865490711134344)) (node (lf 46734412161093) (lf 116553870278700) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273252903) (lf 8855491114249139077204) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162439) (lf 5682272796012252938260) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7969714098252183502870) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 1080947480969642008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114362968260804) (lf 918834386253217846) (lf 114362968260804) (lf 114362968260804)) (node (lf 1144046262788374734) (lf 5460866824533992112136) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 385041) (lf 4832198663) (lf 7674755346455666966554) (lf 385041)) (node (lf 26941055131661) (lf 16107044892) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 1144037459110920250) (lf 1744981) (lf 1744981)) (node (lf 25502367852) (lf 7453250292487068925960) (lf 25502367852) (lf 25502367852))) (node (node (lf 954846693886673028) (lf 16107233392) (lf 1044926379994775590) (lf 954846693886673028)) (node (lf 450585) (lf 9150539916047970631720) (lf 450585) (lf 450585)) (node (lf 140202833862815) (lf 8855392030659290234956) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195173) (lf 6272586616372495335436) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236565) (lf 819738698957897752) (lf 7453367415764194721854) (lf 18143888236565)) (node (lf 56630151028807) (lf 1053954470104891436) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642341) (lf 139653010145376) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408207) (lf 7305604288900155785236) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 7674701301061115166742) (lf 11074117765)) (node (lf 6715398561535624495238) (lf 11274616860) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929465414) (lf 1008906378935009334) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175186152) (lf 7231790284410349322248) (lf 16175186152) (lf 16175186152))) (node (node (lf 1433735) (lf 100064618659894) (lf 7453250305681208459296) (lf 1433735)) (node (lf 4228243499) (lf 1144050653250650140) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 1053954470104891464) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162371) (lf 7674728314962298044424) (lf 3162371) (lf 3162371))) (node (node (lf 819742003801809030) (lf 136348770959460) (lf 8191264187117543702566) (lf 819742003801809030)) (node (lf 11732412989545260630046) (lf 1080956277062664232) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1585320401054597152) (lf 1117004865827799116) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211569) (lf 8560009903114404757516) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 10201022488) (lf 7969903274725300846660) (lf 6375596055)) (node (lf 48933703852103) (lf 15704342572) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355549880488) (lf 1080983764853358682) (lf 136355549880488) (lf 136355549880488)) (node (lf 3473755) (lf 8191075026037589147668) (lf 3473755) (lf 3473755)))) (node (node (node (lf 79791760533807327459983364) (lf 10201653272) (lf 8781587010278994346006) (lf 79791760533807327459983364)) (node (lf 3288670245) (lf 954863182198259740) (lf 3288670245) (lf 3288670245)) (node (lf 53331750395977) (lf 123151745351738) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023603) (lf 8191029983444245594120) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 123151745351687) (lf 7453250307880231714852) (lf 5436219409)) (node (lf 11216124826914660876304) (lf 819747495990444072) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1117015867454554264) (lf 15704342600) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3260685) (lf 8560226073697495678984) (lf 3260685) (lf 3260685))) (node (node (lf 2214797321) (lf 83569729044504) (lf 7453367404769078444074) (lf 2214797321)) (node (lf 4765294659) (lf 100062403674156) (lf 4765294659) (lf 4765294659)) (node (lf 6913024067) (lf 139652204838996) (lf 6913024067) (lf 6913024067)) (node (lf 3359035) (lf 972854491231944716) (lf 3359035) (lf 3359035))) (node (node (lf 87046200935750735069642768) (lf 7822338305145354944536) (lf 8781623065464292442182) (lf 87046200935750735069642768)) (node (lf 99135754527527676485861384) (lf 131948912361516) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 130857655943338) (lf 9372063005305799114848) (lf 130857655943338) (lf 130857655943338)) (node (lf 3506533) (lf 909808493555744788) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 8191327227616722354196) (lf 1204357)) (node (lf 11476983971) (lf 131951596797976) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478159274122) (lf 954863182198407222) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324303) (lf 1044912087619141644) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1663115) (lf 819747500218302504) (lf 8191102050933888303130) (lf 1663115)) (node (lf 58827831877675) (lf 954875276826345500) (lf 58827831877675) (lf 58827831877675)) (node (lf 1080987069898653840) (lf 15033172026) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1693419988264484952) (lf 8191093033839028895752) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14161240211) (lf 1117009265149542484) (lf 8560226089090658467876) (lf 14161240211)) (node (lf 105015642841239) (lf 92365688209448) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 131948912361544) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 8559955859918876213260) (lf 3293467) (lf 3293467))) (node (node (lf 32437539397651) (lf 83567715909656) (lf 936857579513495600) (lf 32437539397651)) (node (lf 97926090784102505085681668) (lf 6711476268) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 9372026969911710318676) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293511) (lf 7231799298206673846292) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 7453223278585886048278) (lf 2483101701)) (node (lf 11074289796) (lf 1080947480969658392) (lf 11074289796) (lf 11074289796)) (node (lf 114362968211596) (lf 8265096208204882935862) (lf 114362968211596) (lf 114362968211596)) (node (lf 1144046262788145326) (lf 6272523563778688778248) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 647199) (lf 123154631229484) (lf 8191291202118238208026) (lf 647199)) (node (lf 59926403964941) (lf 1080983764853276700) (lf 59926403964941) (lf 59926403964941)) (node (lf 1531272257522515988) (lf 139646433263674) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 14093884496544902529086) (lf 909801896485978120) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 116558434312324) (lf 17046683659) (lf 8560145025396877279270) (lf 116558434312324)) (node (lf 991257) (lf 11275108392) (lf 991257) (lf 991257)) (node (lf 1008928926708908190) (lf 13691027532) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260711) (lf 7305604284502109274124) (lf 3260711) (lf 3260711))) (node (node (lf 1279039888305635348) (lf 100065759117336) (lf 7453376422963449479230) (lf 1279039888305635348)) (node (lf 12027736542807803314182) (lf 14227767340) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500738601) (lf 16643981412) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293521) (lf 8559982885914686996500) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221798021) (lf 9060286475) (lf 7453367393773962166294) (lf 13221798021)) (node (lf 819750800901554310) (lf 1144006672784883740) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040730831) (lf 100062404050998) (lf 16040730831) (lf 16040730831)) (node (lf 1007735) (lf 7969660047360073564168) (lf 1007735) (lf 1007735))) (node (node (lf 1695919) (lf 1138746) (lf 8560172043696106668064) (lf 1695919)) (node (lf 7449600047) (lf 918826688060948520) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865689) (lf 981901273039798344) (lf 66526426865689) (lf 66526426865689)) (node (lf 3318163) (lf 8781532959386884407304) (lf 3318163) (lf 3318163))) (node (node (lf 1677910037) (lf 1117021359777448042) (lf 8560226090190170095654) (lf 1677910037)) (node (lf 96114251522628260181950494) (lf 1116985074618515496) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123709622460577) (lf 8855491109851092566092) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326257) (lf 7674584201973245181964) (lf 3326257) (lf 3326257))) (node (node (lf 12819112095) (lf 1080947480969297944) (lf 8560226106682844512324) (lf 12819112095)) (node (lf 48933166964745) (lf 1080983764853276716) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355549880488) (lf 1117012562409209946) (lf 136355549880488) (lf 136355549880488)) (node (lf 3318163) (lf 7231862348601457147924) (lf 3318163) (lf 3318163)))) (node (node (node (lf 84122371432581) (lf 83572212662296) (lf 6051252716781923729434) (lf 84122371432581)) (node (lf 7046766629) (lf 1144014369366392860) (lf 7046766629) (lf 7046766629)) (node (lf 101553310987325458780586000) (lf 131948912115770) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 135255098540210) (lf 6051252706886319079432) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10805715081) (lf 9060532296) (lf 882795691481890852) (lf 10805715081)) (node (lf 12282388643) (lf 8043600163634562908200) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 119853479051336) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 8560289124092278980616) (lf 3244303) (lf 3244303))) (node (node (lf 84122774184073) (lf 1143997876691763224) (lf 7453376411968333201450) (lf 84122774184073)) (node (lf 6644359235) (lf 1144014369366392876) (lf 6644359235) (lf 6644359235)) (node (lf 59930430971941) (lf 1008922871475208276) (lf 59930430971941) (lf 59930430971941)) (node (lf 3506491) (lf 8781505939988143390732) (lf 3506491) (lf 3506491))) (node (node (lf 123705863954585) (lf 918817893713018904) (lf 7969930299621600002122) (lf 123705863954585)) (node (lf 99739700883462732043010058) (lf 1144042956669141036) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742821) (lf 1080992560946430052) (lf 7315742821) (lf 7315742821)) (node (lf 3424615) (lf 7305766418486741418004) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 286725) (lf 3342697) (lf 7453367392674450538516) (lf 286725)) (node (lf 15100813457) (lf 8265096191712208519192) (lf 8560262142076933308496) (lf 15100813457)) (node (lf 120410416455883) (lf 918834384642457654) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584194605) (lf 1144050653250650212) (lf 7584194605) (lf 7584194605))) (node (node (lf 684626317392527492) (lf 1116976279800709144) (lf 7305631313796454940698) (lf 684626317392527492)) (node (lf 7046766601) (lf 136347495383068) (lf 7046766601) (lf 7046766601)) (node (lf 132505178595533) (lf 1117004865827602490) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523800679) (lf 7453205256490795139080) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 13691347020) (lf 1044925280483147812) (lf 1543675923)) (node (lf 303125) (lf 92363809046568) (lf 303125) (lf 303125)) (node (lf 12765696389844702937114) (lf 123152013983816) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227925) (lf 6051198665889813790732) (lf 3227925) (lf 3227925))) (node (node (lf 88520954912905) (lf 7822176175558769311768) (lf 8560199070791429079082) (lf 88520954912905)) (node (lf 13624729795) (lf 119852807700524) (lf 13624729795) (lf 13624729795)) (node (lf 13134568224772871192612) (lf 1080980466318475348) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3277119) (lf 7453376395475658784780) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597575) (lf 3391859) (lf 6272586621870053474326) (lf 1597575)) (node (lf 8338730055520019054755) (lf 1008889886126374936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 100062403821622) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735787) (lf 909820591472197674) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 81000834017446539126980612) (lf 92368037265448) (lf 7453340374375221149722) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 1053958868151468060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107586579) (lf 17046683706) (lf 6107586579) (lf 6107586579)) (node (lf 136905708339416) (lf 7305658325498614562824) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 46731190542357) (lf 819207) (lf 7010528451209908797478) (lf 46731190542357)) (node (lf 135801968320663) (lf 112161460944936) (lf 135801968320663) (lf 135801968320663)) (node (lf 105785658228184424664121374) (lf 1144042956669141064) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522845) (lf 675616913140924428) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897477251082) (lf 1008889885857513496) (lf 1071967769371164720) (lf 85232590957989897477251082)) (node (lf 954875284410613892) (lf 139646433034284) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731273498665) (lf 131956025983066) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195211) (lf 8191029990041315360788) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 8560036930209727168534) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 9372062965723380514840) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449747535) (lf 12214648886) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913457) (lf 8190984947447971807240) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302673) (lf 139647305891884) (lf 6272631663363885400096) (lf 1302673)) (node (lf 11068532857727317475340) (lf 128649974808604) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311307415701) (lf 1144050653250650170) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204310257855) (lf 7231979435594699227144) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10256632915856673923078) (lf 1144034161448697946) (lf 8191237165519779430438) (lf 10256632915856673923078)) (node (lf 11585104751532957909034) (lf 981877084589342760) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843297) (lf 1008918473562914892) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 6125039685380314759180) (lf 3244331) (lf 3244331))) (node (node (lf 2214846487) (lf 8633895965198249279512) (lf 8191327250706466537534) (lf 2214846487)) (node (lf 13356253318) (lf 1080980466318344236) (lf 13356253318) (lf 13356253318)) (node (lf 66527500509225) (lf 136355146301546) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473749) (lf 720657307461222420) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122439) (lf 83572212203544) (lf 7453376400973216923670) (lf 1122439)) (node (lf 57727112241189) (lf 360476) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040714439) (lf 8855491097756464660534) (lf 16040714439) (lf 16040714439)) (node (lf 1007667) (lf 6051207670890045292552) (lf 1007667) (lf 1007667))) (node (node (lf 3288473613) (lf 112159246352456) (lf 8191291205416773091360) (lf 3288473613)) (node (lf 16040452263) (lf 92365687980072) (lf 16040452263) (lf 16040452263)) (node (lf 12691792317210304249880) (lf 1080980466318344264) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227913) (lf 8781541966586139164680) (lf 3227913) (lf 3227913))) (node (node (lf 1677910025) (lf 819738698689249304) (lf 8781695105466144456742) (lf 1677910025)) (node (lf 17114325151) (lf 100060390408236) (lf 17114325151) (lf 17114325151)) (node (lf 123709555343520) (lf 119860995244116) (lf 123709555343520) (lf 123709555343520)) (node (lf 3506485) (lf 7674593209172499939340) (lf 3506485) (lf 3506485))) (node (node (lf 12819095703) (lf 981868287690866712) (lf 7674755370644922777670) (lf 12819095703)) (node (lf 57730333745221) (lf 1117015860944044076) (lf 57730333745221) (lf 57730333745221)) (node (lf 109412288167125515646877738) (lf 1080987063388242016) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3473761) (lf 8781397857995132813332) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 548875) (lf 3457387) (lf 7453376399873705295892) (lf 548875)) (node (lf 2885984291) (lf 8855392002071987912728) (lf 8560289168072744091736) (lf 2885984291)) (node (lf 129207314784459) (lf 1008906378532044854) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 1144050653250650214) (lf 1957999) (lf 1957999))) (node (node (lf 106507) (lf 116557292929052) (lf 6272631660065350516762) (lf 106507)) (node (lf 128104447385737) (lf 119852807815196) (lf 128104447385737) (lf 128104447385737)) (node (lf 132505178579089) (lf 1008922871206674490) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712130743) (lf 6125057697579801018376) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 112159515000908) (lf 7674728330355460833316) (lf 10403094675)) (node (lf 4228309031) (lf 1116985074618155048) (lf 4228309031) (lf 4228309031)) (node (lf 122610245001371) (lf 1144037459110920264) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 7010429357724455305228) (lf 3277079) (lf 3277079))) (node (node (lf 720660063086346376) (lf 756688307127386136) (lf 8191327239711350259754) (lf 720660063086346376)) (node (lf 15235375299) (lf 131948912001068) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 1080980466318491732) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178821) (lf 8781559983183671934988) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335443) (lf 3539315) (lf 6051252714582900473878) (lf 1335443)) (node (lf 55528357437477) (lf 9371954879332323426328) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724082885) (lf 7822338321638029361206) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735727) (lf 972891876976427088) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112159850864778) (lf 1116985074618007559) (lf 8560172040397571784730) (lf 112159850864778)) (node (lf 128654538793098) (lf 15033171996) (lf 128654538793098) (lf 128654538793098)) (node (lf 14698569923) (lf 123152013983802) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 8191102041038283653128) (lf 1007707) (lf 1007707))) (node (node (lf 117108257235091) (lf 1106022) (lf 891803990382477350) (lf 117108257235091)) (node (lf 1107986125593821334) (lf 116559507521576) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 140202833862875) (lf 116561923440716) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277089) (lf 8191029985643268849676) (lf 3277089) (lf 3277089))) (node (node (lf 119857371897994) (lf 1080947480969183256) (lf 1071978764487606320) (lf 119857371897994)) (node (lf 116561924366468) (lf 1008918473160097836) (lf 116561924366468) (lf 116561924366468)) (node (lf 66527500755017) (lf 15033221216) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440973) (lf 6272586620770541846548) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074084997) (lf 3539325) (lf 7674611229068567592982) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 92363808899100) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 139650191573046) (lf 6375989319) (lf 6375989319)) (node (lf 13577312605488510992432) (lf 6051198663690790535176) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1433739) (lf 12214951990) (lf 8191093047033168429088) (lf 1433739)) (node (lf 4228259887) (lf 136347495743516) (lf 4228259887) (lf 4228259887)) (node (lf 118761551593620) (lf 1008918473160097864) (lf 118761551593620) (lf 118761551593620)) (node (lf 140204243140798) (lf 7969849198544423469064) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 6715326495144419672198) (lf 9328967780) (lf 8191246172719034187814) (lf 6715326495144419672198)) (node (lf 1564735) (lf 9371954888128416448552) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 112157031956556) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457325) (lf 7305631306099873546252) (lf 3457325) (lf 3457325))) (node (node (lf 4228112411) (lf 83567716024344) (lf 8560181070686570725444) (lf 4228112411)) (node (lf 48933166964805) (lf 15033172012) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807751488355205353373736) (lf 139654620758136) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359067) (lf 7453205263087864905748) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122313) (lf 83572212432920) (lf 7969903249436533407766) (lf 1122313)) (node (lf 2751782921) (lf 136347495268380) (lf 2751782921) (lf 2751782921)) (node (lf 62127843434573) (lf 116553870278714) (lf 62127843434573) (lf 62127843434573)) (node (lf 13651140118577370775602) (lf 7453160220494521352200) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 5435957257) (lf 1105992) (lf 7453232293481722200100) (lf 5435957257)) (node (lf 11216124826914795126824) (lf 1116985074618040360) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 136904298930329) (lf 15033172040) (lf 136904298930329) (lf 136904298930329)) (node (lf 3178765) (lf 8781559980984648679432) (lf 3178765) (lf 3178765))) (node (node (lf 2214797333) (lf 10200776728) (lf 7453340383171314171946) (lf 2214797333)) (node (lf 1564833) (lf 981884780365135916) (lf 1564833) (lf 1564833)) (node (lf 6778806339) (lf 128657088397396) (lf 6778806339) (lf 6778806339)) (node (lf 3227961) (lf 8560054939110678544396) (lf 3227961) (lf 3227961))) (node (node (lf 53328528793629) (lf 1080947480969412632) (lf 8560226107782356140102) (lf 53328528793629)) (node (lf 48933703852041) (lf 136347495727148) (lf 48933703852041) (lf 48933703852041)) (node (lf 129207851638955) (lf 9150639026026098540640) (lf 129207851638955) (lf 129207851638955)) (node (lf 3391845) (lf 7969759133148945661972) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 7674755343157132083220) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 123155503644696) (lf 11476967587) (lf 11476967587)) (node (lf 8634004080183119200394) (lf 1116992771199549494) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856897103) (lf 666609718919331852) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1155211) (lf 123154631229468) (lf 8560027925209495666714) (lf 1155211)) (node (lf 127554691580040) (lf 128649974579228) (lf 127554691580040) (lf 127554691580040)) (node (lf 1080978823360118928) (lf 1117009263874179130) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121147497) (lf 7305649318299359805448) (lf 8121147497) (lf 8121147497))) (node (node (lf 12013723795) (lf 14228217940) (lf 8191246171619522560036) (lf 12013723795)) (node (lf 34638307581975) (lf 11274879016) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489179290) (lf 136347495727176) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195163) (lf 7674512144379207122956) (lf 3195163) (lf 3195163))) (node (node (lf 972865490711117960) (lf 9371702677753190219800) (lf 909834881834975280) (lf 972865490711117960)) (node (lf 55530505183301) (lf 589868) (lf 55530505183301) (lf 55530505183301)) (node (lf 65428391780423) (lf 9150639019429028773972) (lf 65428391780423) (lf 65428391780423)) (node (lf 3211591) (lf 5903633724897170210836) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 3424633) (lf 8191075027137100775446) (lf 1089541)) (node (lf 92370051022980) (lf 1116976278525476888) (lf 92370051022980) (lf 92370051022980)) (node (lf 936861435992506508) (lf 918834386387435574) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1144046262788374702) (lf 5682227753418909384712) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 647185) (lf 9328721964) (lf 7969903251635556663322) (lf 647185)) (node (lf 59926672416811) (lf 16643981340) (lf 59926672416811) (lf 59926672416811)) (node (lf 46734814781461) (lf 128649974808634) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089087) (lf 7674611221371986198536) (lf 2089087) (lf 2089087))) (node (node (lf 116558434312338) (lf 16644104312) (lf 7453340380972290916390) (lf 116558434312338)) (node (lf 991287) (lf 9371900844932887904296) (lf 991287) (lf 991287)) (node (lf 140202699612367) (lf 9150539935839179931724) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162407) (lf 693631311650439180) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236557) (lf 819738699897421848) (lf 7674728344649111994430) (lf 18143888236557)) (node (lf 56630151012419) (lf 1080976068271767596) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129454227529) (lf 835684) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178833) (lf 7453178241490100633620) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 8191210135125922136086) (lf 13221601413)) (node (lf 783718705347707014) (lf 1008898681950502940) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027448523) (lf 8634085132875273601078) (lf 14027448523) (lf 14027448523)) (node (lf 132507124957392) (lf 7305577260705321746440) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1695879) (lf 1116992772206690358) (lf 909815090625511456) (lf 1695879)) (node (lf 7449468971) (lf 819747494782402600) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332377) (lf 1080976068271767624) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 7969876220142187741192) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 128652189450342) (lf 8560199068592405823526) (lf 819742003734659206)) (node (lf 11732696719070832541726) (lf 1116985074618499112) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 123710025179345) (lf 1144026463994675276) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244337) (lf 7231862344203410636812) (lf 3244337) (lf 3244337))) (node (node (lf 6375858207) (lf 981868287690752024) (lf 8560199085085080240196) (lf 6375858207)) (node (lf 57729796874311) (lf 16107044908) (lf 57729796874311) (lf 57729796874311)) (node (lf 16108036264) (lf 1117012562409193562) (lf 16108036264) (lf 16108036264)) (node (lf 3490139) (lf 8560009907512451268628) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79791760605864921497911300) (lf 10201686040) (lf 8191327228716233981974) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 12214255644) (lf 26940786647049) (lf 26940786647049)) (node (lf 62127843418185) (lf 6711476282) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859795) (lf 5903651732698609958920) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 123151745351691) (lf 7674611236765148987428) (lf 9731940489)) (node (lf 450611) (lf 7527091329569755938856) (lf 450611) (lf 450611)) (node (lf 136354006204568) (lf 16107044936) (lf 136354006204568) (lf 136354006204568)) (node (lf 3293453) (lf 8191327221019652587528) (lf 3293453) (lf 3293453))) (node (node (lf 5972959257) (lf 1053925882802176024) (lf 7674728333653995716650) (lf 5972959257)) (node (lf 5033730115) (lf 1053942375476805676) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 981901273845153876) (lf 15772442819) (lf 15772442819)) (node (lf 3391803) (lf 1044912086343614476) (lf 3391803) (lf 3391803))) (node (node (lf 10625756950164884619280) (lf 112160387203096) (lf 8560289158177139441734) (lf 10625756950164884619280)) (node (lf 1663051) (lf 136347495743532) (lf 1663051) (lf 1663051)) (node (lf 129207784521898) (lf 131948912361572) (lf 129207784521898) (lf 129207784521898)) (node (lf 3539301) (lf 972858889278455828) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 8560262109091584475156) (lf 1335429)) (node (lf 12013854883) (lf 136349643374616) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 12214403126) (lf 1679437) (lf 1679437)) (node (lf 69826438291535) (lf 972858891627593748) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1155085) (lf 92368037019688) (lf 7010528444612839030810) (lf 1155085)) (node (lf 58827831861283) (lf 112156897542172) (lf 58827831861283) (lf 58827831861283)) (node (lf 1728595) (lf 819258) (lf 1728595) (lf 1728595)) (node (lf 136905775456473) (lf 8560027915313891016712) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7748434236364146507923) (lf 14630838362) (lf 8191327236412815376420) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 92365822427176) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701915) (lf 136347495743560) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375389) (lf 8781316788803793485836) (lf 3375389) (lf 3375389))) (node (node (lf 50031738724379) (lf 918817891967926296) (lf 936859778536783920) (lf 50031738724379)) (node (lf 97926681079912863791333380) (lf 6845693996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 9372062998708729348180) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 7305586274501646270484) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 8191093041535610290198) (lf 4630585349)) (node (lf 11275640964) (lf 1116976278525493272) (lf 11275640964) (lf 11275640964)) (node (lf 1695823) (lf 9150539923744552026166) (lf 1695823) (lf 1695823)) (node (lf 1144045712696787118) (lf 630578717843881992) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 647215) (lf 9328951340) (lf 8560226083593100328986) (lf 647215)) (node (lf 26941055082509) (lf 123152013983772) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531270608053633044) (lf 136347495743546) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 14093884496544902398014) (lf 936823494652854280) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 30238650343447) (lf 17046790270) (lf 7305793449980110340134) (lf 30238650343447)) (node (lf 1405189058061467672) (lf 11275124776) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 1144037465621479582) (lf 131955086458956) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3309863) (lf 7453178237092054122508) (lf 3309863) (lf 3309863))) (node (node (lf 1279038238836817932) (lf 8043600154838469885976) (lf 7674737351848366751806) (lf 1279038238836817932)) (node (lf 12027736546106405347334) (lf 981901273039798316) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 57731139051561) (lf 17046683748) (lf 57731139051561) (lf 57731139051561)) (node (lf 3342673) (lf 8781343814799604269076) (lf 3342673) (lf 3342673)))) (node (node (node (lf 73735) (lf 83571943637016) (lf 7674728322658879438870) (lf 73735)) (node (lf 1384489) (lf 100059182366748) (lf 1384489) (lf 1384489)) (node (lf 13893198023) (lf 1053942375477182518) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 8191020976244990836744) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 119856096297018) (lf 7674755349754201849888) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 954855485616783400) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769417) (lf 1008922871206674504) (lf 66526963769417) (lf 66526963769417)) (node (lf 3482023) (lf 7674737322161552801800) (lf 3482023) (lf 3482023))) (node (node (lf 48929945346069) (lf 1117024658312331376) (lf 8781587019075087368230) (lf 48929945346069)) (node (lf 12819292335) (lf 9150638995239772962856) (lf 12819292335) (lf 12819292335)) (node (lf 123709958062288) (lf 9150639015030982262860) (lf 123709958062288) (lf 123709958062288)) (node (lf 3375413) (lf 7969732107153134878732) (lf 3375413) (lf 3375413))) (node (node (lf 14966595743) (lf 1116976278525132824) (lf 8560262135479863541828) (lf 14966595743)) (node (lf 57729259986953) (lf 1117012562409111596) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 9150639022727563657306) (lf 1925227) (lf 1925227)) (node (lf 3342687) (lf 7453223277486374420500) (lf 3342687) (lf 3342687)))) (node (node (node (lf 92918464454789) (lf 83571944243224) (lf 6125039693076896153626) (lf 92918464454789)) (node (lf 57727112224777) (lf 4832313372) (lf 57727112224777) (lf 57727112224777)) (node (lf 101553901283135817486237712) (lf 136347495497786) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023543) (lf 6125039683181291503624) (lf 2023543) (lf 2023543))) (node (node (lf 14026940553) (lf 9328967752) (lf 909817289648767012) (lf 14026940553)) (node (lf 12282388627) (lf 8264961092519480180776) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 119853613269064) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 8781650052977196253192) (lf 3260687) (lf 3260687))) (node (node (lf 119307280507029) (lf 756688303235072024) (lf 7674737340853250474026) (lf 119307280507029)) (node (lf 13356277955) (lf 4832313388) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 1008922871609426004) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522875) (lf 7453367388276404027404) (lf 3522875) (lf 3522875))) (node (node (lf 15100813471) (lf 8855355973274968883224) (lf 8191291228506517274698) (lf 15100813471)) (node (lf 99740291179273090748661770) (lf 1117024657037197356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742797) (lf 1117021358502264932) (lf 7315742797) (lf 7315742797)) (node (lf 3457383) (lf 7453340371076686266388) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 548869) (lf 3359083) (lf 7674728321559367811092) (lf 548869)) (node (lf 1008894837821472912) (lf 954846690597830680) (lf 8560289163674697580624) (lf 1008894837821472912)) (node (lf 129206509478091) (lf 954863182198292534) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315693645) (lf 1117021358502264934) (lf 7315693645) (lf 7315693645))) (node (node (lf 756683911430455428) (lf 100064618266652) (lf 7453205266386399789082) (lf 756683911430455428)) (node (lf 92919941079177) (lf 112155286896668) (lf 92919941079177) (lf 92919941079177)) (node (lf 132506252353743) (lf 1144026463994478650) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523800631) (lf 7674566185375712411656) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 1008918476045942860) (lf 7453340379872779288612) (lf 1812111379)) (node (lf 169328146415636) (lf 954855485616898088) (lf 169328146415636) (lf 169328146415636)) (node (lf 12765696388194831515674) (lf 123152148201544) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162391) (lf 6124985642184786214924) (lf 3162391) (lf 3162391))) (node (node (lf 119307817394325) (lf 92369177608216) (lf 8781559999676346351658) (lf 119307817394325)) (node (lf 14161600707) (lf 123151745237036) (lf 14161600707) (lf 14161600707)) (node (lf 13134568226422339960868) (lf 1117009263874310228) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3309887) (lf 7674755338759085572108) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1204363) (lf 3424627) (lf 7010456384819777716246) (lf 1204363)) (node (lf 1351717) (lf 1008889886260592664) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531386436) (lf 1053942375476953142) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507192090831) (lf 111058929401904) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 112709673787525) (lf 1053934681110429736) (lf 8191210137324945391642) (lf 112709673787525)) (node (lf 129204361715875) (lf 1117009263874179100) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698586323) (lf 119853479051322) (lf 14698586323) (lf 14698586323)) (node (lf 16712007896) (lf 7453232278088559411208) (lf 16712007896) (lf 16712007896))) (node (node (lf 5704458261) (lf 1106020) (lf 7231889380094826070054) (lf 5704458261)) (node (lf 855784546461073558) (lf 918826689671823400) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12913288357932668928030) (lf 1117024657037197384) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178785) (lf 7231799293808627335180) (lf 3178785) (lf 3178785))) (node (node (lf 85232590957989897410068490) (lf 83569594957848) (lf 999913472794427440) (lf 85232590957989897410068490)) (node (lf 112163408068740) (lf 954875276826345516) (lf 112163408068740) (lf 112163408068740)) (node (lf 66528037642343) (lf 136354072559706) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244363) (lf 8781325800401094754324) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 765694403246637078) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 92361929850908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 128655075131446) (lf 5302214727) (lf 5302214727)) (node (lf 62129856716849) (lf 5534689829625983565832) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433745) (lf 100064618414134) (lf 738678303040503840) (lf 1433745)) (node (lf 1433647) (lf 131948912345116) (lf 1433647) (lf 1433647)) (node (lf 118761551708356) (lf 954875276826345544) (lf 118761551708356) (lf 118761551708356)) (node (lf 140203773386943) (lf 7305766411889671651336) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10256632915856606773254) (lf 123154631262304) (lf 8560172046994641551398) (lf 10256632915856606773254)) (node (lf 11585104751532957909018) (lf 8634058103580927934504) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690018385) (lf 8855446073854818779212) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260715) (lf 6272613637970259607564) (lf 3260715) (lf 3260715))) (node (node (lf 4228128799) (lf 8855256894083166552088) (lf 7674737355146901635140) (lf 4228128799)) (node (lf 13826056326) (lf 1117009263874179116) (lf 13826056326) (lf 13826056326)) (node (lf 108807751488355205487820840) (lf 139653681234026) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490133) (lf 7010483405318030360596) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1237127) (lf 819738704125280280) (lf 7674737329858134196246) (lf 1237127)) (node (lf 3288670247) (lf 123151745122332) (lf 3288670247) (lf 3288670247)) (node (lf 16040845519) (lf 9371999931821271629878) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 6124994647185017716744) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 112159514787912) (lf 8191327234213792120864) (lf 5435957261)) (node (lf 16040583343) (lf 92365822197800) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930389) (lf 1117009263874179144) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260681) (lf 7674755336560062316552) (lf 3260681) (lf 3260681))) (node (node (lf 48929945346057) (lf 83566776254488) (lf 909820588183650346) (lf 48929945346057)) (node (lf 140200551833775) (lf 918834384642424876) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859683) (lf 123159530176596) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 8191102043237306908684) (lf 3522869) (lf 3522869))) (node (node (lf 14966579351) (lf 1008889885857742872) (lf 7969903275824812474438) (lf 14966579351)) (node (lf 48933166948361) (lf 1144037459110920236) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411962059) (lf 1144037459110953056) (lf 131407411962059) (lf 131407411962059)) (node (lf 3490145) (lf 765693303735009300) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286739) (lf 3162479) (lf 7674737328758622568468) (lf 286739)) (node (lf 2886000675) (lf 9150539907251877609496) (lf 8781650096957661364312) (lf 2886000675)) (node (lf 129207314800843) (lf 100062269489206) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929895) (lf 9150666053121420951658) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 221195) (lf 116557561364508) (lf 738675004505620506) (lf 221195)) (node (lf 92919873962120) (lf 123151745351708) (lf 92919873962120) (lf 92919873962120)) (node (lf 132506252353681) (lf 116554944118842) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114783927) (lf 6272631650169745866760) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013707411) (lf 1080976068271767559) (lf 8191237164420267802660) (lf 12013707411)) (node (lf 4228309015) (lf 1144006672785031208) (lf 4228309015) (lf 4228309015)) (node (lf 120410684874907) (lf 6845923400) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293463) (lf 7231790286609372577804) (lf 3293463) (lf 3293463))) (node (node (lf 972865490711134356) (lf 8633832914803465977880) (lf 909831583300042800) (lf 972865490711134356)) (node (lf 8338874188302428700867) (lf 136347495383084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 1117009263874326612) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195205) (lf 8191291194421656813580) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 3252619) (lf 7453205264187376533526) (lf 1597587)) (node (lf 6778331173) (lf 83569729634328) (lf 6778331173) (lf 6778331173)) (node (lf 112713566560397) (lf 112162400469046) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485263) (lf 1044949471014486096) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 112159649513604) (lf 1116985075625295912) (lf 7453376403172240179226) (lf 112159649513604)) (node (lf 128654337392778) (lf 819228) (lf 128654337392778) (lf 128654337392778)) (node (lf 14698569875) (lf 123152148201530) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 8560036922513145774088) (lf 1007675) (lf 1007675))) (node (node (lf 117108257235077) (lf 835595) (lf 909818389160394790) (lf 117108257235077)) (node (lf 1107989974220062870) (lf 954855486690852904) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123710025195679) (lf 954875277900152908) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293473) (lf 6051225687487578062860) (lf 3293473) (lf 3293473))) (node (node (lf 119857170497674) (lf 1116976278525018136) (lf 1071984262045827120) (lf 119857170497674)) (node (lf 1630279) (lf 112156897542188) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 131956428636256) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457357) (lf 7010456383720266088468) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 909809593067372566) (lf 13221568645)) (node (lf 100616656707747) (lf 918826688060915740) (lf 100616656707747) (lf 100616656707747)) (node (lf 7449731143) (lf 9371927874227233570870) (lf 7449731143) (lf 7449731143)) (node (lf 13577312604388730732592) (lf 666607514862911496) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1695883) (lf 981884783653765174) (lf 747685502295261216) (lf 1695883)) (node (lf 7449485359) (lf 1117021358502264860) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 112156897542216) (lf 1777753) (lf 1777753)) (node (lf 140203706269886) (lf 7305793433487435923464) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 711652314142883974) (lf 128652189450340) (lf 7674755353052736733222) (lf 711652314142883974)) (node (lf 34638576148527) (lf 92365822656552) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401457315920) (lf 1053954470105088076) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522861) (lf 7453205258689818394636) (lf 3522861) (lf 3522861))) (node (node (lf 6375596059) (lf 918817891968040984) (lf 8781541999571487998020) (lf 6375596059)) (node (lf 57729259987013) (lf 819244) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803241) (lf 1008926170010091610) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391835) (lf 7674566191972782178324) (lf 3391835) (lf 3391835)))) (node (node (node (lf 40133852209157) (lf 954846692946640920) (lf 8191291199919214952470) (lf 40133852209157)) (node (lf 7046766631) (lf 100060390408220) (lf 7046766631) (lf 7046766631)) (node (lf 62127843434569) (lf 589882) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023651) (lf 7674521149379438624776) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 1138760) (lf 8560036937906308562980) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 1144006672784916520) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136354476007636) (lf 819272) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195149) (lf 7969930263337716285448) (lf 3195149) (lf 3195149))) (node (node (lf 1677893641) (lf 981868287690506264) (lf 8781505956480817807402) (lf 1677893641)) (node (lf 1556640) (lf 1008906378532012076) (lf 1556640) (lf 1556640)) (node (lf 6778806307) (lf 131955623329876) (lf 6778806307) (lf 6778806307)) (node (lf 3277113) (lf 909804095509233676) (lf 3277113) (lf 3277113))) (node (node (lf 53328528777241) (lf 1116976278525247512) (lf 8191327255104513048646) (lf 53328528777241)) (node (lf 57729796874249) (lf 139646433263660) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857656139978) (lf 9150666047623862812768) (lf 130857656139978) (lf 130857656139978)) (node (lf 3424613) (lf 8191120062033862934548) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 8191291198819703324692) (lf 1106053)) (node (lf 12013838499) (lf 10201366552) (lf 12013838499) (lf 12013838499)) (node (lf 8634058124478226456714) (lf 1144014369366425654) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826572574799) (lf 738667312957390860) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1269899) (lf 136347495137287) (lf 6272640667264605274138) (lf 1269899)) (node (lf 127554691563656) (lf 131948912115740) (lf 127554691563656) (lf 127554691563656)) (node (lf 8855446076609906966672) (lf 1144030862041055290) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121147481) (lf 7453223270889304653832) (lf 8121147481) (lf 8121147481))) (node (node (lf 14161207443) (lf 1008922874092453972) (lf 8560181053094384680996) (lf 14161207443)) (node (lf 65425170161703) (lf 981877083783888936) (lf 65425170161703) (lf 65425170161703)) (node (lf 120410617757850) (lf 139646433263688) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244315) (lf 7969660049559096819724) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 819738698689380376) (lf 936856480001851440) (lf 1269787)) (node (lf 55531042054213) (lf 119852807815212) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 9371999948313946046548) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227975) (lf 6124994653782087483412) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 3449251) (lf 6272631657866327261206) (lf 872488965)) (node (lf 11275640994) (lf 1143997876692353048) (lf 11275640994) (lf 11275640994)) (node (lf 114362968260748) (lf 9150503894947532996662) (lf 114362968260748) (lf 114362968260748)) (node (lf 1080995317913600174) (lf 5903588682303826657288) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 253963) (lf 1105964) (lf 8191264180520473935898) (lf 253963)) (node (lf 24741897609229) (lf 17046683676) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 131948912345146) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438225983) (lf 882780298319101960) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954846693886673028) (lf 16644137080) (lf 7674701309857208188966) (lf 954846693886673028)) (node (lf 335897) (lf 119858042454056) (lf 335897) (lf 335897)) (node (lf 140202699612319) (lf 9371900864724097204300) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211559) (lf 7010456379322219577356) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 7527091320773662916632) (lf 7969876249829001691198) (lf 15944730714125)) (node (lf 12027628456416746422278) (lf 1117004865827602476) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 62129454227497) (lf 15704342628) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211601) (lf 7674539170375017906196) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074183301) (lf 3473791) (lf 8560145016600784257046) (lf 11074183301)) (node (lf 819747502366670982) (lf 92365687947292) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14027448519) (lf 8855446061760190873654) (lf 14027448519) (lf 14027448519)) (node (lf 16175186128) (lf 7453151213295266594824) (lf 16175186128) (lf 16175186128))) (node (node (lf 1433759) (lf 9328721978) (lf 7453340377673756033056) (lf 1433759)) (node (lf 4228243495) (lf 92362869407784) (lf 4228243495) (lf 4228243495)) (node (lf 66526426865737) (lf 1117004865827602504) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 8191237149027105013768) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 136348770959462) (lf 7969930279830390702118) (lf 1253401)) (node (lf 11732696719070832476190) (lf 1144006672785375272) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123710025179297) (lf 1117004865827815500) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260721) (lf 7305649320498383061004) (lf 3260721) (lf 3260721))) (node (node (lf 10805829787) (lf 1008889885857628184) (lf 7969930296323065118788) (lf 10805829787)) (node (lf 44535120453641) (lf 16643981356) (lf 44535120453641) (lf 44535120453641)) (node (lf 16644907176) (lf 1144034160576069722) (lf 16644907176) (lf 16644907176)) (node (lf 3162463) (lf 6272631656766815633428) (lf 3162463) (lf 3162463)))) (node (node (node (lf 79791760605869319544422404) (lf 1008889888475185176) (lf 8781623039076013375510) (lf 79791760605869319544422404)) (node (lf 57727649128485) (lf 1008906378532012060) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192781) (lf 6845694010) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859763) (lf 7453178234893030866952) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 9060515912) (lf 7969759141945038684196) (lf 10805715085)) (node (lf 483379) (lf 7822239234749645635624) (lf 483379) (lf 483379)) (node (lf 136354476007576) (lf 16643981384) (lf 136354476007576) (lf 136354476007576)) (node (lf 3162383) (lf 8560262102494514708488) (lf 3162383) (lf 3162383))) (node (node (lf 5972893705) (lf 1080947480969052184) (lf 8560172049193664806954) (lf 5972893705)) (node (lf 5033746499) (lf 1080963973643681836) (lf 5033746499) (lf 5033746499)) (node (lf 15772442787) (lf 8634058127770183745620) (lf 15772442787) (lf 15772442787)) (node (lf 3440955) (lf 7231979437793722482700) (lf 3440955) (lf 3440955))) (node (node (lf 10625756950164750401552) (lf 8265060162915189489688) (lf 8781650087062056714310) (lf 10625756950164750401552)) (node (lf 50033081294923) (lf 1080992560946429996) (lf 50033081294923) (lf 50033081294923)) (node (lf 1071985919098699946) (lf 136347495743588) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3359079) (lf 999880487445331988) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 8560289130689348747284) (lf 1597573)) (node (lf 15235080355) (lf 139648178307096) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 981884780365283382) (lf 44535388921925) (lf 44535388921925)) (node (lf 110620845065368920025317422) (lf 909811795379175450) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 42334217805837) (lf 92368305455144) (lf 7453250302382673575962) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 981901273039798300) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 835642) (lf 6107603027) (lf 6107603027)) (node (lf 136905708339416) (lf 747672308155727880) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1220629) (lf 14630871130) (lf 8560262117887677497380) (lf 1220629)) (node (lf 105015642742935) (lf 1053934678895558696) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034719) (lf 139646433280072) (lf 53332690034719) (lf 53332690034719)) (node (lf 3391773) (lf 5682272791614206427148) (lf 3391773) (lf 3391773))) (node (node (lf 50031738740763) (lf 954846689523761176) (lf 972888576092618800) (lf 50031738740763)) (node (lf 117111747289283) (lf 128649974579244) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454243941) (lf 123159932829786) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408201) (lf 7453160227091591118868) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 7453232285785140805654) (lf 1409392645)) (node (lf 1368103) (lf 9150638986443679940632) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 119858981978166) (lf 5436465227) (lf 5436465227)) (node (lf 1974385) (lf 7231754255613330292744) (lf 1974385) (lf 1974385))) (node (node (lf 81605370723245044590002182) (lf 128652189450284) (lf 8191327230915257237530) (lf 81605370723245044590002182)) (node (lf 59926672416805) (lf 123152148201500) (lf 59926672416805) (lf 59926672416805)) (node (lf 1531272257522401300) (lf 1117021358502264890) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 115457101795695841518534718) (lf 999873890375565320) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 84022336846697872777953286) (lf 1008926172627337306) (lf 7453367402570055188518) (lf 84022336846697872777953286)) (node (lf 34638576115739) (lf 136350717116456) (lf 34638576115739) (lf 34638576115739)) (node (lf 9371954918371161129118) (lf 136353133035596) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326247) (lf 7674539165976971395084) (lf 3326247) (lf 3326247))) (node (node (lf 1279039888305586188) (lf 8264961083723387158552) (lf 7969885257028256448574) (lf 1279039888305586188)) (node (lf 12027736546106338197510) (lf 1008922871206674476) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642313) (lf 16107044966) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375445) (lf 6051252713483388846100) (lf 3375445) (lf 3375445)))) (node (node (node (lf 188423) (lf 83572212072472) (lf 8191237156723686408214) (lf 188423)) (node (lf 26940786663461) (lf 4832198684) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972619) (lf 1080963973644058678) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 8781316786604770230280) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 123154631229498) (lf 7969903254934091546656) (lf 1187857)) (node (lf 12819226795) (lf 11274649640) (lf 12819226795) (lf 12819226795)) (node (lf 53332287234073) (lf 116554944118856) (lf 53332287234073) (lf 53332287234073)) (node (lf 3514795) (lf 7969885227341442498568) (lf 3514795) (lf 3514795))) (node (node (lf 18143619768329) (lf 1144050654123114616) (lf 8191327237512327004198) (lf 18143619768329)) (node (lf 12819292319) (lf 9150666016837537234984) (lf 12819292319) (lf 12819292319)) (node (lf 123709958062240) (lf 9150666036628746534988) (lf 123709958062240) (lf 123709958062240)) (node (lf 3391797) (lf 8560027917512914272268) (lf 3391797) (lf 3391797))) (node (node (lf 10671579287) (lf 918817891968155672) (lf 8781623064364780814404) (lf 10671579287)) (node (lf 48933703852101) (lf 123152013983788) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 9372063002007264231514) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375457) (lf 7969732111551181389844) (lf 3375457) (lf 3375457)))) (node (node (node (lf 92919001325701) (lf 83572212678680) (lf 6272613645666841002010) (lf 92919001325701)) (node (lf 3288670217) (lf 116553870163996) (lf 3288670217) (lf 3288670217)) (node (lf 101553901350691461298487312) (lf 954875276826345530) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523817079) (lf 720650710391455752) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027071633) (lf 128651921014856) (lf 936838887815643172) (lf 14027071633)) (node (lf 100067571941522) (lf 819747497869492264) (lf 100067571941522) (lf 100067571941522)) (node (lf 50033349713947) (lf 1053962166686400584) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 5534689831825006821388) (lf 3293455) (lf 3293455))) (node (node (lf 88520954929289) (lf 6715371531134182948888) (lf 7674755355251759988778) (lf 88520954929289)) (node (lf 13624713411) (lf 112155286781996) (lf 13624713411) (lf 13624713411)) (node (lf 13134568226422340206660) (lf 9371954912317672259668) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3162431) (lf 7674728317161321299980) (lf 3162431) (lf 3162431))) (node (node (lf 10805780625) (lf 9371864807339775852568) (lf 8781587038866296668234) (lf 10805780625)) (node (lf 99740291233317385855918090) (lf 1144046255204073516) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742765) (lf 1144042956669141092) (lf 7315742765) (lf 7315742765)) (node (lf 3178857) (lf 8191210134026410508308) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p38427 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9b4038800504894bf697e80bea5ff0b4495f52718f2a1e9641f87a4882f026c20b45298d6e14a23cbc0bf25fe050237dc0bf0dee1bec41e882f0dc21e5c0398007076d1e4e93887928837026c20d53ab80f24cfc0fa53a3839a023c9d153a9861a4afa9d3c4590a854e9618a92d0a74704249d0c31526754e7e152800f03414e7615f9228a737183c69240a5806e02929ccd33d0e894e5e13482f124e64afa9cac05d07ae0ee29c8d391017d4e4e3da847ca7231bec99e80748e031c0405f538f80ba057c0a0538d8bbe10029c5c54b24854e2699e87b8a70f0ac417553858dee02fa9c1c0bf0dee20f499c5381a582091a9bfc16525a1209642288250cd94df602e8263007601c29bdc34106a54de699e8754a6ef057c074826905964b429bac05d007a0fa403952d180ba4c343ed873d048a003c00292d0a61b0174374870f26194bf697e824a8f0b20443c253738a9602fc96bd2d703e94dc63ed8748a6df019c0f3814e8f2320bc3c8479d8f121e7237cc6f9017d490e05f848124861bda9b6d33f03e14dae1098234a6d34cf43785367821204fa14fc341053d1dd64228774a6cb4c04395536390221d1a9b0c2a126bf02849aec7490fb61bd2552c2030ac9282e5058123024e2a92505ca0b025225d29adc6b31066211442146df8dbe1f1a9acc49b0aa11f3e42287ce906b20dc41a46ff8dfe02fa3e0c8450f814d5e3a0927105d54d561288328a6a7122432b535183c20daa9a7c04901ea0194989534d81ee4bda427c851109e4a829a5c17f01114d2622d80dca68f012c044534581ea1b6a95bc0c501964ada96fc0bf25be1d0a9a1c83d0e8149f6026927ca68320bc39c533f8e564cf641786e4a66701841349332a677017c05f92ff028d4ce63a882f08ee721443b9533781b20daa99ac74326120bba999c03900e14cc641f86eea65f4aec17752298cda1acc91488228d7b4cac35e532da5424cae3599229109d4ca690e87eaa64f1604965c66d25961faa992c0f92647014c0545321907e1d0a97ed2fd0e714c7e0309314a5f3070c0da80bf01461bdc41e86ec8db7025402480a88dab1cd439e86d50db61b843cd92f8a63b1bec05f52f9a5f201d298dc82f0f2d4c6639e87db0f354c5e22f8542a62b083c123531382ae0212988c377077d4c3e0b292eea4d7012c93546d980be03ac13f8165017e1bdc37d86d50db21b84385930d80e2000c09f5245809a4912985c0a105d61bbc984c83f0ea54c1e04d930588aa0372981d2ff017d4bee97d80bea60320bc38552ff8e164bf641786faa5f71bf4933813e8eb31b6c3ac52f9800e0ee297bc095256d4bd63b492f3907a1c1a978c05f007603a40af92ef80e24ae605f92b90dc14bb64088718a5d749cc17552cda59a1cd2974c1cb027d4b9e0328084a5cb20f439a408380ca020a971c83f0e294b8641e8792a5bf20fc37c52dd81220b2407792d8a5b70184133824503e21cd441e8726a5b307c405f92d7a5721c9a0d6c09703594b56085814ca5a71c34408873aa5a304fc03892cf8e0e4b3641e86e08e0720fc38152cb90a2208a11ec09904794b2602492c782fe0212962c5932509496e04d925aa5871b6c39e4809908a2022960c73d017e1b6c37f423d85be0ab211bc237003a08f20d8c09703614afe10782448363044c0d852bd85d64aee05f8751257320f437b52b780a202a295ac0c5103b031c1b5408980ca022236ec6dd10394ace28d8560a56319fc35d921fa43e1a6a957c04f24754ab604b81b0a4bb49743b952ab843a087c33d46df8dbe20ea954c08103254a9e0f78550a54b1a042d6869aa54706740dd52a18cfe4a5a3afc8450ebd4a7e06d8540a53b1a34351529b8d0e1af294cc54f0f8221143f052978d521af292ec8510eb91d86359925d0ec1209e413866ca52b123432b52938e421f0e41b87c2a5231a2c36547cd90a21f32947d28b0cf54a3641b8760a51700b40178578a5130b7c154478d85ba0aaa252c49f094a0e6e1cd80150f1a20f43695287881a10ca942c6a90d72192c4278851102d4a0e2a7849b906a20dc3f144918922032424d5281803600bc1d2527f842a0aa293ec065051a0222920c385248149ee04d845d070a106a93cc10b026149de93b8eef07aa3b7a93bd26d1de60f6476e527585de49ce39a9271907a1d423bfc83d0efd49be06480d9040d49b61f583d31dc549ae03280fb030a0212934c79924cf20443865265819e035401952638c0249862c3925f8d661fbc92ec837108d085e10b82190cf50f06035845d0781496e22f841a879301ac1e4524d80ca03fc926525988ce037292bc1110961495622c925383ba14ea23fc43f08fd494607d81d902fe081a927c0fb00ca49360c580848faf20f43eb524b8d161a8a924c559248f116424c524580ca0a340435243907a1ed2920c09b08ba104a918c09b06fe48c291fc457247b01ac29ec37d078514e629e80d90a7148ee03280fd010d48e60ee8559246f116429f523580ca48ba919c06501fa0212918c42d08aa104a917c457078148b635683f90bfa48ae28086b30f9a48a64288840a44f0b84156522584360aa2911c8330fdb21143f652218d5a0fe4283521f90624876428884ea43713b435141ab823606aa90cc4a9095600ca90bc21b05ba096a90ac603084d484e60e84dd1881352623a84791a91) (ReplayFast.packedGroup 6 0x4b9a05fc2e7269102163838085017e44d2372c26901de070c107808f05960184083816b036600e499986e1107a1b4c38987350e82005437293f0817f0dbc8b6820f214a023c8c782cb25aa3ff405f8f7901ca0acc01f81b726c102fe85292d51ffa45b4107808f231e0b2c04a80f7017e3b2407593dd02ae4ccc370883d0e820a841589323220d128609584a124511b960d19315257e0a842b984a306861a2415a9228817f03dc03392c8810b1c1c04293e127ea0b3405f86e5213239dc79e909f210e09a404682b3041e0a843a193668dcb073437280610dde3acc7b490d301d609a401b81b502e61bde9b680708ddf023c1668341041e0a94377826926c91bbe1668e85273e3902372c08f059a44a475390d11ec60d0407581b5006e0acc38640bf8e32427c7b48eb325aa3fac0b781b722523acc13480eb00c207340478039059a4ccc37086e30dca20f441f882f0dee1bbc3aa80bf01460bc420e843d0c7e11b49ef917e8e330b340488719213239dc79e820f01d609a415993568e33024496a82cd039a0d0438c820f054a1d1441793eea7ef395c0db8e408e3302447b18fe30566041c0db82a30e32068296ac1d900ce05e496a53e1810a4f849fad0a3225e1ce68b3808f06820b5c1078738a7e3023c08381b303414f86042870727c23acc9f8836ea75715341f693aaa7e715d401953f1a25209a40758061059a025407b93dd02ae05e47f5830d26661b8441e8735048a082c99190f28e9b207c3a653e1a7c20dba9f6c4dd06791ce61528745105e1ce2992c1c704d203ac107806101220b3404a816b26661b84372883d105e1bdc3a0872b0eaa02fc15081f505e20ac42389091264a42ca38ac16b03661c540f853e181220b34042870727c2083c9ee815702f24fbc4178745054a0d0473b8fb527d24b349f653ef859a1ce639c93ed80c20c349e992bea7d303ac99953e181ee0b3404287071d4e426402e80eb06824f740ab81791fc609fc01c80710dc220f43a08716a7bb07649dfc067029a03dc9df53d181ee02a29dfc01b0153025405453a980ce07640bf814c810b1c1c042836ea73f039415981b50e914dee9bd81b503663c4a9bdcf4f036e3f323a4c09106820a943a487db0dea454c00180a0a6cf0b349af53658e8a20bc39c8061059a4ea29afc0ef05d54d5e9ab82a0a6270c349ea530985660ac47ac5153812207341a093e103411b6e07d86da8e2b02443968729102220fc3a38715273d1d0e9848742810b019c0ec817f029a006c042470da6be0a8a042c06702fe03ec0424707a2a61c1c89a918f214a45b482882cb0396083c38690d701de4d147bc81b50622058496d470d841e04240e5808f059601843868f7905660a843a2882f0e720c449b3470d859601841888267257e1cec408870d027e056c9a68ffc8e0f1c1c851912f22ce413c04781cd06820b5c107831527d11c1e166934527ba4dec84f904b1ed20734084831501ca1cf4879870721a606d40b081cd25ae4d940f84707809a019407d931301f60c5496b87070e1a20f440887510ed21cec9e8473d80c2082c12f82450e7a1f6c3878146a6f70b34048820f277e4dec81453bf841e024403082cd062a4fb418a820f012201841668341277e0a929f6cf3d05660a849dfd3bf0e894f761669129213240fc7b18091039a0d0408482b305461d243ed871b034206d40db90d124d63f8a9e8c061059a099c19e82450496082410590f3279e03cc8bf924d248a460434c9184a79f0bc42d39185051a08d29dfc82f0e724d9a9bdc341054a1d14417873900c20b349e8936784ce4afa96bc1cd00c20c549b352558ab249528a9d15327ba42928d9c031047514f6038803d0a7a46ca968d3bf0a964b5a1e1c021005e0f0a8a9d3cf25a244bc8948ea7213240fc9e8870a8e2f024404a82a5041a4c8c876470b82120734075805d068202441668717034e4fb48a9870b02be434407b93ee8e17073402e82cd26ce1c2c417878326f54fbe0ab816727ce45429f6d33b028e1484387878706b51c5e02e8717105e1c2c9b3815f02b243449f5d34d1fc54b469e793d125a14f8e2ad8498a5a30b5c9f18e77214640a4075826903a24ddc968908702b24d347da53e385ae023c0e693e30682083c9f4c2a50e8620fc3c0937aa7c74f8c8b353e783ba155c10353e583ba150a9f1c2d7039a412c759937f84d24dfa9f0c71905494d8e31286ce8e334d8c38c53df81fe12529e7d3cf27ba07349e893df225e44a4753903f059a09fc075816526f64c343c3c7db0f0d4f7e0e682d727a64f7c75d904f1ede059407092d0a7bf0b5c0e693d520963acc9bfc0eb26fd4f5616b8061039a4dec9ea92bea7a7099c9e953dda26a463c7649051059603ac134816527b7072c9ecc31125a14f5e16b81cd06824afc1ad93d58e7220bc3c153d384da3aea9e8c30d061e40fa9e7d099214a39dc851902905ae09a418a80eb02ca074496847a98f121ea29e6c83d0e254f2e017801b0751021e0328086a793076406e53c78292047296fd2df0549489e04c9226a78b013c91944ff89fe48a29e1c2bd01ca4af29e0c0fb25cd4efe0798443017d1bf637e80bea77b116406e52c780ce4b1a9ddc64708f94ee6048933aa76f4b84370539780ba4e5a9dac069078d4ece2628132a7634d940fa53af86ee4e329d6c05d02e6)) (q (ReplayFast.packedGroup 6 0x91412e93d3237703ec0c2804b010544d60db91348e731ce41b7516d908638a63f3854e8f030b2c12f80e500820af497847398546099c04282a30e72427c1d88f69064e03948b681cd011e0b2c030830923763acc01b87810e6e4b0c97293310dd21bfc3a8807500e210f417892c502ee11bc051918122fe107471492b781fe124a3c0d16d1ed20c9c75981d905960c24122824b001e4b1495b80e5039a023c165806102de1e0495c93e8a58b07640db92b79fd605e48e0c10b029d42963d888428f0300dc07282cb25e20b040e68e250f021b8437186e9279a1dfc998875903460d6405182f10d0a187429090a508da4b123c0c78100e946ee07d817f21af435c8799153809a4b9a86bc0e50596082c15e92eb04894296178835908da148440784528e730a8c16583b1010a0c2410787391e7a0acc85282a08e73083c1658739214b1d149a08ffd84ce09127bcd34124fd1ce615282a106820acc7bc43b185464d141d8918f0e72428a29ec15f24910ec69a282a3010a0c2429e909f22da3acc0e6826901d60ec486988372512412c7f580511ffa055c0be918125fa45fc828c0f901513ff61848837256e412a1d8d16d039a023c184934d1fd6041c1d8820b21e63b2602993d09c53155c2ad9183088645fa3c0c43d07660f1c8bd43b1a69a3fac01c80eb04d20b2c03082450e6e4b0c37486ff087a01d400a837107620f248bd453d85460b2c9a28061010a0c2404891530f023b2471490a521ae09a4075883703861b9493f90511ffa4b0c03386e90dfe10f495b815702fa01e429e91c107b646ea3c0c20f05960c2497f82691cee0d0495f82a526421e0297fc20f05960c2493f87370e764b0c990872d0ede1ba415283411cee421c0759325106e071c7da9029256e055c0be807903ea4fb485a52b782164adc0a7515386124bfc764826924fe4b0c374934d22a63ff297fc30927a6083c165927f0e6e4b0c99086e9054a0d0473b934d1f6a454e0b793e8a26b041c8a94327864e19cc197471784961c5698c83b88e171a6419e42a3810a0c2484c9135225244bc1a082d30e163d8c15982a30e8e1e1495f470ba13244d40e6912905a60d048978085061202549a28ea701d61c2c81f80670e2e43441a987150f023f8c990805102160a94104820d006646cc8764717a13207341a080f705a61c5c3a3878506a54b4607992d08e2b070c38a52db81de4b6a97ec05d27554be616493568e930b4c3a451b3803e46ca978c08d26154ba604693c2a59301849c052b180c24bf235ec6a90d79129607192f88947128c252529b80964b9a93bc0e9275949b616593968dab018c36a5215838a4bc28a9c2d322a5214603093d6853f024414f484d859a0bc2425c0932719212604993ae8a531144294484785ae4e8a422c44926212106354932c907f167493b483d838a4e3a41bc1c526ed20be2209394814b023405248278d524ac240fc6a9253520561f6926c80eb017403a407180ba01c203bc05d00ed01ce02e807280f3017403c45e58d5617922f1c6ab0bc5178635585e08a0b1ab428245018d5a14020d0c08f0341091603082448543024415041a3811e068a0d3c08f034d0eee03183ba8773018c1dc40a1811a02821fec09307f90ede03183b6877f018c1df43bd80c60ef20d2c08f034909260308248849b0184126424780c2091a125c0610495051e02f81468283017c0a0414380be050a0a2c05f028904fe02f813e87f7024c1fd43ff81260ffa051c08d0145204e23b9214854b024415244018126100235cc6a90d710d1635783448a0f1ab428345038d5a140a1a5c6af06950d263578348868f1abc1a346bb8d521aea35fc6a90d7d0a8e04882a2902320dc41347fb906e1fea3f7c8370fdd203e42288408f5721143d5471f908a1c7a400c82f10011db6417876c8e0b20bc38247e9907a4e12369c83d0da51e8e41e880e8f1720f43d1477d8f161df23b3c78b0ecd1d3e3c5874e8e4b1e2c39247e78fd21f9a3eac7e90fa91f1e3f487c68f631fa43d847a18fd21e82391c7e90e45203640f880c8ffb207c3fe47af903e1eba3f8c81f0fe11b5e42886d6900f214440347f790a21fda3c4c789102920163c488048fbb1e243ee47bd8f121ef23edc7db1025200e3ed88028ee31f6c3b847d990221f623e5c8110f951dbe408876e8e5b20443964015907e00523c7c83f0f1d1cce41f87328d672134359484390961aca420c8430d6520b642086b2905721243594829908e1aca336c82d0cd9208e415866c8f6720a433646d7904619b2229c7b308a5005636b80148da71b4c00a46f781d2017437b52bf868207341698352a51301740e180eb02d609a401c81b30ded49fe03092fea493042402f92e8a45f070c9f8522588ae4ed23c6c0990f19485e04c9288a20f026493f474180d648ba39ac0ff2491104e04d8412815f0254057425380d2094a20ac09b0829106604d841884b701a412d425780d2095a12ac06904a9096603482588553026415442ab81320aaa156c09905591c6604c9224855f0264157414d80ce05320a9c06702a5055603381548117019404540ab812a02aa056c095015905460338150829f019c0a741ab812e06aa0d4c097035106be04b81ae878b01ac1e243c780d60f1a1e0c38507811c4e07e92448e1b013c927470780d2485a377c04901ea) (q (ReplayFast.packedGroup 6 0xb9c37a86369cdb15cc0d28085268a39b40b98269038603bc74b80511dd64bdc06380c5019203e477692fd1dd201c403c803d07ae3e7c0858fdd20cb05f40a74fdda3a648f48f34f9fa0b6419489a906c9ddb41ac77691fb02fa49e2776c26901de3bb40388079007a0f6c8e8923d23c93bb607780910596018437086e70dd24b943f4872d0eb249fc98f81f505e20c242a4861506d647f436391fe9dd709a43a44ee981de0244165806125d53a9e23183c89d2f09a474281c301de0244165806125123f7402980a901f240549758f9e9cdb3a5c0ab816102da39b42508e569d2f03bc13383b11d2e014c04881c3059601843a48e6d00ce079499181b30152395c06480f91dce4b44775927902fa3ba42a681f51d4e18fc32393151dd94c8e133809501de0b2c03092dd03e210f4395872f26821d6498f82f10c2a18fc77682e71e9e037436380f91dd6110c77353158d8e3d3a988c31124911ce615b8738a61748bc894c2f70689426631f85d4834b42640d29128a2a303e401a803d22a2465286fd0df088201ac8cc477d8efa1104035917aa01b1dcc4164f9f81be032403c8f9f07ae48f4806530980620e9a962c7e90e021b843ce92c4a5ff388437441998332421a962c075000e0eda93ac2cb0b1e191493a8246a1c7091c39f879d0775437e22190df03d2468286fc43d088a437606e82e7234943662c78593234a45548cc477d88861df40f49182a05f1fa49c9477d887a111406e82e7230d19b63be866c9e9f0b9c31d4ea785921cbc710c75905e11bd62fa8577047515ce0d282670333069410782c9010a1bd407581991c423d3c159803705421d1499e857300e138861b6808483331bd40428ea7033215ce0b78fcd02ae059481784a183ca47020cccea70dea03ac0d2820f0592021474290cb03321d2481781e50216128407c90dd0ae605f486f83ed00f21b8497282450da70c240aa457381f243740858053029a0c2493f92c30dd201c403c803d07da43649d990de89433a1486580530151066675386f51d0a432c0298e2101d606941078061059202440428fcd020e4fa401c86e10dc64b949a186d30e06091498f82a1054a15cc1848689056a0d0c0cc84a0a1c3053481fc02d047506660cc80a90fd2031c06280f906d64374222844321c61b1c8704ea78dea06940428ea7269a05bc81f514f842e08ea81fc0eb07623b247ee503ba67a01d2802c46524793a9e7538ec91d0a076c10782c90e9240ec0bc8fdd27d21b84972824506124f4400d81549d4f3b247534f9f81d64fa4038803d20093a9e74281db041e0b249a68f9f1fba4fa437092e5048a0c249df4e8581d60b24158903e8deb069410780910dea3a147538f4f0566039497c4ea782ae3a9c06f80e51c82454c7ac830524d63c4a753c20f0122453c7538e40a29f055c07d9153229d3a9e15992f89d0b1bd40ab8ea70dde3a1289fcf790e893a9e37a90d1269a3a9a868c0f702ae0e027f1c59308824b2237ac1a50dea037c0728fe31e9e3904868804d258e4bc2868c0e5041e0b249848f5905421d149a0824506124bc418292d51e253e7e3a4903b060a3e7a37ac1a5041e0b240428fe3258a3d3c74282b305421d149b893410dea0914184913f21a21d2481781e50216053289fcf4f26f644fc7e652c5841e0b249628e4105660a843a2937126024d0437a824506124bfc96a8e6d039604240a052ff9c824fdc89f8e56a58b49ac07d914f009a4b9c0bf92f105664b12978c7491e514b1610782c905424dc437a87491f3e3ca401f81b701414556173846501b9453e107914981220ec497c82b31eb144fe01f80a09fc706947f18051269a3a1407a92e721a305ec8684fe39fc64d1474250ed85924cd415050d18e9240ba7f1d3451d4f395c1828ec91d2d1d26188927f25a649221c0c04925cd06960d290d10e923a9c1c04f638f9a1402753c25d050209cc8aa90ed009a3a9c0ab927c9d4f03bc0e182c91c4e3d8c0da81f10e524cc499082b3014200141504e2781ea021a3a4c1a521a203bc7138ea70e92017407781c3059202440b983b121da014c8dd8fe3258a00f489f80a901f2453c8a4807925d71b8437386e90fd21cb43ac81f508e20bc2962c05d01de0b2404880710dc21b9c37487e90e5a1d6405481f505e203e4238914ea377070c0d980390ded463e07c9151886202aa8a4c3ed07ae45448a49135898a0df41d4503f841a00ec150939900e1389e0d290d101de4d143a4cf63036a0acc164809125e2001497c473980820834050935d05410ec604882b1076106961648085034a3d8c15980e50e720e0412e80fb23763f8c0db803f01421bc4376930126860a8410690ed009a4d2c041903f02ae0cc492447399ec6039415982c90e723f8c0db803f25e11d1e02693c08e733d8c072926b1d4e00dc39c815702f201c481f86e10396042497981408e73076c01b80e505660b241758755267a01c40b291c1207d148607282b301220ec610692f8870309fc75342bb87060e0433d42a380e24b3c92441a5834a3b2487641a5860a4faa042c08506120a8c03083b10e72463c85191671c4e3dbc1698341039a023c10782a50e8a1d1c990934125da1e14126835b0d0a44d486a81b501c606943a486f90a420aec30e92b9a6561ae289ad18f041e44d47f982d306820c2415287452682) (ReplayFast.packedGroup 6 0x3fcc8cf8107036611b47b7873921fa1c0c0cd86e48e07060c8cf80c901fa02048ce8a4d07be0f4c8ca923d23311b960bd8ff30306467c2368f6f007e0794032820f05a2021c14691a30e061b948cc83d91116114a381c0610df21fa496487030e4e436409581f309a2222a372c43d0dca1bde01583c888db079403282d100c2025407a846d23321b943f4872703e619b42a491a08dcb079421e80dd05ce469430ac4510cda4682236c2d100c24b64229c43d089e43721dad12f21461d2482781e521aa070c107808f05a21bbc7b781b503361ce487e92e7019203f48ce8089051a468c1c08fe323310e061e1814e834b066489780fb034a097413090fd0617013404341a581f606648b3912f21461d24827817f034349ac9738ff3009a0c1487e419b809601347f990fd036e1ce20ccc085034a06640cd815703423acc0b9816502de434c8258feb0607076c8e041a182ae0684869816d02c23fac250904a848707940a741a1a1a23da407d815704ce068482590d701f6055c18493a90347006c97341a182b649ac7f5419b834a0664133909f010a066c86981c303423acc0d18f6903ef00dc0da86f683470184165808f04ce03bc0e193db20964a247f581a322fe0ed482841a382164bf48c0817d26de460c22193728343434c84f81c301de099c165834d03464c4482581e503ee18540da81f10f021cac39790f326821db43ac81a125b6092c19e8209279d068684f90d301de0b2c13381a32622412c0e181b503e21cac382872926624b8c030808f0e4e1fa4397875905e20bac160824306120c2c0d04243836a05ec0c18feb2302041c01f930b014604ac3bc846d096e1ebc21341a1a13e434c0da81c31c4a053408181a1042340341a241f78596099c0d19311209607940e180ef011e01847b4809501ea07dc108817b1fd606cc0f892db0e561c9c10593410fd243cc1c0824a84231bbc7b441f79ed20b2c13381a32622412c0e180ef069a0c2c377817b1fd606cc0f887290e5e4b8c3ac922f05d60bc41a286050ef21d3418282c48347070c07792f30e4e07c40da93451ed1066e0d2819904ce427c165808503b6068c06f80f301ca03ac8bf8f691d66025402481f70336019492484530e1e4b0c122820b21e61c4c8c2858f0b26461c8aa917a834702140ed81a50332099c84f808f0596084475993db20961b947b4803700e21b8437186e925c24b943818759034602ec0e79183060606040bc91811fd6041c0db812b060a12dc879917300b6090c12282090475090e759826705960bc431f859122f60f6c12187d5848e004c1dc42438486461c3bdc46726291646231923c8607099c75982cb27b6412c18182671d6600dc03886e125ca0b2c9ed904b0b220914104820b047643ca0d1c2671d6600dc03886e30e064cc437093cd05964f6c82581db011e01841a687e903463864181c01b029d068e0c0817923023fac08381b70346068409580a30142127c18184b70c160d143bc877b0f5e1f5421384430a01386603082cb011e099c759803700e21b843f4843d25ca4f349ed904b03b61644122800f029e00bc08583c91fd645ec0db8441089a068c8bf91830efb13ec92a459186124b547f583050b2243ca372c1990dc91cf6191831b0cf5090e03082430b2e00548bd83711d4d1bc6165858f0c8a187a372c3b527a11b6e17392588cdb118c1e34591861243821dac05100a61642108c199213e03ec30a83b504211856025804d0b233fac18290f28ae71c14378421183321b6c7b481a504ce427c1658085069a4f040bf818520963fac08483112492084439e870f21e64b0c12282090469114e188924925a6092a108c03f036e041c1338e2505960c44924873d0e121c3c879870325c64b0c146812b03460684122824b230a0c0c24f83450422164433643b58396066a1c0c065087a1df406e917f05ce1c4c8c3858f230907de02480fb0622066e963904a83330694107819905660394048826725f106660d2819b1e7a099c0fb8157070206640b986ef1ced0e060ab80f7269a3ed40b783811ced07de0d2819b04ce3cf404283b501de0ec4848805308a602ec0e281c9205242dc9a28e770ae602a407c90b303ee07b40579279083a05f485a83ed00f24e2423d41f782164dbc0be90b50a9a0fb40fb933f00f115ce133820f01de024497c82b505960d347da93e90dc24b949a1927f054a0c2c1a387731c3e20b2229c0ef04ce0ec4848805301224d1473b84531f6a4bdc07c90b31dd24bf40388079216a00f41eb90a9226a42ba229c0ef059601849f486e10dce1ba43f4872d0eb202a40fa82f101f211c485943b583363cf484381a504ce1b6c73b8e851d9242420cdc1a5010a15cc736819b02ae05840b68f2909423c4a0cdc267041e03bc04891491c32070c165806125e23bac72086e51e26015c74b927902fa3e2497e8f87033600f47be83b500f21b8437386e925ca1fa43968759263e10f40fa82f10a9218fc30a8f8b262a3e321dac3db247e3e120cdc0ef03864bf4107809125f20ad4165806100e21b8437186e70dd24b949a187e90e5a1d6498f82a503ea0bc40cd85490c2a005440783b508a53bae13392f1041e03bc8a481c303d6013474b937b02f649e274bc267041e03bc8a482cb00c24b740f8843d0e561cbc9a08759263e0bc431f86151f1a)))) (q (q (ReplayFast.packedGroup 6 0xd343654f47875210e245ec60711793cde7a38f3706824c5299fc7f10ec54ce67cf9338a66b08c479753339f7e06d47825315812a025c98a8f36a65b06e4811532b813602542448436a64f15ac2c04f498136025c29685149e8f02647a48f47036a06dc7e14f479e92025404c8f0903663d1a79ac0950132025c0ce809f211a3cd41588f3292171824485532387f21782447c49f097521c604d80972645217e42f8123025221c242fc85f024e223a2f2c56b05360fe42f253258ece1f22846c0950132025c797908d0566423a991c4a70a2d4c5696d83151f26408c0dc8f1ea61700dc03852db812a025c83e8fab03723cc2840c82b0dba192a83fc5ff05360d2c2f18779901a1de27e3c82b1f5b1fc42bf4f49812a026404b8f3320fe06e47d64945901a178a467c94506a2233a4acd32b0d75254604d809908a508463578210929f253c30085fb12b1253e4a785f912a13cde04a80971e6e4b6c7e381b71e913cde79b9080a6071dc437452fd893210da97cc51d0a051b7e36f84baa5ef06e40d98f3ea5e3026c04a8436a5d7434425c52df8c4a195a96ec69b10663ebe3f6880f0cc21602381c0cb0e053cde7d781b91e6d4b6e0d981b51e194b6616e821b04a92c8e5978b23072a2c4a96ac6a90bfe1864407885323fd08462ff829b04214b4611082230cf54b1e109828904a949c62238377077e49c4200528988960ddc2cb83bea4f304243cb5259812611243f4525585ae075498e522f8a8e149a8ffc6850d7547f60ed80dca3f7077406e51e788ca0f1a8f2c0fb009a020a8e9c5b90b66346a8e8c60122a924262d385ad0b42344a427c84f106123de2b5858491cb23dc4728397121123de1cc839311ed4696210841f1e1d20e636e88389ddb3bb41db41679e2e059c77f51a381fe03dc78a51a185960b3c7f2519f8bbe39da8cec7e71085466604c82df01b9465608281091e011e5e02f8796a30f016c01946398192031c363863885430b2410682b105414616227858d0771460e06d80c9230309548bfc01d010d45ee32382f0a2e7077c0898154a2cf07149818144a2ab15a42c051518b361fdc3f551498ad24c9a09dc10d035104d609d801b026944fe25384c6a26b139c879512f8afe0eb63f7880a87470e8c00f83ac8c9f20ac36e864ea1fb14742a850f3894e1322870c7c10fda15fc33384b8a1bf129c26550dd8f561f8286cc82b101a179286bc40d0a2d43562448564a1a712ec868c7c7108542de2068510a16b1c8c42150b38fc2153a857c391098d42a62538510a14f07840d450a3891e158284fc62d01b942461b68560a10f04a40de506d872210ca832c1e11d09413e08c81a8a0970b7c8835029905a0bdc3b9834aa04f4d6c34d500d85ee0d2a7f9c459091e03727f5c56b0bc9141e24f85069fc70b7c9a84fdd80c21e6c98d92c3263a3ed600582469f3f024c22587e89f1b025407b80dc9f17006c11a435b86820d6a7c4c41708360dfc21d4f879f12072c7c34f899f12409c0e990a69f1307440e681d520553e1e0e781cd20a93dc607680e101d63dc27c2c3b9276e01d27bec1dd01fe4ef2422c05f108a49a40a34f6f807a03ac14183e900e93cf601e83d107723bb69db8072815701240554eeb82264ea2774c1df022606a20d5c50b03553b26187813e9d770434759c1d703513a5e1f586990b953a160d481ad0236144273bc2b1041a43b23a4c2d1041e0d0418a87489cdb15dc9f94e25862a4afa1c4c389070e19ea70fc09105a60d0496f4e19862a4b5c96982448f0309b493f476190221f442804749a27e0a9239cc62b0d9107de0e181f68e53082c9be92cd04891c1623283c88e07009c0aa46f38ec20c1a372c06703ca037236dc6eb0f7a120230ac62f0d911286188813e88db18fc30f44538c4a17ca218c73b076b499c0a24303861a49fa0f9c0672791068606d84928337010415b80a10de61cb40f8419983d21b6a0bdc62701b902160428199214605ec0ab819b1d7605cc0b2816f21aa413c1818ff28337055c0cd80df034243540b6929b1fe5068606f81570341066e0ab9167269e3dbc0cd90d502da05847f984a1209d066e89782d10336055c9e0417b8332428c8b3912f010a05ec75d93d30e92413c1b690d5038607cc0fb8f6e83e703a40e181e503e603e48ce91bb25fa3fcc8cf810b20c907ce04a80e903860794033808f05a201840f9919908a61fa4370807100f245441eb919c83e7025407481c3011e0b4403081f3233a454405f8071234a1b8430a87e883e703a40e181e5011e0b4403091bb21be3fcc37f810b25861b4c93f41a58216055205fc1e500ce02fa0bdc199225e459c16890a3010a069486a817b04ba09bc13091a321fa0134389919d010e022406380c901ea3dbc0da81f308820ed48cc41f381e2070c04780610fd24c74393930103e64c442a6904f0306467a1dac443088a46848d286c70c7a0f241c485f482f706640d290d500ca44bc8b390a305a202143a4904f03ca0ed406f80b501c603c47b7919d012a0124973817b03063fcc8cf846d23320c1487e8713234643641ec931f0e7e02ac3ce843107720dcc8ca446da1463fcc8cf8049012a459c3a4904f03ca019422b80dd05ce0c1487e871323461a6405584310be646541f286a71a450ed689790a30e92413c86a81c3011e0b441da817b0306) (q (ReplayFast.packedGroup 6 0xc4482f4ec180d2019c8374e299136232c068832f01aa150448084cf0d4219f406880d50a8201a449c8921125a153c3ef921d0d72165c2c69160920301ac034806720d20c448a64859a52e38a442c489b8d1a1a82446c25f1d812176446885c865f0cbc44d868b0d42173c43980d50186126406882071201226e9da889b06660cc4430489b90ce0cdc44d48d1872e2342480c06700ca240473781611d0d24060b9816520610cbe34584eb0d420cbc36693bf12010cbe34586a101aa030c1978499276e173c44e88e511423b0e0348ec304fe09e48754ec380d2019474f82731d19239600b80230471227601280170752019444e88e51232252c452839704ce09b475b48e580ca23942cb88a104ce09b476148e5914201ac032826704da3ae244ec06b00ca227447d826704da3b0c2cb8eb8865f0354068853b065e4a44472890186c2232a47fc9312165239634586a100d601a40328025002e41048ae914b1d52239447f83d10752450247fc3311139239603480651d5201ac8a58025002e173c1d4914107a223ec474890111ca183c94388fea08301ac0338065004a005c1888e6f20ce41cc2cb83a920ba0f4447d432f8d1601a403386c7065e232c0349041061e0c4489b504180d2019c820830d20a54efe03480670d924edc837d159062241ba9dbc0d501863d9a9dac06900ce0d8419353b3803a094a9d7c6e70f320f5c1db800700e54eb613382f0a7570b2c96453a382ca4f6236ac6d5048d4e7e33a867904494e660c1814ea72f0dcc1e683b6a72b082c9c9c2d9048d40ee81d87b8a71f013c044538da4ca0f229c4c37f08254e0634786caa6fb0a04178535d89fa069a084c1cb0212051a9adc05f03a61bfa996c1d1020a056c76452db871a19ea8bcc01d026145c606180c106fe0164019417982f2053a893c2d10499449602c83a6a09b0814826509d88c2179c1c68414a13720ac40685e08fa720343e950979f1210da846c8070eb941362458560a09340ac4b88127154140ae0918129140d217642e812910dd2236091812711194096033814f004e03727c9c06904aa00a406e4f7f932e027c4b24f77938616844e04f3790661fb42bf4f278d021a6a4aec60712b93c7e1cb8e618ad615fa4afc68f06c21b324aec3950b7215fa4adc1db2331252633f869a9263180426885b512470e5c87044b58cce12d42c2491f8b4615a4303857f084e24163d887f291b7182c04f882b0f5e10aa467c6010c2215ac89785e09027429440948cd837e4a4c25e489389d243ca381c055015d0eae3f7881a842313ac351408591b6233404282111172224c9be8703019a032c1d5819d119e1a8c345894906d6241414d8930920b026404b9097061a4272467c097012a3c7c04f80270032139c27681331246156c978890487574df446783ab053624c44a486a309ce247a4a4c09b01324d6a48fc027003213b4099891f0e060334065809b012e3d2428a836b0aae3cda467c351119e3d2449e48cf869a233c345836f0d46155c36643aba6fa1c0c06680cb01320eac1b58f49123d0eae89283112091084604288cd26ba230c44c82110756250448dc8711e8d0eae44c819d2656230c00c8029012e254c48189570ba2168c11d82312129084638180cd012a00a404b8911013e08444a0819d04b63c7a108c953122203340658095005600644388f4912360eac1b5895f07320d447bb4085a6ba021410888711282230c00c802912a6226411d819d04624232108d35d010a230c46682f90d5e1c0c48d8f931cc225743028f2712b625744a480cf0182126404c821108f2240a793c09b013217d42b392290d12255a730d35d010a39844a4809b012a10dc48d88c312063dfc268809b0132194c81287c50fe22034793895b0bea254c2b389570c120e5c2d1857e9e4f183414d85ff1e4e178a812cf930136025425c839108713e4e04d8097093a127c28b89409eff230c066809b013200a432885f312b60a6c12d89031236033c01580190132255c1e4895307520e5c8bc91710b2e449a730d35d010a39844614f278ae2255a108c2f905360844187904c9cc3244448d8949019e030404a802b0032026448183a5092611cc1c991751efe0acc8cb4915845a161a042c08526fa2334381891510e239844494915912624544664e61819e032c04b891f0a7640aa48ad37d0e0602540158019117224544778f47120a027c1c983a51e4e0c447b040858136025c28d8515119a1c0c84d9025010a247a491c097012a3c7c96d8311265a3e4a042d37d0d46026c04b8099010a13f473080951e3e1a8428d802b003222e44918893013e1474482893d07521b249c084349cc3032c0608019012e13ac491889310ea081c97381ef1cc20c4483e5025923e22e49be8099012e0a6c449819d212e0c4481245e58bfa17929c2c4750c9544e62b49228a1371a2c48f89230a3a24f282ac09b012e1452795d0551e56107c79350558842108c82e5023a0aa0c4489c4e61a04605cc730502b833a40ac188909aa703033c0608f678ca21262796cf2d06223d9a9bec0cd0052096a9bdc47722d94dde8ce8550a6e7080c0c7536da43a1aea7a3c09b012a00ac00c8f46a6cb18343674f1f9e3e0c44798482390464d863e384b89217182c485535d866a23329adc66f0be94d5e29d86cea69f0e9c26553158c1a) (ReplayFast.packedGroup 6 0xb129fec59d0d414fee1b09380a7f31694116860922a91bee37d8001001a3bb29fbc21304ad4fd6300857ea7e7057c49653f18cf20cb29f7c04d26d50eee1b983baa7db054c0d28194a7d703e405653e985624d9a43bc46105c217ac31b46d590ee1b529f0c20b04c20912893c20f224d4f7e02b8138a7bb1f0425d53db873223da6add3db1ab6180c3008d4e9ab74f6c6fd86071ab54f6e2fc85fd0bf635424b5c96b12d2135c4bc417182e2391a9ecc5b50b5216fc6fb539b87ae41d268fcea12736347a750c6130c2234622d5c5ab0b4e170458e45ab964216ac68e483f9d4220fa40acea11de6205477b4f4d99be04a45484ea19e9a3a829ebc399072e2c429e9cd1f072a35629e7c59f0b6a16cc68e49099a2a242468753cd817a02ec2188244a793082c16b8244815703d405553c3894e144a9dfc1e30275487e33f921f0d71272e4e5833514890fee1ba841f07f5066e05c80b3036a066a3c6c21b0f194ede16b830d25614e9607d808aa72705cc0748070a63f011c1f0857d07394c0e22f850d0a7d49e62ba840b0bdd295e52b822b045e29a252bca470462295a921c03901d601c21c6c09b00ce0c9418e92ab0cf60e3401946358426096a319c63301b618d28a8c56923a2184c8a85209859a03cc32492429f4701540544e5b9cb605947d151f7809e4b9a8cec75905d5458e303857ea2bf165c9c940a1837202828aec3cb1de1456624f84b89d5f082c757514da33a154a8a2c4fb0a7544de28692aca16707140778796a10b074c0a043a5885a48c487983a481430af40505075a0ea0f8c1f491eca0eb471c1f791cc81c719d42f840a38372038c0514e8781a200840d4412b807e038c0954e839d023a1c1e58e82a0a70f2c7374e4987aa3922818c021002e04e42748130a0070c5441b45998c2616627c2c0eb04d20b2c3f487970dc2000c0384f4d87b60f5c1ee92049e7b083c9644f3b85a24c7a394c2630e513b9e00883be9d5f097c9d5469f8d161a7a721cee70846390a750cea107da0fbc8f84ea1a3d20fc48f64e758f324c6c933931d00120502724c3cf1da538de2b585fb0b0122364468eae894b023c2524e358ad215fa496c2d7274924660e28efe922b00dc9774901804a005c1d4412b837204aa47dc8fb210a06dc7a648fb837206cc79d48e98cfe1ae2468c40d0bdd23261bb83fa916f072c93c48899112392c71981b51c9122264448e37036e39d2444c1b9036638d22b9c2310c12161a095c0a30ae604aa443c3050b0521de00980051f090cbe34586a084830904480832f09d621ca197c32f10ee1a8434588a51cc623ec2358659123121e6304891490ef249c4768877023e16744898901099e0e5c25f87c50fe224b42b4857f0c1222da43bc877065e009400b88ed0752394a43bc241065e21dc4438879065e01ac0348025002e0f5c1f183a92279221e01c80ed0d2601ac0338025002e09b403886e70ede0cf418883a910f20f5c1f1905890ef21dc43cc8e90252222243bc241065e01a40328025002e221c43788770b9e21841d48879072e3a8c1338eb6910f019c032818d11a2019c0328025002e232444383a91cd1232606a80d100ca009400b854107523b5a443d3b500d201944438311061e0db47504887910e04a446448d1865e0354068806b00d2019c03283cb1dc239ac75283110a824ed446888c88483008400b8157048204dc756d0311101394e0358e531ccf0f5c1f190029ca701ac03288c79caa0f2c729488180ce01948294241920209049da832f01aa03442a088ed118e019c03283d7079639cc76b815b098a3972120c901065e01ac0338f3d048222041eb83e302de05947ce84c520b109060ab80d1018601a403380650482399c0b082071cf909064768ead065e248423c89330b9e090279ec90102ae13c2760c60126ed3ab675688ec9cc701ac0328e6323ea0fbc7704ead865e019435088a5118e398e1eb83d51df5231e035806700ca3b840b2906891030ccc463487790ee11e4440490192020cbc035806900ce01948598ef520ea457c8f7831107ae4a744634901865e42cc351868d119623b41e9890091a70dcc79e42419142232c120892c914b03540688e62865f0cbc034806700ca42cc4528e731d5a0c4494e88ca914b0cbc351832f21660354061868d0d161a9c89b88a10b9e12644528ec111a544de034826d04fe44c2859c0d501a21a8c731c68b0a8121f60b48e62865f0354068832f0a8221f2829cf9520a605b4837c1611c8d414e0338f9500ca4106731815b1c953e560b9816f02ca3e52714c24d25a6051a43ec87d02ae019c8188e2902ca05cc81a503181a2030c1034e2980ce019473981611d15252e1b5836e92330354069806b00d218ec44e9161229a16348b1489d913a47d42c791f6913b164c2cb921090fb21f4714832f01aa034403480650a8222942e7889d1d5a44c413f88a0913b38a4197887d01a203542a088a50b9e24649db887309d6227248cc0651de209b445048a581aa034c061806b00d2126431d915923d6165c904487d90fa38a4197869301aa0344061806b00d20194012801709d6150481888a509323bc48ac91eb04da0ea48ec803d07a20cf49818076914b009400b80230b9e229447d891912960ea41cb8239045e443a818c06900ce009400b88fb1232252c1d48397228a))) (q (ReplayFast.packedGroup 6 0x4a44233941aaaa71f4c2f044b1806212c2aa8c5a322a9437686e8426a99f08c45ca4bb389a2533a5d7cbaf1765553e1c483c8aa9b0e648ac94570b0d552e0648540aa93036424955478c1a146ca4f5545822e0542aa1c2e90c9941b61fa906caa831f342814b37987e0cc459b48218fce2082a9fc47708e63392a9ec51b069a506aa9dc51b0bc21834a4f55398d0a33c2a9bc6a90d563842a9ac45f082954ce30686c88f5f13441c984730972109c3d787c4aa63197c97552f9893e4be2a97c4d309ae136c4f34d778d5a1aac6bb552d866a306aa95c47905d2193a6bfcd7f09ba33a2a94c2e90585316662c84d11855549661d84d7184150ee22f8540a5fb025404d80c1019e4bf2a0cd525283250ec6b85527aa4a5064a888d70aa4b359c6d884d719d9548e2468436aa430cd44cb551f8cfe1a0c3408c62aa3b053c193551b88be1184a4f55198ae2183c2f155178d06409aa8ac34d06dd544e27b84c6aa23138426e89e2aa1f28542718cecaa1b032429d550b8d5a1aac6ee5467a8ce10e2a84c43901f21262a83c82d0f9a488246ac8d50666220a4e2c33506762712a82c37f082953ee19a94faaa0713ac3535501867626c24e5c33b139553fe26784cca9fb116c24c4235842e08d2a7dc33b137d53e626e85bf284d530635694c09c2f027c70b54f7846249826fdc2310b092fde1bf841897d32fdc302860117d12fde6fd860917ed538611894e0a9eb14746d054f3a4be3982a78c231045e2b8aa77d28d29db19a4183548d8a3a36c2897c56b291a1684897533781b64cdaa75c33b138153a619a833915fd539e2dc84dd0b02488c34d54e584622b82a71c3eb07ca0f648e354e19052537694687ef060e53742c25125894e4492a6fc33518614d369a6843aa94b1224a524d598cfe1a046ac5125898e43cc1bf9124a9bb0e4408f84caa9b70c3440587fb0b35536625394d780b6535602b84caa9a7173c1485283a5062522a68c609101d533e1cb8e6126c34d843f954cd893e369aa65c59d065d53263ed879aa98f0e641cb8cd2a98b049c25d54c389a20e5c25c54c1893e4baaa5fc33516dd52f61cc90e0a9770cd45b254b9846251d2a5bc7ef22a952d6401879aa96704a4a4388f6a8fb51f43f954b1845e2bba214c6ab085152be3468328a95b19c4366469f899e1a7aa55c251064d52a619a8a76a94f12242b054a5813a10eaa51c68d291d5286244855ca93f1a2c364549d8b9e0cbaa4dc59d0ca552661188b6aa92f1b2430685e0a92b11ac3068656a7fb1fbc9fe8580a927014c05753db8406157a214c3990bfa210c41490d90f621fbc21482b727b54b6e1c592daa9230cd45b3548f8b9e1a825d7c5fb175d52362b886190bc1522e3b383069a9f118406e4bb39a9e18243038bb29a9f2fa43058d4e975f17fc2fe8baea9134cfc18354878fe61fd43b387c72907520c1834f278b423c9aa42c4550ac1520e33584bca90317f42fd8d52a8ff488c4a4547d8f8e12faa3dc46b0ab950d622a9434a8f3135c67950d1a1a212faa3bc12921a551d6355856b0bf651ce92f8580a1371aac2b585fb213551c632886c8a8df10b422a84c70952129c20d45c58b8a16b45a7546d88aa1572a35c19d152151a6354914ca8cf106c22a843aa8cb07bc8a65409813600cc0989408a8c7137427089e88937154424d869a9c5f38bc9315461866a317aa2fc80b0fde3982a2ec02f003e04daa2dc4bf09720c1425a4feb8bf63faaa2cc4bd28af1f1c3f9545388c20b84a2954558d1e0ca2a29c2ab0062106aa28c4d309ae3432a27c5a71e4d51362698daea89716fc34d41b183be06c2a24c0ff0931511e2b4859f0c023f1aa22c4792299510e40c864a9b271a1430986b89b17364c3098d8aa883184430c8d1a9bd3184430c8de8a87f184430c8d8ca87b04a4093897aa877137466c483f8d161ce240ac83f102950e602d83a8a05f03cc81747d1a51a1f42a1bc485286b118432b53eda7da064a4c7c33b0672263a6c8c60f1b213a86235843a9a433a84690543395a204a46cc54319022202aa17c20309e950b630991fea8570cd46285429875210ea8b3c05f22cd509e354880f10662522a12c5f91c01508e26884d31a295086419869aa83f04a4567497f866a0cec19c897ea83b07ac1b7541b8d161b32a0cc4d109a633daa0bd3cf15a1436635585fb0ad64362814c6af2051505670786011bf9504e0f381549c3f073470f51518b3e4542050c0ef014116663428598a75f03b49d753ad859a4eb29d1c26d27454df6166937c923f0e5448f541181e645ea92ac06124a948be221922e908b074c422435b85a60d6a70cc2d71c3149d61359274a6ff0b2c9bf540f81fa4a6a936c0eb24d94f6e2fd93daa73711ac9cd4e4987ba39229aec1cf26b93c7e2fd8f1ea7df074c0a351d38b42474a764c1d11d9146ee0b591ba853f0b4c14f484d81de2132425c44b1095212622388488a5307542945303850e4fba1fdc43f07f547460c593a4a2fb078c981513783c644da051c03f014505e60ec817891ef17ec47b51758b3e4742713c2e504b5029607080a4917b182c45e40498092389a0d5c1e303551c6616e87189d6b45f48ba83d11d695036029823aa817105c20a84a728130dfc26554078b2e1b52a02c46705c20372a01c4770a9d5006354882aa7ff1abc41542c58462) (q (ReplayFast.packedGroup 6 0x2292120c8d901aa2484120832f2496146c2ce84eb293e1834489891d11da232c19888a10b9e24cc493893188f21804498493989d6492a48ed3b501a9236606a8873066622969da88ca912303ac03a40d59122236445288ed00d2019c19a88cb064e0cb4743834d0cf224e433f8921099e035406885410a2658747314891926a224446c8021002e04c401080171239224649a88d9114a01a403380651d5a21cc27588ed12260634350889102525884450833111960db419356219226248406a80c3004a005c2e7893309320ea44938479072e401ab0dc33311953ab60ab8eac923b13ac09c48d9914a248446c891d0d4624d248ec06700ca064443984e11cb5204e301881291b324e401080170272586cb0e8241126a247408f806900ce019419a833b119621cc1938193069a236444881eb25424a8c38f8852ac37129c06a80d10a82586a452d6292c465884b1588a49cc7213c42c859d1cc558ae034806700ca24e419c83351142232c1938295069a167442756299242229426e88ecac4f08c48ba5623ac462292b10c8a52c42588e347962290cf0cd419d8866ac4b0bdc1a35621ac425872b11c3351195588628d9620914b24d4120868b114a5874b10c6712c35587e1e891daac3b248449c851d1239586e7438512ac3304ec2895043861e0c348215359a4be458a952c4dd26b24a92b0bc129097d585633b866f0659584e35782f70dad5846010801702711b7e36f869aa2a34b4415540a18d0a454201fc03f01414ebe22093aea8230b3ca08435b839a0d6a9bfc31126fd567e2fd959ea9e717eca7954538bd6514a730c5fb1cc132ae3548caa99831aa46604179821605e2b07c68d243513fe35684fea5f7017c97d4e7580be39d29bec30d27914a0616686ff0eb24df2776c59725124c6412547158b2e1c548af407387c600f4039483d82be4ebc1eb9267107a00440018eec916f023c45b4133a50204cab06c68b0d920b9ca0d560b891e57fab04c68b2435581e2998560ac0b03fc9a45603840a57fab00c4e90991427e315909eab77169cadd5293893e049425d9293254557fe1b2836301b957f627493daabf714b42b0484f909e252240fc51d103d4156065854120a957e60a4832cabef0b9432955f59ed6145aaf9c29b2251579e33b866f065556a627188eeaa4b19fcad451698a36157a880c081020130f6a928c3ca1ef129c25592aca14b52346d3508d8c52195a161c29b05853dce84685e299831abc3558cc099571ab43578caa8f5f11cc3d784270cc642927b5c09b2bcd3d767ae91691ee60adc8804f5d9eba0ac415e8f6a9ebb3d7415990f6a23b44747c882bd235157c622c8540abdf0a6c1a25549818a5522af6c1df029d396e72d816f02b639c2af5c1df02260532af4c1e125593e2e0168f8aabcf0dfc01955ddabba31cc26b8c8cabbb134caee55e5828200243f455e3820a05024cac33906762652af0c38b0825572e08b815484870cb41218328aa4b549426e95caab2b0314aca55df8c1a17c2a1dc2e304a9466ea1d8516a32f0b9c31e4ebd9d7a465c1e8919aab1b56346d355cb983630842698c2aaa231964ae58652aa1f5444a8755dd89ba31b2aedc32d2bb3045c33d55d78bea18a415455d59732134c5c955c985f65722ae9d5cd0cad463e02a918eaba32e8c5f284d1178d573e0f38192ab9b031c064863cab97116c24955c985fa00caae3c4590925514617282549f0b3e144f084e119b93e1626d84d313cd36760308f848aa711cc2a94d7f997e186465e4d2b9a5651446bf4c598cf20ca261ecc59187934ae6958d9d09a237caaabd55714291bee03186fa9ac311cc6b055c58d1a570a087c10f022219eaae1c2fd0651570617b82f5181956fe0ee8f8cab7b083c70f55bb8c06409aadcc6811b8556de2568414ab6b35c450e84d919ed3e2621b8f890806496aad9d5b309ae136c4cd55b39726138c4cf55b189ae138c5005479972a138c4d0505d9776135c5ca4d6da8f235b282cc49f2b2d39a682e8e6907ae4162ad7c3312b5b0ccc4c9549184625242ad5c23116ed56a63428dc0ab4f08c45fa55a5846208bc57655a3842a5032ad0c37d0789567e2b585e0ab3b0a548a98290ab37168c704559187325642accc23117f9565eaa0882c9bb3168c6ec55658ad608c417a9564ab2b03242a15593a59645d2ac8c39719ad563e1cc83971995563624f8d70aadb167c307956cab17122c24180dca4430cec51247d38fa64882a75c33529d5562608f84c8ab0f07ac9ac55858462522447b55838bc21f4c28255818c924cbaa83c6ab2a0d55fe1cf84caaafb13745ca557b8cd6140aab8c11f2ae11cc63de8730aaf30ceca9055778b424552a99c51b2a6555d628d9376aae7133cab8c3910999488e2fd9222aadf18242fd8bf8aadb1824407882d28ea2064403864d056253caa2fd45f29e555ae28d860d0da155a60798647059e4cbaab3c335188d4c9e1188bd6a4471a6c9119326a96308c4a58536d87320e5c66a4f639ec61faa40bd36d102d559636b87eb264d558ea0d95550a7555863f791748d3f167434f555f987e0ccc50954e5845e539247fc4d111fd557623b914c97d32fa4aadc5f90bfe17ec5f54da58a3a3692aacc51d1795555e28e8a12a9e715ac2f154438d5653ca47fc47911fd24c64989442928b20ac2b58944aaab) (ReplayFast.packedGroup 6 0x3a240b2903290fb05dc43e4f219e420adc1588f249e433c841599038ae1b18d414b4f779eee2722b85d43d1421255e4ab8fe71e120af47eb4957ade2255c78580eb2ca1298eb858123024e298ab85c99f0252258a80ad709202a108c78a5709884a107c789503b81da40ec23e570780620f22b82c1c502895c0e220854d07a61202b80c5310e7141be22887e88f6f107c23e85df0f6e1e941fe504380b204e223ec41f08f9408e02780869e8b1e5c73a8011076d2a8e821902283f707ec2af488d92e6049c551427d96de08c46284265911a09947a2906f111a09947a28e9084cb223413b827d04ca3a7a837c26b1d1941063038b909f2b3e548379040adff0f5c1e58ed8adfb0ea41bf8436adf70f848f456f989da14e2b7bc25b2deb007401883a89103220443956f389ce1a9aa83c4890cb125362fe95069207080c1b748fd920623f447c85ad1299242e29d895e8977127c09284ba91bb1ab435788dc917b242c45e8ba891fb240c2dc85a111f9554e28d895e8a030fe42fe95530a0141560679054ade30adc1598fd8addf18ec2f950758b3a0f7483a53338d1a1a927d4d3331f5141ee7a1907b036e3efa7d5c0cf019621c4273853a9e8b09c4141827d21d538f60db8f4491f723ec7d54e3b9c76255e4ab8e39056238f24abc2b3056e3a424a9cf050afa3c3a481c0850b3a255c481889b12a5240e042859d0b46226c48149578b3a226c4ab4eb1813602642fa4e8f898a0ea271dce3b1d1e0af475842ff806200bc17f56ed805e12b4b75c5172cb21442b74c4cf24955b9e1988c4aadcb0c449d856e38a9607240fa56e188c23d3a9b4d3690149487e28d921eadbf26e40948964adbb0cd462d54f188ca07ca5a4d4f117be08ac5a449058c0e10ac4828586adb70c14a5bd4b710515b66965857eadaf1b8403856d58c025b4e2b48fc6ada318043018d3aad9f04a454c54438bf6510a6bdc4d71af5508e682942319bd35ee26e8d7aad9b049c55356cb805a096ab64c62d0ca55b1e1288294aaaf555c50f52bb81e64aeaac1c5fd07f2560ab62c2f72d870a6c1a556c18d0e1aa41a88958ab870c9cae1936ead7f0e2c284841aad7b043c01956bb86520cb40f295db029d5ae625384c92d6f145c9df8510ad6b0d341a25421a1c25082b59c60d21015ac630693faa6130074984513380a202ba877c0fb040d2236877888d1d3943be877826904c64412877d0ef04ea44cab57c05d00be018c73556adace609d49bc56aba8ca0d849c0836f03fe427ab54c51d11d13d8e24f856b0732458c1fc8f62ad4f016426356a586a20be41a24111821a044428956a38b3e184c3429284ad431224219569d861a5a72b4fc09905c25812798c1b903663cc2b4ec2d704955a6e12583bba6320eea62cc67118b15a662c9963c8e2f164c16b8716a80f113ca03569781c201d2b4ac6330c6e119c366569385c20aaab48c457078d5a3eb47828104f609bc875568fad1e09841399132ad1f441413390eead1b57fc366508b872a458a841c5cf0d4d3f562ae80ff0abd3f062d994429e97079cb2b854306ba4e0279ccf39036e06cc7a54f399e7206e48414fab9f563c425a9cb531e0d3eee07e8741005603741ae836e9f673ec40da8fc89f573f2c0da8fb296a73eac0da8fc08e2b3c3c7838f11089e082c1b983cd0e2917067ea8f1b036a3eea2d5c5c10b55170e0dc81b7211517062e085c316a6169c5a7568b845e08ac5b845c38b4216cc5ac45c18b5e16ec2e08df48b5716ac5908b550b6a2d7a2d5c5ab1a4e16f470045ab8b8616aab44c9530462230ab39c03b2ce55a1e1418078ad0b1cb43ab4e7182c205cc0ba8e708767018c1d987e8ad0700b490b5681805a04c2b3fc02b074d59f60ab814eacf74b44154567988be4e22b3bd2d1242d4de69bc82eaaceb4c04764567384ea01c2b38c72d03e959be1bb8447077159b61a6941cacd708c4b1556698c0a18045cd56678ace17d2b32c0c501b21252b31c4e90329541622a9504acc30f5c7ce565f8352593e00d964eacbb0be41a3565b867627b2b2cc1e30351595e0f38152a0df05b4837565585ee0c1c92e8346a0df07ac7ca906eaca70c7c1b74f338122023c79952bb859e4aeca0856519e163c141d88f08ac9f00bc1d347499e1a3bfc7808f070e923c22b26c031005e0bfc15d53b1838a4ec409f564b81220b2415892bcac930b24178564781fa022a91bc1e7246d59169d4964380364d2ab20c21b05ba094aaf6c1132bd905460a98151018a068ab1fc58f272a1cfc40285c8ac7b3f741dc963b801a004c964563986fe54d2b1bc4510c4558d62968512ac670b9412c563183ca054aa36c52b28da144223ec43f08f958be02d823aac5b049425f562b8b66180496ed2dd0cba196ca3956298d02186435c562388be104a050c0a1061a4eeab10c7f127fd5876a1a86270bdd578e31385f0a8cb07e49dec35f06dd1ff63fe8856a4a3494414a53bba85a4ca48ba53b580b63daa9c8c6af28c94c7e6fe86071ab94c160eb809701fe4c12952c0f327753ab602e93909cc70a1c1098252926b107c98f478186221e02499c1d32bc5249e2209396924303f403281e92779247604c82dd01b9244e2238377076d088e15682a9044617ba450c113226d0906312865281ab035412088a0919718942f848a583d64a92450c935066a))))) (q (q (q (ReplayFast.packedGroup 6 0x9cc0084143889a5c6c78c40119dce3c1c0b48143002202cc05c80bd05920b3c0a28f091e3a499c37396731c660dc478a83d312265d24789414380d21e643ce92670dd60424b828143028a3c047818003016207440e9809700e23c3478c8e3305c603ec401892103323c6cbab8f1480233b9c7838169074a38cc07583db2ce61b849798143028a004405d83b6874b05a41d2844107a603cc1db800d22ce3c0c40192091e350e9603481691e2a0dc405d844f088e11340a28f1d1e263c6438782e501365c6c3c387590ee23df47868f0306b221349b3833d0e1619fc302928486e3133c9cb8f0f009e4abc1458f1b07b2244c1db8f1306e20e92773c16905960c44773820b27c23c749e6873b0e7e4b94933879d0dc20424b828143028a3c047818011000602c40e881d3012e0edc0388f0d1e325d3471982e712423c52493c8031e0e03ec8e890231e2e3c3c165816904ce0c448d08f050e263c5449387990f36499c9618143254b003c12251a1862205a410593e1279a1cfc3ce93969007020c78e82e505164b649638f091e0a0ac41398ade810718344018eff1e16020c0ab8ee71e0e0a2c30688031dfe3c2c04181571dce3c1c0c58f17089e03ec8118f0f079a4e5c3cc931b24ce1ee48d08309061e3c3417193b2a34301940a18145232a07040e881d3012e3c3478c82e31242037478a845f2e124a92773c2cf089e5cfc2cb831104961cec39f92670f3a3b9c0a1408381f6468491980832e3a3c528d0c0fb23ee3c3c0268f0523423c1c145808aa343097cb8985970f364b0c9ca48039e3a03ec0bf91f71e1e200c78a871324663c14045801b05164ea47858f0723420c24b89931927c1200e7858f1d089e03ec0bf91f71e1e0dccba683b726361ee40ec864701e612042a282068b9307640bf9643029d15f61b9974d08820edc2be83730f2a1e3c49a8f130f36200cba6975708c23c2c324974b0b915d3e0768074ae97163478e85931e0e0b94034879d0dd64c6c47e844100c603cc7b7974b1c6603ec06e81c103b64c741668f0ca413482478783732ea601344a9974d19dd482647e80fb2e9a01942208063009e5d4c00683771e265d5cba784612eb2164c78382e501ba07040ee81db1e323c342a392091e155d66ba6844107795d5e78e97231e155d4eba697531e3a16348c286430f36200c74b825d04de09ec783936b1e095d4eba68441076e5d3e47e80fb2e9a0194220879b26364b0c3dc97531e165d3cba85755a32a0c3c9f75753a6361ee4ba6844108ce3c642a38f0b2ea303cc3248480ae9f151c78c81dd01ba0b1c17082e51e123c1c107859304d6091aba6c3d707a60f2c719971f9e2e1c34787571dae3a5c7c719574b81263c4c0488f092e46164c78e8f072e9317ac3c657478562097c17753b3a766021aba2c58d1e1e254c1e79185296a1722ba1c14b06555d060b09248ae330dd48118f0e9e7b024479e450b80b607040e481c7038a070c78c8f0d1dfe3c0422c855500ce025c08985410a7645cc362850b0636085cb8c57398122024c7848f1308aa4662b6bc24b25624b9400096d6a8275cfc16c8597089e013438980fd1e3624bca0983cf07b24b9c7878f170e1a060c7818eff01de071418892b0a8271c4c78d8645009a5cfc2cb844f282603bc781924d1e2e1a642e587ff25c24b94b9c54138e263c6c32282d92e7e5ceca09573f84d6097c1348f1b1e0a38ccb9b87131e295cde13397372e765cf63aa9410ae77165c227931b26825ce61dc801322bd5cdeb918f1b2e6a38cc146804d05b2165c1e980891e2e060c77f8311282249cc125573581e60b6413483d7280d54162169504a59303bc0e492c8ae67116403280fd05ce1b1c0cc88fd1e36194431d571b888e11047898f150136248293dd71b1e123cec39f87890c3e17742ef8f130a1a49eab8dc46303d201948cc80fb1e0607147748efea5ff08241078f0905be0aaa378c64504d623f416586f1088a114478a8f192e3600141078f0905be248497f8e32ae3719142c7826b05965c6c12352c98c8a163c13582cb259202440058f09048e0b7c39f82ad0f12177430f52c985964b24757820f1e0a412c784573183aa073478c850d1e015cbe1e08f10ae5b0f04789537fa6fe3bfa450c8a11e015cae1b68f0d039a074478088a11dfd5ca615097278e323c22b91d72305025042b92c28726d55c8e2c683d508821d5498d83bcae433c2c167864704ba03cc1eb971f1e363884003c79b0dd246140038074ae3f0b3c079825d07ae501c783864705123c1401d92ffa5fe01d2b8ec2cf0c8e0974079828b051a3c1c7828597272a5c6e9a094138eaa0bc21d9c1e502a6023c0cb81e500ce504c719818302fe3c5c78183d3079a0f640e18f151e1e3c6c07e8713255e11648cc8f0504ba0a2c7858f0905623c1c16580ef26be3cec1d98750a82707941ed83d107ae3c5c7878f1508b21554a09853b003600bc08b83a7085a145ab8cc2bb00655c5e1308f049e4b191c79257158c8a3c2ab89c59706e6113c1df46db888a03b413f86470db601e2b88c13b09915c3e06e909f0e72116432b552f8cb203f414b4f859f0a3b541eb91d69f0b0f2c1e88eee940b3e14a9784e309ba2812b86c9a721db182c4fc50398c12181c5dc50338c0e26724a2c29b12893c9607990ec9d135c3412c487d90fa) (ReplayFast.packedGroup 6 0x9749be93410eaa1cec933873726423c2c18682d701063c7428f8f092d3e075c0ec81091e015a7e170809901f60194b4f8f1526ce037228fc08301f64914782859d1c2a0ac415082ed05d617e4079908088ff03ec9228f0500ca076c4ad8f091e160ac423f8f1101063c7417388b901b911fe03280fb12b63c249228f0508fe3c2c168820b04ba08fc0ed9781048a1cdc99082a12f063c742ef972c88ff019407d81db248a3c1411f91d12046021c78b8019003e037413082e71e3a0f2438a43fb87f63c1c145918287f7117422b8463087a019407d81db2f063c7478582d901f64914782820b047e018478980931e323c5413380f30c8e5e1478791a52f02091439b873f26821e943de931d07f6147c23f57859e0a082c11f80fb23ee05fcbc08eff048a4b0c9ad578385ce1c14232802b01b95e0618480fb1e0e0c440d1ceff275205fc0d1577f81de3c0c13380f31e2a02cc06f80651e76092c1238f0904160264782830d06223c3477f895b017e115c78e94131e2138a61a081a6849b074402f83151c524c7499d9341001e0932714c009001638a2ba3c64701e60b1c17182df1e0e3c24b9b973f1e0a3cec9399746a05f191c817577d856209d456c577b8c7e191c24c8f14aef307140e397779dfe0c7c78655d9822a576290ac05d242a1fa477f81c3038e3c04786831f22e55dd618c83212a9d5dce0ab815f029a3bfabb8c1d3039e072477f8f011e063bac98c8e32aedf4bcc3838309063e3bfc0b28144aedb0f7478d410982123bfa9c5c44327155d069d18f06ae2f177415555e5809a5c5a9d7c7b90f6a4c04af248cda3060f223ebc309063e5d0477f47cb87ae0f6c78a85551e2d148e3f4800b0489139678c814900ba037c29184e507ae468c78187cb1e160724789809324b25d8c16597491e19148e78c87d725c215141008f030392148c29384fb0d6a23341db891306e63c4c78792310ac123361008f030392017406f80c907a20f5c7878f152462123c7858f1301264964bb182cf1e1a3d3c78e47cb8f461f5c0a480c909ca0f441eb83dd1e1e3c5478d837f246210b424886511e1613ec20a863f1e3a177429482cf1e1a187c18f85971e0d13960a492e109ca3c0c0e4815701be1becbb396531e0d13960ab81eb234608040c083d71e2e151c55693af272e0edc3e58379119a13929b5c05b26d55daeb488f10aec7071c16687e88a173c2c13f81eb00da04040ca815701be4e4cb398035000a3c1428593ab1e0e084c1448238aec306a4780575f8bd60aaab92c09105a64c72966c5dd2ca105260a5806702ae0c2421e92771c66052478b97612e4a3c44223844f259a3c4c78e8f0701360b9406e5725887a0f1a0a4d75f24ee38cc21e814b00ce5a447889763089a111c2278f191e263c742aa81490136150429d8f070d1e142418e82e50cf6037484e85e7091a5a5293bc1832e49052603680bb017a10f423581490296055c18497631e1a5dac78181950aaa150435a83590f064cf49a09276aed7019c8c391a3259a3c5abb4c44d08925d62bb3c2cb1e155d8e0a58067087a111c226844f1e263c6478e809b0d8e06642a085552ec15c960bf975b1e2a5c94786831b06465d8c788844f2ecb050c1738f1caec70e243a05761aeba065407e975faeb63c52baed1a32eb7110421f9759ae5a3c42b92d72501fa0652b92d72503294b3605a80bd087a0f6c223844f1e263c7404d80dd05c23c24785820f04d209149668078ae4b05240a58067061210f47dd8f11088e11342278f131e323c7404d80dd05ca0b847838f091e16099c9ea91371e01461e0c0936e85770aec8c3571b80d259cc0388f05006a084c01e803305763c3a37cc18b01f64f9a31cc063087e024c078863907960f4cb838f0f1e2e3c640278f0b2e125d4c98e87e90df24d0439387510f4a5c6cb21847905e2099c1398f072e4a3c12ba9c1c1038a070c77f8f010306044c0a7463981e20ddc031843f0126019478597092e3a1e9c3dc931d038e07240e281c31e1a3c6477f8f01022618e4b81974b9e2e060c9b74639812e10fc31f86471e3a066431c85dd080213ec0d85749863e3c1ab8ed31b12255c6e3a8927d1e0a19b4788971d2e3615149c7808b1e1e0314064914507f55c7693e8f05087e1ed43a8971b271e3c3c8d283cb08f55c6eb84825d05165c747838f1d26fa0bc4786863f0ef55c1e04983d51e360f2c7878f0b2e125d3478180f10882018c0e4854b0dfe1fa496187272e0e590c06491f6ae130b1c16482cb1e123c1c10d828b04a95c1eba68f030a96072404983cb1e1e0f5478d8f0b009e03c422080630e4e1d44b21808924fa0974145971d1e0a3c1c78e937d05960bc478686fd0c7e3d3c3ec86b50a4d4d9e12f820b0596110403180f30192119c2308f191e26024c9b38f030392152c3f4931d0e4e4c6c48983cb1e1e47dcb21c15703e94f360c18f16a6cf024c22080632e9a244c3cd931b25864c7412281d3039e0c2477f8eeb1e014c66ba680631e1603cc13a803b00ea1b8497293191e0e0b2c1059735048a3c74184846708c23c64789925903a6073c77f91731e014c66ba68f0b01e609d401d80750dd21d6437092e1250a3c7423089131e254a16785827501e60b3cb90864725b20bbc1588f08a343055477f517fa2fe3b9e0649706874b084c14382548023)) (q (ReplayFast.packedGroup 6 0x3c2408f0d0492591477f830f15e509260418f1b041a474478b869902123c44007830904923c141768eff26960c9400e86a528a22d6c2c68f1c85db004478542498612042478880831e36474478b92091e2a4abc787837307b2003c2408f0d009a084c9a58eff03a25e14388879d230a514478e41098212083612e80831e3603ec13d830b1e09042678580fb01063c6c47e800f02120eec78e817f0de21204786864505da083412442ed9e363c7432282cd1e1e10f4231845708ba3c6478a86551e2610d480a81d507c2024c487902e841b003c1438f0509023c3416681d901063c6c47e80fb00ca037448e82511e123bac158820d1e020bb43a1829e87770b94a7842498b92042600784811e1a020c78d8eff02123c6437c84631e2e0eec18782488777003c03280fb03ba020c78d88fd01ba0b9478e8f0b058e1204786876d0eaa1da43bf81dd03a20c3c1ac94110d6a3c542ac85408213003c2408f0d1dfe07440848f1d05b61adc1dd8769061e1dfc1ac4381870248d2084c1090e1e1dc41ddc00f09023c340418f1b1e160c3c30b8f17049305a43854109801e120478680831e3623f407d806505ca119406e81d72ea9003e2e383bb1e2e003cb4f8f10801f0eec78b86f91e321c3478785c70212097478380831e3623f407d80650b260f3c1b9844d07721e6c98d92c30f723cec78482e1001e3bfc0ec81f32c0a118478a8f131e1603cc324847c801f3c1c084825d01063c6c2c983bb1e2e1c3478783cf06e61be478c844d07721e6c961879924ce0c44124800f27dd0eee2e3810904ba3c1c0418f1b11fa03ec03285cb1e1e0f944028f1508b6147c788837307763c244ad82e11e1a3df40f98f191dfe113418a871687773c1c0418f1b0a3e3c442c985c7100a3c542e58f0f07ca042412e88fd01f601943a480d705ce3c34785847f07763bfc0a995ed06124f5478043bb862a0eec93f47499e0e0a6422d87492c0920162e3810904ba3c1c0418f1b11fa03ec03292091e221194bc18f09100a03743a4c1f303b6075c77f8f0d1e021d2418a88510bba1ad431e48058b8e042412e8f0701063c6c1738f0d1e1603cc324830d275a49cc93f451f8b8e03ec402851f25cd201678385c72f063c2423f8f0a8b97171c0418f1b0b963c549048803a00a3c422e5c0831e361a6426786a7247e3c441ec8cf68b8f020c78d85c70e1a3c5c2e583eb07b21ffe78a8747a47e3c42378c04f2781172e2e3870d1e2e020c78d8f071e3a163c16c810904ba3c2c32285ca8b8f020c78d8f071e3a163c16c810904ba3c3c46685c71e2e0f9478585cb8d32172c3ff92e50f465a74123977f1e1a4bfc2ee86f08b8f3c744668f0f01063c6c783858f021209740c587471e0a254c401939507c21cfc78a88050ab6171c34984f68e8f062c3a348cd81065c5478d41099e0e042478e8f0b01063c6c2c782d904d619148e88f17274a05fc77f86990622092c39f88051d2e172c78a83e5255e3c3a401cf0512a658fa084cf0701f63c2c8e88f1702123c44bc18f09011611fe10782cb01063c6c135815702fe3bfc18882450e761dbc385410981063c6c13591d11e2e0b2c904859307b23c549578f0f021205fc77f83112d3504260418f1b04d6474478b92091e2a4abc787837307b2164c16591e51e0a082c871408382123c4423f8f0d01063c2a084c0fb02123c1c14583fb919a0e0600f8086821303ec9228f0507f63c34084825d061a4df439d926707023c74382801f25ce493c0bf8f1710063bfa1c0c0fb248a3c14084825d07f63c349be873b24ce3c2c18683811dfe185c4018f16870303ec9228f05021209741fd8f0d26fa4d043aa8f0b28223c5422b81d902fe0e02401cf0d02d207440a2410987f63c3411f80fb23a2408c04580871e2e3c3c0bf801f2bca3bfc193831515e60f7c3a08f148107020c4018f1d1e0e52d478b8109124e11342208f191e2a194439a492781f6408c78788031e0e5c249cb89270f363bfc961930ca96b04248e8447f81063c742408f07296a0a347828f0b08fe116c9b38f14a96b020c78e82e70286120478380fb23a2408c78b8f0f272e1e6c9618f0b0596249c77f930dac8a05fc18491e50c874f84782448181f6190c043864305c6076c07d806504ba0a1c1458f051e163c6c47e848101ba3c44986845b1e2a15f62be92092e3d4c3678e97570b1a191478a924d08aa3c5c789869907b2244ca5a85ca8c870b8c0ed8065003201340278f051e1e190c12e828b1e163c6c2408f1106e615f478a8935ac0a3c7432297448c870074a1d448180ca03ec0ed88fd05c6037422b8f1508ca3c74321845d1e26118c78c843d0b3a3c2c32a828101e6120478b870d1e1e10d48d283e119a9120634c83eb0a8e12043dc88010b9a0e94ad0895287f70fec23f479187920df4787461783a20b343c88e3301d64e8c0b2827f1e0e4c343c3875906b20bc435a863f0e323c2404886d9087a185c78e82e50c751e460e880fb03161be4386915325ce022c78c8f0f1e0a007c3c887832f0d1e4612e93410f224f2478383c10e820a2c7898f151e360dd449a5787859a0d6435b87051e395e160b48144af07119407d80650132256c1708f0d01ba07cc16b81dd03ae3bfc78c8315232a4fbc38792c327c25e068838f04ad3f493c28fc01f0e09042607d92451e0a) (q (ReplayFast.packedGroup 6 0x7a478682851e0e0c5496b8643a5a60a1478380771c661c4c321469580ee38cc3898f05050a3c1c03081c10dfa1bfc93392c30d4a1a5477f46a5850a3c1c0f28f0d061a4f8234ac0771c661c4c78282851e0e01840e084a1232a07840d18f0c89430a1478381c1094101de1428f0700ee3c340f281e1121e3bfc780869524ce4c4234ac0771e1a07a478c81e103b63c0c07486a51e221a54780808f050a3c1c03081c10e2e1bf230bc6171e251c5e14297671e0d1a9603b8f0d03c23c0404781e91e32079477f890f050a3c1c0e0844d1b3a3c2a03bc0771e15185e1c2870480ef185c3528eff03b23c0c07481df1e02023c0f38f1900ee3c6c1428f070382036406282690e2e07d42a28499050a3c1c16b8061038218fc328884d1e3a41bc3a847178d4a3bfc0ec8f0301d2077c780808f03ce3c641428f0705ae01840e087272ed21fa230bc6170d4b1a941428f0704da0a1478381c1125a09c60758f0a80ef0a1478382710e2e03a478181d903ae076c77f8f011e1a0c5435287431c32499c00286e700ed1c5e46682851e0e09c40e088051e22164c1ee963d05ae3c344878717259e01e2402c6a51009243e0ed81e51e06057c77f480587823c4c1428f0704e2201478c88cd121e4dd491f8f0e921f024c1428f070dc24cf497992551e1a07940f08eff26223c02466c2851e0e09c405a88052ed23c62402c2851e0e07040f381e903ba3bfc4028f0c90a35d7c7894805a7e63c0a34ac4492e590a1614288051e0600440ec86951c651d1e1f483dd0e8d201614281eb02c23bfc0f2836e850b0a1478547ff81b2031424c4285850a1e6607780eb0ee33c0c0088e32850b1e6497982850eaa4cf43b88e3300221c5c1b7451f8c7e12621aac1e703c63bfc8ca8ec8850b147c1aa82850ffe3c143838f0905924e1a3ffc2130512389c78d84311e391c5e0e081e503c21c5c77f47998a3e0d5414286e10ea21dc47198011050e3c0c7858f050e0e3c243cac2c905624d7a218c2cf08611dc61aa87711e360a247858f050f1f03acb3947719e1603640758f6f2d0e3c3c1ee86f9a47a3c4228fc3550df238cc28f82891e163c6c07587710dc23dbcb438f0f07de0f743ff477186124bcc3a193bc8a3f3c1428f8f0a80ef01c403b80ed07d20f7478a87478e8e3c3a3a1c1d903ae3bfc9248f008a3f1be4719803b06120a1407580710dc24bcc28f871d1e19147e0ed81e503c23c0c28f8efe8e3b03ac16696ad05625c9a37cc01127790d5637c871d1c660d540a580c501151c7637c81d91e0605cc38e86f903b23c0c07481e51e1a0a1406b80710dd21d643b882532c82084c78487431e091dc637c82850296261a38ec0d700763c1410982548df31c7437c474982ca38ca38ec0c5003a021c77f8e330e921c7477f474982ca1be478181db1e1a075c8ca8f01050a3854104821304363c147848341149606fc39286b305720a7cb3a87448e3b38cc14280e902be1be4109821b1e0a3c2401d80710dc21ba497987590e3a3c343a1d3e91e151c760e081e10e2f46540a0470f859e3c2a1aac0c501ae4eca142c35505091c2e1408f0a86ab097406280d723010a1606b8e33050a3c6c9638354850b0a1471946f981ae0952378c7d90f311a960b98f0303b21a560b28efe8c2f3bfc0ec85cb82e63c0a2e4c44f08965d622e3c45105163c6c78582cf0c8a03bc710935a8b13459c04892d91e1115f68f38f108a3f14f478044818e0e3c2223fc78706b110c632282f087770c2412d43b5810e38ca1cec1e502a90dee78a83798e823c421aac2791e090d4e12e846b05160a247198f0b1ee23c1401d83531e220f5cba786e10dce4d0c39683552632119c7818f1902e65b8a1aacf0b05ca18dc2ee972886a700ec2358465247a0d4c78785dd07c65d3c37093430f160a8478488771e26405421f837507f90d4e17284650c6d0c0678783732e890926145820d9e165c8c78d4145841a042478680111e0605840e281451e0e10c4bb393e0828b00447818161038a3854124828b1e163c6c07781450e1e1c443ac87710f3a0cf434a830106a616242d685a7076e0bcc1bc939c86a70efc1de837b06f216fc91482bf05e5092617180fd230108361398f0a83e3007412a41bd80c6004478181c502c21104078830f041a092438793010f0e1dc43959725067a07d40f8854b037a023c37e82cd1e1506f60de871d243a1dcc806835306aa0b6c474424980225c14781420d80223c0c0b081c50769068e187820b04c20b5c122873b2682499c98e8009027d0426008951481070dbc008c0831e36003c2408f0d02123c441068249050e3c142be8f15073a00447878953079e068c78b924d00364ea461182ed861e3bfa0d1c00f04920a1c78281091e220e742408f0d01f6068c18782ec8023003c1248f0b050e3c140848f1109023c3438686f11e2e05fc77f830f00210e760848f1101063c6c1ce870d1e2e4ccc1ec869919ed0e76007824904a20424788820d01063c6c1438f050afa3c5478588fd00ca3c3c1b9839d1dfe076449a439d801e09241438f051e1e011c0848f1106e6020c78d83cf12a60194106857d1e2a23f41288f7d1e3211342408f0d03aa0c2478582cd01f60bb478b83b70ab61e543cc878f0f0a0e741ac841d0d6e124c22d8f1c8493020c78d81091e2208348e88f1707b2) (ReplayFast.packedGroup 6 0x5a4a3a3c1131e025b2c184831f1e1a11fc78882331e3a0084013800f2c0a594a119c063039a023c059802d089e1bfc3c392bf046511fe0898f012d960c7c78681cd022e0c94184808f016600bc38283c107923c74789843d08ae118c78a8f190a321b4403b84fd0d6e250c23f86fe8e135c5c20042d18eb210c2151c2891e0902ce01682c705a202cc12d4145802203f40408f031e163c540b0864907aa27b2059c2fd06121c3c78e87951e221d1c2ee82d1017a02e405982c7020600bc00d8021004e00b412a825d1e160b241668f091e1a17a42f5831f064219ec7898eff2432046c1bb8f01054638cc00882871e063c143eb87090f4a05141d483fd234a3c52151c165027e0a8c933803b0dce3c1403c92c72ed91f6601d87b582ca0a8a3cac7950e1e3c723cac02f0e09051e0a3926912251dc61eb97071c651d1e163802d05563c241648f0a85a33c1c16b8f0d05a25a0c78447438d8617a433d47338d9219bc2f7471790ee3c2238ac03107891a9600781548d2b017c03097491dfd190e78180df1e1601b4080815f038a0c24172800f04fe148c09f92670dce01e4b3987471e0a14969638f1a8a47040c0d49194894309a444843bd80223c0c78b854d08d6146c2b183c108d6119478983c906fa3c3c21a91a507be333216ccf0704163c448af873f26824b0c3ce844f05b2165c0ab806100223c0c1df83bd001a128478c80f11e2a01dc1e986ff2ea63c5a250c0111e06072498e83d981de3c2a0efcf0b03be0de61bc82731e090de692280c7258e099c78341dfae1218fc0088f032ea6110403b806303be3c14922927d018e060c9638eff1e0e0bc418887550ea24d0429141dfae1218fc0088f030c723c4c220807700c601940ef83d91e120de478e85971e0e0a2c96c4379818e117c2f595cd2d7e1b048a841df88be026c220807700c6003c06e81df1e0e165c78e82e12c963c220efc00f123a0b947848f1d01220ac4ab440f18cda3c440088f0308b203f40788f172ea6155424c83790e263c14785827300223c0c78580ef0ca23c74167844f0e263c1431f80fd00c6019400781df1e0e247478483d981220ac499741df9e16194478e82cf0e263c1407e81de86f33c6c1bc845901fa03c478b85550ca612621bcc06508b203f400788fd01e23c5c2aa8499213e1502078c0fd08b219b478880111e06019400780f11e3623f41ec80dd1e1603bc1bc973305ca0b847868f071e12071c07685931e761cec9a0872d0eaa07d4b2485450a3d0de67858f1b01fa3c4478e864506f24abc1858f0504ee0c021bccf1b1e223c742c68f0b00ca03f40078379123a0a1c7848f0505622e721bccf111e3a3c2c7839413052103c678587131e0a03f422c866d1e22004478180ef2e1203c4957825d05163c1c0ef8f1d2e6619447868499038e4df42a2837883bf0044781820b01de0194007915f0e764d0439687550f2a0bc4784977b2332151478681c703e903c63898f0501fa1164336801100ca003c0788f130136037413981df1e3a1c54142c2e306dd077e008973306dd042673a83b681e319b47888f0f079a5c240088f0301de1c4c78280fd08b20194007827301e224741458f0905622b62078cf11088e024c03180111e063c1c38a8f1d2e663c340e392c126f903b61358f0a80ef03b40788770801f003c78880d9078d003e1428f07001e3bfc0f28f0d05ae01dc78a81d91e0603c40848e3307ae110423d859703be3c7223dc26d0da9077e03b8f15001e3bfc0ec8f0301e211040ef8f01011e07041428f0700c2079478682d70fd21ed40f38f190a96042471983d708f610749c5863f0dfa1f6406c80d70b2618ec78d86b5283614942ec84fb09fa09747898ead271200f47874109850a3c1c03080771e2a003c77f81d91e0603c422081df1e02023c0e081e51e1a0b5c98e93410942060c084830902a1128603b8f15001e3bfc0ec8f0303ce3c642a58f170ac60f4c6764109850a3c1c062915301163c1412e93c8801f01dc78a800f1e0603c422081091e1a0784780871702c222da084c0771e2a003c781844101e220f40848e32801f01dc78a8441050a3c1c00781d703b638cc7808f0d01da211a1aac01f25cd08ce1548f0880ef3c2c03b8e3300223c0c07784a11e360a14783826b03820364062864309321514119815706aa1a543528f0d03ea1cac3b6830d2d3a169c19e46a582ae15140088f0301de0a1478381e503c23bfc8ca96e48d2b055c0088f0301de07041bcd6710e7508ce06286432cca0a1478382cb09423c6c13580771c66035c9e292e722a6254c00e801f006a3c141058379048e1cdc399823305623c2415584390bd63c743228df486f3164c1bc46438c7e0d521bcd2351e210d561428f0700ee38cc2508f1b04d60d54148837886ab004478180ef050a3c1c16581c1018a454c0ab82f10eaa1d5c98093410e5a07d41aa8f190a923c5c0c18eff06224a9409f435583d20d547864379850a3c1c2508f1b04d601dc71980c5255e021c1858f0f12a6007c58d83cf06f1128603b8e3300223c0c1428f071e160b2c07780771c661c4c78280111e060a1478384a102c23bfc0f281df03ce1a947868f011e324d04047976924a912861428f070e863c64bb48695011e002478081df03c23bfc78684a1062a190a3a1c74303ce3bfa3a1c1e31e02)))) (q (q (ReplayFast.packedGroup 6 0xbc1bd80610f3202c400981131e02023c059802f0dfe4b0c08b8f0d0162044c780808f0026036c01783c91e22165c9db411781b60b7c784820f22be11ea058c01301b6031c0898f01022e02cc0178021004e02c40e781c3039a3c647818f0d033200441718f1d1c663c2c783826907923c44a03973507b60f443e58f151e2e3c3cae38181085a145c7a54013805e004c23d83d91e260c4c78e83ff004e0084007801301ba037c14f8f0d04663c1c03081131e02023c08b80b3005e165c22785291e06070c37f83b325621f6c45b83090bba188c35a836a87b30c4c78e83ff004e0084007801301ba037c1198f0700c2044c780808f016600b422583d90d6a13fc78885970a523c0c0e186ff1e7a1f6c78497170c4514a606f801123465d34a038e3287b30f6478884ff80260f0a1ecc3131e3a08cc783859709fd0c4e1ff80270042003c00980dd01be0a7c78682331e0e01840898f01011e045c08a80b3005e0f6429485dd0c363c4c18987d70cf617a41b58f090612083c93f873726824c843d2931d054a067c4874313801e0a7c1898f0c8c37179c189867a8a530f64009829f232e3c3227fc3ff004e0084007801301ba037c14f8f0d04663c1c0898f010166111c27f8f190766070c781801123465d3436a8e328767018404792b10dfe58f418492c3076513fe04781cf25620c241b543d987fe009c010800f0026037406f829f1e1a08cc783806102263c040478117022a02cc01786c30d8e19ec78c81cf07b23c4c224925909fa1c043a887a9121e18dc31f82f11e1511ee1e48f1087ff08cc1ad8f0687b3179c45b435b84ce3c2a189c6c306460daa009c29f1e1a08cc783806102263c0404780b3004e032421e82710626004c78887471e3a02fc233846107b23c52009c31304ba08cc783827100263c2421e80c900c2044c780808f0166118c22e84651e323c4c78e81cf09fa1c043d4884b2e320c5e1368e32862708cc783827100263c2421e806102263c0404780b306263c44231845d08ca3c647898f1d039e13f42ef87010f520c5a189c3131e2a08cc783827100263c2421e806102263c0404780b306b63c74233846107b33c6478981cf0ee25c7498e435b841e10f40898f010166006c8af85970e7e3cf43ce81cf07fe3c641bb845f1e250c4e13880131e1210f4064829f1e1a08cc78381131e0202cc0138457017e11647888f1d1e32165c0e78f3c84e30c4c1388e32862700441ec8f02802710f41198f0702263c040598013039e070c78c8f0308ce118c22c80111e3a3c4478a8e330b2e5d3423d4013887a08cc783806102263c0404780b300361bfc98e870125864c6c3d483131e3a0d6c22e84551e223c542cb83ff00261d1c8af43ff887a03241dc882f07a638cc9e692e686b7044c780808f016610f41198f0700c21c043d48313005a0aac7898f1d087a023c05980610e021ea498e931b0dfe1f6c2ee831709fa3c6423184591e223c542cb83770c3e0ee423a83fc862f10f4017801b08020ffc1ba841d074e3c3a189c43d005a119423384611e223c6478984fd06ee1c2214fc2331e0e01840898f01011e02cc081802d039a14a430d887725da0a7c21e846508ce11843808f111e323c4c3d484fd26ba0ddc1a086f108010a7e0138021001e037443b92ed0a52186c0898f01039a08cc7838117022a040c017802d0fae233414f8f1311220aac92d8f0909f638a214fc02f0a5223343828f110c36044c780808f016607341198f0700c2045408b80270042003c06e87d70e021ea437f937110ee1e149768103005a0ddc40282ab0c7a3c2435a86c1041e0d041ad829f0cf6387c0d383170626159c2ff84fe900b018400785dd080213ec493867b0bd22012493c6c10a852336294861b02263c0404780b3039a08cc7838061005e045408b80270042003c06e87d70e021ea443b92ed020600b478c88cd1e2613f49ae83411e120aac487c5dd08020ddc3ca48cd9e02224445bc5130835224603085dd0bd62016ade8f088faf20143eb8f18900b003c3828f1108823c5440284471e252016402848d091e54d4312854090ef14a430d81131e0207341198f0700c2023c05986fd2eb600bc08a81170a52044c78081cd011e02cc1198f0700c2186c37e80270042003c21e80dd0fae3c643ab8f1501fa3c2c719826905e218fc3828f11088e3c4c402c6370c76179c360867a8faf11343cac7051e21186e0108027001e037c03b80dd08b63c52294c1131e0208cc7838021004e003c78e861b01be01dc06e8f1508ae116422a8f111e323c4c27e85288de317741558f088a534a2437885288c373c740898f01011e02cc0e682331e0e01842e486ff0fb64b0c01787951e32186c2cb83c51e21186e35b82331e0e02cc01696370bba0aac78491270612186a3cac2331e0e044c780808f039a17240178ea71e22165c9db8747ae7e3c2a30dc1131e0208cc78380b3005a0aac784830d0c350dee222844f06f5186e0e68061011e0d048938c110e764d043c2931d0c360d6a23fc6ff0f0e4afa119d6cb063e3c3419281131e02045c0108027001e08cc06f807701ba3c5422a845b08b23c4c28c8f1d1e321b4427e86b71b5108ce23f8f1100c6044c78096cb063e3c340e68115022e0c9433d8309011e02cc1198f1d0e8e3c5422086ff0f0e00b495f8f090bd2) (q (ReplayFast.packedGroup 6 0x3c12059c44b00c61e2c04980b31e12212427d8f0b0f321fa40e881cd1dfe06c478040b386ee112c97083b90b2e3c1c031809305ba4b649638f0b2e42097478287991e2a1fa490a8f0308d6468c3c58069001e075478c8459123a3c243be88488163003c03486e90eb223f406e82e51e163c743cc82830861020e71980b5017602f40588083002600a400c802b01363c4c223938d1e2102c6034974081073c0c785941d1e0638cc21e800f01061b1c2a0800f1fe61dea041c2e505ce3c1c8018f0c8027003c0138021005e004c77f829f1e22020c7808119023602c421e844f089a111c2208f1d1e323c4c78a850d0836104c2f3867b0d8248e48be8f030aaa562c78b82e505ce058c7838f0b1e1a03c48018e328163004c77f80b302060084013800f01623c6412681431e3a08cc23380dd027a3c548d180fd1e063c2c719815f216504f612680b11e32050c78e8233034e004c77f80b3020604f478181c5062504f6138824d02863c7411980b11e32069c1818f07053e3c440098eff00be02cc008974d1c663c2c96283170f361e7496186eb022e04f403c4317853e3c44ba681431e3a02c478c8271002238cc0098eff0166017c12681a704664b14489972b1e2509c61818f0704ba09c47818011062d09c612681431e3a08cc0588f19034e0a7c78880131dfe02cc081801b038a20f41ab879682873c2c14f8f1106063c1c2cb80b11e3209340d380131dfe02cc01080272e7e050c0e28f0300223df471997351e2909361818f07053e3c440098eff01660ecc13883b51e3a165c1268f0d05be3c2c784973f2e8e3cec78a873f0f3a4a24b898f1324623c3a1dac3031e0e004c77f80b302060b9c1708f0d1e12074418a93b887670c0c78380b11e32020c78080131dfe02cc081850d1e26024c13883b31e3a0b9c78681d127410ece13880831e0202c478c850d1e2613ec1818f07053e3c440098eff0166165c12692711e1a177c16f8f0886af055c0448e3286070c0c16e8f09012202cc785879900263bfc1718f0d03a2040c1ab83131e050d5e0088e3306063c2c3cc80131dfe0b8c78681d105ba3c2404880c701623c6405981030f2e055c9f38166860702c478c80131dfe02cc0818021004e00b400781a706063c74119846704b60374184933b038a07447818f0d0d8e08142a0430386ae0c0a1bdc16500f10d5e1ab8e33053e3c44016972104a90d5e14f8f11005a092412a430381623c640d380131dfe0084013800f1e2a3df422c8f0301ba071407e8e3302be02c478c80831e020a7c78880131dfe02cc08187970df6024c1e88f131e1e143491841a78042009c00780df00ee037422c8f14816300b40d38f0701620b8c1dd81a71e0e02c417180131dfe074c0418f01023604640598103005a09c499d809101263c24789878d04b617b4190867a816309c4786810300263bfc05893ef2602069c78381d301063c0408c805f016600b499d97251e120b74119825b1e3a0cac34786b71275069e0d38f0a846700b4048809310a23c220d3c0131dfe074c05981030f32069c71980111e0608cc78e8303062705843cb4303805a02440498f091e2617acb4942338f32004c77f81d3053e3c4405985972e7e050a0d3c79900263bfc05981d32745050e7ee963b077d020e0098eff06ae3c1c1888f0b01060d5c783829f1e22004c77f8021004e003c0d38f0d046610f4220814301ba468c71988371e0508ce785879900263bfc0e5808f0166040c99d41a781061e641ab8f0700263bfc423829f1e22004c77f8021004e003c21e844101ba3c5407e91a31c66400c78140838f3208cc78e83571e0e004c77f81cb053e3c44081802f001e036c17382e11e1a3c2418a834101060c4c0d3844d088e13ec78c8f13083618c42a1423386ae3c1c0098eff0396023c14f8f110166165c227837b1e161e6411983b31c660c541818f0c86f70a7c78883571e0e165c0098eff076a0c441bd43b580263bfc1ab8f0706220ece14f8f11089e004c77f81cb0166023c1ab8f070b2e1d1c958437b853e3c440098eff02060084013800f01be01dc06e8f1508b2115478c88451e250d5e138835700263bfc1bd82dd05c63c24786830f06250dee04780131dfe072c0598357020600b412d830926750d5e14f8f1100263bfc0108027005a003c21e844f08823c7478a82e52c0a096c06e80fd0c8638ca189c0131dfe023c0e580b300be11fa181c2df1e163c243cc82691e790a7e01783c9053e0c240098eff005a036c12d82ed86223c1a14fc3c308c63c640098eff087a074c22b8f1500ee040c059845d1e26024c97d81570192006c97387488227044c03a411784d21284089c005048902c600982ec81071c6c3c38e24802700bc0418f1d0f2a004c0418f1d1e160b94783826705ce3c341708f090606004c0418f1d05ca3c1c03081131e020b9c78682e11e120d041078f0b0f3202c406d808f0166040c017873726824c84971931d054a069c22385dd022d020e0418f0a822f13ec20d8f128107004c06d802f08f6040c0898f010026045c78382e31e1a0b74784834101621e6404780b3010638cc02e844f0dfa4bb40d384fb0f0a09fc1ab92bb0d6a1adc78a836f24723c62041c013022e3c1c1718082822f004c063801b022e097413483b484671e642cb8eaf1e0a5cdca098f14822f) (ReplayFast.packedGroup 6 0xfac34c81631e225c0c3dc87bb10021d642e6823105e5058e0068f1b1e2e0fac23580111e0619b478c8563088607241de88f511e6050695d8f1c80bf003478d864904ba004c00782cb00be3bfc18b81090eb61ef49cc8f1707d65d440aa9277029d04263cc82f080ef0b2c22083d50b265d443dc931b26821f5202fc2cb0f3209740068f1b00223c0c0e2805f1e2211041ea969880bf004478181c5059601840068f1b0c921e6412e805f270610fcb96405f81265cb2006c0111e06092477f805f038a068c78a8077001a0974145828d1e163c1c78281612e120c449f0873b26824b0c933872d0eaa04fc19082f1001211c437f400d83463c5403b80111e06092477f81c500be3c2cb8481f11e3a003478887050782007c3368f1301123c6492c854b0e4e590a006c0111e06092477f816100223c0c1248eff03463c5403b8f0b2e1211040e2800d1e8a459c1e583091e1e408c063825905d90036785970904923bfc0d18f150882004478181c500ee39d40b18f1703e23c7431c8f1308c20244004800d1e12050408483bf05c217ac98083cb0c6e1cac78781df271e3c642a5964282c711040e2816307a609340068f4483e33c2cb8481a31e2a01dc0088f0304923bfc0e2805f088a191c16c8f1103e23c5c0b193af2e0507c678881a303e23c52126c16307a6093216cc1a31e2a1114785970900ee004478182491dfe071402f81610cda3c642a583210e5e1c9c3ac87e92822024400482671e124ec478383092c81068e785859d027a3c741248eff00223c0c07e816101e23c6422887131e0a071402f8065001e1e64b8482d906ae0a2c783831127c2068c9a08f0d2e724c721abc0fd07010b66b8487990b3a04f478e82491dfe0044781816101e23c6422881c51e220b6400e804f1cea3c3cb898f0705161624184825686431e640fa42d98b3a04f478e87131e0a03f4973808704ba0a2c16c417580223c0c0e48f192ea603c40ba8f168493004c007814f06ae3c5400883211e223c0c31c8f1304923c0c0e481c311423c621abc3211e22004c007815524ee060c78b81570b3a00447818713027a3c1478e80f11e3207242a48f0b0f3209cc0fa82d90e564c6c1b843218026003c0aa80111e0601943368f190392092478a84571f75092678583172e12004478180770026003c1248f110236055c33681f51e321c9c1e081551e26496434a836e8493004c007824907a64e6478b424984920c5e0088f030026152c2a6974b1e3109260088f030c723c4c00983171e1e01940278f6b04125c24235800f06424d040aa814f0612060c1248ffd1e0d0c8603b8013001e1cacb3e81f4862f004c00793990796004478186391e261104031970900ee3c5c2a68175062e07d4783872b0e5e1c9c133973b0eb21fa41788f1d012218fc38b431780223c0c78b854d0c723c4c1e5846b049109360e2810884930044145809b00ca004c12482731e0a084c922804d0066031c044838b1cc60e340c742498aca2c620f8c3af1e160de478881f11e0e5cdc2cb8f05049a4e520f8c0111e06191c167860d0882018c03b846b049250443ac81f103063bfc0e286ff0cae22aa0f8c08b0112031c0f841139e223c1c0898f0504160c5c78e915f049b4d04b9e41138596018c03b843d2e6e3c7423084671e263c6404983770ee20c84009800f0392074c7818eff002238cc489879b0f3a4b0c37580790226055c12643178596118478984671e321dc40498077087a4d9c719803b26323ab40e48f0284373c742308f1308ce3c643b883770126018c03b843d0426086c7828f0905920c5c190d31d26360eda18bc3132ee10c0e78586490f32119422e8f1d1e260c0c109821b1e0a3c2413b919e86071174789809308c63c642328f1d0f32004c12d825504ba0c4c1818e3300223c0c2e396531dfd0c0e1f783028627074c0ea97768607017404982cf087a40bc75691a5006a0df493242eb9e1609fc0b9977906121e64009800f013259b4786831f06420c6477f971b0dc24bcc291813e853f1b849799249020509c610d92171e19059e13482cb0f32004c007933d268201e408b815702ce0936184814c846700ec1678799280e01d478386e100d24d0c00782cf0542501c784891d1e0d050e07f865108b64f8a09ecf0b1e36194422d846b027a031c8d180fd1e0638cc0a18f07049a3c2411982cb02e61e6418487292f0108ce7858f031c663c1c1198eff00261a92126cf0b08d63c6c09e91a31e0603f4719845b0ca2050c78382331dfe004c00786d31e160b2c13f87990c1a11ac70a927f24da4d043aa82eb056a4202119c311106d050e785827f1e0605cc0638799258e18dc78285dd2ca21c1c321871d2eed04f6785865108b604f478b81430c76492c2e841438f320b1c17382e105ca3c347848f07061a099c93f934125ca1d5437082eb05623c143898e3302ee01e41f383db10063c3a09ec65108b6126424a8f0b0f32003c2aa855b1e323c0cbb481c902863c1c0308267046604f417382e11e1a3c241868f792e4904f609e80dc8467019403381a7a6fe38ca0a1cf0b0f32003c03482e51f262474144863704ba4b3209ecf4709ce174208dc013001e053a05ed34305c6046c05e8f088237112c785809300261e64383831f0d2a3bfc3f481cb0207429c78040bd8bbe3c2c15080b5a58e))) (q (ReplayFast.packedGroup 6 0x4f478e82cf017a3ab401d80b4817b00347198013001e0c4c0ea81d31e1a3bfc05e814d0dc2055c03c41099e161e640068e33001e23f406e845b1e3a0b44003406180d23c2c3cc800d1c66017400780611e3623f4141864907de037421e83031e225c8c78e821b08ce118412d8f191e260c24189809302123bfc18f92811e1904260a3891300061e74375816280c301847888f0b001a38cc00792c71e0a00ec13a81630dd21d64942810904aa086c7c9410980c23c4478592c71e0a003471982750076058c3748759250a3c743cc83530c7e046c78481090e0d046e164811a821301a40068e33001e247417593191e0501867858799001a38cc02e8013001e4b1c3368f051e3200ec13a844300c23c7438a82cf04b60c2418983c11e26024c36c810925dd0186007846500c105d6216849482c70f5cba7414588d60f8c80a903b06ea5d3c30786e10f160ff2084c15701db053c77f40bfaee63c0a03bc44b07c60dd484c87b680c301ac37b80dc80bf4aac12a401187ba1b52006c0611e22003478d80111e06017c7838593017e037c07e80ed1e163c5403b82cb08820f5418b89192c7902fe02f81091e163c1c03080bf1e3a003478d88fd00ca003c135814501ba116c0898f14828b003478d826b00c23c442c980bf1e3a004478182e105ce3c247868f3b24e62132084c00d1e3602fc78e88fd002201940078f0b0c923c5422d80dd05ce0dba02fc0bf1e3a017c0088f0305ca58cc96c9451074a5de4784801d1e0a021c04880611e22018c0068f1b01be03f47858f1505920ac413b84412b01018605f8f1d00be01840848f071dce5142084c00d1e363c2c03080fd1e2a1924165826b028a1eec3ac8108828b003478d80bf1e3a3c2c03080fd1e2a19243cc846507920df41c28f0f1e260f8423e4061817e3c74232800d1e3623f4032800f01ba004478180bf1e3a0b9c78681c705c23c240488f0b001a3c6c1728f0704d60184163879900be0d5c78a8649109a1d443f4843f0c2d02fe0068f1b017e1634788858f1e0e017c0a280c71dce09520a2c00d1e36017c05f858d1e22163c1fd8f0682370ac417740f1859e4c7205fc0f11e2a003478d80bf1e22017c9578f0f079e017c07e800d1e360c2c782827b163903c605f8f11001a083205fc0bf001a3c6c078805f01da460c78340f180223c0c2318f1908ae3c542a5805f0ac22d2a05fc00d1e361c2c785805f017e3c1c8bf80111e06046c78c81451e1a071c0788f15088a058a078c05f01fa022c0ab80f082c7003478d86450c1a017c78a8655115622a495d4145801a3c6c322860d00be23f40088f0305c624841298f150caa5de434a84450289046e0068f1b0c8a23f4387860d00be00447818065001e11440e4811b1e1a0b8c06e825301fa1a5478a8655028b22ac95d411b88a21adc42686210f461d4205fc00d1e361c3c0088f0302363c640e481451e1a3c2c3cc8645017e21320a2c451001a3c6c0088f0325923c2a08dc00d1e361c3c0088f03023602ec0e381c31e1a3c04b8a927a8237003478d870f1e161e643228109017f01840068f1b11fa019400987550ea24d047cf8247272a3c4c1048f05070a0134019405f9e1609740068f1b11fa0194007879900be3c5407e80bf08ae0374163811b1e3a05141438f0700c2163c0ba866d08623c643aa875908a24d047da86fe828b003478d811b1e3a23f4032805f1e2a03f400780bf08ae037412e80111e0a05141428f06828b003478d8645058e1e640088f030b1e082c123927526820ac43aa8f09109a0b7c786411b801a3c6c47e806500be3c5407e800f017e115c06e82e71e1a0b9478382e11e12097400993132ec102fe02f8f1501fa1e6412e800d1e3623f40088f0300ca004c0078f11023602fc78e845b01ba0b9417082e71e0e3c247868091041e071c9d58447089a3c4c78c913726263c0205fc0bf1e22017c78a825d001a3c6c0088f030c8a0b3c0a28301278a055c0788f1903920424b428320828b017c78a828728263c1a05fc05f1e2a3c4408d879904ba003478d8545017e055c9e28f0f079e0dcc0a28f1d08621e4c8c24145801a3c6c2a2811b01fa1e6447e8065001e116c06e82c705ca0b847838f091e764d043aa851f05e1046e07e800d1e3623f4032800f0b2616347838f1d05ca4d2205fcf1102363bfc02f8f1504ba051449780be828b11340788f18817f004478180bf1e1a0b3403180fd0f32003478d97630ea20424218863f29fa3c7205fc06301fa1e640068f1b11fa00447818065001e5ce405f8f1d0b1a1914167844f02121d4c3a887a50f461fa431081c903861ad478c8f01246e11648be84fb23323c4c4248f08823700441b780111e06071402f8f1501fa1e6412e800d1e360194007973902363c1c14897670b260c44a0997652561046e007806501fa5ce412e800d1e3623f40088f0305c6248406e8f1908b6171c78e405f84ba0044781805f1e0e046c77f81c502c2058c0a28f1082c7003478d86490f320044781816303ea1cbc3ac9649109a09c4784416380223c0c2a5866d1e31051602f8f0700223c0c08d8eff02c20714143879904ba003478d88fd00ca5c8c0de8f1d1e1a058c2a58f19033254bc0a2416387aa11040fa87312ea1046e08d831700223c0c02f8f07050e3c140068f1b0c921e6412e81831e2e) (q (ReplayFast.packedGroup 6 0x240038eff03a2001406f830f00b500460088f0c80b704fc9679672802300440478f010026003c0d4400b800e3bfc002800d1c66004c00791a3001500460038eff03a2003471983090db23c2a005cf030a7a5d82003c00501be031c06180c1001a38cc009800f02aa053c18481570292001c7888f0b00163c1c18f8325063a3c34166827f2e361b9c374876f0eb20cf417880111e0a084c15d8f0f11a6169c292401182ae003438e8e3280173c2c0038f110026003c0aa814f0292055c184800501be03240068e3300ba09a416580110b2e01d478e8f1502020f5c100807700f2059c37092e509ca09142a0800b0d8e4c7478681cd2ec1004678582cb001a38cc13480071e22004c0078155029e05240ab8309000a037c46986d504965b5c0088f0f07ae4b9405b8f1b23461b842858f02800f004c0078005001a001c03b96910201001e009800f029e0014006800723460652003c00d08d6004c007814f000a07fc0804005801a38cc009800f1e16016c78880b11e2a02d4002846308ca3c6478e81c903a63c0c77f800700ee3c5c1f685470db5001e05a805b1e2200142318f1903a63bfc009800f2cf9001602d8f11001a38cc0038f07016a001477f81d11e1a003c03591991e1202ec37092e50f0100160588f1500c2016c788806b1e16001c78382cb001a38cc1348013001e055418480bb0dc24b9493f824504963c240028099078248f406e8f131e1e0b840a28f1c817702c478a805b1e2200347198f0b000e3c1c13480b30f2102d60588f1500c2016c788806b1e16001c78382cb001a38cc1348799001e02d478480bb1e1e00f41f180b31d5a1b84049800b25ca3c4c122845d23320c3478640bb80b63c441be805b1e220f240068e3300ba3c2c3cc80071e0e0b2c02d8f1108ba3c4c13484631e3249643a880b11e2a11948bd8f1c816b02c478a806100b63c4478580071e0e0b2c0068e3304d21e6402e8091263a4cf40598f0f06fa1c140a040b3807a0f8cba740b180b65daa030c5c91e3a15f402dc013001e016c05d8061029e05240aa405b8026003c02d83092342016c00382ec80b7016c78a800d1c663c2c3cc80071e0e0b2c1348075002204f478e86d507a23c3c125873f0f123bb478984552a0a05d42ee846c80ef06040a740758b2e164c09e8f1c80c33c2c0038f07001a069a02dc3af1e16001c78382cb001a38cc1348799001e5cd408983d708823c7402d8f0901320b8406e80671dfe01d442d806080eb074403b8f0c80b7001c783800d1c663c2c13482cb08820f5cb9a8f1d075e044c009820f00b63c34173807500ee3bfc372809701363c0478981cf03860ddc78c8f030d8e461c8cb81670bba1d143d382a5033e100203bc2e7001e072c78080971d0e037203ac0071e0e0244220800d1c660f5c78582cb04d21e64030c05d2589016e0038f07041e0244220800d1c660f5c78582cb04d21e6402e8013001e016c3f4931d0dc24d0403c824502ae0c54076405b801a38cc1eb8f0b000e3c1c16582690f32004c00781d11dfe016c12292e50dc259f403c405b800e0c347834007801a38cc785879900c20b1c1728f1d05ba3c240038f1500b63c441eb80751e0a5c849b58f0f007a09fc00680b11c65016e0038f1500c20b7478482e51e3a0b1c06d8f0b0f320034719805b247a3c3c1e0803d07c63c4c084807680b7018478580071e2a0b7478482c70f3200347198f1b07de01d478283c100b502c60b186e90eb2504203ac03b04ea0ac49bc8074800f018416e8f0905ca3c747858799001a38cc0598f1b050619140038f051cee046c2ee85df0eaa3c4c99e95051ede3c3a003cf0b00c202cc78d805b001a38cc14182e51e3a1e641e08f1108620f743ac800680b7084c785800d1c66018416e8f0905ca3c7406d80cd00d2004c78985df01623dbc787805b00660df41c18f110bee0f742c68d18816702cc9128f108167018416e8f0901220b8c78682e51e3a0b1c7858799001a38cc02e844f016602d4789950506fe10b491885dd074e5cc402d86ff1e0a4dc415040b580c20b7478482e51e3a3c2c3cc85df016a09741449650816b018416e8f0905ca3c742ef80b31e161e6405a936b2ca102ce03082e51e3a0b8c78682dd1e120b1c7858799001a38cc787803d07a2042405e8f1301661b8413f807482131e640068e3304ba0a2403a8f050dd20ac48ce40bd801a38cc78783d100c20b747848f0b017a4fdcbbe8f04817b00347198f0f07a200f403082e51e3a113c16e8f0901220b8c78682c71e1659b4781827f0f3200347198ead06265cc478c93fb247102d6006827f1c6501860348f0b001a38cc00780611e2a4c1c78980bd1e2209fc05a40bd80c23c54034800f08ae03740158740816b018478a80691e16003c1fa80b51e32116448e80dd1e1223f409e8f1d0bbe02f447e813d1e3a3c6c22c8f0b001a38cc24c87cb04660a8c44f40bd91fa04f478d8f090f3218fc73b85f31e0a0a2445340b580c23c54785800d1c66004c00780b507ba0f6c78d813d1e2e3c7405e83130392074c7818eff0302053205ec2cf06ee111c0498799001a38cc02e931d26360efc167879901260034719805d0e021ea47cf87510dc24b1c78296730b960b3c2ad82f10c7e183c248841d07f902d6223809300c23c540348f0b0f32003471981091e36) (ReplayFast.packedGroup 6 0x1824a70445d8c125592228c2fd2bb5113e2da8dd888971aacab644498c0e5532162c609058910fe2fd912e886319fcadc4421854a56d2200c3352b5d0ffe2fd945e87f716e42e2437d86fa0e1c26543d9826204d402c913e878707e41b7417588aa05d21dfc67127e102d605a8f8507b60f4c1e68ed2816b02d41df83e707be3b721dfd1c707da3b3a05ac0b523910ef6337867702f50b8e171825887770e642699420877320a481387ef0cba25721dbc6812b75056e0ad9034876b203c23c87e1210254cc2a743b3ab0e1a6a1d7c5350e710eae28e88588563184c15843a5a04e1a6c3308f36871b065c28b438b8c064dea05dc1dd0175052630181488713053cb078154870b159c2bf41a5ab960694264438384a218da1c0c19d2b2d0dee08983a686f31814414400d88b600321bac3a320110dc62d185690c0e497c845435b886e0d5e02a93d086a712a4089957e868b14cc363909f064b08141b740b5816a47a2190c52d293d0c763029528862f3f5424a855c862b19e417d81a92be90c4e1d48055086d0c0e11891548603160499f829e85e70bcc70486191c1d0bce30886131c0d0bbe7068e130c1e384202ec08d00ba038448a42ed82323aca175c5710c32166a16ec0dd0a6a0b66742851485a30b2406e85372d190b2629a8614858f182c40742bb8bea17bc170863a8563205c32540b18c2602c2152d5b113c6136c66c420d898a0832151c0591d1d027604e8f211e450a867c593de826701642628132853f0bdc1834287a6de506a142c32b065a0b8c02f4283851e09ee171825a84ef0fe43e985e084eb2dac56f8bd729462f52138c60904621fb43af94ed0b0109ae03082698cea435a131c4d5024e098c09386f284c719ac869425f9cda17d2129d36d19ca0e54699424d822615e494591788493129c20696b70995091e950823390a61dd43e7957b068d046e22f811a843706a40d781e30a21083e76984211da1082e795905a83eb07d41058b26841b0164a2e83a8813b02747909037057a411a021c0370082010c749420b964607d41c98b1a84030af415990f083eb4f5c59141f1857a0acc87441df911a04a40918a0883ab03dc05641cf8d5e203a0e4c61129e5071e31293fa838b05fc19341c388aa104a03ac29b00e906f60ff92a8834f178c3bc8344834742d4951417b87120f12002c00527b205c42dc85ad1be905c69ec81711c0105de23990dd0aa505c69ec959a82d300c415482af05c249e20b3c68b0bad058e206845282bf057c0b18e7f04c6433a0b1c27504be39f20afd0c71cf609a4861414d8312503a0a4c4770c95051e31286ca828b18a40bd41418732458a09fc3a1099504f632f865b21a5046e1bf841a822f1a046d14113805e007c0984109824e048c54f4103813601a41728d4e81e3026c22f91fa800f001c7ba8f5f05623db2077c12315a103b60768fa102de39ba076c15b02ca396205fd2312cf2157205ec0bd206a059474540bd82e6058473940bba4de150205cc6710cf20caa05bd5ed09ee1a3419540b59f0a0f8c76f40b3811a0b24159932e816318042cf85690c960eac2bf40a58dda1b843a880a52d2e11d417740839ce221f203cc2f70bf608c4b62829b058a06dc18340758bf25462039c5b90b0d01be0f4854080c310342fa405b8d5a4162009d0a50d71004633b866f0651003e72d816902ee05c2006c2e723f9002e07780f080130c341ac4007800e45ac15b9104800f0af415990f8800b24248e993cf1a4d000e319863b08c217d2000c0030612002c78380011e160b242404003800e3bfc0068e3300063c0c0af8001000a037c0098f0b02020b3c16680091e3a3c34788813d07ba0a7cb43400baece0002001c001001a38cc78582cb1e0e002c13a80031e09002e0008f0b059a3c341648f0905963c1c05c800d1c66002cbb786e0801700148d1800d1c663c2c0048f1107ae001c77f80df06f5002600082cd1e1a0b2478482cb1e0e001406497750e0d000600280012eba0004006800502020024789800b2e5d00260038eff001a112c22480088017001c77f8005001a1104227844d1e2a468c004cf1d01063c62001c005018e084c12e825480030034719800104fe3c2a000c0071dfe003471981650002001c77f81cb1e02002400990a6800300240008f070016001c77f800501be0034719805d25de000c01d92fb1e0a0c2403a400b8026023c0814001801a38cc0038eff02ca002400080110dc100061ad800501be00347198071001e00040054011a5e6001c77f80132622040a007c005000e3bfc0e28f032346074c78c80df001a38cc03980791e1e5d342c88f1080173c2c0038eff001a367471940099e1600440068e33001209d413480611e0a084c7834009800a037c0068e3300ba001c77f8f0d03a2002498e934126021fa437080110192003c787805b1e0e0c544968117001601bc0b186f880b700440068e3300b600ec782807584260014063825a80b7001c77f8f0d03a20034719805d000a037c004930e801f0034719803d001d00260088f0d000e3bfc00280c3001a38cc0098091012600040048f091e26016c7828215276a3c3c030800f0dc24bcc0b28ec880c30014063800d1c66097413482531e0d003e00280df001a38cc009800f016601c48d180be80b73c340068e33000e3bfc0b2800d1c66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34ca238c7684430884069833f1996335c6358cd5198e2e446678cd10c0a127c311c5690d020bdc914433f8746034c3a187e901a600142e88cef067e33942cacce1172613f641587f12c4d0cfe2ee86b501a6127c1cc917709fa42b48ea83f718de0d041a191b90d8e17dc8f185670aea0b54b6c8ea7239a1654311966e8443088419f868b25224b4431882a89003034ca23433f9992088406987430fd2174400283a3100a33bc19f8c6d1726067404f90ad21723d0420f93eb21790cfe24f8399237242b40ce8801067d20163f483a3000a17446778a89093e0e648dc90ad10060cfa311d4c90c450cfe0698c7b1a4e346c19f86810ad25b62401c0d3288e2a4a400c71518ed1d0e67d8cdb1a0233f4ac7944689fb47848ea84fd2159088616f82a9044608843a147e98c06181c68947db815e1c0c02884ca8dbf04a436f47d7881a419428a47d599ce564468a47d3846227a23dcc23115211ede33d87a9801e39b238bc00f0a5a3d2438b840e8f335b3c673440f8a5a1b2216ec40f05b90c4e2ba9622841f0cd460141379072052206ac40d216e145425781a881a71abc63740d18a5a157a061c313250d01ae4f3852d13e101a6356922a804b0e7c2634021abb2053a00bc20f1c7d003e06a800f002e1ee43468068802f035400787b90042005c35184e7026e23b4440801701aa003c3dc802109ce04dc012855b10ba0ea43e94069ac3621ca033c131099101961e891408047196c33186de801f008c007806500ce005c01081311101019e06880c30ab6081a032c00f00ca080c06a406580ce01940c6903101a9003e03380650042005c034806b0262003c441406980d201ae3d480d480d31e6406980c300d2019c0328021002e04c403587d510ba003c14780a910c621bc435910709ae1b62035c021002e04c43eb88d880471e64034806500d603543db87d7115e0a3c032847d00d2019c46a8023077e132a3ebc06508fa01a403387d5051e008c26583bf10cd008e011962e8f6f01ac06a8021002e1edc09847d586762182035d61100ce01943ea806b09de0642035c7d500d6019c03284f9001e1f6c43547d580ce01943ea87d710d613d400747d780d601943eb87db920202d23ebc4f50fab019c032820303191f4e03580651ca6403c80383d11cb11e6612e88e50f311f2e2fe93228f7b500ca9981488f331e641368ec287ff0a6c1ff47bba8ae4fd23dcc4ed0f511ede27487a980ce01943d3c20303251e8e27d84128777181c1dd479d8c0e15a49ac479b8ad23eb23ccc0651d8609843cbc2671d211e560b08e808f270c3c18690448dd71bac89d47918bf2183c325478f91a219d485b47898ad2167c2bf4787866a29ba3c0c7eb0fea1dcc3a7876700f11df61ca809f08e624123bdc39511b51de63bc877b1bee16f468e477b8b62169468a477996422d542d18b5a89431284779961f23d91dc62f785f505c259ea250d39b09423b8a3add6572c62506a3acc0fb0316408c2664755867626923a9c60327091d4673083ad875a567a3a4c33915c91d1e19c8b50837306e47d441b78e8e06dc0da8fce8e8f00040d98f508e8b16fc2dc85b30e830cd461445bfa8c216fc39fc335184506e683d81b903663cba222c44525751cee04f80008e734aac12d47378d920daa398c3cf2df51cbe8ee91f107964812396d61702521432048c50908be5782047c091011e4282046c091011a024c7b4472ba432132a394c4af095a00ca105cf2b04163ca4212906a8e4f134c59c471d84f24e4a38dc56503ba157238bc6cd0abe00342ae47158d5a5b52387c68d04211c2e14f8cb08e13138c50d4701891e195a37fc6a90d5e331237ec6af076d1bee2aa84908df30264a0246f799a234c41cb8d4c856743d47ad82b321fd1bce28e8cf88de315d42bb84fe8ddb135c2698b988dd70c4482b46e980ca012cb5e46db8cae1b2407e95c68db300047f682b31fe91b5661c89bb09b6312a369d6f100010bce7068e130b3e38120b5c52b0a2903a601c80e902d601c2177c2f305dd1a961cc947d02811a56a878a1d19ee137c6d841ab83564efc2644655886e3e8c21946498c92354c3058bec8c9318243038bb68c8f55bc5f685ff1bf91916089940a8c87168c2b4908a8c731a3c29686cc884f146ca3d84268c430204147461f85fa4f1a30dc6250d91185e3e184cf111d18462b48397104517b6992888e8a93180489c44d583de1354949405b893e0674357805b21a615240d145e98b6a24c22f3c4792721178e26a84d112d116462c888328bc3134c44745cd8dce1e3a1dcc5b90c0e0ee22e1c5c31ea606cc7a045cb803259fa2e4c3052c55171ea1e970b02462aa22e2c02f003e04e2123c19d048d164e070930a821304240948a028b231f04447458f8b1e048cb66458f941e04a44bc40ef81de29022c6d04f251e06a22c4c6ef271e591c21d457d8afa29fc09389668afb04a409189d08aa7317c2fd8c6482570414095454d93f218044fe4547ac9e5baa294c6ef0875149684e85108a4712fc28fd325053d143699283068a1707848274115822a0e7208cc119035d13fe096812f0065139630394bc801b03fc00642eb8d0a0baa250c3d52dfd120620496ec858717fc161447f8c025a8a23ec2032cc511ee22388c880ef076403b4471843258ba0aec15d126511b60468f3288c7) (ReplayFast.packedGroup 6 0x3c9c25d44fd99d6140427e84499a2a2e8c3cc8231089113f60ae833f2656140c283833501a62d9427e8a6e8a0f003c995895f068a4fea281c00f06760cd44f496ab184514060698c7518e22df453e84fd8c12127ca3b427781a609dcaa9838084ef034c41488351e4e309468c856b04ed135619d8335136912ee364868f184910a624494a10aca3e2407b93d10caa0fde00f925a86f318242fd8b9e86b7034c41488351e4e31da19fc33f19ca337c300882e867f33d419f8c6f06f20fdc1ad8cea87ef1a2c90d836128ca558a1add6691516127c1ad4379867e31bc1fb8379172e279417b812704620c1c3b187f122ea33f21bcc33f18de0fdcb34849f2496133c21484b106f2135425d812517321f2417b8231291510a692584cf096210a41b0895f0aae0dba258c99b12d21f4c09484498bda0a7a214c49f06662d9411881270a3e53121fbccfb13d2127c548819d2496133ca6287bf06661f3461195530a050de60698a8f0bc625a409390d286b7034c60e819d105a0e043b9953d2cb90cfe19f8cdb18da339466f8ce72a5a16cc30080d312be146c5c9823115120de41c087ef0cce160219fc00519de31bc19f8d031a4e127c17b8ba3046211241fb835b0d990fde24f83f7185608c41a684288893034c33e8d1d0ad2564a214ca990f32067414f925d2cb90fde118895f06b7146c54c8799033a0d6a19fc15d19de31bc19f8d01093e0cd4614895f0a362e8454b8231033a04a41adc5030fa20a7a19fc0d3067e2e5c1188a8d06f204a4946829e867f1804069849f067e0d844af93fb0a361834034908107ea11ac1b7835b08650cfe06986010d661d9c41587f1066a2d9411885732c5612dc14f4221a0da567a0aec15d0442141c1fb8cd3199631ac6638ccf0ad617ec19f8c19113616742ca433f893e334417b85fb0ad6034c27e8689067e204430685df0eee5ad494843f799b208840ae85070a0210a467583990c0e1a2ca4783f7163e12c4613889b253a16742678449045a2e7a258c49f01a612c468c450181a633ec63a8d11093e17f41fc85270a36343c2b884fd0a025ac4611452781a6257c6878c2309fb15c427e45078d1618940a3949f06270c4c16f82230bd659da27ec2f90d1220443b0880b2a7512c62b482f90d12208c34f96d8885331c41fb8c788627114c18988ca84430884664433f81a6204440594f305362e42110c15d044231ba13bc2f90d062042110cceb19de0cfc66c80d3093e08846918d1d0ad609dc214860d0b164fec6158ba305f250c42f244298ad60fe406985012b3e146c405895f18560be4344881084ef15ac24f839901a6398413b87eb0cfa1a3c36b82f91855088611085a11a320fe42148b9c8443127c67982770d1e088219fc1c7067e54b4673433f838e189430380d30732127c19f8d1d185615a417c868929365b6219fc1c70c4a526c24f822199e20e6430380d30ad21a04b6c82f9183906c63058b9a82bb05740d88cd319a2333c66a844b172106c60ae81b104420cfc66d958f19fe532ca21433f844205740d884b109fa0fdc19f44fd844205746ad81b119c6531c24f80d32dd24baa110c15d036212c41108cde896331e463a8c6d18e20fdea65839907f23d8caa38750836305746ad80d30362332c66b8c6b198e333c24f862319a106c60ae81b119b631b46718cdf067f0fe486c829b172506c60ae81b084ef0fe41cc8f632a661d42110ccfb1a22127ca35894c8363356c00281b1044233d41cc88011a323f0468e422199f634446898d0f093e183c2b8946b04ed06c663c8c7518e231ec63b83f90732183c3a8415d8362165c0ae8cdf19c233943f484fd17250576675822107321fa4402815c84431fa4110815d032e33ec689924b099e034c416905929821f3428d8507293e532c20f96b283630cfc635415d9992336411087e90ba200140d8819707461ad4677839920c20fdc1cc8d011a36057471a43f7873212c20aec7f30f8e1fac3e6849f0a0e456428184bd07ee074c0ae87110fba149c91785450922476a258c80119e1088641b86170441109e01684b0867f31d419f8c6c8443332411087e918de109c66f8ce719c21a0424e80d30c2b0bdc89c45eb8ce257840488614884f00142e887e918de0e8c6778399215a034c21396d31a35109e069944719fa0674549433f87320cfc63d43438baa0cba110c2210686109c41b459799aa331c6678cd10c02167c2b4859597222a1c11881290601109ea8d8413003e00c42138cdb18da2e4c66f8a89015e08ec04f819d2669109e3f480d3084e33ec6808cfd2b1e497c3c44427902e546c209801f005e2e6c5488f4d027202bc39d43439992088492080d30e861fa4069834319ca165466f43438b2e174400287e90746034c24f842718f6349c68d8d1304a61a042b490ad22ee0d0cb6c4427893e1fa41fa80d319de0e6440988011a0e210ca6080690f62133c21345978ba21fa406985eb0b2e339466f8ce110561fc48ba82270e322e4c9fc82911625165e67a85d1000a0e8c6778399215a47348f18719228e165c63b819d100508861108617106f33545c88cd10c0a13f4667461781a61d0c3f48617102e3394417cb9319c213f606984fc902f1fa41cc8805add2530230bc61717351c86317949e8c2f337c63a868b1e9a2a4404f819d210e1a8c30b8720867f)) (q (ReplayFast.packedGroup 6 0x57438b844a8f7f048c180469f86c20dba225c44b19de0b7406986b30ece31ec17b8ba104620c1c00296db1a35112e67782dd01a620ac3f8844b0d3e45d468e444b866a057467782dd0f7e1f442d983390fa60d844af93fb08ce0f0c1b781ff04061f7440080dd0c621fa458e8b1f08962b62400c029003221c445a88f125fa08ec79a88e68fd30d841b793fb05ca174492883268fbb235c5be80dd297218c463c47d38b66034c41587f10d661d9c6018b65046215cc14f962b0722047ca7f47d181a620ac3f88a5f046245d454947bf8f7e596c69347bf99de034cb3487bf0d661d9c3e889ef02461a7c14f8c7c8fa3034c41587f10676266c118917513d51f26b4a86ca8f7f2a6419d89688f632a644b484e1151d1e6668a94631a09044608883d88f0f0084193474f85363faa08ec11d027e00ca3a1d6650ac1109609f851e883f07640a9420b8f5217da00bc20b02ca005c721841f084a39023a0c361010a169239dd5e9255a1cae29986cc8e530cec4f4471789ce492a388c23115b11be61188b9c8de347dc14746a585fe553a34fc231174516ee2dd85a11639188e54993f914bd003e007872a8c2f003c37c45fd801e1ca22f6c00f0de113fe00784fe862b003c18a400d801e00321a2c00f06890b4600782d084bf003c12f40f1801e03c20a2c00f0289179600793068bc7003cb8745df801e5aaa2e4c00f2d19169600795fe8b2f003cb014595801e5812293c00f213d148e007958a8a3f003cae44507801e502227ec00f233112ee0078f8c895f003c7be4199801e066206ec00f01b900ce00780328893003c90c433f899e4342190c39913bd0b76304860117410b2629690b682bb0b2416e815d1512337c63783210c122e4a190c68b291e2c4c67085a50ad208bc2c0833118362e4c0e3878119c5057616482dd0d16523c0ae8321067e112460e833116291126007929d1236112219fc2c905ba0cfc677868b291e2a2c6798b1519920e6411794b2867f057416482dd19de1a2ca478c6f04820eec2ce924b099e0cfc2b48a8b199204a4352433f9526334419f8b1c86433d2419086250d160ebc29684bb0d9a13f40f081a9095e163227ec52d2c6a56dc28a433f873204a4117852285bb057416482dd07760cfc6778cf728320de429343bb8c4a10340b188d1044619bc16f814685bb0b24637815d05ba337c66386070776073c4198ce728323c9c67043bb801e23ac296895f0a3e338460d848f090e15a417c95ff2d1a141c367867119c61834b1a819720fe2e4a16ec4fd05ba50645d78cef0a4e1f541dd8ba28a4f034c41488351e4e33c227ec00f059205742968f490a3e123c24395ff2d1a1b3c338862d2c6a1444982836e85bb0e8c164815d0c4a25440e382dd0a0e506427785270a02162c27e8cd70faa2e8c54c809f1f01162e9f586568a4f071c39f8d148a0f003c4a8852d26c6582c28f44fd89fa168467842dd801e036c06480d905b91406304904087771824069882925d643443f7823109690b2667a815d0a020eec2838c6f0d16034cb34832f0b3a33bc414882d0d664a343f787730e9e0b245ca8a8b00f233ca164c2c9172a149c1c885728a4f1034a8492868a0f3d2425d44e584620c021ddc50101a6149c1dd8ce519be331c66e86012a7e139428d924b099e45b2272c3bb19ca149c66e8cc72a7e337c300858b0a010eee2938501077633bc925832f099e16746648cf509ca1f8428d85068777165428085270d161a8c267832f0b3a332467a83bb19d9165628085271a26333c68287e908ee344c2c5d49f0c1a034c197859d2101149e280868b02ba14b490d895f0a4e27841998c1a8a4f0c5c2678cef19921a2c90d89e3065e167454581250d4a15a46784507a80633b2280ccf719ea33bc280941919b216cc30080d3204e197c2e490d28a03003c67785b30c020574280852d1e92413428f84830a0e5a34aff8819103619c433e86cf101220d485b85110c1a1a6c1fa959f1ad9147e29695fb285e1572283c00f209a11ac241864b2bfe4d92280ccef0a0233946638ce70a0e3374a0c84770b661804069902721021a0c30693fb1835141e2808ce719ca33bc2d9860102ba034c296831712be133ca8b8c1a8a030e8c28084910a0e335c69387d51a1611dc277941923ad141e2808cef01a6141c66a8253289a1fa4286c8290fde1f0ca2d4507a83216cc30080d3204e20a432e87ef02823322280c15d0a5a1404693895f0e8114060ae8317099e14b44af8cef0a021f5406994471a39140630085b309fb034c41490270fde13f218bc52d062d13f632e86830282306218bc717062e19c4a3644bb801e1a2c296941b209a0d94b46951b1d0a05aa1ddc3990c0243843f088192806551c0a4433f8a5a5284a1794a684c70e641dd865d0cbe4d848b1415d82ba0cfc13184b1001e071c44d836112be4fecaaa862d0ca20dbcadf909689633074198868b291e2c52224d6ab09e109de24f81270a1a5312131c33f04c6339c00788eb06760cd44f096ab1835098e0ae833f04c6506426784890aca080c210426381a6098c67d8d03172e182441488351e4e33f2131c50108920cfc28084fd093e140c13183350976071c1bc827684c7003c0698a5f11162a3c304823104c61e1cb5584b08a0723e428144bb81a62d9430494d104ee0e0441986250a36) (q (ReplayFast.packedGroup 6 0x23fe2f4953311fd250e6908d24927756a443a480989c6285a110c7ed101208847304935958e06746e949338902147a498c13d204d24be17286ca897b15fc33384bc924f047c493492d89ba36b2440c88119dd249e1c890de899b047c266491d98fe11dc6464919813e11d4215479188f21e4248ac4791a851de60238ce884c7134c13143fb87f61de2285c6730a151e2630087888e3b122421d403b80761c723d7c0471a2d045618d8114870312a4abf40e78d5e0e02052c0e70149068e35781a2862b0bf418a40b381ca02ca22ec3930f5d0b5e355845c80130b5c0044913a1ee5c42376c6ed2ba117e62fd8bb28aa7154c30085f918b9243e02894668ddb575437684dd177d24261c991591b41240626b8c3888bf20dc20a80d90276117a285c6790a1658d247cc397072a27ca47ac0d9107123ce67c84d71ae523c619d89b691df1abc3558c1091db380c2d08e0a91d74fb40f2819291cb07fc0c644db89b6134c27089b891b3080c0ca473788b2116c39b48d7832a042c0c948d5a9ea36aa341c6830d02316a469ce89052923365a98f311c7a41f2464c6af0d562c2a45bc335001a0ce4580473f8d021cfa26dc9bf09b630ea459cda30a3a36b2457c297052a57dc31a486783fa219a455cf7f136d22a64548b710bf62dd2454c5ff0c123172453c33515a9227e1cc96168e7f1a0c622437986f2168444f800d0e7d0de644f800d06f122862d29196913f16b42dc800d2db9103e337840e8a1714b428586cc912341d47248ecf07c23b7214ec4e90539223624781989117198c25c488385ee1cb2440c4d71ad121f600688778d2616e41ad452584a25672207c6750a5a1494207487386d25d0a437c677050921ae1b3862d2701125e06380db092d1c9e3938b2c90cf14bc2b0486382020512430c32710bb4b64a2885f090b72bbcaac8ae290a31abc64b480586be2012426c7dd0875212e32c87dd891a121406e472b8d1e0da4395474992e227e404f89a68b5f16e402341af8c1217ec5f8400d835e00342d7835d06be1912394cd4d002e28ba322c8fd0b3a1964329845b0fb916be00681af07f623f42ce86530cb20dbc481845b01fe07f406e82e52b390036006884b0c8a16b439444a38d5e128a2cac33b131900362d781af0b3a21342ca835d06be0fec32c88fd0b3a116c00680dd01fa54bc14a831f049e0634097823a8b2b16bc0d7859507f51d1e3a385ff0e9121362d781af0d2616741fd84ef0b2a19641ae946511fa167422d80dd037a03f418f82948b2b51942ce836f0b2a5b1c17281c48b2b23f42ce86590b2a0dba425c5a10b720cec4f54849909236aa22fd3c308be20da424d4f50d79211e0bc83268b7700c415445afa93606ba1fdc3fb0b760fec2d78b1a8447088c2f9404b831e064c025923a908b4adc1b7483d89d22a9241cd0df2cbe4f0a41bc4a72d6d20be5658bef013e3552411c0c5019214fa40fc0c52a95205e253867a90271ee401948118096132a402c14b064d200e40184c9098e0e7c27f48038952112427f83a1099920062a081e30a2d1f7624780dc8f9b121c06e47b9ad4e1322281c4a70a051ec60f480dc835f1a4c002410d821a06ba38bc95f08ce4fea335c2fd2bf1191619d8a2e8a0b0cec50b4503a9b2453a258c6032ab9128e3558cb4871b0cd461e4379866a30921adc7d319ed08ce1a8881f0a3a067411943458c1253da167c1db103a081a14ec20321a9083e675851d19d9072626791688357129cafe820309d206ac2b28517224a1034a37415da426509a049c2cf25d101e614d81c880d70b74b348d12808f057403580470d1624e4a47871700f2071c94e836112be4fec44d95551f5618b4328836f03ba494c25d84a70b1a145c049848108760e8428f805f295d024e322953480f301ac258804799ee01ac28180470c120de40e394ba808f140c035815d01a60d14023820f038e257c28d829d06b620b44158843101e20a43b9874d0fce20cc9468093071a01e443885df0d2a4a9c79389ea80f301e467f438d916a2e742ef86951e4d024e46b85df01250d6e6398b991a0e34242b485a104621e042c0429d80d6071c54a8a5f1526222c3dc85a10d02177c3d89222841f011c281815d041e0cd414e434b87ea0e3214ec0d3183e2d9425382f708c615a4612409398e62734270835a808f140c03580d30fba1f4c0e3895f27f6146c3068801033a20b441583810f9a1dcc3f886670cd614141a58093008e41fc68c82312aed011e33388b3173e2e7414e95830b4238d425180470b01200603593fb0c1a071c0698a5f128a2a523eec50300d6083c0e38c7918ee1684a5c8b7c868b01ac3e988ef06891f4e19a8c1c868b257c1a293fa8a07140c03547d18e820dba392c4f721e516be2d78d0e88970a6ca794313828e0c4c364406b82ba112c49c89e3066601ac0ae844b1272344c54b89ed18520b74091889b0b3a31ec5d08231060215a468d406b8fa2057422589390d6a59a43e987dd0e4a4a741b0895f099e555428d80d30d661d9c1b781eb24a63b040358c731732048c3f4c231053d1c9649c89b51842300c09181ef01a61acc39281bb032e210c3f381a3183e4f0c925851b099e4a9a3eec0d3151e29bc94e836112be133c28d941d26ed1f4eb34815d089624e40698a9113d2308c68281ef253a257c26795748fa3) (ReplayFast.packedGroup 6 0x5b0a3dec7e110321ef268fd481263d08b62b585b7045a51ca68dc5491b911e761cc879c876f350c6f083b71bc9346662586891b81345e5eb809f1a7d3456304860b1a75344e5e684e113412ff60ce9094970b1ab43578b84945728ac5db860317f9308e2da894497bf308c5ef49ed89e24a724b4cebd13da25a24eac6ad0d5e2752688d4150bf65092687c62512a21f7432b48738d1e21ca685d5611051179e955827a89bf137c2f34d09ac1a18da250c4a1008d245623a89149a0b5adc20a953501b25862680c6851b692fc63d783ef15951f565f887d495a32b445c94cff849e09445b2477d8b461df267ec6750aea4d3a67dc68f06564dbc366492f9e723ecc00048f78b0a23dc2b48e0684f7096c13d892e8527524c9a280ad015e0a4c063801d04b532fe35786ab197d33ae5fc944317d933a6a38856099c7489c11e86ca99bb076c3664743835a075c0f1874299b717c42f985750825335e0d681e103c61b32515c60b0c0a357a4efca2b13bd33563698fd699a71cac2934ccf98ea02a25e9c5fb0c122f4a666c51b2c51332e7ae88b8998f05142f843d587aa06c2639c2890ca51ea681c8c7282d31ea40b480328c43188406e43678d1e0d9c9aa4c878d521abc3318c8713fe325a65ac693283132c63408db4994f159c1704c998ad2166a646c46705752fce300860917e531ee58d880e971b18245bb4b89971218043048b8c97132e243028cb697bf37943028bde984f1ab43578c988627189418942c98a5a0b243eb94ac9633309c58c4c798c0e18245d64c77a24a5ae263ad5cd0e0131ce6aa860b17dd2e5e35486ad1bbd1e663cc84e3172d31c61e0866d215128b628d860d0f1d27fe1cc9459028117de4ff8a1104c628b21dec3bd0bed31b606d825a82b302740ac8e3a952f417c73983d120d123d654b8bfd0c022fb22a3c8f50a8d31ae3058a9c98cb0f043828ba780622e9a4f0c4eb21050c864f0832113d1317694d8296984718243008be296fb31746118b7c9473398471a8a3898bb46c476283db236d30eeae793ec984f239c30089a6984b0f942af4c2387ce0f3476343a58cb60e922f2c43b08721ffc07e85e4983f18043048a6a97ef0e6466448f597ee58e447a940a983735fc662495d9b2a257464a47318e6250fc6c547fd8ffa50b225ac82b21a24bac3f884b496b715d40b4c16916b5300e06380c90c752e9e2ba8b92953f508c6bd8dba8e63366c6c88d968e5f1aa495c43d58c92135c28043d387aa538c54f91db07a647321eac3d50e5d140660d86070c122e9a0d8c5010362333a1eac73123ae0f548e44a9f87be0f348f64065953e01925f8cbf11806361a60dcbc10c1634ba608c8290fde49848aa93d285c317d417085ee98070e4c1cb8d5297e30e541cb8d3493cf35244f345a781025442179c5a705e52ece30490ec9263008c4984a479d620514523454d8a9a180c3038a32973f38ec0b2809c973b449441b4b9b954626fa382c3c90e0a0f0406d8222972f28d4a318a249727575c2f74411805e10425bececd07a246fa5bad4cd21a523b635686af195116ce35686af194d004ea9280128b4f23b42d385b31bf1211e423829496cb0aa4001441188225baa423c289108e0dba158c68505612d6e20585f496a7466c2894b239b0a223c6e94b218d5e32ea58dd6d116362fac3058d509637181c3048bb4916722cc6e14b1991ce26b2589c00317d12a5e30286091c012a569088a8da14a3732473c6050c1228ca436c09b012a21b400b88e6902b401440a4795872a0e5c5d3446994be1e521f8c46901b90fb61e8911287d72a5454643e588b212521f0c3ed07c20fc41f283eb1da525ae4b58a9707a20f8c8de496ba36a3b141eb91b089b325ac26c84e3154d2c2e0cc865687df23ec44483d11e7200041f781b51f611136733900707a2403a221c44d08863b724f6c3e307ae464a463c8c71cb10fbe7e483d11f950fb61f083ed07ce0f7c77943ed9db20fb48ed43e9ab662f1c26c89ae87c30fbc1f483e107c63bda1f4ceef07d248124f3cd2719ae11dc68549df93da277c23b89e695df0fd448f4a979d8e0f2c765420bacca082a515ca97145611d44fb45f7878217da568d5e308252a7e1888a4b9cd2292c54f47959d061e540b08a9fa0a639aa4a1ca8706dd22464488942952f11cc23c89fc8417125422d85e5019e082a2fbd1e70bed2a5654a8ea907ce450254ac3ed07be3a8a001c0030be12a4e76b915d1dc10b8617082a8948f17c42f9809b0f510fbe8ee91d707de3b524dbc9b712f9016602c83a8936f2b945748a47136e2b72547c2050a4d2a36755914307c6455a379d12b07a244b21c7d1e7071d019603286f295131cfc8134a87818e2a1a40ed3370ffe207424c4a8781ae081a136c27f04f209b48754a7d9d2a3a641e58e928de729f4754420f841e33ac3798d0c875b0eb471b4a7d9d460f2c752406580ca0f8c1eb913c80cb01948a54a6f807200dc00049699d6e0f2c75c48919a3e25a2250c8910941297e0b28a4b1cd11e563ca8e6894970f8c1e89066941f05bc0b29660940711642af495392a636ba4f2c66d23ce527a4f1c5a9145d26de092898c936b168c4c6c39728fa3c7a4b4d4411a51259e50e8db103de2ad24aec29b178d256e2398d5e92a736946e5494da4de51224a2c82b0fe20e5c2bf866725d5)))) (q (q (ReplayFast.packedGroup 6 0x1c5c1928463067621ec384c36701b9118e19d895f0a5a27541b083250e2e1cac006870906ce0374812887f10ca21a405c856905ee118a384cb1b0e111c5651d830313591c2641487ef0e2a1c244ce89fb2c4e27f238aca0d133e589c504470987321e742b989a88dab08c493142ab86720cec4c341fb822e16e4435872b038e0d8415593fb12be1a4c0fd836f03aa155c5478421199516e608b800d0b7238a419d8a3713d22024a1345b99c520cec50f86a9284e35eca3c823124c251cc1ca856913d50c8647c832086cf0d8434793fb0c6209441b387868b6720f4afe84e9090e31dc2a1437b98d629a20fdc36112be1cac38b886b06de08142ab902501720dea08bc11703f61d122b1c4d70fa5138e33f86bd069a240a149c661190d045e08b897f03f61a4c2e9829309d2348c19c8335114e2bd457f8a4907cb08c404f8f5e862f198c4ff4293822e07ec34985d306720cd456a8af715ea2c0457f82311c461e7208bc1fb0d26045c1498317107a57f422c85d10b5a125218bc31729d50e16879913f07b20e441c2810e862f133c3e9837b09c61c246bd84a71432284c1ca87148527045c0fd86930ba20a4c18b883d2bfa16b41f243178d26174458d873f0676409c70d83351155094e34983350da9045e08b84cf03f61a4c2e887d30746138c26b81b50b5a094c10183d30cda158a129c203099e30920dac3351371045e0fd86930ba20a4c2dc876104061cfc0da8317022e57ea0dac1fb0fa62c6c12987430369094ea25902710661ab435785b31246322a0dac3a328c2094c7c190db222242b40da823114d5045e0fd87610d2617442d685552cca125422d845505b2045a129c25328c1045e0fd85b916361ccc08b476183f61a4c2e881350ec2447c182901c8ec31a4c27a472f803a493a2dccb1b284e1f4ca8f869b106616e439787ab11161de46c4472f9a6e248c6aa45b9866a352a2d6c081052d157607e849489b300c4017801f0a0d07ee0fd869306b616e42d696dc839321040e4942683f71d840fd8085151e38f41b741fb8ec207ec26c8903107a57f4042888c89b307ec70a8761139653ac4f99427099e357c1bd893b28f2129c6ef81fd040a4f940a2855d244e194400341fbaa3e1d8430684d912060d34173836b03d207ec26788271c81136634989cb29d61aa44f9877b099e1cbc28d84d90ab92a2e13081f48ef727cca1347618ef61d84367836f0ab2195a3bdc77b0406240c1a68a8b099e157c28d81e91792387c6ef4bc98d260d6c26b83d510822f2464b8d890462390e3578c1095172a2c720c33518992a2ea138d1513e70cd469a44d986b611ac26c477b93961aa4a7586930cae11ac1ad8e4128f235ec3bd8a8a89b3135c271869307d2136447c88db13e539064e58e3f9c52509a71ec62b0d8e02143a0859721450dee26487b906f6131a3b0c7010cae121c3a04411894e1042012c4a900491ca621a8728823b0e0408e40a58d5a1d8201bc037014938ce1b094548eb349ac3ac4111822243ca714c33b140538960eb93c29c4307fc1b74e1f894e195c6fa8555173a13226fad3c3027620e25acca630c124122594cb4b16b205245944d4d9bc237d40a48d4c9c330bd417b8af09c0b0e64a594547894e117c2a38e049c2b1c0c9f581d5226602b486f8e06964f184c3a9426397ce2ee41318bc88ef30e641ca877895b72b6c5934c9385fe4b6a5d9d3eb0cb1280eb868bb32065222e26b8393111525be50185649117222c419869b0cb654c2445c7c1111521be35786ab1925042625f9159024e04244b746d18bde024436845eb8bd617ba3c6c67510dd0aae3c682ab005a5472709c1fd2779244e25389129c2336cc26e8cf89c17129c6b68816837b080c2b2855f08b2125407e81bd2ca60a3a255c14f0956132a704c1d9064d381eaca85609c0b117c86f4df7864e0bec12a4ddf8aca121c62b4dd98a8257c423386569ba713a4afe883d2d724e9a6d2c4f72d71368e0e2828e9b3b0d849fd89432d29350e9578d4286cf19bc33b836106ce1f226cbcee9050936461018d8b851e594c0c641c5838a0dba489c91316a535fe0f393c281e703cc1d84a8b92da138c5454d7b93ea138c6644991867226426bbc36f064e080c0fe814e9a97509c6344c0b8d5a1abc6054af386720cd457e84dd15e530ee1018c3a98af157c1b781e90a852a3e0fe8a8e8e37195c2b2871b185308140a24ab9907a5994afe8459092a03f410184e927d91b7e3578b0e822f1b7c19a9027022e197c616947714e11b7e356865b0cc61aac6bb86df1571045e813882b2ace197432f867d022e203491683f90a36525a554cc5709ba30a222fc11308bd24661b686ce8f571f043d5880f284e198c06984b917922aa448c8d369a1b11e468684751a95272e34989ca9adb413c5a94d5f88b6119c2ae47098e1233d26adcd5b051e49ac2644d5b8e1a0a3a6a9d3690b253546aca94a6832306540c881d902a9353e20688d10576300c6a4c45b0ca9222e445880e9a87574c8114d358c0e18245b34adb8c0e182456d4b2795ca182c5934d159a2a2f3a694c02f005a2e4c2f881c3211a0aa2119cdcd156a328c1198c4a8c9f109c955454b8a96193a1b4c68f01ae0da43e44d25818a5432691c1d527d61592690c45b08b21b3a575cadb15d60524571462f8c6218bc06e47e185f2) (q (ReplayFast.packedGroup 6 0xc0c59442c7a7f6189446488290fde0b1a0fdc11701560de44f98339066a2b541188af325b904de08b8693026e16ac2e98b1b06720b1c3f8882b0d5252c4711414995e6509a09bc11701561a4c0a4800d06722b6c2d9813709ba07ea163cadf06062cf2155cb3106062b720fdc5d715b229345888bb307c904de09b8b4d03931fc4a0041498156045c4f9814915e616ca0dec0d705be331a0a4c5a1116d04de5a4915506722d2a08bc0ab0292045c0e481bd026e07ec15586af19390aae58d93fb0c1a1c5c4af8361001a20a440787fb10323534340860d1b460dbc11f82510e320e0c0ff859b01e2599a0fdc5df008e13744a34137a7f6183400681fb16360aac16386af0cb632dc64181370d350b1e813880f0d0220646a642ab876e1abc65641fb92be146c1b081c70bbe0dbc5d784a3128e07ac9bb41bd829202ac08b81bd055650aa0dec1490d0606f418b8b1b058d06f60e48149015606f434181fb058f409c3578335181d07ee358869b058e20ca0e4c0ab02921a4c3cc811703f6257c28d80ab02920ffc91081c9067628cc1c589d887ff045c4af851b06c202ac0a481c706de2ebc25181eb26ee48820fdc14929d5072619d89f88293045c2d781c9022e0aac1ff8b1b015605245d68d4508ee32020a4c0ab03920ffc0a484b71636133c26b8be114ce2e1c5f186810d5e0bdc2a481fb2da612748578bbe89af045c9fd860d12be146c1b081c9099e02ac11886971f5e135c357947324c2199c2b4839107322afc6be913f01ce374226bc7f9195e15a42cd823f1b4512de58d80ab297e08c419a8c53096e30320a4c3ff1636072426781170156135c34793fb0c1a16fc26984e1029227ec4ce89cf08ef15a41c2c2310b7105262e584770292420440c86af13aa1fb41c289d08b971c54b1089da8b7f02ac1ff8b1b0eaa08c419d8a27096e275a2dcc6af28e5135e58d94fb09c25484266c231066a26cc4e184b78d5e52da1ffc1c9022e02ac25b804709ba135c1ff85df1176225448388df1e6a24fc438891687ff072408b804709ba02aca548bcd29be0e541ff44b7839202aca8742ab89ba011a131c33511e1072608b85af022e072458d92dd0462098c5da8bb1289e20cc0e78b7e84c70aac02341c9896e072408b80470556098c1b0895f0bbe0dbc28d88a51219098e02382ab13e6098a155c607055512de05584b7099a2eb4b358d46899b12dc0558c7907722f8c5f086fd170d12de0e48117015612dc48385df29bd12de02380ab072a13342ef84b6899b025445d88950b961cca25bc395295252fc1ffc231013e15cc482846b25be0cd462a87811819098ea4892dc8393045c05581c91636098c1ff895f0a3612dc96e8231067626b44cc838b8d5e0e2a0e4c11703920ffc1b0895f038e0dbc28d8baf03d64ddc32d849a87ff38a41ff44b7a5ba0cec118899c87ff4b7411895788393045c0558c7929f64fec0e3860d008e0ffc1ca81c887ff0ffc19d89a51452275c3c08a3887ff2b0454083ff14cd098e96e82310ea9045e131800d0e8a098c00680ab022e06f4a754263822e36f413181171a75098e055811704c636ac26e8cee84c7045ca13860b179d045e1318699022d06c61188e16822f045c3d480ab04c606c426e80d3172a08c460841b18f522f9c1188e431965045e1318117096e13743548b91036208c4a39856919a112de08b80ab1a71045e13184b709ba045c5ca44b781561aa408b8be106e22e6208bc6a90c0e20ac3f886b30ece098c2678117046215cca3983910cd2133418343a589ba1f4a131c87d04c61ea41d28bb9077308c496e43a584c61ea496e8231174a0aae1dc83950749098e4a488330d52509ca6882aa83930cec4fb4117822e07241318317801a16fa131c1c901561a4c54f81c9022e2c6ca138acb1b1204a449841c990fa07220fdc5690f3a04a418b41c9839202ac65a41c98156045c58d81fa822f02ac349811704c62a7c0de81c90d262a7c0d887a90a02252441987c106f6585c1eac3931a750b1e19a8c33058e2dc2131c0ab022e1a4c1318d2b0d5202ac0de95dd0d260f5437686b3105608c43b387f124c2455414f84b70dee136e1ca8ce084c702ac08b81bd03f602ac08b81bd0c0e356434d88330f82182430381b10a0229843ca961683f7509c96e823104c506f62ce85ad2a21045e08b800d01561a4ca9381bd067628dc5019426837b045c00680ab067638fc2fb4117822e1a4c19a833b1eed045e05589cb022e0cd426d9426822f27cca7540ab822e07ec0c981fb040602ac41e95fd09d2116462b84e9173a224a055c0ab067206f459d45b3a84e52c496e41bd8156045c19c800d03ea06f452d8b0f296223cc4418b34837b2b6c35494f715bd02ae0fd81170156064e1b08902815707ec0558b1b022e00340c981bd11020726a138d550f5e222c6c441bd822e07ec0558193001a072426781bc83932c6c0e494270cba196c23ed47308c708c45ec41c9963616e20c9c203107a57f427484590aba064c23e814b173a150a055c1fb0406045c006946512060d341b0835d0b6602ac23188810e8607246de47438f5222f4413860d0cae1c043e6446388c60e8c0e48d410ef22adc5ec87338462027c7aa40aba26602ac6c845b9a04e4b743308305190d118e30482ab8c0e2ea20fdc2ab03f6045c2dc83610e56) (ReplayFast.packedGroup 6 0x14bc481835d0a462484055837911b116460d783b9099b0034a1385f687730d8431c42c9801a0ee20d5c203107a57f4274845903561a7c0ddc20318ad06be0d781bb059213320ddc1af0b2218240dd4591835e08dc055800d099a133c34b880305f616442f58e110d520ce456f82310b36047c1d245eb8e2e257c439853a8b7f08c41d24591835e08dc05584cd099e200c00684a7227e0e442c885eb0b7e38422f5c2fb0d1e4aac71944cd835e17ac0ddc33915bd06be34984cd0c1206bc37681ba83f7181c3048501175607ec53045cb8c12180460f8bdb03f62f122d7c6070c1214045c887950b5d15261cb85ae83771334304800d037619a42a48bd88377133430386090376138ca328dd9175203545e941bb8d1e177c9fd836117d218c471082d0835f13343048715099a00340d78669037615263048bcd0a5319fcaac83ff87fe213a271c6090c022f520ddc60917b106be00684cd094e182c271894910661fb430485fb28ca06ec2538b53035204ec86f83912c9e160c2b48bf3035e376485b41bb94ca129c113830501565194006894910661dd438f8b53032e06ec0f5836f069a1524b128b8a89c7182430085fb20722fec2718bfe899b14a42668cb48a530034a138683001a172c2ef93fb06c21c5c4af853706de07fc31783830a52368a266c4cd0cb61bf438ad57d17991bf635484cf001a1a6611892612ae20e9232dc65b0cd2384232dc60b1c211336266865b0d0717dc334c3610e2e257c32ed25306dd187e0c3818107020c9c05c8251049e04fc30f926501b9196e2fb860b8d1e0d8428180ab090210946d1824f100517de5ec85eb801a16e22f0c4070445172e2dc8bd88b7f1aa4b6945b98c120ee22d7c7ed0f8212e425f8667110d168698b86548b37409cab992608b2b0ce42ca442586de061c0c080b9084a0caa2c8c92d19e1158e3e394c28aa70e5c3964529844e4b721c6c539071a4482270c33b132108e60148019047113360069426873f035c06c863c871f0e7c93c840b071d12de31292df028e1b240f487dc8047409c96e83050045090e01682fb049e090a24dc23b042a1bd2224cc8d0bdd0e9641494ef28e50e364a9917511650c5e22487b685930ce4393426386ca0d8c2d285e30cde5872039c877066a01ca0aec40d2d7101ce039921302ba526496e415d8c122daa0a4c40d1b4901ce0398c4729722daa039c15d00e6052413184cf09c2021425b827d062e57f441e851b08b2122c1648c0b14f6305c5bd8c4f01ce08c43339472862f01cc13184cf010a12dc13e833b099a265a164c5a51205098e0ae8c0b0292098c13e8a8884c701cc2518e40836b13a441e946f2d7105760a4815d00e614a40a4815d188e17ec4778a8882bb01cc1648c4c82930cd40da815d036a18240a483a516dd052630481b5029209f44a48831243a2db45b7851d2d525254941422188d6195a0dac335044201cc13184cf040643541c68553062e06d21c6c33500e606d411084cf010a12dc13e8263062f0c5cafe4263867626ea110c33504c608842a9942684c701cc042867f0d52094c13e9026836b098c1c6833500e6098c24d833b099e122455285630369098e13183351152509a110c073129220cc24486570c1a209c110834d120627121c6c6930719098e0a485910d26098c1c6894884c720ec3f388330f9e1f0435494d1066a098a2c8c08500e6094c19a849b89c2126a269c2f7046204a4183449b929220cc0a4833504fa126a129c4890cae1c6c3068117099e5454413414984a60cd40a484d30b22166c26796b9227e1f4c55483f5072213744678c548b37052413e94268b23052413e859089a7052413e8073081a134c2c8c693187a509a129c335029201cc13e8253284e14a6267833b09c25ae4a37883d1375094e0a4827d04a601ca270c9010fa5094e2069427099e5ae41298203062e157a13ec60117190526039827d12fe1384210833511520522210c48926a6080c552860d0ac2133c90f427d866a138421087d3115219fc354882b204e1fc426e8c5504fa38da210c0730d6a1a4c244935310ce183463a8655080a040c8cb890306de14a42108949106608844e24529894e1a44281828f1ab614a2270c33509c115264138a2d109d134eb5c84d3099e51fa270c0730d6a138433f86a90d261524304882b204e1fc42698c3c8a9301cc35a84e10fa619fc3548b7316c62dbc2b482f709ba25244198825093a138e85b90d703c63762270c08509124d4c43381170c52252a26bc1291559134e253840d04925bac1c8802d194e15fa033c4f700cd12de244871a8947122496f449b901e3ebc1188b8488ef1224061c40d01850ffeb36849a84c729745b78b6916da134c2f092f9036643f208bc1fd185101ce19a811700e602ac6188227186a1a042b48c1913e6539a08bc11700e6168419a8c34826f1e0471b411780e602ac1138263066a30d44f98c050d0215a48aa83010fd6047c09b811680e70cd430380ab044e1f4c1ca80730fe2181c9ff8c0880af015c81f8130876f4c24b1743ad8c1a0eb21bcc8d727bd0c5e28d84e2860719d42f542c78d522c820fdc1290b22252209bd613093a580208bca71025230b2055c339022e2cec08b80ab0d2604dc1bc81fb27f6183419c8adb058e174c18186af1c4608c456b43039052203c3f7881915d6))) (q (ReplayFast.packedGroup 6 0x38aa0e2c4910746071435480d31c5635846f841c5905620a43f887c31b7e38d416585a3099e0712165c59d26660012135c397072a34b2125c7d5283214a48eb41c5a8b633920d8d10b221a0f5c53e4171ada625146c683b51af904be069882b0fe212d42c2856919c104b637b839909b500260d5800880d300141ec4009804601a400494650bbe05c409684e106ba09446d181c5108d04b6a3285df025e04b438785ed02d2587412781b10102071427e8a46836305a412786ff023e06c4122c60917ad05c6a32813b0bbe1c3c1d98370807b00f49c9400980d204bc011815704ba0c2419e876925ca1dac3d281710012091434793fb06c21c5c4af838306520da4499853a848b1c3c31982ef083a047c387825d061200142e8826b09f631c48fc847b2402102427f8209049e459412282cb235d05c6034812d025e008c004817116b605a428f824a82e31c3c08f847704d50026034870f0046055c12e8309067a1da43bf81710d6a0d844af93bf0011092e1278e328013124429480050ba2470c85e92bf039a00248c5871922b505c6034812f015e1c3c011817083630a3c266829482e323d400281b101e101a6011806902e2092c081d4650bbe040c0d684e106ba094424d44e18fba574c212449ba8ca31641b784c903fe187a212c7dd01ba50dc32a4103a8ca376425390df076642a409f81a9080a10b40168657047657348cb81031b45092e2ef824a8703129c86f88390766593cb1c821a82e3008c38780691a2205c41c09537000a174431982ef09c2437c1c883d882e301a40b8868f27f60d8438b895f07060ca462c940b100a413c28b853a82e3008c387854880d3008c034817086473ee49248fa480d351940e3824b00d202040a286570ca61f74145871306ba368a034d465038e376406a81ad084a01a40ff836d0aca05142648c7318b101a6a3281c71bb203540d684250e1e0dbc0c6855f0646014c152849b093a0fd45468bd70c1201a46d3456583fe0db430f455fa8ca0dbc1ae87dd10c6195a212d465051e362c12781ff06da187c401424ba8ca1c3c6ec883906e105c60b8824b07030d8438b895f0cba0d843478381084a43ca125c70f004605c41c0815704ba0c2419e876f0dce1da497280050ba20f142108539151a407c18291210abe3bec03f9303038a126c8d591612dc20b2c44e824a8abf490c8d54421894e42dc206881f248e19520b8c70f0046055c12e8309067a1da497984910a5210849fd8361008e05c42e89019238634fc996839520e2476c0a583b70b5a18ba210c491004614a421080050ba22a3429c92068843008c1bc8420871f12a41c745498c66124400285d105de482c294c9e71bde256c69343719b822e5c69f837119ed138629c8a94899b089c2ce83a480c342dc468806121ae207c0f1861684d72e5c47a8005074a089c1358bd688ef17b46a74247848e33aa21fc68f062506c635480d303622b4c6f98c011ac63834113877c81e30f64078882b0fe20f648aa8231176e0e545d14421a1be0e441db8703036220ac1ec87f11b82168c2b48dfb174506c63548ad3180206c46b143d9868a5b4c5fa43b3894e2d4a1bccb1b29461922164cca92be63772152c13f229d09ae29c8a8d0ba208c48904253a16e10342244247997e0d120ddc479016103c668e83951aad008e01180f1067621d2078c0f100460064014823b01563d1c065809b0326374a078c0230132025c00680f10bf6180430488bd1176230445f895104d622d446284dd0a5106be35485be81e303c40118019005208ec7a380aa81e3008c006887111ba03c42678699117103c643880cf0196003429d895f284e24f2011c1af01e218241bc80f10c1217ec01181af001a039ca80833b14062c6412989aa81e303c40dd81af054903c60d7800d0376133c0788247099e0de46138698848f008c11b80ab035e0ee489f96b902ba26541c883f5131e10fc2ca40f1867606bc01180e70376133c0788cab001a1a644d040f1894e44fc87981112d721ee41ec802d047602ac2168565040a03c41288d5a837700340dd85b3035e0de4118802327f60d84b1584e1151e0dba0ddc00d284e06bc01180e705925402073d3fb06c21c5c395832519a61c22011c1af004617ec3048d1301ce540419d8b19038e26aa073c00d129220cc0d780230c1217ec19d8a031356266c0738549133d039e4cc89a5001a252441d87e712c6039c4d1851d048e59b487e40e78d260522011c1af01ce281407381af001a008a09ec3b306dd008e19d85b9133e298c09e802281cf06bc006842101ce344c267833b13aa1a62073c1bb0842257c28d81af001a0cec4ea85b9204e258c4d189990cbe039a210c1af0d2606ec347836112be14dc39291c106560bf427b83d886f30ce419d897c837706ec0d7950e83770034a1381af001a06ea0fdc251051d06ee19d85b9136106d6274815d036906be0d781ab0376182482e81bb035e064c0d5800d06f210840fd852f0b9510863048601032640e42978bfe86f306ec0d78193035600341bc89491066138c21085ae86f3182430085fb20722fec5ff848108ed06ee0d78379099a133c0c982030abe2a9422c81ba899b06bc0c984cc8b23080c006890328ca0d341ae85232566213a297c2030912529caca8b0b12050de60d781ab04061644267855f154a) (q (ReplayFast.packedGroup 6 0x1a629c84912c9e04cc0a78f9513be555c87290bb202e46ec778406786d2382a031d4a300c609441b7926f0b36172a031d4a30aca0c9c18385ea806f297c5494013806e0024011801300c601a434783610e2e257c435836f03ba12bc10384bb0876548c84b83a1062a1424033928b102d01a6034835d06be1382034c69509ee0dbc543926f01761384156863d0222075c54690bf231a471490783411835018e2ca86690b2a0dc2009c0370012008c009868f06c20d9a009cd11197e0bbc40788530026129c39296b707ea426c6e2401385de004c6e640378012008c269814904ba0c24031835f00d2071c9de81dd03b2075c05c83272bce093c38c82e1151a13dc34a84c70992463485f91c5235210bc918962f24d60b4c95f8f91223a480c77a877f006d01a6031835f029223b4034868f12be2d6c47a851b03ce02e4195851f074204fc3dc8051023e133c21d846b105245b494680b280d32a3429c806881672f94118870a80d300142e884f70d2a4832031c14904ba01a40e38c6500c60d741b685b910462a3427b869512ce439a031c1c70c7e06b41b78a8724de081c25d80ff0a7e4a54a919453151a13dc34a91ef231a42fc8e291a924063e440318441039a02ca034c14911da01a41a6836111ea203c4298a8d06fe3732034c1490b0a0524476806911ea23b454682f280d323d41c8806889a7002401185a10b660d7c26993bd03b202e419395e7049e1c645c984d915a117ae06c80d70b9718ec1118413006215d45b245b981ba0514a1a82228b67008c2d0858506e10dfea929296801f3d3c111841306fe00c400f8113001d161638b890a85e70bcc67f8c59064e470426542f3901e214c41487ef0cea159caf391c109960e441ec858505e656646c995a68b5f02ec71245ad8a6e257a2d0c0090b29167e0918a3c8b370c1c2bd83268b2b13dc63b457babce33fa2b2d5c52a3914ae0538100880b0c9420280dd04a20dbc1938c591aee3ba4016801b0a2602a411d85590de210ea202c52b080a0b621b4c6752c2a57b45a943678f920da41b340eb9dfa448c83c90c1235a03ac3ec42b191660ac44a9446f88be0e02041c4a7060e13dc08887b9103e02ec9738082816f129c86b8537209e02da236c1a9029e11b4b578563041a25a44b58a4b14be0b340e88a7d1c764af41d8846f1d69158e0768479141e11d471d8bac83f74b9c0fd44838192101c24186548a93053c2a1904d0a920372097c12f0185157e00285d12039148e273929c81eb122432b811706de529c2918199094e103486b96b72a4657b407a8f948a470dbc9de835d0a46158470385a08a930d74a55452fa94619d467f840889cb15a4272450d80ee0caa269c5d1000a13dc34a84910a524812204c68d0cea19e4b5d4307abda35fc1d941718af64342097c555216d002600488fd0136025401380190052025c011812f2c1e080c47188992d1208ec46181b905ee182408f8139106e0c0418395fd1282199c3ae851b033a5502097c009019e030404d8095005600640b894a30d1a084424c83a9086a04ba0b8c009004624da004c1712c1e002401181930a1a240ca32835d0c8a35c426984890a5e102427044d38faa0de46e08e350fe61fd43e38767156a04a4269450d801205c40c9960f004623d400284bd897a35c20b5c52b290a05aa09bc231026d13f65d185a317e912f625e839719ed134e9939482897b1bfc9308829060a1fbc3e184bc88ef18242a4440996b6030a1c2c8f51b1e36645e38c950ad2167c1c243998ad20c0216ec6b30ece09d41cb85a307b109d663e8ba309a62a620b8c023001205c4a5185df1ae2506437f863f061209742af82dd0c1209d216eccf70b462512165c601184509ae354885082e3008c004817104d6226c2ce82dd1b5e33b41cb82ca85bb0b74194c60108ee0e5c06988290fde13f467842dd9b7e15a416e8397081218245ea426b89de50642e880051c62001447a894519ed05c66b8889b253a1674267817127f6257c306851b1ace011c2ce8d6f0c0211e42a788210c95071635783b482e3359c6b5856902e2180466c8d7308f213320b8cbc51b36182411886a928e504be0b8812f07320e5c664412f82e2008c125929d099e226c2ce868d06f204bc02381c51c6a1fcc3e384b92c2e198c55983b5155907160238dad11fe36fa097c02304964a74267889b0b3a0de40978e350fe61f1c25c86630a1904be6d6802306f204bc0e2417182e209ac66c41718046092c94e84cf1136167434683790652158c71a87f1008e12441d1817127fe38ac48e8ca08ac734c46c68d7d1922073c3de43298046092c44d859d06f212441d18563038a0ca4b69456389220e8c5e18d8d06520d12125c491074613bc125455f9bd634745fa95a7072e1344304849a85bb034c5d082dd0a9308c4a3944fda99e45d226dc05320a113363548613210111de3008477288e210c41487c70fde133433393f50b6a33c2266d4c319e11026b69840901a50b2e26686011b5a1e24b6987f30d52198c3e384b9099e492c6d9412f8c0211dca2384db059616d426786f9025d136e300847710521f0c41587f1288e49849fa86f90cce530a266c59f0b6a341a25ad3290f11126e25a86610cc64d842c244778cc2198c06994c30b6a1eea204c4d10a1a38d433185630fe50ca635480d31a1a) (ReplayFast.packedGroup 6 0x554454c412d880a151a077c013004600240078e1300220d742dc8205091e158428d87010c1a19141a694a301ce01e414f815b0eba549490e86be80f3528c99340119c260c941b781450b72195c12884890ab20c9c62c80111dd2053c2898d28802704b4004800f01ce008c47a81fb2a6e20b44038013039603bc0918ad3150a2b3c03c8a6c83f704b40118009001e039c0e580ef0b1e047c47a86ff03f60e441ec94470b3e505a0fdc4cb0ce219d433c8cff2d75072e004800f025a039c011800511ea1bfc99383a482b733141cc8e0c825b003c94e84e71136167400480e7004604b42e381df16b21aa4b6d412da53a139c267889b0b3a039c0968be91982072c4a2815b297233ca0e5cbe90b7e2eea096d29d09ce133c44d859d01ce04b40978379052625145fb90d082b725145ca412d81ce4a74273826b113616740978379025a08c45dd412f81ce14bc709868d04864a742738b5b090604bc2a18549209a006c06e823b03f5004e51f8a4513ba290403c89ae801f003c00480230396528c2c7813500260ac40ad42cd992a1fa45e342b1a946163c09a952709f20ac434793fb06c21c5c4af8ce310d6011c306836f03ba3fb43ee84bb12ba196421b86d9072e16741fa875117f10ac6a51858f056216743298659073e573429287dc8563191c65f83a52b4e0b746b841cb801e008c00489ed0395056ea9384f902b504b693094730ad204b2152d0d7216e3ba40f1904f0655092e22688c68397163c09a952709f2157a0b2c0c9080e352411141618dde179201bc00319fe441c1474013801e00244f684f32a4e008c09a858f0026259c7e84017881a42dc28a86710cf257b43eb832a8027002400789ed2a4e13cc09a80230b1e004c00b81c7017600dc0adc7d506e900de85b80d506da076405c4017801249bc54381eb001e27b4a9384f3026a008c2c78e1d0026005c347895f0b5a090c28d84bb0552372436c8ec117c9005e004926f150e003c4f68023002602ec125863b0f1d004e0078009004627b42799527026a163c70e80130a72071c47a8b750709004e4af8a8d2035003e009868d001e005c1b0835f02ca00da034d48922e900de01b800f0026528c00b8361001233041af868d0486226c12e80230612072c03486ef05160a3412784092c2a056c08986e882b714e4265839105de00fe01f807780ee05b40ad40779f4a05847e9403f89220cf44ef876b234e44647c7901721ca4cc401f406984ba0024a51929d06c20d7c0d680690a721244319835d0d1a226c12780772266044c08083c508320fc203bc00904ba008c18481c100ee132a127c0212516053a0e5c36d002d00de00b835f06c2004c007868d006e0596253858d0765024eb57863301d6224454b81d7039608a40b28e9b1d7e024c7224229867a4bd492441d7a16242ac1e88e78806f003c0098037002d04ce0d68021038100de00494a3253a1a34121835f035a00dc1a9857906c20d7444d8021006604cc262810f121e04c2099c00904ba008c1848133038100ce34694a30dde0a2c2f2804f08a200ca0e0c5391f2a0cf4aab876925e60c8c182834082671a3415280778512102201bc35306be0d7493794490976106c21a807707421304106851f0239005e00780130d1a528c00483670012004c00781590a8e004c004800f02b20dbc29c94a3092218cc004868d04860abc94e889b04ba008c184926f03aa105c1e3808d006e07040ec81d7064e0a241458016806f00243468243055e49bc20b81d5011a528c24883c70a7218cc94e889b04ba008c1848565035a0a2414580771f0e005e0768133002e03ac1078037112103b6b578539092218cc12780eb041e22440768a0f088a3afa03bc077251600820acc68d04860d4c2bc81591c1616bc1b74159a9460dbc543926f2892106c0ac80c50ca9056625d9096801f1774009868d0012090c94e94a304ba008c184800f0d6a4fec1b0895f13ca011c31882a90cd216b428180b705a2124406f836f01f603dc0ac91c10266579c4b589691496043c16681d106b21e0c3c2876d0eae0cf423682f082b31244253804713ca437cb2782872dd60fd4114895702b2277c18282b284531244114856317a908a64ef899d123e26a2007c0130d1a0024121889b0b3a4a74a51825d00460c2400783530a5e10843828cab04520d341ae835f06da2d940d6856705e64704262961505120a2c1b489530166180423582b108f90da629c80bd067a1da49798315068343348498e9b0a7a40f218ac23113410bce00994a311361674265839109c63f1a114c421195614e400485dd0486167412e836f150e49bcb3d8b650c7651242b380112bce0a2414581d9204a05e406f84cb07220bbc16982f3045205be7f0816f1d3508a61828231045240847fb8f251fdd0bce58c8fc685df22cca238952801f004c34680092946018c1af8149001e49bc1ae85ca85a7469c88c83b12311083e248833d13be1dbc8d391190b9a3bc200bc20f2aae297c00b8e3b177255645d6424f8922083c4a985632aad003e004806306be1a340a481ad06ba090c94e889b294609740118309001e485c2978b6501920ef433b81cd099647041968289051600ea0e6d1f700d1052670583b3027606a400d8cfc807714e424880b3017a0cf44ef876f21ca446477886e7007502ce10784692aad))))) (q (q (q (ReplayFast.packedGroup 6 0x2d7409b8b0c811f18240d740798046003c04780790b6e002419b822f0bb608dc4d782e92209023e007800900462d7c2d585db0012003c0118601046e2bb41188e231326296409185be80f30cdc520400f8012003c11c80cd01820064014808711460954070400f8d1a003c3508079011e042435184e72c1e002401c810f001208dc2ce84cf01860cdc04b8a030642161c3f987c713ea227c4b640c3801212249a9801710ce57342c4842505ca0382047c009001e01e4084868d2c1e1a8c27386a10b3a133c0618a53024a023c3048adb002e038a092c39103ea0e5cb509353002e1c4458f83f50759023e061808f024a12fc3e287f11c6a0802047c98105ee023a00bc481002d030e4c28b31160e2b7452885690c1208c43df4017802e15540614109801e01e408481fb001200e4b07868d0d461a842ce84cf039632ac1048337133627ac4f889cd0ad24fe434282f7259508261cb84b90f8a1fc443c822f0b0615a419b89a883f71a34007960f0d46139c087810880731a34b07872b10d60d840e3824f0071043e19b8a008213003c00481fb0d1a1a84351960f0b3a139c26781090e222c5c4c18b0505ee09da084c39702121f143f88201021e38d2100c57315cd07ee34686a309ce002459641cb893e0cdc50941c58532577c32641c18c0207120b9c6a90dbd04c63428d6a801f0024007889b02e600240078131253a1a340e08609172a182426781cb072e2e0c4418a64839718241088bba83834a743468211099e072c35481c101a5072e94e80090d1a0844267889b0b3a02f20e0cd73072e2adc4418ca4817b51cc41586670ad21fc405e8d6b128a434c0948622817b02f458e4131a53a1a3410884cf1136167409881738bbe1752098c22f0e2252c435480bd021f182456f40bd905625143f882aa81171a34016825508a100e6346803880ef43340b98e9a807337dc195400f801e4a740e0807909e2002494e836f06c2014411e93bd046e1a346ec824f0f1a382c0d6803901c2057c2618f952aae025c0b64039846e01dc01c81ca80a3022cb2395d2807308dc01c810f0262014405e8b9f10b5072eaab8961130226240ce909280733e5401c4077812e53940e58077268e02f20e5cb490a3a52c20d9c5d5113505b6881827f1d35041e1d181f521f608047aa4101826a0c1400086d3057a3f9a079cfd904fe3932071c9b715b102ce2d78e0a811f025c4c2872d12c1019e13982791c9d003e03c81c71136070494e84f10d1a00249de836f06ba16e4064800f0812019cb3b808f0fb6336c3288101268e4e3c265408f80f2071c0e093bd0d1a4a74278800f00ce06b41b784092cee0d742dc8dd90c7e1774004823706122d6c2c487dd0202029c28f87b7050a042c008809701e600e2008c237011e05b40b980111c99023e11b808f218e431473d926d2185023e52b8123002100e611b9557012e25848668fe10366424a007c079038e226c63281c1277a0dbc1ae85b90192376494e84f10966002411b868d25b2003c18c831f02be007401680310412087c40b90f709861304071808904be3e5432896af0166104c04b808f2232107474d8fe1222a443c849803906e60f5c083839a83834a7400481bf950e0db40ad415fa556003a0adc68d01ea0954096ce090ac903d601682fb0a19038607080f384da1e5c74640e184e6098413c8e9e812f08c404b40998746295c4978a8b1199025e117897c812b044c1be4079913600242ea4043805a0bec67d4011846e2d2452b81ef02be3f3c7e280f31f85003e12a943b128500260118009001e00640138011110a22640988123012a006404c80292d12230c11d8cd48023528c00780cf019a032c060802b004e0064004825d06124a741e492e7099e00442738131204a0ea442f80790c6e4fec06680cf0c6e253c04a8001003200ac1d488fd0052025c11d804301ea0384448898d0e61038672f80e11f7a3e9c3da8e5e81eb23f44aa88bf09ca238203cc0c100324b9c066802701323d1c105824b10d9013e3fe82ea8023003c00c80290476002400780c10196081c013801902620334a5180cf002218dc9fd92e7012e0974011830906de0a3c18f905503810046007809b004e0264004801100270d8414395e70be9004600794a3019e033404d80992ddd003e004800f0026528c01180790b1e047c008804f03f6528c07a8a3d13de168c07740f582462ad2077ca3f026e25e2027ca6d024626ba008ce132946039c008835d06da16e42478e070822437c02780f51439013e70a83a7009e040203cc0132946008c004800f01ce1bfc03c8647108620a43e3928d01de528c166827503960e5ca4140ef80460024007801300f203bca51864702b607ea077d4a30c8e04b40fd40798026528c0118009001e039c7098011037e0d341ae80ef0b7218243808c0117ea18348ff88530ebe01e414f41fba946328a0dfd4a3171e039c6628e13002232f463e834d06ba1a142d185b904e20814247870110a618342b0851b0d7d056e1ae834d1c26528c0738079053e1d8c3ae87f10ee65894270815b0a8e06741648bdc825b528c1b781eb025a072c14f87630eca1fc439188f702b60e443ea94a5037d072ea518231174613f45e38bf907d22632096c36f03d6528c709812d264e0a7c3b187650fe21c8c0ad92a31bb65544681415b959a) (ReplayFast.packedGroup 6 0x11c12e871712be0d8494e889b0d1a1a4c0048309048627b433482a90d3e16b416884a7016e07ac0a184bb01be03ec00984cb1d7605e4195805914960bf4236891504521d2479f40138d260de40238361253a133c0048391041a593c009828707ea01642b18a2502ee27e202ccbeb173e28ca01fc1310e62256201dc6791ad900ce01981b2806f06fc94e4033a53a133c3468693001209741638033042200dc1bc8c7b10a600fc02c803b023e17146da836f069a016c682849d21a6362439891fe80770974349837900121a34108803f00b20b1c42187c7253a133c44d830906de0d3411e835f1b160a2c0c1866b065a0efc0d48d6d00763d340318d5512123622031cd01109100fe3468211253a133c004803f06de0d341af80631b160a3c08f813b19fe016c33a8b5280c70d7494e889b0d1a0a2c0c183bf2c2a59dc001403780121a340198211058e097494e84cf1136167401b8be900b201ac031811f031236d41b7834d06be04ec1478b53047e12748698d891b06013c6c2406389020dbc1ae80631b1501ae12e8033006e2fa402c80090d1a084494e84cf113601ac08f951500b501ae00482c717d2210c3d0859d06de0d341ae835f00b6362c7a6806d01024d142f2806301ba0e4420183f308d6195201dc2c710861f1c319805b1b6a2c8c01d860f0c2637fa02cc0090d1a084416386930612055c19e876925e64a7426781eb03f2061c1b6818103160cac05c8d6d02325be402c806b11aa01de56581291b1101ae31980eb26ee379c6f48de280b3024c19140378d1a084412e929d00120c245ad8705007e0dbc1a6835d06be018c6c58037023e05f402c806b027609a2035c157099e1a4cb7c81ad00b601ac0498a970452075a02dc2c7105a210c90e87c71b6a2c8ca168acb1976379c6eb805b1b11018e03f93450752179201fc36d030215ec6d1403b9fca3fc49ea8fbc8067018c12e929d0d1a0024184824313da00cc03b835f06da093c2378693012600fc089820d049a1ba41e2803a807f14e4349808d0dde00fa049c8d51b79023629c8f952aae083a03bc063006627b43468077060e117caf3838101664ef203bd29d00c600cc248868d0486002412e83090a7201dc089820d021a44cc12686e91b7a0f1420c88d506de18cc3498179012603ac30e872880ef0dbc29c868d04860abc12e889b0d260c2493781d5025a105c1e3828b011a01dc19582ed1f0e03b203bc1d9049d00ce4f6868d0486097494e889b0d260c240ac835306ba0d7c1b685791c1600cc14783190cf6130c099406380ee097494e889b0d1a1a4c18489ed0a5e018cb3b835d06be0db400183bd0292172c0d680c9039a132c8e0803b0516585203bc009253a27b42108539017a0834061836f069a0d740b08dbd1a022354077807716321af2061d26f28924d3205ec9ed08421a34121852f16b6002409f851f018602f41af921706da06b408e831f051e1bbc91981b9155a29a454880f1158d02f60618b5b13da14bc09f851f09960024210868d0bba0b1c12e929d099e0dbc096832b03d62a1c937944906ae1c3438c81f301be02f45f78e030f5e379c078c479056502f629c88d5017a05bc51240c393da108400480c3069a36f4077c2c71a02235494b88530eea2f3c4078b890572181449a834881872d6c4f6852f027e147c00484210d1a1774163825d253a133c1b7812d065607ac543926f28921c640f980df018636f405ec5391a02235405e82d281872af46e78cad17be0c140d140bd8aa21f7c90e86b926ee19046dc40238912425a007c267235500260078023126e002203cd133032900562d585d3220900260048015032601e204bd4870b0d002603c8015001e002401180bd07f6569411b804b012d02f600780090b56002403c8023001e005402588f50979012e10184e9107a57f402584590296374c2a181b52249025e2eb950700c31f541d19110802b002400783fb002a01e400780090046177c03086ff048a5694a0c80bc80c3177cad2823700c2300430485d7012d018637f95a5046e018425380c30c8e091c49383a481871bfc022864901e1018685285390bae4482022c06121ae19dc3378d96802b008c004800f2b4a011447a807902ae0c2406193fb0c1a00547d788190212550c661943301dd04265c780c101df1abc1d240c38046003c00481570612030a071c1291665030ead288f50dfe0e9400a9475105651cc3a68567018250cc18e80c3283e2572061c82b0dba1d3418e82e9038903065e3812914d901160228023001e0024ad288f5046e01e40ab8309002a2f5c060868f19c632fc2ed804721f2030c6f6952b1c1d030e116829b19850306ad288f5046e176c04b40458046003c0048044812f388c2df8345023e0e4486f8539151a4482022c5d317ae569411b80450d1e0d844af8669094e0a942948c770df6446a022ce2311ea0d1441580f107221fc4124838c802b569447a833d115a22c45768b0d14b21dac3578345074a51cc02281210ada15bc00a40798012003c03c8023012e030419b85bd13dd03064c98aed14b208c4304812301822d849fd81c70c1a2d74586856b05363dcc14f40c18d521acc3b3829f1619025e03c8009001e008c04b8337045e26bc0608a45038e03bc4ee40c18c121aa4a3985691479025e4c98aed14b2048c0478b61038e)) (q (ReplayFast.packedGroup 6 0x4bdc7db4015a8765144948400d8a3a4a64447400b801600cc0c98015001a00240d588810072240c1a680170e0218344138dbc8073002400a800b0066064c0d5800d110200fc58d8038807f0054004800b006636e400481ab1102064c006803f0c0a16445f7403f910200e6218869b10660b1c40740338012141400a40178406384c481835d01ba121c5858560802b002c01f82370012005434783b919ae005c5f68b550bae0fec6ea8cb9159208ac5fe4017807206ca00ac00b007e005411b8009002e01445f68b550066175c1fd822b00960182028c00b0a46583c34682370012412409a805b00b2384c028824f00cd01660058e130016148cb078009209204d402d80590d1a08dc1b7835d0b721c0403181a907121e34033808900920074369885d242e02647eb40679f2a019c4c54063846e00b400d9451242e022405780e10202041a02dd29d2c1e07f42ad836d0cae1594172815a802f00fc00a80091b76002c291848900b6005c03194a72cb201acaca8f890caa0fdc667406ba6a605ac8cb836e80c74a74b07868d091207f41b686570aca03d4a2840178a46583c94e80170906018ca538e130a85018e24481170cad016e00d802f07521c74b508ccf27a202a42068d5080b32b9419b89a6802b00242ea889b046e2fb45aa8e0104560ba400a40538cda0f041e283870a2100fe01f94a300a501169a29493052d00fe005803f2c1e014a01fc00b007e23d41bc812f17d100fe01f8009008a36ec00580e70012226c94e859d099e0b1c6de90491b7220ac36e805921a20f54677405999be36045938d2e808b00240058dbb01ce002409782c7179e36e4415880d1b6a327403a8db6807f002c00485231b7500f69a281d500f100ce01f8b5480170024677803d0016257c28d836100b613740068009196204f2005c00900c6016c01984dd001a002c21885d7008a13bc02c806b0746477419c81f480d713bc03640598a72483419c8058808b016c00684dd08621a6c41d87e7106248744198063001208dc01980ab058e01ac25380450e8e203a035cdbd11aa153ca4a88e880c700cc02d800b086201ac03184ef001a137400482c700da3454813406d80120b1c006902700da51946ec80d5179e17fc6db406d826a41245e78ff5057e0ad41608fdf1fda568c000406b80b6003426e84310d3620c490e803300d6002c036859528ca37646fa406d80b6002c004806d28ca0ecc6ec80d50276040a036c4f702ba020c0888a31146e3334517406b80b6018e21884dd001a00246de88d507fd00ce01980091b71017e3ee843680b7002c029c0091b7500de2538036807f0cdc51a4033806600f60048daa806f536411a402188f20082019c00b0066257c28d93fb0c1a002401b84dd1b7500de31f800508f2153c3f187e5106a1b7432588f51962512a019c00b00122f3c6de8dbb0c0a53e2010c5a9099900464f189e88017004400594a3046d002e008800b00bd004ea9c8958801708dc94e868d0422055c267889b0b3a1a4c004830904ba0a24146833d100a19ac3b6876f03524f7c373806306de0634825834d06c20d7418d82c702f601ac39e8b13000612740198021101e016c256881910a650e400981ed007a014c828800b1c061ebc6fc87911bfd002e163880f10a6004c0198d01007e4a5c4ac80e9124a24a401b8443001500f6444803d125d01ae33a821908e22d4ca068bf10042340446a8bdf06f23a8442c4063a53a1a34267800903d60604b0a8327077e0d341b0835d2cee0b1c589803280bf004411b889b00220a244f6868d0486102411d962f29a9016e5348acb15864b54562403f9982434c01f403b82da09e41398ebe806f152c6dc4033905a48740098db9288a33ba010c06300ee016a009cde71bca50b46f040118026528c00883610bbe00dc1b7401180660024009868d00220844a51929d28ca376401d834d06ba0db4010806b0f1a022c0d4805f16a60b642569435232e037494a841480bf01b402f93450312350c426809903722aba01dd46500121a34108929d06de061c0c091d1017216342898b3b00ce01dc46a830502d900ce00480130d1a004410882c729464a7426794651bb200cc1a6835d06da16e459d806b0f1a022c0d4808100762d4c06a832d093a4b64a1d85f1003a183409c80af011a01dc68089590a0204a41bd408d800220bc68086bb12b2214c9ee850081031a340048b3b00d61e34045806d268a062403d805f077e0cb43b882fb07ea05a404c81b906f62a8454e8a9108ba2af202fd43b084e017a036c0e1031a017c2e2925680d70c7c0c180e080674a74346836f030203d43c688608023004c008803280cf019c079405996ae14745a140338d1a528c94e8009006e13c41b7834d06be093c028802101c2057c261803280432d5c5a88b4f25aa2b92008c68d0026528c94e803709e24ef400884a7008a0522008c013294600dc9de929d0d1a13c400480110cea1024261802110ba007404480339f2a285a008c013294600dc9de836f06ba16e4064929d0d1a13c42ee889b00120c24b3b815f00221e3419685f50be2022c17d86510a0e007c20985890a55004631f814f2382006c01784cb01120e9c07087dd0022262a009c1b300661c5c1b093fb002619a42d6836f1b4607fc3178382802700cc4af866d0d1a36749fd86310bba) (q (ReplayFast.packedGroup 6 0xfc0598613002611e4263816d09a200342f48da10042556cb6882531b6d02ce35386a30ce200fc31f81d70376167492580131b7a15a426381d909a20e5ca3e93f4807f075c353859d066602d401f8dab01331aa404c8108807f075c31f8333016a00fc08593db0a36364c42986a901662fa4407410b8666285c18a80a0816b00fc9258db3143e1a9c31f81d70b3a492c0598be91b8e2f6403a8ca4807f18fc00981d724964a7401f81550c2602d450f8db311b2240c085839c816b287c3d38db2807f004c0dd86a30ce2492c94e863323ce300c05a803f08b60b9c1728499092a0dbc5be84c703960c3c1868135083e3e5a0aac15503b647cc8ef83d11df1076e0ed91cf07b63b6a0edc3cd07ce3b920aac3c52d220f1c0ed802f01b20fac0aa831120c641dc1ef907283b70f141e3803118d902ce0e580b327b611642ae41d7a4961a9c2ce81bb17a2370c0478db4839b1a8c33884c72496080c41e896f01ea5ae462b41cb84061a8c337924b1a9e120c62b40f981f22afa0ddc1bb0d46047c33881cb099235aa0e5c1bb02522ac20ddc1cb0d4e06ec0ed85cf039a075a0edc1bb03961a8c08f8671249613240ecc16d1ae5075e1988b2c82db35bc0098d6902da0d4464441bb837604a49258ab6839f175435341bb8376072c094812712da080c0e790831566004c557836f069a05b20ddc12903ae420c0098aad155e2acc1cb81ba83af04a40e581cf8662294a0e5d29d0396073494e8c38839b1a8c3389588839704a453a41c7825230e20a4c335029107162998cdd2c0d06fe2938656837b18141da41b7949e11cc52a41b598422bf42de8337137e13ac108867118a613242b4811f16de326c0d7c609060106ae6418b1b039d009e016802710064f2a077c00901dd069e2b484768347546c20a41a18b46004a0b6c5b502da50b208ec5cf023906568248395072e0c840918a9a832703844c340cd819a06f20bbc0d902ed060e055873a822303fc088412d8d0204b20bec73f1a3105ee33886d082ef036c39b416f8ae21f2a0b6c5690c02184c429885510ae1fb43fd86dd0f1216641e5864a82c31814421411788964c54af740f98252359a068c5390786244a05ecd17156902ae7a4852d02da02ac0fe8597040a0374a0d86cf0c5a080c2a285d1025d02ae296816f018a0b6406395fb091e014c826840f01f203f428580d112be011c0558117017a04d40b083a30cf6143c7ca817587de25b205ec52d1be902ae27680050ba2234c12c82370156099405e416f8fa205b629680d902da57ec22a82d882db036429682d908c2246204fc09f0c0616d423a839511b610ac33087ad0fde422a0a5c14b16f105ae31585270a6e17220b0c68b09e9045636681150cf5022e0458b2a82bf0024b73415d8d8e0dba096c6851b990236046812c82b700241b54159ad162b541188afe829f29e41988a58829708c4630413d804a204a046c157011901d614d82f90d1215c4307807529b6069a097c1210666011450a411d8d4219bc0228009115e1964b0e80fd023a124a090c0b7029204f4304812f008a0024098827d024234d209ec009188a04f40a480130ad21aa400485a3293251ca0a4c009188502de09f800918c202dc004860916f102de0048b79001231846e08569027a1aa411894730b4602da09ec13d027204fe004807329d504f6004832f189904be00489ba808b002409789bb025e25b4097804513ea04bc09e9507143504f609e812f2de61a9c267832f0026287c50086a90596285a022c12f1342011409ec13d025e2872022c41d027e011404f96f3026a000418286a7099e5bcc0978a0105ea1cb40a1c393002504fe0978331130d04f60978009066a26ea046c337001225fc046412f867604ba09cc009189504be09780090666312a097c009066629d419996f30d4e133c19780090026048c09c812f1892313461c86a90596310a09cc3330267002419b8af88263002419b8ad4825f04d400488af0dde2daca838001013e30ba096c00912fe10044e441258cae4a4494a84850b490486457811d01fa196208ed48f2106173c457867109e24b9c94d813e823331a4631860f18cd02562b886190129045eaf596572a8a144a04ac5ff05360be404a41118ab2571a087c8010a71043623380dc821318044164107801201cca7441038c1a088a080d39f0bf903d6216923102ea124498483a32c9e45c489a40038c660b94383800281e720541f040f18252025a077c339189503b619a8b3e81d711643d840e9803a5a02073c7930dd503560048084818713ec29c40bd846e29645aa8aed07ca2caa05cd5a516aa08ac5f640b7801213540048c2b066627ba059c4ed154902be04c87eb0f1102663098687243a1fdca16830d193102561a881a6802733bc637804719f233c40698009012a30741ad8b1506a22e543048231277633d42e786530c1a004a04ac00906623072046d5ad1605022e1988c368113085411d40838c02342a040c4b51b2501e635283c880ef109c10b406d83b60774a0d406ba8364a44299862e80cf3494ae34063818e0682030c2e32c664a4202dc889002e0f5c47d4059878e0f14064835480a302541e2404b8cda479c364403f88b618ea00dc02d003608ea005d2e723ee2042004c00b001224aa01ccd09293d00ce49788fb0796005e0db9089036e) (ReplayFast.packedGroup 6 0x4a542d240b7804202da086c021130d041e010800f130d03ce72f8e510d6e3972077cdb5156203bc6b581290106042c08380f31b861aa400184cf00260e5c0b8872c81df03bc041410b810603cc6e18bd1156236d40478021025228640138d6a820f0bdc64f408381063702079c0f31ad603be01380ee81e7041c6d680131b6a1a2c47f8dbf293a03ca083c00309da03ba079c00f167903be0108a188107002419a8c4480cf194403386c880df035c06d83630c5a4d5a034c4670d8e01ba021cd5d176e0a6c642400f8672003a01dc4ed0005003e0af83310012310c01d8331066e002402189bb00120974030803706ca1a2c013800f075e08dc3a080e1009203f4034807b0cae1b1c16c8c9328521052021c03b045e011c92584cf0d160cc40048043004e486c0778083189103be6b395c10aa629da041c8ff1871010e01d825d045e0cbc2ce924b099e1a2c1988337001226cc4e386af0c02010c4dc84e7076a06d2021c00913660bdc1cb872d12c900ee1988009189a004c1988009007616f42d88c5a80770cc40048c430662002462286a90012069c5b5402789d6000a007c25d001e000c029400f804e133c007808309d60cc42ce80090026310c6228c39045e0e5c2b4849f26c2160a007c083004e0024276832f2df2010c12e8009001e0b8c9fb825706de1cbc01d408384ba014a021c331189a1474620400f808609bc0074043a2c20a0489840278662002461f400f801e458200ac01500da0d941b740158d161ad4041948f002a161459b401580861a2c35a8083291e5c0490d8015004e123c1b7832f0cae1b1c67440278e820214013404380061ad404180ef040a155c02140ef8d6a1a2c041948f29ca08dc001858500c2474404280e115c22d145848afb0c1238642b493fd0eee202c08b8333168e00dc4c481ff04c503b60f081e32835035624995c7107d00561b080148107020c0768d6501aa008450940ed8106004c6bc8bdb072e000c2278573099e1fcc3e39617157503566d4868b002623fc90d8d9e8107008406a80ed134608c451089d5010503b649c8da881ab03b427580d481db492c6d440d58042288a021c83f0e82506a00ac68b0d9a010c00a95c2816f02dc19a8a1c812700dc029408d920638841e1852726ae348432b403780420024925941b252258cc01b862d010a0dbc11b809323a207fc0c94037811a5554a0d80372c120f0c29d408d8d16002401b8021130e274c19889bd138e27041178997046e259466b82e9033a423a045c0090115014e029833101d9014e00480ef15f100de02985d5006e0dbc0fc80d503fe014c29392910bad014e01b805306de0cbc0ff80ab09de03cca0c808c81e700241858f8b05420642046c3fb020e02e488f4053806e0dbc0558009127221c43ac81ff011a014c36686cb02d614d4b199449002603cc0c0810c80a70dbc01b8939011a1d64253800900a61b04b19851322e60432029c0371272014c1b7808d0eb202ac36785350ca651240858012821b00241fd8107046e039c1328b0282170fec08380b9046e3a7488d83d7222d02360ff887102ce1b2c0b585d8806f0dbc0558021001202344c393a500061a2c94884f12c6600dc07040fb816a01940ac40eb80422872066c0cd01d5034606d85e08167192cab5854e80d303f407d92df02a90086199802100123112010c01302ae048406881310b9e02cc08681230b3a00240108c1300d208c45b1402181a204e40938009188203440ab8021099e048409885cf01660434091859d001207bc35785690266180408541338d5e5114ad58300826302cc2b48157021a048c090859d066e0024578813102b206ba059c15701a204e4093810d0242002409985cf18be314460780b309bd04e608680d1066e00240098af902ae048400485cf1892002462181570042133c09181210b3a00242b486010272301c180823116d104e61cb87bb2c59049e2738002821b002453a410b96ee069c62f41098c020ed2068c33b027101a630083a50cca01a205ac1b114fa0f8c1f640afa4d6132a049c1dd0219013e25393a6807f077487740278a4e4a42006d6df0246049c5394003801a000c92581bb1b961a9c6dc859d011e2f52010c003001a4a74624833314350036353800d0b9e2cec006929d0662310a006c6a703761674925929d001a00840478331189900861988b6a801b173c5a0859d011e2b7a001c1d70d4e16740068391016a00fc057803f00060ccc50b4003807e075c05a86130d4619f49258671001a0e44354810b0d4e009c001828b009e0d3435d88570dba167442987ed0f12004c3a98775253a0e74146863f0cde19cc042836d031e410c0e681ab027a089414c96a517120082027c90306de0f0c0d4817f16a614e455194470125000e94e800306da23aa001d29d001a1a9c08580270322410c08482f5016a075c0dd859d0d4619bc925836f07860d5c0bc891301a2000c113828900d2024c551400384ba184c31f828f047e1c1c00185f117d200841a891091ef645bc8c8804f0a41008664d80210025055695a836e821718fc0e740b5816a0bd40eb81bb249636f42318068804f009cb274109a53a30ec9ed40b5a4964a7462640b38c0a2dc2006c00d007f075c0dd86a70b3a4a7462185690c022dac11883011811003631f81d703761a8c33786712496)))) (q (q (ReplayFast.packedGroup 6 0xe403982050c1a1894041813f07f2567c40587ef02210816055841d007201cc102813f0626004c33780830cae17bc2358aee840b02ac00a83f9007201cc04180130442247a0e3c231038d03c61cb80f080e701cc6dd420380e608ca021c0730085038e03980e2840301cc50e414b80e6052a05ec0730179030603980c0817301cc05c41fd80e614a20fdc073197d07ce0398a2a83df01cc47a41ed80e61bfa0f3c0730c91078e039948c83c301cc48841dd80e6225a0edc07311310766039833c83af01cc6e441d580e6312a0e7c073194507360398db0839701cc61b41c780e62eda0e0c0731a7d06f60398a58837701cc5e341b580e6230a0d9c0731b9906c60398c84835701cc5c7419d80e630520cac0731929064e03988e2832301cc5bc418580e62a120c1c073161905fe0398bd682f301cc576417580e62ad20b8c07314f105a60398646827f01cc6e24135894e005208dc691192501f686f801480ef195ca32814480b7144400a404da786005201cc0ab249613b427380130072016c02681750cda05a2026c32f00ee492c276927d0b3a1bbc2738135249613b4010804d00b6139c055801300fa00043a488f904623f6a03ec013032a05e203bd24b09da01ae01089a080b7492c02684e70745013601c804d018e016c7d1843700b60134063803925e205a4055811b06c601aa02dc04d018e492c273803925e205a429980ab0d1606fc21d8433268a016c1e084a102e2175202dc0772819013692584e700724bc40b485330a6203742ab84ed015604fc4f2807d026a004c345817527964dbc9568f95001201344b6805b00aa0ea48d9828e82f300543569049068a298a0bac1350d16092c004875b001a0134032407d8dde01f4b7e843a82d31a2c3668039212101e62328078807300e492584e709da04d201cd24b09da1514097924b0aaa527c22d868b0d9a00e407e87408073492c27684e70aaa527c345855b23ce00e4083801301560024010804d051e136c00d817902e900e6345924b0aaa156c67484e700721a2c9258555293e116c36684e707460ea424580190b4900e6a4f845b006200ac017801f074605a401c41798d16060a0b8c68b00120134147413fa49613b408340eb827e03aa0b6d1c10955059ea6b914e82cb036c0b2415fabfa079c2749372829f16a400941498b6a004a00ac00900e600520a1c6132d810506aa88012802b369c6d0955f004e004c0a080151b521aa46ba85a3034e2ef20a0c013072e2aac00a8da90d52000c267812921a218245e5413981fa1554923410981fa116c7b3410387c6004a069c3d7002502ce1ee8012813f0e5c00940478166027c0398d87008e52746c2409f80e6361cb04809e808f01cc0238d868167003c597409f8042281a023c0470d5e29fc6b380d308f21a2c35786ad191621bc3588661065e167400184cf191e2e04118809f27fa31fc3f1881b081a02cc32583630205011e197859d0d16359c00184cf008e04240de8bc0821b00a400c823a81f301cc345806d015656346e0810d01f21a3c33e8c4b1b4e36ec17a86ad0ad21b5c3f58139028234fc2518d1a827336ec2d18046821b0434345868f00e601b4055958d0cfa00146258dc51b760b5c5eb410d80da0434244932b0cae1b0454794a6821b1a3c03980470d163704086806d0156542cac6867d1a3e1f546dd85a32db20bd462540f98d1602de0398d7080db01cc07c806d016e1a2c6e081391b2a361c64a8bc7154e339c2d18136827303e403680b70d16371409c868b05ea2f5c55a80130252050cac28dba82870e5c6dd41398d161a3c625406d8d1601b46b88d3f02861a2c69f868b1b822ad4b0b87c50fe236ec088c643002503e63458dc100da1a3c33e958d1ae203e4009410d8ad215c46fe40f99896369c6dd82f50d5a184205bc66f0ce2234436090b681171ab4415406d8d165062026c64f04f5012e001868b009a155c045949d0d421244336804702be012c3458003009a155c045949d00da0db43e4406d80da031c103408b801e0434023804d0222000c3368939031606041d18009046e018407d404d86da506a025c08b009a02dc023868b009604e42e780030922133c010859d03d603e40a4814f02bf24e40c5818703020e8c1258009060a02d41448065038e29d20a7c9d30d5e12c450d4149808e1a2c0258003099e00840f581490a9a274c4fe86af288905260238003099e1a2c49c818b030e0e8c1258149153a04a46974149829223fc69e41499a66070463f40f98d16012c24880f9029234e207cc0470006289c49c818b030e0e8c07c824a8293011c00184cf1b5628541ca864312721fcc5568d670f8e585a05bc0730042287405b804c82731a2c00182050012155c04287210b9102de0ff82030ba2189432b815f1a424ada026c32f04820014045832f016e080c004824100e605248d9804d052a234c10980db092e58bc1e484a0809b46cc02683b709220f1409c4149852e0614248852920320c1488d408b80e605240b382410b56024c1b082e3046e5a3c0458aed16aa053c0ea83e482cf05242eb415f92a2098a0a4c1490c4a06cc0368149010a18bc0ff810682934fec9488085293e0d8c25792df068504f632881308267118409940bf89d202fc2634139808e128492783d280e7002403981488267324c20d41318d96) (q (ReplayFast.packedGroup 6 0x2860048a0d1412284405089b881330084022859d00de00e40048b190132029a055d011201601a480b40a986de0d34b2a89d2814f28cc5178a371382050c4e94099801208c44cb89ad136202644d44095945e269c5188a37012a2702037c5cf0089003603780a9007615f403780a9007600240068a630072171c0ef80ab06a20254505806f014e00e401d85c703be008408e830512ee4eec4b840ab81520024053806f0076298c01c85c703be04a409189b906a20254505811d060a28349dd902a815302a40948174815301bc05b40a780de041c01d800f01c606f2027c04f2bf901be093806f023e049c05380eb009f20f4b00815f009d029e299811f0012029c27481a526e5029e09380ea8127274c4b9896312f6259404a89748123222405988fa810f080c0e6407b80f2167403d80870612009c4f093c5115d009e013810680f701ec046c0ef034236e2043c0870b3a0482043c59d2a0501ee03d814f0292002462d407b829e052400184eb066628ba03cc083034201ca03ac459228901c60f181b280b7012c170805f00b600b4b2c406fabfa03aa036c13500b50056025801480270fcc00940698796004a033c3d1002501961e7801280c313ec0d640158a2a005202fc5170029012e2068014809315d41c74037801e4e4a01ac5ff00e900ce23c8012803300642ce800f000e05cc011c0ef15be069c59d401980061a8433e867101fa021c00c964709da062c267846b000e003c329845b09260dbc1a68199232e42dc00a8b3907562d0200ec3910f35001e00480070d160074001948f09d6041a00ec0070d160074011806f010a00cc06480d90bc500ce003868b010a00cc0488035003a008c03781310c4a04cc01b808d06ca169402f8433014e59341d44037800e1a2ca478106806b121409e4033800e1a2c350801d000e1a2c66b948f006a012c00180230db601e43288107046e01241d18013031200cc52b800f03ea06dc8864035800e0e8c009804b0d16523c030801d00460c4c350806713ca195c049836f073a1b1c0f295cb2516045200ec0070d161a8c003868b0d42001c2e7823700c2167401b8085017e1a2c00e80a901562794009806d004601a41d184f102ae01ec06f858b0db603840fa806501c21274ae58101017200d471d809d00e21b9c3b781d906221bcc0f88f6080f7008c00380a9010a02fc03d4093846e03ea034c007017e1a2c00e80a9015601a203dc0d5037d00de05f8007003a02a4055868b006e01a625380658b1a145a01bc0070d161a8400380230d16007405480ab09e2527411b80610c5a02fc1d7808501ba0e8c4f2801300da194401b80b502b2024c03280692b9645cc28c403780c201ec08080370a2102fe003801d015202ac07685370a2902ae3458c93034502a648d80070152123405540b995ba2ba457185f915c902ae345816b024902a6036801d000e1a2c1d7802325e2195c32c862d0b9e018411b816b018a02a425d80a706de0404034858d0a2502a632b80070d164bc40b580c50cb2000c24085cf046e0184316806d003a008c42682a30152163428980378d8e00da054c0c5094e572c08084f100f62392048c32f000d01b600e80070d16338a00ec0070d16189430d8147003a232c46885ef05be024200ec0070d16051c33a9677000e09042e782370d16114c1fa81630b3a0074312802325be1b6c23580e100262cec085891f1649001e04180ab000e02e409f8073017e0eec036866f0aee051c90b801308a64b7c1fa846b123e0702036c3bb0046232c03682a900c64b7a036c6250bde232c1dd8023042a03940a3817b00da4c24054912481cb232c153802d0c4a17bc1dd80e50d8a0246048967a81cb008c30d806d214e4f0a05fc0b9027e189405f83130cde232c2f780230cae01bc2dd81c2817f02e409f89510c4a008c32b806f252a088c68784b704c648c4338806d0786544a05cc17f01ca01cc05f80ab04ba020c31f80130b46073c039813703ba02e40b840e581ca02fc041801300e603e411885a32aa21fac3b9880701ee0654078818481ef0bdc08b40e58046020c0dd807300261bb406089b4817f17740b440b980e608c42b880b9002a02fc3f78140817f08c414d82f70e961ddc40582c505861f84af794f30e9e03940cf834f267102e611882f7094e53743bb880b0fc20d2c3a740a989ee010e26384cb03120a3a014c2f705ea0672003c01d02d204fc003859d00e6020c0bf823122aa05d43c081ce803b1c1c465866f0aee09ea003c70700e65b2412d821f1196001c00e80f9255612740fd813f02fa00a40d88185035606541188e04805317ec30a8082803b001cb64825b0e0e087c46581fb027e087404180730ad205f400e88172556194c00a849d0c1a073c17b87b3101a53cc0b78042803b19c4b64825b000e194c32c86c30046552401480230a4e4c247109512800f5b2412d80291096031403980830026168cb64825b003a18d438380a9000e05fa055c0ab0bae0902055c13f07f601cc05c8169010615a42c087eb0ee6003c0c18e1901260d34af78178804702ac05f811108521224995803901d613a407c9701038a008c0df80f7294e05749a94111807204440e040bf8c4a04440558039040a128c21f81cb062602ac18180390cde17bc05f83330401081625180f901560c4a088c0ab002a) (ReplayFast.packedGroup 6 0x1e2c5198a2f006a0ff2014c00f060a432c7a190c9205a164c08286e125e61e2c842847b00ea4332012c06108f5005e00294a300390046002800309d6041c0088005000613ac0354011801200840028017004a001400184eb00160e44014869d002225b4002800309d6274c50b800505ee000c00584c102ce13141c882310ae606e43f581970ee654541a34029800a00441978029142e08c409780331c5d00a64738a33148607242b94011802228cc0d08a3a802305240084027800a274c356832f0126025404886d4804b0014005800309d6049c543870d11a60014093800309d61a74005870d150e13040b38739051d007600285cf115d005e2e786588017001400184eb024e133c01580250dde49f401380090516054400b85cf026a01f400580e924d6503c062836f242e10ec09d804d0a36007404e802113be0acc00f823106221d247b2401d803a00844e989ad0716269200ec99d06662d9a00bc021000a049c00184eb002e007406186ad004a00ac26780270012173c14581511436010c01481eb059e02cc5cd4029800a00ac093800309d6009401e85cf00b249f4377836f256a10ec94d802e802f001400184eb0d5a00ac01281270dde1a742ce80070086286c016860d0d921b2c01f813903d2451403080c908764a6c4ef8016804b001401580030d3a16742758127006201f435680250b9e00a44a687ff02da01d40048f95008600f4364860d005a286a01ec005000613ac09385cf129a00f40aa8498807b001400184eb024e173c4a6869d02ee0dba014c005005600942e7803100fa1ab4001869d0b3a13ac09380290042010c50d802d0c1a1b2436581e900c200f48a24043800a000c2758b18807b001400184eb005600a401080250b9e049ca8d803d0866277a01ec005000600a401084eb024e49bca8d80c9006210cc00bc0ad002e25b2014c005006201f400184eb024e01440144031800a00c4001802b09d6130c34e8009020e015c2f3828e80630014001802b09d6044c1e28127006202ec01285cf129a00a475d804c8063001400184eb020e0024002800309d6015c07480308053030c014403185060dba015c005000613ac44d80250d420cbc338802b06de132c95a805718b900be061849113be00740558305223100ae002800309d6049c54380250d4219c444d80af11a500a6014802a805b28540199080805700ac76b8ef100d23b82015c02b0206034c8e5402ba3b2019c8f5402980420072012c0270009007e4cb82311381007650f851d142900560378106800b05fc0398005027e1aac0608082800b014c02f801d000a005414e806e802b002402f801d000a001c0b28087026a012c0878024800b0024029805f003a174403c8073000a007c1e28083002a00a409a804b01aa016c016801b0cde09ec148402982fe1ab40d340158ba201e403980830052005403880c323ea06cc034808103ad005602f8135002a012c0ea802522e6043c22480a108ce15dc2f9825b1fc6039a014c073010600a440f80c3248e02d41c881b30162075a014c0730106017c0128071036611fc0eb4025809601b200ec05f003a00940148009157100a600e80830052053c0eb4029817200740fe808303e606cc26681d6804b02e4029808300de13dc34a849103fa38b40d981c103ae180c04b401d81d602e402f801d001220f4afe804f1206021424785ed0199007601280310cae014c00f807300f2020c2b48049003a02e4096805f007a010c32c8629017200a42a08145005e01b2014c03d03ce01cc05c805f019607e41e1946511d607a4372807f051601b40c783a7005601c408f84c70fe200a404c849d0afe16040528f2d0846071a024c0b900be026ca1a87a3026a1f6c01886570c52010c06e807707864d440f4804c808707fc88040318172018caa4815b1089007600e8025819e036c06480d90b71007601285770cde19d403c801f0106017c0f380730172043c018806d003a00aa017c193036a0434017403180be02e40878167099601b427f8193036a00be0ed8f3503c1009602f81e700f201cc02980b903da020c096801f078a3ac4b0e85ef0bea18a45c991070e324c24021828f0c420a4424e813509860424a328071018602ac01483052291007e02f8575014e007c01284e9009202e42f7802f174e0aea017c0790172017c22d862708ce07f42e8806d00e2481a012c05f0952131c02f802501720024348964c8057079c045401f803e00bc015803100a6017c037800909ee009405c869105fe0c5a053c40b0172002408d40a181ae4a7a02fc05f039d025e30980be80bf0384357805f01be20aa02fc07303ae017c113800703da03840418569014d017e05b80972832017a04bc0a1001a075c039809f01c202f432c859d012d02f6039809f09124fac1d180bd1ea902860508072818301e40d3405f83ae01cc04f800703da038402f80c10462126a02fc0e121a10056025801500be19d42244035829e00d2070c0730c1205fa05cc1cf0172001c0eb93ff01bf1fc40bf80732c4e020a06ac21b00bd02fe0fe814f210102e600381f2816b012c21940b380664532053c1a128e50016039808303de00140508569001a0c040e740a1846205fa04cc073029606440d7819c80df03ac022c021024e01142ce800900de00e400680991632029c050809f012d))) (q (ReplayFast.packedGroup 5 0x1c26780d119822fa400c8129229a2ab200cc0050016000c267914d1acd005e002801101fe000c2ad800f002a126422d894d030e06040c58735000e0064004881d002d006600480050032019c007801101fe000c2ad80150932116c21e80db129a061c0c08157092209740f5846b000e002c40e80d1055a2fa400d801d1ff23fa48008f99231e0b540e9800180ba000200ec30f061a3e6cb7b8f968037001400184cf188251a46264019800a004407f80030ab6003c00a849908b6115c4a68187030212440038f9d2026002440e8ffb01a21adc1878118802f391c0798e51061e313200ac0050016000c278818b002d003e00780188023003c0088015002e0066003817300462cec0d080ee802b001400a801108d6001c00184cf0016006407e814d268a004c278948f0b9e528c042801b0ca60dbc33e91e7090a10e4450834d05ce012c9a8801d155a0eac55b401d925e23ec03285c30b810056002801100165bd4b1780150032173ca5194d31c4e194a00ac00b00224f2c82180170012041c0c6839d06dd0046002801100760052008c007001220741b74007800a0044003800b003e0cbc2ce8d6f194204a45ea80ef1b7218242724011800a007419780330b3a009400886010c0a2f3a012c6af193a1abc00e800b0652322200fc005003a0cbc2ce80250066007c1948a830d5e00443028a68804b001c559401f8016011c53f86010d5e001400e832f0b3a00cc008c0050d16000c2678010803b001401c800b19361abc6b38007003a007c010c09f1b55007e0028bdf0016359c094833f0005007600280391559006e002803b002e173c2d34013800a00ec0224011a10254cc8b6400b800a00440058fa300aa4f441b78003018a031c27586ef0982002408388d306d61a742f38167051d0046002800300161314260839109d6049c00893c5247e00240108107003a253424887ff01ea0e8400980890036059c37a81a901aa1a744d080271435004e002800309d6008400581270022041c9e28009003a274c3ff81530922107407a894d001e48fc03d846b098a00a40098a6f006e1b84371878b2662007c18291bb01463d6479780251ead007e002800300161314008846b09d64f1403d923f024e041c004801d01ea124420e87ff02a600844e9894d0052004c58c800f0002354c0fb80a9056e40a2009c005000613ac01082f72d5e002400584c5072212cc26780130f3e1dd40158e55000239347238e570082007c223830f068e44a40cd84a480570c14732812b1c7100a60148e7b060a392a014c0090ffe054c248841d001e00a40008fcb1f7e3f342c98d53003e0ddc22386e10462) (q (ReplayFast.packedGroup 3 0x46b7400f8016000c0048007001b00cc0778bbb000a35ca001c0090002000c5598007006603bc55b8a65000b053c30284cc8007001400184cf2c2e1f143f887c70252000400380ef00221e246de8bcf0d520582004c005000e003c009800b1ace00240008003099e0032000c005001e173c00086588023372c6dc8bd5011a023a006cbdf1b661aa401090d08013003400584d71acd000600280070006004407f855b001e097400a894d0e6a12640ab818b0302061c21e845708b6006400b90211cba40447d2800900ce20748058fff231e074416d80008033001400880ff0006156c00780150932116c24881eb08d6) (ReplayFast.packedGroup 1 0x2000c005809f1b72000c005809f0012001c01980ef000a2f3a003c0071b79002e004800b000e003400580108007003c00580030023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38427 : (runProg 6 (evenMask 217) (s38427,get4 s38427 0) p38427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h43 h46 h64 h88 h94 h96 h100 h107 h114 h115
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s38427 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3795,Z7144,(R u1 Z4 1)⟩,⟨Z802,(R (R Z4859 u43 43) u107 107),Z7842,Z802⟩,⟨Z1897,(R Z5312 u86 86),Z1897,Z1897⟩,⟨(R u62 Z2783 62),(R Z5860 u114 114),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z184,Z4038,Z7298,Z184⟩,⟨(R u28 Z988 28),(R (R Z4972 u78 78) u93 93),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2055,(R Z5535 u93 93),Z2055,Z2055⟩,⟨(R u57 Z3020 57),Z6785,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z386 u88 88),(R Z4502 u100 100),(R Z7518 u88 88),(R Z386 u88 88)⟩,⟨(R u28 (R u26 Z1290 26) 28),(R Z5097 u115 115),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨(R Z2316 u46 46),(R Z5684 u100 100),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3390,Z6885,Z3390,Z3390⟩⟩,⟨⟨Z579,(R Z4754 u93 93),Z7674,Z579⟩,⟨(R u65 Z1694 65),(R (R Z5225 u86 86) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2582 u58 58),(R (R Z5774 u114 114) u115 115),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3608,Z7012,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3831,Z7171,(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z4878 u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,(R Z5447 u100 100),Z1928,Z1928⟩,⟨Z2850,Z6327,Z2850,Z2850⟩⟩,⟨⟨Z268,(R (R Z4154 u43 43) u107 107),Z7340,Z268⟩,⟨Z1046,(R (R Z5015 u78 78) u114 114),Z1046,Z1046⟩,⟨(R u57 Z2091 57),(R (R (R Z5556 u43 43) u93 93) u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6809,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4594 u43 43) u107 107),Z7564,(R u26 Z446 26)⟩,⟨Z1385,(R Z5136 u100 100),Z1385,Z1385⟩,⟨Z2415,(R Z5702 u100 100),Z2415,Z2415⟩,⟨Z3454,Z6903,Z3454,Z3454⟩⟩,⟨⟨Z620,(R (R (R Z4775 u43 43) u86 86) u107 107),(R Z7720 u88 88),Z620⟩,⟨Z1756,(R (R Z5255 u86 86) u100 100),Z1756,Z1756⟩,⟨Z2668,(R (R (R Z5790 u43 43) u107 107) u114 114),Z2668,Z2668⟩,⟨Z3658,Z7048,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,Z7222,(R u1 Z41 1)⟩,⟨Z926,Z4901,Z926,Z926⟩,⟨(R u7 Z1984 7),(R (R Z5474 u43 43) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2881,Z6725,Z2881,Z2881⟩⟩,⟨⟨(R u71 Z318 71),(R Z4244 u86 86),Z7396,(R u71 Z318 71)⟩,⟨Z1092,(R Z5038 u78 78),Z1092,Z1092⟩,⟨Z2164,(R Z5583 u93 93),Z2164,Z2164⟩,⟨Z3254,(R Z6837 u88 88),Z3254,Z3254⟩⟩,⟨⟨(R Z515 u43 43),Z4644,Z7607,(R Z515 u43 43)⟩,⟨Z1461,(R (R Z5164 u43 43) u107 107),Z1461,Z1461⟩,⟨(R Z2452 u107 107),(R (R Z5724 u43 43) u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3517,Z6930,Z3517,Z3517⟩⟩,⟨⟨Z705,(R Z4807 u114 114),Z7783,Z705⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5271 u86 86) u114 114),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2684,(R (R (R Z5809 u43 43) u107 107) u115 115),Z2684,Z2684⟩,⟨Z3708,Z7069,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3978,Z7270,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z972 28),(R (R Z4926 u78 78) u86 86),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2019 71),(R Z5497 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2942 57),Z6748,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4408 u93 93),Z7476,(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z5065 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2261,(R (R Z5667 u100 100) u115 115),Z2261,Z2261⟩,⟨Z3351,Z6866,Z3351,Z3351⟩⟩,⟨⟨(R u28 Z552 28),(R Z4733 u78 78),Z7630,(R u28 Z552 28)⟩,⟨(R u96 Z1586 96),Z5192,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5751,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3566,Z6963,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z745 71),(R Z4839 u100 100),Z7815,(R u71 Z745 71)⟩,⟨Z1830,(R (R Z5293 u86 86) u115 115),Z1830,Z1830⟩,⟨Z2740,(R (R Z5838 u114 114) u115 115),Z2740,Z2740⟩,⟨Z3759,Z7092,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3803,Z7148,(R u1 Z12 1)⟩,⟨Z811,(R Z4863 u115 115),Z7847,Z811⟩,⟨Z1902,(R (R (R Z5422 u43 43) u93 93) u107 107),Z1902,Z1902⟩,⟨(R u62 Z2790 62),(R Z5866 u115 115),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z4074 u78 78) u100 100),Z7302,(R Z191 u100 100)⟩,⟨Z1000,(R (R Z4992 u78 78) u100 100),Z1000,Z1000⟩,⟨Z2070,(R (R (R Z5542 u43 43) u93 93) u107 107),Z2070,Z2070⟩,⟨(R u57 Z3033 57),Z6789,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4530 u114 114),Z7538,(R u1 Z398 1)⟩,⟨Z1341,(R Z5107 u93 93),Z1341,Z1341⟩,⟨Z2332,(R Z5689 u100 100),Z2332,Z2332⟩,⟨Z3424,Z6889,Z3424,Z3424⟩⟩,⟨⟨Z587,Z4760,Z7679,Z587⟩,⟨(R u65 Z1701 65),(R (R (R Z5229 u86 86) u93 93) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2616,(R Z5778 u114 114),Z2616,Z2616⟩,⟨Z3613,Z7023,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3839,Z7182,(R u65 Z29 65)⟩,⟨(R u26 Z873 26),Z4885,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1949 u46 46),(R Z5451 u100 100),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2855,Z6579,Z2855,Z2855⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4177,Z7371,(R (R Z294 u78 78) u86 86)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5020 u78 78),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2117 121),(R Z5564 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6813,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u26 Z459 26),(R (R (R Z4599 u43 43) u107 107) u114 114),Z7572,(R u26 Z459 26)⟩,⟨(R Z1389 u92 92),(R Z5143 u115 115),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2427 u43 43),(R Z5706 u100 100),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3470,Z6911,Z3470,Z3470⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4779 u86 86) u115 115),(R Z7727 u88 88),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R (R Z5259 u43 43) u86 86) u107 107),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2672,(R (R Z5795 u43 43) u107 107),Z2672,Z2672⟩,⟨Z3670,Z7054,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,Z7229,(R u65 Z62 65)⟩,⟨Z941,(R Z4906 u78 78),Z941,Z941⟩,⟨(R u7 Z1992 7),(R (R Z5478 u43 43) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2897,Z6732,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z322 71),Z4330,Z7404,(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R (R Z5045 u78 78) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R (R Z5654 u43 43) u100 100) u107 107),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6850,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z522,Z4668,Z7612,Z522⟩,⟨(R Z1471 u30 30),(R Z5172 u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2461,Z5736,Z2461,Z2461⟩,⟨Z3524,Z6937,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z714 7),Z4811,Z7799,(R u7 Z714 7)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z5276 u86 86),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2689,(R (R Z5814 u43 43) u107 107),Z2689,Z2689⟩,⟨Z3715,Z7074,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3996 u93 93),Z7275,(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,(R (R (R Z4931 u78 78) u86 86) u114 114),Z976,Z976⟩,⟨Z2024,Z5507,Z2024,Z2024⟩,⟨(R u57 Z2946 57),Z6756,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4474 u100 100),Z7489,(R u7 Z339 7)⟩,⟨Z1195,(R Z5069 u86 86),Z1195,Z1195⟩,⟨Z2281,(R Z5671 u100 100),Z2281,Z2281⟩,⟨Z3357,Z6870,Z3357,Z3357⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4739 u78 78) u100 100),(R Z7639 u88 88),(R u28 Z556 28)⟩,⟨Z1598,(R Z5212 u86 86),Z1598,Z1598⟩,⟨(R u57 Z2509 57),(R (R (R Z5755 u43 43) u107 107) u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3581,Z6976,Z3581,Z3581⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4843 u100 100) u114 114),Z7823,(R u71 Z751 71)⟩,⟨Z1834,(R (R Z5299 u86 86) u114 114),Z1834,Z1834⟩,⟨Z2758,(R Z5844 u115 115),Z2758,Z2758⟩,⟨Z3763,Z7109,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,Z7155,(R u1 Z16 1)⟩,⟨(R u1 Z827 1),Z4867,Z7852,(R u1 Z827 1)⟩,⟨Z1914,(R Z5427 u93 93),Z1914,Z1914⟩,⟨Z2827,Z5871,Z2827,Z2827⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4086 u43 43) u78 78) u107 107),Z7314,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R (R Z4996 u78 78) u100 100) u114 114),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R Z2077 u100 100),(R (R Z5546 u93 93) u115 115),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z3069 u107 107) u115 115),(R Z6795 u88 88),(R (R Z3069 u107 107) u115 115),(R (R Z3069 u107 107) u115 115)⟩⟩,⟨⟨(R u65 Z422 65),Z4548,Z7544,(R u65 Z422 65)⟩,⟨(R u28 Z1349 28),(R Z5127 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5694 u100 100) u114 114),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3430,Z6894,Z3430,Z3430⟩⟩,⟨⟨(R Z596 u92 92),Z4765,(R Z7704 u88 88),(R Z596 u92 92)⟩,⟨Z1712,(R (R Z5247 u86 86) u100 100),Z1712,Z1712⟩,⟨Z2622,(R Z5782 u115 115),Z2622,Z2622⟩,⟨Z3635,Z7031,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,Z7197,(R u65 Z33 65)⟩,⟨(R u26 Z882 26),(R Z4890 u114 114),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1963,Z5457,Z1963,Z1963⟩,⟨Z2866,Z6695,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z304 7),Z4183,Z7380,(R u7 Z304 7)⟩,⟨Z1077,(R (R (R (R Z5024 u43 43) u78 78) u107 107) u115 115),Z1077,Z1077⟩,⟨(R Z2131 u107 107),(R Z5570 u93 93),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 Z3181 62),(R Z6818 u88 88),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4608 u43 43) u107 107),(R Z7585 u88 88),(R (R Z487 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1396 26) 28),(R Z5152 u115 115),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨Z2435,(R Z5712 u115 115),Z2435,Z2435⟩,⟨Z3475,Z6919,Z3475,Z3475⟩⟩,⟨⟨(R Z651 u93 93),(R Z4783 u86 86),Z7769,(R Z651 u93 93)⟩,⟨Z1766,(R (R Z5263 u86 86) u115 115),Z1766,Z1766⟩,⟨Z2676,(R (R Z5800 u43 43) u107 107),Z2676,Z2676⟩,⟨Z3677,Z7060,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,Z7259,(R u65 Z66 65)⟩,⟨Z948,(R Z4911 u78 78),Z948,Z948⟩,⟨(R u7 Z1997 7),(R Z5488 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2910,Z6739,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z327 71),(R Z4346 u114 114),Z7417,(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R Z5054 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2253,(R (R Z5658 u100 100) u115 115),Z2253,Z2253⟩,⟨(R Z3263 u125 125),Z6857,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4684 u114 114),Z7619,(R Z543 u107 107)⟩,⟨Z1566,(R Z5179 u114 114),Z1566,Z1566⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5740 u114 114),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3545,Z6941,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z722 7),(R Z4816 u93 93),Z7803,(R u7 Z722 7)⟩,⟨Z1822,(R (R (R (R Z5280 u43 43) u86 86) u107 107) u115 115),Z1822,Z1822⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),(R Z5818 u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩,⟨Z3737,Z7078,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z162,Z4012,Z7285,Z162⟩,⟨Z980,(R Z4955 u78 78),Z980,Z980⟩,⟨Z2038,(R (R Z5524 u93 93) u100 100),Z2038,Z2038⟩,⟨(R u121 Z2956 121),Z6760,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4484 u100 100),Z7504,(R u7 Z343 7)⟩,⟨(R Z1207 u32 32),(R Z5088 u93 93),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2290 u100 100) u107 107),(R (R (R (R Z5675 u43 43) u100 100) u107 107) u115 115),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3375,Z6875,Z3375,Z3375⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4745 u78 78) u114 114),Z7660,(R u28 Z562 28)⟩,⟨Z1659,(R (R Z5216 u86 86) u114 114),Z1659,Z1659⟩,⟨(R u57 Z2518 57),(R (R Z5759 u43 43) u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3586,(R Z6987 u88 88),Z3586,Z3586⟩⟩,⟨⟨(R Z779 u32 32),(R Z4848 u100 100),Z7828,(R Z779 u32 32)⟩,⟨Z1838,(R (R Z5303 u86 86) u115 115),Z1838,Z1838⟩,⟨(R (R Z2767 u118 118) u125 125),Z5851,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3780,Z7117,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,Z7165,(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R (R (R Z4871 u43 43) u107 107) u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1922,(R Z5443 u100 100),Z1922,Z1922⟩,⟨Z2836,Z6079,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4116 u78 78),Z7326,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R (R Z5000 u78 78) u100 100),Z1023,Z1023⟩,⟨(R Z2081 u100 100),(R (R (R Z5551 u43 43) u93 93) u107 107),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u28 Z3091 28),Z6801,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4570 u115 115),Z7558,(R u65 Z430 65)⟩,⟨Z1378,(R Z5131 u100 100),Z1378,Z1378⟩,⟨(R Z2347 u125 125),(R (R Z5698 u100 100) u115 115),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3446,Z6898,Z3446,Z3446⟩⟩,⟨⟨Z602,(R (R Z4770 u86 86) u93 93),(R Z7712 u88 88),Z602⟩,⟨Z1729,(R (R Z5251 u86 86) u100 100),Z1729,Z1729⟩,⟨Z2634,Z5786,Z2634,Z2634⟩,⟨Z3647,Z7044,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R Z7204 u88 88),(R u1 Z37 1)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z4894 u115 115),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5464 u43 43) u107 107),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2875,Z6717,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4220 u43 43) u86 86) u107 107),Z7386,(R u7 Z314 7)⟩,⟨Z1083,(R Z5032 u78 78),Z1083,Z1083⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5575 u93 93) u114 114),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3232 u64 64),(R Z6832 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4618 u43 43) u107 107),Z7602,(R (R Z491 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1409 26) 28),(R (R Z5158 u43 43) u107 107),(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨(R Z2448 u107 107),(R (R Z5718 u43 43) u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3501,Z6924,Z3501,Z3501⟩⟩,⟨⟨Z663,Z4803,Z7774,Z663⟩,⟨Z1788,(R Z5267 u86 86),Z1788,Z1788⟩,⟨Z2680,(R (R (R Z5804 u43 43) u107 107) u114 114),Z2680,Z2680⟩,⟨Z3691,Z7065,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,Z7265,(R u65 Z70 65)⟩,⟨(R Z968 u115 115),(R Z4919 u78 78),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u71 Z2012 71),Z5492,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2930 u88 88) u118 118) u128 128),Z6743,(R (R (R Z2930 u88 88) u118 118) u128 128),(R (R (R Z2930 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4386 u43 43) u93 93) u107 107),Z7462,(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R (R Z5061 u86 86) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2257,(R (R (R Z5663 u43 43) u100 100) u107 107),Z2257,Z2257⟩,⟨Z3322,Z6861,Z3322,Z3322⟩⟩,⟨⟨Z548,Z4712,Z7624,Z548⟩,⟨(R Z1578 u32 32),(R Z5184 u115 115),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2489,(R Z5746 u115 115),Z2489,Z2489⟩,⟨Z3550,Z6953,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4820 u93 93) u114 114),Z7809,(R u71 Z736 71)⟩,⟨Z1826,(R (R (R Z5284 u43 43) u86 86) u107 107),Z1826,Z1826⟩,⟨(R (R Z2717 u100 100) u115 115),(R Z5829 u115 115),(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,⟨Z3754,(R Z7084 u88 88),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z166,(R Z4026 u114 114),Z7291,Z166⟩,⟨(R u28 Z984 28),(R Z4964 u78 78),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2047,(R (R Z5528 u93 93) u100 100),Z2047,Z2047⟩,⟨(R u121 Z2963 121),Z6776,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4492 u100 100) u114 114),Z7510,(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R (R Z5093 u43 43) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2294 u100 100),(R (R (R Z5679 u43 43) u100 100) u107 107),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3384,Z6880,Z3384,Z3384⟩⟩,⟨⟨Z573,(R Z4749 u78 78),Z7666,Z573⟩,⟨(R u1 Z1674 1),(R Z5220 u86 86),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2556 u114 114) u115 115),Z5765,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,⟨Z3594,Z7003,Z3594,Z3594⟩⟩,⟨⟨(R u96 Z790 96),(R Z4853 u114 114),Z7832,(R u96 Z790 96)⟩,⟨Z1879,(R Z5308 u86 86),Z1879,Z1879⟩,⟨(R u62 Z2774 62),(R (R Z5856 u114 114) u115 115),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3786,Z7137,Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,Z7145,(R u1 Z5 1)⟩,⟨(R u96 Z803 96),Z4860,Z7843,(R u96 Z803 96)⟩,⟨Z1898,(R (R Z5419 u93 93) u100 100),Z1898,Z1898⟩,⟨(R u62 Z2786 62),(R Z5861 u114 114),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z188,Z4042,Z7299,Z188⟩,⟨Z989,(R (R (R Z4973 u78 78) u93 93) u114 114),Z989,Z989⟩,⟨Z2058,(R (R Z5536 u93 93) u114 114),Z2058,Z2058⟩,⟨(R u57 Z3022 57),Z6786,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,(R Z4508 u100 100),(R Z7519 u88 88),Z387⟩,⟨(R u28 (R u26 Z1291 26) 28),Z5100,(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨(R Z2318 u46 46),(R Z5685 u100 100),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3413,Z6886,Z3413,Z3413⟩⟩,⟨⟨Z581,(R Z4756 u100 100),Z7675,Z581⟩,⟨(R u65 Z1695 65),(R (R (R (R Z5226 u43 43) u86 86) u93 93) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2584 u58 58),(R Z5775 u114 114),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3609,Z7014,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,Z7173,(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z4880,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,(R (R Z5448 u100 100) u114 114),Z1931,Z1931⟩,⟨Z2851,Z6395,Z2851,Z2851⟩⟩,⟨⟨Z269,(R (R Z4156 u43 43) u107 107),(R Z7347 u88 88),Z269⟩,⟨Z1047,(R (R Z5016 u78 78) u115 115),Z1047,Z1047⟩,⟨(R u57 Z2100 57),(R (R (R Z5557 u43 43) u93 93) u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6810,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4596 u43 43) u107 107),Z7565,(R u26 Z452 26)⟩,⟨Z1386,Z5138,Z1386,Z1386⟩,⟨(R Z2423 u43 43),(R Z5703 u100 100),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3456,Z6905,Z3456,Z3456⟩⟩,⟨⟨Z621,(R Z4776 u86 86),(R Z7721 u88 88),Z621⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5256 u86 86) u100 100),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2669,(R (R (R Z5791 u43 43) u107 107) u115 115),Z2669,Z2669⟩,⟨Z3661,Z7049,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,Z7224,(R u1 Z42 1)⟩,⟨Z932,Z4902,Z932,Z932⟩,⟨(R u7 Z1986 7),(R (R (R Z5475 u43 43) u107 107) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2884,Z6726,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z319 71),(R Z4248 u86 86),Z7398,(R u71 Z319 71)⟩,⟨(R Z1098 u30 30),(R (R (R Z5042 u78 78) u114 114) u115 115),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2166,(R Z5584 u93 93),Z2166,Z2166⟩,⟨Z3255,(R Z6838 u88 88),Z3255,Z3255⟩⟩,⟨⟨(R Z517 u43 43),Z4645,Z7608,(R Z517 u43 43)⟩,⟨Z1464,(R Z5166 u114 114),Z1464,Z1464⟩,⟨(R Z2453 u107 107),(R Z5732 u114 114),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3519,Z6932,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),(R Z4808 u115 115),Z7789,(R u7 Z707 7)⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5272 u86 86) u115 115),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2685,(R (R (R Z5810 u43 43) u107 107) u115 115),Z2685,Z2685⟩,⟨Z3710,Z7070,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3982 u86 86),Z7271,(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,(R (R Z4927 u78 78) u86 86),Z973,Z973⟩,⟨(R u71 Z2021 71),(R Z5502 u115 115),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2943 57),Z6749,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4416 u93 93),Z7478,(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z5066 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2262,(R Z5668 u100 100),Z2262,Z2262⟩,⟨Z3352,Z6867,Z3352,Z3352⟩⟩,⟨⟨Z553,(R (R Z4734 u78 78) u86 86),Z7631,Z553⟩,⟨(R u96 Z1588 96),(R (R Z5208 u86 86) u93 93),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2505 u128 128),Z5752,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3568,Z6965,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4840 u43 43) u100 100) u107 107),Z7817,(R u71 Z746 71)⟩,⟨Z1831,(R Z5295 u86 86),Z1831,Z1831⟩,⟨Z2741,(R Z5839 u114 114),Z2741,Z2741⟩,⟨Z3760,Z7101,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3805,Z7149,(R u1 Z13 1)⟩,⟨(R u1 Z814 1),Z4864,Z7848,(R u1 Z814 1)⟩,⟨Z1903,(R Z5423 u93 93),Z1903,Z1903⟩,⟨(R u62 Z2792 62),(R Z5867 u115 115),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z192 u100 100),(R (R Z4076 u78 78) u100 100),Z7305,(R Z192 u100 100)⟩,⟨Z1006,(R (R (R (R Z4993 u43 43) u78 78) u100 100) u107 107),Z1006,Z1006⟩,⟨Z2071,(R Z5543 u93 93),Z2071,Z2071⟩,⟨(R u121 Z3045 121),Z6790,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4532 u114 114),Z7539,(R u65 Z415 65)⟩,⟨(R u28 Z1343 28),(R Z5111 u93 93),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2334,(R Z5691 u100 100),Z2334,Z2334⟩,⟨Z3425,(R Z6890 u88 88),Z3425,Z3425⟩⟩,⟨⟨Z590,(R Z4762 u114 114),Z7680,Z590⟩,⟨(R u65 Z1703 65),(R (R Z5231 u86 86) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2618,(R Z5779 u115 115),Z2618,Z2618⟩,⟨Z3620,Z7024,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3840,Z7185,(R u65 Z30 65)⟩,⟨(R u26 Z875 26),Z4886,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1950 u46 46),(R Z5452 u100 100),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2859,Z6611,Z2859,Z2859⟩⟩,⟨⟨(R Z295 u78 78),Z4179,Z7374,(R Z295 u78 78)⟩,⟨(R Z1072 u86 86),(R (R (R Z5021 u43 43) u78 78) u107 107),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2119 121),(R Z5565 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6814,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z462,(R (R (R Z4600 u43 43) u107 107) u114 114),(R Z7580 u88 88),Z462⟩,⟨(R Z1390 u92 92),Z5146,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2429,(R Z5707 u100 100),Z2429,Z2429⟩,⟨Z3471,Z6912,Z3471,Z3471⟩⟩,⟨⟨(R Z647 u78 78),(R Z4780 u86 86),(R Z7730 u88 88),(R Z647 u78 78)⟩,⟨(R Z1763 u114 114),(R Z5260 u86 86),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2673,(R (R (R Z5796 u43 43) u107 107) u114 114),Z2673,Z2673⟩,⟨Z3672,Z7055,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,Z7232,(R u65 Z63 65)⟩,⟨Z942,(R (R Z4907 u78 78) u93 93),Z942,Z942⟩,⟨(R u7 Z1993 7),(R (R Z5479 u43 43) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2899 u64 64),Z6733,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4334 u43 43) u107 107),Z7405,(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R (R Z5046 u78 78) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5655 u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6851,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z525,(R (R Z4674 u114 114) u115 115),Z7613,Z525⟩,⟨(R Z1472 u30 30),(R Z5173 u115 115),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2463,Z5737,Z2463,Z2463⟩,⟨Z3530,Z6938,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z716 7),Z4812,Z7800,(R u7 Z716 7)⟩,⟨Z1819,(R (R (R Z5277 u43 43) u86 86) u107 107),Z1819,Z1819⟩,⟨Z2691,(R (R Z5815 u43 43) u107 107),Z2691,Z2691⟩,⟨Z3729,Z7075,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4002 u100 100),Z7278,(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,(R (R Z4934 u78 78) u86 86),Z977,Z977⟩,⟨Z2030,(R (R Z5521 u93 93) u100 100),Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z6757,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4476 u100 100),(R Z7490 u88 88),(R u7 Z340 7)⟩,⟨(R Z1203 u32 32),(R Z5070 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2284,(R (R (R Z5672 u43 43) u100 100) u107 107),Z2284,Z2284⟩,⟨Z3359,Z6871,Z3359,Z3359⟩⟩,⟨⟨Z557,(R Z4741 u78 78),(R Z7641 u88 88),Z557⟩,⟨(R Z1605 u93 93),(R (R (R Z5213 u43 43) u86 86) u107 107),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u57 Z2512 57),(R (R (R Z5756 u43 43) u107 107) u115 115),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3582,Z6978,Z3582,Z3582⟩⟩,⟨⟨Z758,(R (R Z4844 u100 100) u115 115),Z7824,Z758⟩,⟨Z1835,(R (R Z5300 u86 86) u114 114),Z1835,Z1835⟩,⟨Z2761,(R Z5845 u115 115),Z2761,Z2761⟩,⟨Z3775,Z7112,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,Z7157,(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R (R Z4868 u43 43) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1919,(R Z5428 u93 93),Z1919,Z1919⟩,⟨Z2830,Z5872,Z2830,Z2830⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4088 u43 43) u78 78) u107 107),Z7317,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1019 u88 88),(R (R (R Z4997 u78 78) u100 100) u115 115),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2078 u100 100),(R Z5547 u93 93),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3071,Z6798,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4554 u43 43) u107 107),Z7547,(R u65 Z424 65)⟩,⟨Z1352,(R Z5128 u100 100),Z1352,Z1352⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5695 u100 100) u114 114),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3441,Z6895,Z3441,Z3441⟩⟩,⟨⟨(R Z597 u92 92),Z4766,(R Z7705 u88 88),(R Z597 u92 92)⟩,⟨Z1723,(R (R Z5248 u86 86) u100 100),Z1723,Z1723⟩,⟨Z2623,Z5783,Z2623,Z2623⟩,⟨Z3642,Z7037,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,Z7198,(R u65 Z34 65)⟩,⟨Z887,(R Z4891 u114 114),Z887,Z887⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5458 u114 114),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2872 u115 115),Z6713,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4205 u86 86) u100 100),Z7383,(R u7 Z305 7)⟩,⟨Z1079,(R (R (R Z5026 u43 43) u78 78) u107 107),Z1079,Z1079⟩,⟨Z2136,(R Z5571 u93 93),Z2136,Z2136⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6823,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4610 u43 43) u107 107),(R Z7586 u88 88),(R Z488 u78 78)⟩,⟨(R u28 (R u26 Z1397 26) 28),Z5155,(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨Z2437,Z5714,Z2437,Z2437⟩,⟨Z3489,Z6920,Z3489,Z3489⟩⟩,⟨⟨Z653,(R Z4799 u93 93),Z7770,Z653⟩,⟨Z1771,(R Z5264 u86 86),Z1771,Z1771⟩,⟨Z2677,(R (R Z5801 u43 43) u107 107),Z2677,Z2677⟩,⟨Z3682,Z7061,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,Z7260,(R u65 Z67 65)⟩,⟨Z964,(R (R (R Z4912 u43 43) u78 78) u107 107),Z964,Z964⟩,⟨Z1998,(R Z5489 u115 115),Z1998,Z1998⟩,⟨(R (R (R Z2926 u88 88) u118 118) u128 128),Z6740,(R (R (R Z2926 u88 88) u118 118) u128 128),(R (R (R Z2926 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4350 u115 115),Z7428,(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R Z5056 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,(R Z5659 u100 100),Z2254,Z2254⟩,⟨Z3317,Z6858,Z3317,Z3317⟩⟩,⟨⟨(R Z544 u107 107),(R Z4688 u114 114),Z7620,(R Z544 u107 107)⟩,⟨(R Z1574 u32 32),(R Z5180 u114 114),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5741 u114 114),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3546,Z6944,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4817 u43 43) u93 93) u107 107),Z7804,(R u7 Z723 7)⟩,⟨Z1823,(R (R (R Z5281 u43 43) u86 86) u107 107),Z1823,Z1823⟩,⟨(R (R Z2714 u114 114) u115 115),(R Z5825 u114 114),(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩,⟨Z3738,Z7079,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4014 u43 43) u107 107),Z7286,Z163⟩,⟨(R u28 Z981 28),(R Z4956 u78 78),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2041,(R (R Z5525 u93 93) u100 100),Z2041,Z2041⟩,⟨(R u121 Z2957 121),Z6761,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4485 u100 100),Z7506,(R u7 Z344 7)⟩,⟨(R Z1208 u32 32),(R Z5090 u100 100),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2291 u107 107),(R (R (R Z5676 u43 43) u100 100) u107 107),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3376,Z6876,Z3376,Z3376⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4746 u78 78) u115 115),Z7661,(R u28 Z563 28)⟩,⟨(R u1 Z1663 1),(R (R Z5217 u86 86) u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2521 57),(R (R Z5760 u43 43) u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3589,(R Z6988 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z780,Z4849,Z7829,Z780⟩,⟨Z1844,(R (R Z5304 u86 86) u115 115),Z1844,Z1844⟩,⟨(R (R Z2769 u118 118) u125 125),Z5852,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3782,(R Z7122 u88 88),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,Z7167,(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R (R Z4873 u43 43) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1923,(R Z5444 u100 100),Z1923,Z1923⟩,⟨Z2839,Z6095,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4130,Z7329,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,(R Z5002 u78 78),Z1032,Z1032⟩,⟨(R Z2082 u100 100),(R (R (R Z5552 u43 43) u93 93) u107 107),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6803,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4584,Z7559,(R u65 Z431 65)⟩,⟨Z1379,(R (R Z5132 u100 100) u114 114),Z1379,Z1379⟩,⟨Z2401,(R (R Z5699 u100 100) u115 115),Z2401,Z2401⟩,⟨Z3447,Z6899,Z3447,Z3447⟩⟩,⟨⟨Z605,(R (R Z4772 u86 86) u100 100),(R Z7713 u88 88),Z605⟩,⟨Z1734,(R (R (R Z5252 u86 86) u100 100) u114 114),Z1734,Z1734⟩,⟨Z2635,Z5787,Z2635,Z2635⟩,⟨Z3649,Z7045,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,Z7209,(R u1 Z38 1)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z4895 u115 115),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5466,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2876 u115 115),Z6719,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4228 u86 86),Z7389,(R u7 Z315 7)⟩,⟨Z1086,(R Z5033 u78 78),Z1086,Z1086⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5576 u93 93) u114 114),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3233 u64 64),(R Z6833 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4619 u43 43) u107 107),Z7603,(R (R Z492 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1410 26) 28),(R (R (R Z5159 u43 43) u107 107) u114 114),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨(R Z2449 u107 107),(R (R (R Z5719 u43 43) u107 107) u114 114),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3503,Z6925,Z3503,Z3503⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4804 u43 43) u107 107),Z7776,(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1789 u43 43),(R (R (R Z5268 u43 43) u86 86) u107 107),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2681,(R (R (R Z5805 u43 43) u107 107) u114 114),Z2681,Z2681⟩,⟨Z3694,Z7066,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3927 u100 100),Z7266,(R u65 Z71 65)⟩,⟨(R Z969 u115 115),(R Z4920 u78 78),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u71 Z2013 71),(R (R Z5494 u114 114) u115 115),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2938 57),Z6744,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4388 u43 43) u93 93) u107 107),Z7466,(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z5062 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2258,(R Z5664 u100 100),Z2258,Z2258⟩,⟨Z3326,Z6862,Z3326,Z3326⟩⟩,⟨⟨(R u28 Z549 28),Z4716,Z7625,(R u28 Z549 28)⟩,⟨Z1579,(R Z5185 u115 115),Z1579,Z1579⟩,⟨Z2498,Z5747,Z2498,Z2498⟩,⟨Z3551,Z6954,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z739 71),(R Z4823 u93 93),Z7810,(R u71 Z739 71)⟩,⟨Z1827,(R Z5289 u86 86),Z1827,Z1827⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z5830 u115 115),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3756,Z7087,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z178,(R Z4028 u114 114),Z7293,Z178⟩,⟨(R u28 Z985 28),(R Z4965 u78 78),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2052,(R (R Z5529 u93 93) u100 100),Z2052,Z2052⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6779,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4494 u100 100) u115 115),(R Z7514 u88 88),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),Z5094,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R (R Z5681 u100 100) u114 114),Z2295,Z2295⟩,⟨Z3385,Z6881,Z3385,Z3385⟩⟩,⟨⟨Z574,(R Z4750 u78 78),Z7667,Z574⟩,⟨(R u1 Z1675 1),(R Z5221 u86 86),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2573,(R Z5768 u114 114),Z2573,Z2573⟩,⟨Z3595,Z7008,Z3595,Z3595⟩⟩,⟨⟨Z791,(R Z4854 u115 115),Z7833,Z791⟩,⟨Z1893,(R Z5309 u86 86),Z1893,Z1893⟩,⟨(R u62 Z2777 62),(R Z5857 u114 114),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3787,Z7138,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3800,Z7146,(R u1 Z6 1)⟩,⟨(R u96 Z804 96),Z4861,Z7844,(R u96 Z804 96)⟩,⟨Z1899,(R Z5420 u93 93),Z1899,Z1899⟩,⟨(R u62 Z2787 62),(R Z5862 u114 114),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R Z189 u100 100),Z4044,Z7300,(R Z189 u100 100)⟩,⟨(R u28 Z990 28),(R (R Z4977 u78 78) u93 93),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2059,(R Z5540 u93 93),Z2059,Z2059⟩,⟨(R u57 Z3029 57),Z6787,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4520 u43 43) u107 107),(R Z7520 u88 88),(R u1 Z389 1)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R (R Z5103 u93 93) u100 100),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨(R Z2319 u46 46),(R (R Z5687 u100 100) u114 114),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3415,Z6887,Z3415,Z3415⟩⟩,⟨⟨Z583,Z4758,Z7676,Z583⟩,⟨(R u65 Z1698 65),(R (R Z5227 u86 86) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u58 58),(R Z5776 u114 114),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3610,Z7016,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3835,Z7176,(R u65 Z27 65)⟩,⟨Z859,(R Z4883 u114 114),Z859,Z859⟩,⟨Z1937,(R (R Z5449 u100 100) u115 115),Z1937,Z1937⟩,⟨Z2853,Z6471,Z2853,Z2853⟩⟩,⟨⟨Z270,(R Z4170 u115 115),Z7364,Z270⟩,⟨Z1049,(R Z5017 u78 78),Z1049,Z1049⟩,⟨(R u57 Z2102 57),(R (R (R Z5558 u43 43) u93 93) u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3121 u92 92) u122 122),Z6811,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z453,(R (R (R Z4597 u43 43) u107 107) u114 114),Z7569,Z453⟩,⟨Z1387,(R (R Z5139 u43 43) u107 107),Z1387,Z1387⟩,⟨Z2425,(R Z5704 u100 100),Z2425,Z2425⟩,⟨Z3458,(R Z6906 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z623,(R Z4777 u86 86),(R Z7722 u88 88),Z623⟩,⟨(R Z1760 u100 100),(R (R Z5257 u86 86) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2670,(R (R Z5793 u43 43) u107 107),Z2670,Z2670⟩,⟨Z3663,Z7050,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,Z7225,(R u1 Z44 1)⟩,⟨Z938,Z4903,Z938,Z938⟩,⟨(R u7 Z1987 7),(R (R (R Z5476 u43 43) u107 107) u115 115),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2885,Z6728,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z320 71),(R Z4252 u86 86),Z7399,(R u71 Z320 71)⟩,⟨(R Z1101 u30 30),(R (R Z5043 u78 78) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2177,(R Z5586 u93 93),Z2177,Z2177⟩,⟨Z3256,Z6848,Z3256,Z3256⟩⟩,⟨⟨(R Z518 u43 43),Z4648,Z7609,(R Z518 u43 43)⟩,⟨(R Z1469 u30 30),(R Z5167 u115 115),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2454,(R Z5733 u115 115),Z2454,Z2454⟩,⟨Z3521,Z6933,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z710 7),Z4809,Z7791,(R u7 Z710 7)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),(R Z5274 u86 86),(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨Z2686,(R (R Z5812 u43 43) u107 107),Z2686,Z2686⟩,⟨Z3712,(R Z7071 u88 88),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3984 u86 86),Z7272,(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,(R (R (R (R Z4928 u43 43) u78 78) u86 86) u107 107),Z974,Z974⟩,⟨(R u71 Z2022 71),Z5503,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2944 57),Z6750,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4470 u100 100),Z7480,(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R (R Z5067 u86 86) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2264 u43 43),(R Z5669 u100 100),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3353,Z6868,Z3353,Z3353⟩⟩,⟨⟨(R u28 Z554 28),(R Z4736 u78 78),Z7632,(R u28 Z554 28)⟩,⟨(R u96 Z1589 96),(R (R Z5210 u86 86) u100 100),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z5753 u43 43) u107 107),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3569,Z6966,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z748 71),(R Z4841 u100 100),Z7818,(R u71 Z748 71)⟩,⟨Z1832,(R Z5296 u86 86),Z1832,Z1832⟩,⟨Z2744,(R Z5840 u114 114),Z2744,Z2744⟩,⟨Z3761,Z7106,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,Z7152,(R u1 Z14 1)⟩,⟨(R u1 Z817 1),Z4865,Z7849,(R u1 Z817 1)⟩,⟨Z1905,(R Z5424 u93 93),Z1905,Z1905⟩,⟨Z2825,(R Z5868 u115 115),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4082 u78 78),Z7308,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1012,(R (R Z4994 u78 78) u100 100),Z1012,Z1012⟩,⟨Z2072,(R Z5544 u93 93),Z2072,Z2072⟩,⟨(R u121 Z3048 121),Z6793,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4536 u115 115),Z7541,(R u65 Z418 65)⟩,⟨(R u28 Z1346 28),(R Z5113 u93 93),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2336,(R Z5692 u100 100),Z2336,Z2336⟩,⟨Z3427,Z6892,Z3427,Z3427⟩⟩,⟨⟨(R Z593 u92 92),(R Z4763 u115 115),Z7682,(R Z593 u92 92)⟩,⟨(R u65 Z1704 65),(R (R Z5232 u86 86) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,(R Z5780 u115 115),Z2619,Z2619⟩,⟨Z3632,Z7026,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3841,Z7188,(R u65 Z31 65)⟩,⟨Z877,Z4888,Z877,Z877⟩,⟨Z1951,Z5454,Z1951,Z1951⟩,⟨Z2860,Z6675,Z2860,Z2860⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4181,Z7375,(R (R Z297 u78 78) u86 86)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R (R Z5022 u43 43) u78 78) u107 107),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2126 121),(R (R Z5566 u93 93) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6815,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z470,(R (R (R Z4602 u43 43) u107 107) u115 115),(R Z7581 u88 88),Z470⟩,⟨(R Z1391 u92 92),(R (R Z5148 u43 43) u107 107),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2430,(R (R Z5708 u43 43) u107 107),Z2430,Z2430⟩,⟨Z3472,Z6914,Z3472,Z3472⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4781 u86 86),(R Z7731 u88 88),(R (R Z649 u78 78) u93 93)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5261 u86 86),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2674,(R (R (R Z5797 u43 43) u107 107) u115 115),Z2674,Z2674⟩,⟨Z3674,Z7056,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,Z7233,(R u65 Z64 65)⟩,⟨Z943,(R (R Z4909 u78 78) u100 100),Z943,Z943⟩,⟨(R u7 Z1995 7),(R (R Z5480 u43 43) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2900 u64 64),Z6734,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4336 u43 43) u107 107),Z7408,(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R (R Z5049 u78 78) u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5656 u100 100),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6852,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z540,(R (R Z4676 u114 114) u115 115),Z7615,Z540⟩,⟨Z1553,Z5177,Z1553,Z1553⟩,⟨Z2472,(R (R Z5738 u114 114) u115 115),Z2472,Z2472⟩,⟨Z3531,Z6939,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4814 u93 93) u100 100),Z7801,(R u7 Z719 7)⟩,⟨Z1820,(R (R (R Z5278 u43 43) u86 86) u107 107),Z1820,Z1820⟩,⟨Z2692,(R (R Z5816 u43 43) u107 107),Z2692,Z2692⟩,⟨Z3733,Z7076,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z141,(R Z4004 u100 100),Z7279,Z141⟩,⟨(R u28 Z978 28),(R (R Z4935 u78 78) u86 86),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2033,(R (R Z5522 u93 93) u100 100),Z2033,Z2033⟩,⟨(R (R u57 Z2948 57) u58 58),Z6758,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4478 u43 43) u100 100) u107 107),Z7495,(R u7 Z341 7)⟩,⟨(R Z1204 u32 32),(R Z5071 u86 86),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2287,(R (R (R Z5673 u43 43) u100 100) u107 107),Z2287,Z2287⟩,⟨Z3372,Z6873,Z3372,Z3372⟩⟩,⟨⟨(R u28 Z558 28),(R (R (R Z4742 u43 43) u78 78) u107 107),Z7654,(R u28 Z558 28)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5214 u86 86),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u57 Z2515 57),(R (R Z5757 u43 43) u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3583,Z6980,Z3583,Z3583⟩⟩,⟨⟨Z762,(R Z4846 u100 100),Z7825,Z762⟩,⟨Z1836,(R (R Z5301 u86 86) u114 114),Z1836,Z1836⟩,⟨Z2764,Z5848,Z2764,Z2764⟩,⟨Z3776,Z7114,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,Z7158,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R (R Z4869 u43 43) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1920,(R Z5429 u93 93),Z1920,Z1920⟩,⟨Z2831,Z6031,Z2831,Z2831⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4096 u78 78),Z7318,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z4998 u78 78) u100 100),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R Z2079 u100 100),(R Z5549 u93 93),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u28 Z3080 28),Z6799,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4556 u43 43) u107 107),Z7549,(R u65 Z427 65)⟩,⟨Z1358,(R (R (R Z5129 u43 43) u100 100) u107 107),Z1358,Z1358⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5696 u100 100) u114 114),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3443,Z6896,Z3443,Z3443⟩⟩,⟨⟨(R Z598 u92 92),Z4767,(R Z7706 u88 88),(R Z598 u92 92)⟩,⟨Z1724,(R (R (R (R Z5249 u43 43) u86 86) u100 100) u107 107),Z1724,Z1724⟩,⟨Z2630,Z5784,Z2630,Z2630⟩,⟨Z3644,Z7038,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z3860,Z7199,Z35⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4892 u114 114),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R Z1973 u118 118),(R Z5459 u115 115),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2873 u115 115),Z6715,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4208 u86 86) u100 100),Z7384,(R u7 Z306 7)⟩,⟨Z1080,(R (R (R Z5027 u43 43) u78 78) u107 107),Z1080,Z1080⟩,⟨Z2145,(R (R Z5573 u93 93) u114 114),Z2145,Z2145⟩,⟨Z3211,Z6824,Z3211,Z3211⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4614 u43 43) u107 107),Z7599,(R (R Z489 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1398 26) 28),Z5156,(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨Z2441,Z5715,Z2441,Z2441⟩,⟨Z3498,(R Z6921 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z654,(R Z4801 u100 100),Z7771,Z654⟩,⟨Z1777,(R Z5265 u86 86),Z1777,Z1777⟩,⟨Z2678,(R (R (R (R Z5802 u43 43) u107 107) u114 114) u115 115),Z2678,Z2678⟩,⟨Z3689,Z7062,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,Z7262,(R u65 Z68 65)⟩,⟨(R Z966 u115 115),(R Z4914 u78 78),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u71 Z2007 71),Z5490,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2927 u88 88) u118 118),Z6741,(R (R Z2927 u88 88) u118 118),(R (R Z2927 u88 88) u118 118)⟩⟩,⟨⟨(R u71 Z329 71),Z4362,(R Z7438 u88 88),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R Z5058 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2255,(R Z5660 u100 100),Z2255,Z2255⟩,⟨Z3318,Z6859,Z3318,Z3318⟩⟩,⟨⟨(R Z545 u107 107),(R Z4696 u115 115),Z7621,(R Z545 u107 107)⟩,⟨(R Z1576 u32 32),(R Z5181 u114 114),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2485,(R Z5742 u114 114),Z2485,Z2485⟩,⟨Z3547,Z6951,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z725 7),(R Z4818 u93 93),Z7806,(R u7 Z725 7)⟩,⟨Z1824,(R (R (R Z5282 u43 43) u86 86) u107 107),Z1824,Z1824⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),(R Z5826 u114 114),(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,⟨Z3739,Z7080,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4016 u43 43) u107 107),Z7287,Z164⟩,⟨Z982,(R (R (R Z4957 u43 43) u78 78) u107 107),Z982,Z982⟩,⟨Z2042,(R (R (R Z5526 u93 93) u100 100) u114 114),Z2042,Z2042⟩,⟨(R u121 Z2961 121),Z6764,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4487 u100 100),Z7507,(R u71 Z361 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5091,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2292 u100 100) u107 107),(R (R (R Z5677 u43 43) u100 100) u107 107),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3378,Z6878,Z3378,Z3378⟩⟩,⟨⟨(R u28 Z565 28),(R Z4747 u78 78),Z7662,(R u28 Z565 28)⟩,⟨(R u1 Z1666 1),(R Z5218 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),(R Z5763 u115 115),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3591,(R Z6990 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4850 u43 43) u107 107),Z7830,(R Z783 u32 32)⟩,⟨Z1871,(R (R Z5305 u86 86) u115 115),Z1871,Z1871⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z5854 u114 114) u115 115),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3783,(R Z7124 u88 88),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,Z7168,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R (R Z4874 u43 43) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R (R (R Z5445 u43 43) u100 100) u107 107),Z1924,Z1924⟩,⟨Z2842,Z6155,Z2842,Z2842⟩⟩,⟨⟨Z247,(R Z4142 u100 100),Z7334,Z247⟩,⟨Z1041,(R (R Z5006 u78 78) u114 114),Z1041,Z1041⟩,⟨Z2083,(R (R (R (R Z5553 u43 43) u93 93) u107 107) u114 114),Z2083,Z2083⟩,⟨Z3105,Z6804,Z3105,Z3105⟩⟩,⟨⟨Z436,(R (R Z4590 u43 43) u107 107),Z7561,Z436⟩,⟨Z1381,(R (R Z5133 u100 100) u115 115),Z1381,Z1381⟩,⟨Z2404,(R (R Z5700 u100 100) u115 115),Z2404,Z2404⟩,⟨Z3451,Z6900,Z3451,Z3451⟩⟩,⟨⟨Z609,(R Z4773 u86 86),(R Z7718 u88 88),Z609⟩,⟨Z1735,(R (R (R Z5253 u86 86) u100 100) u115 115),Z1735,Z1735⟩,⟨Z2666,Z5788,Z2666,Z2666⟩,⟨Z3651,Z7046,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,Z7212,(R u1 Z39 1)⟩,⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R Z4896 u115 115),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨Z1977,Z5471,Z1977,Z1977⟩,⟨(R Z2877 u115 115),(R Z6720 u88 88),(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4232 u86 86) u114 114),Z7390,(R u7 Z316 7)⟩,⟨Z1088,(R (R Z5036 u78 78) u114 114),Z1088,Z1088⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5579 u93 93) u115 115),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3234 u64 64),(R Z6834 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z499,(R (R Z4620 u43 43) u107 107),Z7605,Z499⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R (R Z5160 u43 43) u107 107) u115 115),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R Z2450 u107 107),(R (R Z5722 u43 43) u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3505,Z6926,Z3505,Z3505⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4805,Z7777,(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1790 u43 43),(R Z5269 u86 86),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2682,(R (R (R Z5806 u43 43) u107 107) u114 114),Z2682,Z2682⟩,⟨Z3696,Z7067,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3974 u78 78),Z7267,(R u7 (R u1 Z89 1) 7)⟩,⟨Z970,(R (R Z4922 u78 78) u86 86),Z970,Z970⟩,⟨(R u71 Z2016 71),(R Z5495 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),Z6745,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4392 u93 93),Z7474,(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R Z5063 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2259,(R Z5665 u100 100),Z2259,Z2259⟩,⟨Z3335,Z6864,Z3335,Z3335⟩⟩,⟨⟨Z550,Z4724,Z7626,Z550⟩,⟨(R u96 Z1584 96),Z5188,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5748,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3563,Z6955,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z740 71),(R Z4824 u93 93),Z7813,(R u71 Z740 71)⟩,⟨Z1828,(R Z5290 u86 86),Z1828,Z1828⟩,⟨Z2719,Z5833,Z2719,Z2719⟩,⟨Z3757,Z7089,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z179,(R Z4030 u115 115),Z7294,Z179⟩,⟨Z986,(R (R (R Z4967 u78 78) u93 93) u100 100),Z986,Z986⟩,⟨Z2053,(R (R Z5530 u93 93) u100 100),Z2053,Z2053⟩,⟨Z3018,Z6780,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4496 u100 100) u115 115),(R Z7516 u88 88),(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),Z5095,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,(R (R Z5682 u100 100) u115 115),Z2310,Z2310⟩,⟨Z3386,Z6882,Z3386,Z3386⟩⟩,⟨⟨Z576,(R Z4751 u86 86),Z7668,Z576⟩,⟨(R u65 Z1689 65),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,(R Z5769 u115 115),Z2576,Z2576⟩,⟨Z3596,Z7010,Z3596,Z3596⟩⟩,⟨⟨(R u96 Z794 96),Z4856,Z7834,(R u96 Z794 96)⟩,⟨Z1894,(R Z5310 u86 86),Z1894,Z1894⟩,⟨(R u62 Z2780 62),(R Z5858 u114 114),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3789,Z7139,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3801,Z7147,(R u1 Z7 1)⟩,⟨(R Z806 u78 78),(R Z4862 u114 114),Z7846,(R Z806 u78 78)⟩,⟨Z1900,(R Z5421 u93 93),Z1900,Z1900⟩,⟨(R u62 Z2789 62),(R Z5864 u115 115),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4062 u78 78),Z7301,(R Z190 u100 100)⟩,⟨Z999,(R (R Z4991 u78 78) u100 100),Z999,Z999⟩,⟨Z2064,(R Z5541 u93 93),Z2064,Z2064⟩,⟨(R u57 Z3031 57),Z6788,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4528,Z7533,(R u1 Z392 1)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R Z5105 u93 93),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨(R Z2320 u46 46),(R (R Z5688 u100 100) u115 115),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3422,Z6888,Z3422,Z3422⟩⟩,⟨⟨Z585,(R (R Z4759 u43 43) u107 107),Z7677,Z585⟩,⟨(R u65 Z1700 65),(R (R Z5228 u86 86) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2586 u58 58),(R Z5777 u114 114),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3611,Z7022,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3837,Z7179,(R u65 Z28 65)⟩,⟨Z864,(R Z4884 u115 115),Z864,Z864⟩,⟨(R Z1945 u46 46),(R Z5450 u100 100),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2854,(R Z6511 u88 88),Z2854,Z2854⟩⟩,⟨⟨Z286,Z4176,Z7367,Z286⟩,⟨Z1062,(R Z5019 u78 78),Z1062,Z1062⟩,⟨(R u121 Z2115 121),(R (R Z5560 u93 93) u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6812,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4598 u43 43) u107 107) u114 114),Z7570,(R u26 Z456 26)⟩,⟨(R Z1388 u92 92),(R Z5142 u114 114),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2426 u43 43),(R Z5705 u100 100),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3469,Z6909,Z3469,Z3469⟩⟩,⟨⟨Z625,(R (R Z4778 u86 86) u114 114),(R Z7724 u88 88),Z625⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5258 u86 86),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2671,(R (R Z5794 u43 43) u107 107),Z2671,Z2671⟩,⟨Z3665,Z7052,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R Z7227 u88 88),(R u1 Z45 1)⟩,⟨Z940,(R (R Z4904 u78 78) u86 86),Z940,Z940⟩,⟨(R u7 Z1990 7),(R (R Z5477 u43 43) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2888,Z6731,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z321 71),(R Z4322 u100 100),(R Z7400 u88 88),(R u71 Z321 71)⟩,⟨Z1129,(R (R Z5044 u78 78) u114 114),Z1129,Z1129⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5653 u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3257,Z6849,Z3257,Z3257⟩⟩,⟨⟨(R Z519 u43 43),(R Z4652 u114 114),Z7610,(R Z519 u43 43)⟩,⟨(R Z1470 u30 30),Z5168,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2459,Z5735,Z2459,Z2459⟩,⟨Z3522,Z6934,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z713 7),Z4810,Z7798,(R u7 Z713 7)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),(R Z5275 u86 86),(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨Z2688,(R (R Z5813 u43 43) u107 107),Z2688,Z2688⟩,⟨Z3713,Z7073,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3990,Z7273,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z975 28),(R (R Z4930 u78 78) u86 86),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2023 71),Z5505,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),Z6751,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4472 u100 100),Z7483,(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R (R Z5068 u86 86) u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2280,(R Z5670 u100 100),Z2280,Z2280⟩,⟨Z3355,Z6869,Z3355,Z3355⟩⟩,⟨⟨Z555,(R (R Z4737 u78 78) u93 93),(R Z7637 u88 88),Z555⟩,⟨Z1597,(R Z5211 u86 86),Z1597,Z1597⟩,⟨Z2507,(R (R Z5754 u43 43) u107 107),Z2507,Z2507⟩,⟨Z3570,Z6968,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z749 71),(R Z4842 u100 100),Z7819,(R u71 Z749 71)⟩,⟨Z1833,(R Z5297 u86 86),Z1833,Z1833⟩,⟨Z2757,(R Z5842 u114 114),Z2757,Z2757⟩,⟨Z3762,(R Z7107 u88 88),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3818,Z7153,(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z4866,Z7850,(R u1 Z823 1)⟩,⟨Z1911,(R (R Z5425 u93 93) u114 114),Z1911,Z1911⟩,⟨Z2826,Z5869,Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4084 u78 78),(R Z7309 u88 88),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R Z4995 u78 78) u100 100),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2076,(R (R Z5545 u93 93) u114 114),Z2076,Z2076⟩,⟨(R u121 Z3057 121),Z6794,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4541,Z7543,(R u65 Z421 65)⟩,⟨(R u28 Z1347 28),(R Z5114 u93 93),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2339,(R (R (R Z5693 u100 100) u114 114) u115 115),Z2339,Z2339⟩,⟨Z3428,Z6893,Z3428,Z3428⟩⟩,⟨⟨(R Z595 u92 92),Z4764,(R Z7699 u88 88),(R Z595 u92 92)⟩,⟨Z1706,(R (R Z5233 u86 86) u93 93),Z1706,Z1706⟩,⟨Z2620,(R Z5781 u115 115),Z2620,Z2620⟩,⟨Z3633,Z7028,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,Z7196,(R u65 Z32 65)⟩,⟨(R u26 Z879 26),(R (R Z4889 u114 114) u115 115),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1957,(R (R Z5455 u43 43) u107 107),Z1957,Z1957⟩,⟨Z2865,Z6683,Z2865,Z2865⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4182,Z7377,(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R (R (R Z5023 u43 43) u78 78) u107 107) u114 114),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2128 121),(R (R Z5567 u93 93) u115 115),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6816,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z481,(R (R (R Z4603 u43 43) u107 107) u115 115),(R Z7582 u88 88),Z481⟩,⟨(R Z1392 u92 92),(R Z5151 u114 114),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2431,(R Z5711 u114 114),Z2431,Z2431⟩,⟨Z3473,Z6918,Z3473,Z3473⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4782 u86 86),(R Z7732 u88 88),(R (R Z650 u78 78) u93 93)⟩,⟨Z1765,(R (R Z5262 u86 86) u114 114),Z1765,Z1765⟩,⟨Z2675,(R (R Z5799 u43 43) u107 107),Z2675,Z2675⟩,⟨Z3675,Z7059,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R Z7242 u88 88),(R u65 Z65 65)⟩,⟨Z945,(R Z4910 u78 78),Z945,Z945⟩,⟨(R u7 Z1996 7),Z5487,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2904 u64 64),(R Z6737 u88 88),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4340,(R Z7412 u88 88),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R Z5052 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,(R (R Z5657 u100 100) u114 114),Z2242,Z2242⟩,⟨(R (R Z3261 u125 125) u128 128),Z6856,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4680 u114 114),Z7618,(R Z541 u107 107)⟩,⟨Z1564,(R (R Z5178 u114 114) u115 115),Z1564,Z1564⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5739 u114 114),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3534,Z6940,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z720 7),(R Z4815 u93 93),Z7802,(R u7 Z720 7)⟩,⟨Z1821,(R (R (R (R Z5279 u43 43) u86 86) u107 107) u114 114),Z1821,Z1821⟩,⟨Z2710,(R Z5817 u114 114),Z2710,Z2710⟩,⟨Z3735,Z7077,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z156,Z4010,Z7284,Z156⟩,⟨(R u28 Z979 28),(R (R Z4954 u78 78) u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2036,(R (R (R (R Z5523 u43 43) u93 93) u100 100) u107 107),Z2036,Z2036⟩,⟨(R u121 Z2955 121),Z6759,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4480 u43 43) u100 100) u107 107),Z7499,(R u7 Z342 7)⟩,⟨Z1205,(R Z5072 u86 86),Z1205,Z1205⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R (R (R Z5674 u43 43) u100 100) u107 107) u114 114),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3373,Z6874,Z3373,Z3373⟩⟩,⟨⟨(R u28 Z560 28),(R Z4743 u78 78),Z7659,(R u28 Z560 28)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128),(R Z5215 u86 86),(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128)⟩,⟨(R u57 Z2516 57),(R (R Z5758 u43 43) u107 107),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3585,(R Z6986 u88 88),Z3585,Z3585⟩⟩,⟨⟨Z771,(R Z4847 u100 100),Z7827,Z771⟩,⟨Z1837,(R (R Z5302 u86 86) u114 114),Z1837,Z1837⟩,⟨(R (R Z2766 u118 118) u125 125),Z5850,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3778,Z7115,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,Z7164,(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R (R (R Z4870 u43 43) u107 107) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1921,(R Z5430 u93 93),Z1921,Z1921⟩,⟨Z2833,Z6047,Z2833,Z2833⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4113 u78 78),Z7320,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1022 u88 88) u92 92),(R (R Z4999 u78 78) u100 100),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2080,(R Z5550 u93 93),Z2080,Z2080⟩,⟨(R u28 Z3081 28),Z6800,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u65 Z428 65),Z4564,Z7550,(R u65 Z428 65)⟩,⟨Z1359,(R Z5130 u100 100),Z1359,Z1359⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5697 u100 100) u114 114),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3445,Z6897,Z3445,Z3445⟩⟩,⟨⟨Z599,(R Z4769 u86 86),(R Z7707 u88 88),Z599⟩,⟨Z1726,(R (R Z5250 u86 86) u100 100),Z1726,Z1726⟩,⟨Z2632,Z5785,Z2632,Z2632⟩,⟨Z3645,Z7040,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,Z7203,(R u1 Z36 1)⟩,⟨(R (R (R Z912 u86 86) u90 90) u114 114),(R Z4893 u114 114),(R (R (R Z912 u86 86) u90 90) u114 114),(R (R (R Z912 u86 86) u90 90) u114 114)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5462,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2874 u115 115),Z6716,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4218 u43 43) u86 86) u107 107),Z7385,(R u7 Z308 7)⟩,⟨Z1082,(R (R (R Z5028 u43 43) u78 78) u107 107),Z1082,Z1082⟩,⟨Z2151,(R (R Z5574 u93 93) u114 114),Z2151,Z2151⟩,⟨Z3231,(R Z6831 u88 88),Z3231,Z3231⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4616 u43 43) u107 107),Z7600,(R Z490 u90 90)⟩,⟨(R u28 (R u26 Z1408 26) 28),(R (R Z5157 u43 43) u107 107),(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨Z2443,Z5716,Z2443,Z2443⟩,⟨Z3500,Z6923,Z3500,Z3500⟩⟩,⟨⟨Z657,Z4802,Z7772,Z657⟩,⟨(R Z1787 u43 43),(R Z5266 u86 86),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2679,(R (R (R Z5803 u43 43) u107 107) u114 114),Z2679,Z2679⟩,⟨Z3690,Z7063,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,Z7263,(R u65 Z69 65)⟩,⟨(R Z967 u115 115),(R (R Z4915 u78 78) u114 114),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u71 Z2010 71),Z5491,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2928 u88 88) u118 118) u128 128),Z6742,(R (R (R Z2928 u88 88) u118 118) u128 128),(R (R (R Z2928 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4376 u93 93) u100 100),Z7455,(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R (R Z5059 u86 86) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2256,(R Z5661 u100 100),Z2256,Z2256⟩,⟨Z3319,Z6860,Z3319,Z3319⟩⟩,⟨⟨Z546,(R Z4704 u115 115),Z7623,Z546⟩,⟨(R Z1577 u32 32),(R Z5182 u114 114),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2487,(R Z5745 u115 115),Z2487,Z2487⟩,⟨Z3548,Z6952,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z733 71),(R Z4819 u93 93),Z7808,(R u71 Z733 71)⟩,⟨Z1825,(R (R (R Z5283 u43 43) u86 86) u107 107),Z1825,Z1825⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),(R Z5827 u114 114),(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩,⟨Z3750,Z7083,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z165,Z4022,Z7289,Z165⟩,⟨Z983,(R Z4959 u78 78),Z983,Z983⟩,⟨Z2044,(R (R (R Z5527 u93 93) u100 100) u115 115),Z2044,Z2044⟩,⟨(R u121 Z2962 121),Z6773,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4490 u100 100) u114 114),Z7508,(R u71 Z362 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5092,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2293 u100 100) u107 107),(R (R (R Z5678 u43 43) u100 100) u107 107),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3382,Z6879,Z3382,Z3382⟩⟩,⟨⟨(R u28 Z566 28),(R Z4748 u78 78),Z7665,(R u28 Z566 28)⟩,⟨(R u1 Z1672 1),(R Z5219 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2551 121),Z5764,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3593,Z7001,Z3593,Z3593⟩⟩,⟨⟨(R Z784 u32 32),Z4852,Z7831,(R Z784 u32 32)⟩,⟨Z1873,(R Z5307 u86 86),Z1873,Z1873⟩,⟨(R Z2771 u125 125),(R (R Z5855 u114 114) u115 115),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3784,(R Z7125 u88 88),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,Z7170,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R (R Z4875 u43 43) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,(R Z5446 u100 100),Z1925,Z1925⟩,⟨Z2848,Z6271,Z2848,Z2848⟩⟩,⟨⟨Z267,(R Z4144 u100 100),Z7337,Z267⟩,⟨Z1044,(R Z5013 u78 78),Z1044,Z1044⟩,⟨(R u57 Z2089 57),(R (R (R (R Z5554 u43 43) u93 93) u107 107) u115 115),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3118 u122 122) u128 128),(R Z6807 u88 88),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4592 u43 43) u107 107),Z7562,Z440⟩,⟨Z1384,(R Z5134 u100 100),Z1384,Z1384⟩,⟨Z2405,(R (R Z5701 u100 100) u115 115),Z2405,Z2405⟩,⟨Z3452,Z6901,Z3452,Z3452⟩⟩,⟨⟨Z615,(R Z4774 u86 86),(R Z7719 u88 88),Z615⟩,⟨Z1743,(R (R Z5254 u86 86) u100 100),Z1743,Z1743⟩,⟨Z2667,(R (R Z5789 u43 43) u107 107),Z2667,Z2667⟩,⟨Z3653,Z7047,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z7221,(R u1 Z40 1)⟩,⟨Z917,Z4899,Z917,Z917⟩,⟨(R u7 Z1981 7),(R (R Z5473 u43 43) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2878,Z6723,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z317 7),(R Z4240 u86 86),Z7392,(R u7 Z317 7)⟩,⟨Z1089,(R (R Z5037 u78 78) u115 115),Z1089,Z1089⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5582 u93 93),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3237,(R Z6836 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z514,Z4624,Z7606,Z514⟩,⟨Z1459,(R (R Z5163 u43 43) u107 107),Z1459,Z1459⟩,⟨Z2451,(R (R Z5723 u43 43) u107 107),Z2451,Z2451⟩,⟨Z3506,Z6927,Z3506,Z3506⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4806,Z7778,(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1791 u43 43),(R Z5270 u86 86),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2683,(R (R (R Z5808 u43 43) u107 107) u115 115),Z2683,Z2683⟩,⟨Z3707,Z7068,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3976 u78 78),Z7269,(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,(R (R (R Z4925 u78 78) u86 86) u100 100),Z971,Z971⟩,⟨(R u71 Z2018 71),(R Z5496 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z6747,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,(R Z4396 u93 93),Z7475,Z334⟩,⟨(R u71 Z1169 71),(R (R (R Z5064 u43 43) u86 86) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2260,(R (R Z5666 u100 100) u114 114),Z2260,Z2260⟩,⟨Z3337,Z6865,Z3337,Z3337⟩⟩,⟨⟨Z551,Z4732,Z7627,Z551⟩,⟨(R u96 Z1585 96),Z5190,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5750,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3564,Z6957,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z742 71),(R Z4838 u100 100),Z7814,(R u71 Z742 71)⟩,⟨Z1829,(R (R Z5292 u86 86) u114 114),Z1829,Z1829⟩,⟨Z2735,Z5837,Z2735,Z2735⟩,⟨Z3758,Z7091,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z181,(R Z4032 u115 115),Z7295,Z181⟩,⟨(R u28 Z987 28),(R (R Z4969 u78 78) u93 93),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2054,(R Z5532 u93 93),Z2054,Z2054⟩,⟨(R u57 Z3019 57),(R Z6782 u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4498 u100 100),(R Z7517 u88 88),(R u71 Z369 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5096 u114 114),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2313,(R Z5683 u100 100),Z2313,Z2313⟩,⟨Z3388,Z6884,Z3388,Z3388⟩⟩,⟨⟨Z577,Z4753,Z7673,Z577⟩,⟨(R u65 Z1692 65),(R (R Z5224 u86 86) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2581 u58 58),Z5773,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3606,Z7011,Z3606,Z3606⟩⟩,⟨⟨(R u96 Z801 96),Z4858,Z7836,(R u96 Z801 96)⟩,⟨Z1895,(R Z5311 u86 86),Z1895,Z1895⟩,⟨(R u62 Z2781 62),(R Z5859 u114 114),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3793,Z7142,Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38427 ok38427)
