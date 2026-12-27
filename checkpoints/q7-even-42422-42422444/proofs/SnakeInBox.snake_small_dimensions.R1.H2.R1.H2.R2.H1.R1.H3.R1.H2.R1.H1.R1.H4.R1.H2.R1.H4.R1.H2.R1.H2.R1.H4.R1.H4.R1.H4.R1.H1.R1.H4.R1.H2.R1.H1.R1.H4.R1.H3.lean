import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s30224 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309935) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 8412616119798322495546) (lf 15235080355) (lf 15235080355)) (node (lf 1044949476249747652) (lf 8560172037099036901396) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 131407143297191)) (node (node (lf 1155085) (lf 123154362990688) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 1053954471044661324) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 7305703376888051138596) (lf 1712209) (lf 1712209)) (lf 62129454063665)) (node (node (lf 10403094675) (lf 7822194192156302082076) (lf 10403094675) (lf 10403094675)) (node (lf 169328347742228) (lf 6493920521460625080328) (lf 169328347742228) (lf 169328347742228)) (lf 48934106603545) (lf 3195157)) (node (node (lf 1286173) (lf 116553870131252) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 8191020978444014092300) (lf 125908377215173) (lf 125908377215173)) (lf 53332690018337) (lf 3350935))) (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 1008908579166224442) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314784459) (lf 6493992586751244533782) (lf 129207314784459) (lf 129207314784459)) (lf 62129454227529)) (node (node (lf 918828892453707908) (lf 94561490010136) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 95119165653132) (lf 116556286525524) (lf 95119165653132) (lf 95119165653132)) (node (lf 1008921229322191048) (lf 792726998811541546) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2023543)) (node (node (lf 85771907383428) (lf 837755300114546716) (lf 85771907383428) (lf 85771907383428)) (node (lf 104466155454634) (lf 8191029983444245594120) (lf 104466155454634) (lf 104466155454634)) (lf 66526426767385) (lf 3375389)) (node (node (lf 720662262378037388) (lf 116556286296116) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98530627489893313900199942) (lf 7305631306099873546252) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7181459523) (lf 3375437))) (node (node (node (lf 9463472261) (lf 9060679704) (lf 9463472261) (lf 9463472261)) (node (lf 11879637129) (lf 963880278936961096) (lf 11879637129) (lf 11879637129)) (node (lf 1495239061920055308) (lf 7231844337501482516506) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 131407411962059)) (node (node (lf 1433735) (lf 954873077803057176) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 1035947769116541018) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 8560181067388035842110) (lf 14295916691) (lf 14295916691)) (lf 16510730462)) (node (node (lf 963857191810515078) (lf 981870488727535644) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819325087) (lf 7305676339897124077576) (lf 12819325087) (lf 12819325087)) (lf 1794261) (lf 3195179)) (node (node (lf 10671579287) (lf 8053981236) (lf 10671579287) (lf 10671579287)) (node (lf 8486466157489704943750) (lf 909804096448970764) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1603336999258325028) (lf 3424599))) (node (node (node (lf 1237127) (lf 963886877550231636) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 1053952272021405768) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 7305703374689027883040) (lf 5302214727) (lf 5302214727)) (lf 13503516619794991923246)) (node (node (lf 5436219409) (lf 1026938369496236056) (lf 5436219409) (lf 5436219409)) (node (lf 1450159) (lf 126451891175526) (lf 1450159) (lf 1450159)) (node (lf 48934106488855) (lf 8191291226307494019142) (lf 48934106488855) (lf 48934106488855)) (lf 3178761)) (node (node (lf 32437673631771) (lf 94566053494828) (lf 32437673631771) (lf 32437673631771)) (node (lf 14161600707) (lf 8560226073697495678984) (lf 14161600707) (lf 14161600707)) (lf 12913153249393488019486) (lf 3473717)) (node (node (lf 10805813393) (lf 119854821228598) (lf 10805813393) (lf 10805813393)) (node (lf 48933166948361) (lf 6272631656766815633428) (lf 48933166948361) (lf 48933166948361)) (lf 56631493189671) (lf 3506533)))) (node (node (node (node (lf 155659) (lf 3391859) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 900822188109135930) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 7674755343157132083220) (lf 1663051) (lf 1663051)) (lf 8781695141208057757862)) (node (node (lf 80999653353768227677749252) (lf 126451891093515) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 963886876006727764) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 891802892078989348) (lf 62127843418185) (lf 62127843418185)) (lf 974899)) (node (node (lf 12013723795) (lf 85765531271196) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 7453151213295266594824) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 66526426882121) (lf 3227927)) (node (node (lf 18143888187405) (lf 102262098051124) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311429) (lf 6051207673089068548108) (lf 125907840311429) (lf 125907840311429)) (lf 6510288929) (lf 3162439))) (node (node (node (lf 1597603) (lf 9059893259) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 1035930176393625658) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1053955576194228418) (lf 7305703369191469744150) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 13282196226605860028488)) (node (node (lf 385035) (lf 3624304664) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 1008923971792142422) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322158224) (lf 7305766433879904206896) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 7986798679)) (node (node (lf 954848892909928580) (lf 900805694897848348) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 7305604282303086018568) (lf 1564735) (lf 1564735)) (lf 1558297154224275530) (lf 3178785)) (node (node (lf 4228128799) (lf 119854284357684) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 7305658327697637818380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15369789603) (lf 3178833))) (node (node (node (lf 11074117765) (lf 85769960259595) (lf 11074117765) (lf 11074117765)) (node (lf 15637733513) (lf 8412724213885960978504) (lf 15637733513) (lf 15637733513)) (node (lf 13758980293) (lf 7305658335394219212826) (lf 13758980293) (lf 13758980293)) (lf 130857656139978)) (node (node (lf 1695919) (lf 109958679560216) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 1026943868396666976) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 8191246189211708604484) (lf 14698569875) (lf 14698569875)) (lf 135255903944894)) (node (node (lf 13745439023113) (lf 8486529180390187106332) (lf 13745439023113) (lf 13745439023113)) (node (lf 1450145) (lf 855758701897170952) (lf 1450145) (lf 1450145)) (lf 1843405) (lf 3440941)) (node (node (lf 14966579351) (lf 102262634922038) (lf 14966579351) (lf 14966579351)) (node (lf 57729259987013) (lf 1044912086343942156) (lf 57729259987013) (lf 57729259987013)) (lf 128108474179749) (lf 3473755))) (node (node (node (lf 40133852209157) (lf 116557293224020) (lf 40133852209157) (lf 40133852209157)) (node (lf 90067113590792198824411146) (lf 963882477960216652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 7674728328156437577760) (lf 7449731143) (lf 7449731143)) (lf 16040943823)) (node (node (lf 14026940557) (lf 119854821228568) (lf 14026940557) (lf 14026940557)) (node (lf 1450129) (lf 5903588682303826657288) (lf 1450129) (lf 1450129)) (node (lf 122609976631495) (lf 999910174259609674) (lf 122609976631495) (lf 122609976631495)) (lf 3293449)) (node (node (lf 50031738740763) (lf 954857686519414828) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 5682263784414951669772) (lf 1613893) (lf 1613893)) (lf 15101321431) (lf 3408183)) (node (node (lf 1008894837821505680) (lf 1035953265466703926) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57729796874249) (lf 7674593213570546450452) (lf 57729796874249) (lf 57729796874249)) (lf 128108608643271) (lf 3228009)))) (node (node (node (node (lf 548883) (lf 3539315) (lf 548883) (lf 548883)) (node (lf 10773132750418740527108) (lf 954865383100809274) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979623499) (lf 999880487445659668) (lf 58829979623499) (lf 58829979623499)) (lf 1908841)) (node (node (lf 95118293082253) (lf 900805692213133336) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351106279510409228) (lf 1008922872280514644) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 101553901283135817486237712) (lf 7305703377987562766374) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1666396739890462770)) (node (node (lf 7748434236364146507923) (lf 85769423585308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115739) (lf 8559955857719852957704) (lf 34638576115739) (lf 34638576115739)) (lf 66526963769429) (lf 3408153)) (node (node (lf 1279039888305586188) (lf 1035937872303685684) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8412634141899923931268) (lf 7305586270103599759372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 123710025113761) (lf 3293511))) (node (node (node (lf 1409359877) (lf 109960223064088) (lf 1409359877) (lf 1409359877)) (node (lf 15503515811) (lf 918844282663174216) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 8560172038198548529174) (lf 1679437) (lf 1679437)) (lf 15638241481)) (node (node (lf 647199) (lf 126450682724376) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 1035945570093285462) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 8560181059691454447664) (lf 6107603027) (lf 6107603027)) (lf 2023639)) (node (node (lf 47832447000599) (lf 8412670146501176623132) (lf 47832447000599) (lf 47832447000599)) (node (lf 1432179320012783646) (lf 8560009900915381501960) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 14967070923) (lf 3195173)) (node (node (lf 6375596059) (lf 123153356161076) (lf 6375596059) (lf 6375596059)) (node (lf 127008023060679) (lf 7305703363693911605260) (lf 127008023060679) (lf 127008023060679)) (lf 15772442819) (lf 3342673))) (node (node (node (lf 13221798021) (lf 123154362794038) (lf 13221798021) (lf 13221798021)) (node (lf 1351817) (lf 8486529204579442917448) (lf 1351817) (lf 1351817)) (node (lf 14027432077) (lf 8560172040397571784730) (lf 14027432077) (lf 14027432077)) (lf 1071985919098699946)) (node (node (lf 2214731789) (lf 112158239719448) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 1053965466160939104) (lf 1450033) (lf 1450033)) (node (lf 1531272257522515988) (lf 8781560013969997512772) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3162371)) (node (node (lf 48929945346057) (lf 1035913684256079900) (lf 48929945346057) (lf 48929945346057)) (node (lf 5033730115) (lf 8560172030501967134728) (lf 5033730115) (lf 5033730115)) (lf 1679517) (lf 3211569)) (node (node (lf 18143888220177) (lf 112158239719478) (lf 18143888220177) (lf 18143888220177)) (node (lf 44535120453641) (lf 675621313871790100) (lf 44535120453641) (lf 44535120453641)) (lf 125909249589412) (lf 3277151))) (node (node (node (lf 9740205143286557491204) (lf 117656804851798) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 129204227498147) (lf 1008918474234003532) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966989007) (lf 891800693055733792) (lf 14966989007) (lf 14966989007)) (lf 1076488969238724782)) (node (node (lf 11879587985) (lf 1035953265466703896) (lf 11879587985) (lf 11879587985)) (node (lf 3557187619) (lf 7305541231908302716936) (lf 3557187619) (lf 3557187619)) (node (lf 1108007568553951430) (lf 1071971067906162768) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3244301)) (node (node (lf 120409073885339) (lf 981879284820557868) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042054213) (lf 6272559594774731063308) (lf 55531042054213) (lf 55531042054213)) (lf 122610245099679) (lf 3440955)) (node (node (lf 2886000675) (lf 126451891093558) (lf 2886000675) (lf 2886000675)) (node (lf 128106595147973) (lf 7231916391796985692180) (lf 128106595147973) (lf 128106595147973)) (lf 131407277777063) (lf 3441003)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 11611185285) (lf 981886980865081402) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385855918090) (lf 720658409657204758) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 66528037642343)) (node (node (lf 774704907479523460) (lf 1026906483658555416) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318390243469) (lf 1035944470044786772) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573321) (lf 8560181054193896308774) (lf 123709085573321) (lf 123709085573321)) (lf 1859795)) (node (node (lf 46732801155093) (lf 963856087936057372) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414162721943142426) (lf 7231799291609604079624) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 66526426865689) (lf 3244315)) (node (node (lf 88521223348365) (lf 112158239719476) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 7231817308207136849932) (lf 1630279) (lf 1630279)) (lf 6913040483) (lf 3162443))) (node (node (node (lf 2483134469) (lf 123154362794008) (lf 2483134469) (lf 2483134469)) (node (lf 1368229) (lf 8486457146985404858440) (lf 1368229) (lf 1368229)) (node (lf 44535388872717) (lf 8560181045397803286550) (lf 44535388872717) (lf 44535388872717)) (lf 1630363545429098570)) (node (node (lf 1302673) (lf 7516635160) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 1008926170815397978) (lf 7449600047) (lf 7449600047)) (node (lf 6107586627) (lf 1044931877553242160) (lf 6107586627) (lf 6107586627)) (lf 1693419988264484952)) (node (node (lf 84023517546408279848181766) (lf 963856089681149980) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564859) (lf 7305649318299359805448) (lf 1564859) (lf 1564859)) (lf 122610245066907) (lf 3260711)) (node (node (lf 10805829787) (lf 126451354222644) (lf 10805829787) (lf 10805829787)) (node (lf 7896134315035445444742) (lf 7674737324360576057356) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 57731139264581) (lf 3473749))) (node (node (node (lf 188423) (lf 102262634921995) (lf 188423) (lf 188423)) (node (lf 1908913) (lf 8634112164368642523208) (lf 1908913) (lf 1908913)) (node (lf 5436465227) (lf 1071941381092212762) (lf 5436465227) (lf 5436465227)) (lf 13503521126143666995246)) (node (node (lf 3288473609) (lf 1035944469373550616) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 1053967664647323748) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 117112082825364) (lf 1044942872669519940) (lf 117112082825364) (lf 117112082825364)) (lf 3252619)) (node (node (lf 48930482233353) (lf 954857684640104492) (lf 48930482233353) (lf 48930482233353)) (node (lf 13624713411) (lf 8560181037701221892104) (lf 13624713411) (lf 13624713411)) (lf 52232909938767) (lf 3326257)) (node (node (lf 10625756950164884619280) (lf 1035945568885194806) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 48933703852101) (lf 7231844334202947633172) (lf 48933703852101) (lf 48933703852101)) (lf 61029942616135) (lf 3375461))) (node (node (node (lf 106507) (lf 123152819290119) (lf 106507) (lf 106507)) (node (lf 1053937981860438178) (lf 1026932873280389196) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 16040714443) (lf 1071944679627096096) (lf 16040714443) (lf 16040714443)) (lf 7584211025)) (node (node (lf 1204243) (lf 126451891093528) (lf 1204243) (lf 1204243)) (node (lf 102266595197074) (lf 5903624711100845686792) (lf 102266595197074) (lf 102266595197074)) (lf 1108007568553853078) (lf 3260687)) (node (node (lf 981871590655615122) (lf 1026915281094344748) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 125907571876035) (lf 7305577262904345001996) (lf 125907571876035) (lf 125907571876035)) (lf 14967038111) (lf 3162431)) (node (node (lf 12013838499) (lf 7822320309438543102010) (lf 12013838499) (lf 12013838499)) (node (lf 128106595147913) (lf 7305793440084505690132) (lf 128106595147913) (lf 128106595147913)) (lf 131407143526567) (lf 3162479))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 8486403096093294919738) (lf 12013887651) (lf 12013887651)) (node (lf 1044945627757707400) (lf 7674737328758622568468) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 135805189808295)) (node (node (lf 42333143965709) (lf 123153356161035) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131685) (lf 112158240014412) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412361) (lf 792723700276658212) (lf 53331750412361) (lf 53331750412361)) (lf 7583965233)) (node (node (lf 12013707411) (lf 8264916049926136627228) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 7010429355525432049672) (lf 30239992635415) (lf 30239992635415)) (lf 53332287348809) (lf 3227925)) (node (node (lf 18143888236565) (lf 126450682740788) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853765) (lf 8559955859918876213260) (lf 117111478853765) (lf 117111478853765)) (lf 6510338129) (lf 3547567))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 8486529196882861523002) (lf 1368103) (lf 1368103)) (node (lf 129206509461699) (lf 7305649325995941199894) (lf 129206509461699) (lf 129206509461699)) (lf 66527500738633)) (node (node (lf 253969) (lf 954857684640038936) (lf 253969) (lf 253969)) (node (lf 96768634421388) (lf 8265123247394833252438) (lf 96768634421388) (lf 96768634421388)) (node (lf 8265082710607389065360) (lf 7674737340853250474026) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8121147495)) (node (node (lf 954848892909928580) (lf 837755300651417628) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104466155454618) (lf 8559964864919107715080) (lf 104466155454618) (lf 104466155454618)) (lf 103972048137830297584074776) (lf 3440925)) (node (node (lf 1302559) (lf 117655261069364) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 720652912099065868) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15504023779) (lf 3440973))) (node (node (node (lf 11074084997) (lf 8053260299) (lf 11074084997) (lf 11074084997)) (node (lf 15637815463) (lf 963880279473832008) (lf 15637815463) (lf 15637815463)) (node (lf 114912724082885) (lf 7305631313796454940698) (lf 114912724082885) (lf 114912724082885)) (lf 131407411962027)) (node (node (lf 1695879) (lf 963880277192015896) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 1053962167626055770) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 936853182003937342) (lf 14698602707) (lf 14698602707)) (lf 16510730430)) (node (node (lf 117657878806662) (lf 8412724189696705167388) (lf 117657878806662) (lf 117657878806662)) (node (lf 1564849) (lf 7305703361494888349704) (lf 1564849) (lf 1564849)) (lf 1794253) (lf 3244331)) (node (node (lf 12819095707) (lf 1008908577555300406) (lf 12819095707) (lf 12819095707)) (node (lf 1646665) (lf 936825694213242892) (lf 1646665) (lf 1646665)) (lf 1603338648727093284) (lf 3342681))) (node (node (node (lf 1368199) (lf 1008922873824018516) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 109959216758856) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 792721501253402656) (lf 6375989323) (lf 6375989323)) (lf 16040943847)) (node (node (lf 9731940489) (lf 117655261069336) (lf 9731940489) (lf 9731940489)) (node (lf 1450157) (lf 128650914431082) (lf 1450157) (lf 1450157)) (node (lf 52232641372183) (lf 8560226107782356140102) (lf 52232641372183) (lf 52232641372183)) (lf 3211529)) (node (node (lf 50029859676187) (lf 837764096744439852) (lf 50029859676187) (lf 50029859676187)) (node (lf 15235342531) (lf 999873890375893000) (lf 15235342531) (lf 15235342531)) (lf 12913148743045081579550) (lf 3506485)) (node (node (lf 123705863938193) (lf 1026943867054456886) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729259970569) (lf 6493992585651732906004) (lf 57729259970569) (lf 57729259970569)) (lf 61029808136231) (lf 3539301)))) (node (node (node (node (lf 286731) (lf 3424627) (lf 286731) (lf 286731)) (node (lf 29140078338083) (lf 918836586081779770) (lf 29140078338083) (lf 29140078338083)) (node (lf 50033081294923) (lf 909808494495481876) (lf 50033081294923) (lf 50033081294923)) (lf 9076843046387410583718)) (node (node (lf 81000833945388945089052676) (lf 9060679792) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351106279510458404) (lf 963886876543598676) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62128917192781) (lf 936838888352776228) (lf 62128917192781) (lf 62128917192781)) (lf 811091)) (node (node (lf 14161207443) (lf 900805692213329948) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 7674512142180183867400) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 48934106505241) (lf 3277079)) (node (node (lf 1279039888305635348) (lf 102262634922036) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125908377182341) (lf 6272568601973985820684) (lf 125908377182341) (lf 125908377182341)) (lf 6510223393) (lf 3211591))) (node (node (node (lf 873787397950718084) (lf 112159246352395) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10847144907794593103878) (lf 1035930176930496570) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053962173398221003) (lf 792716003695263766) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 128108608659657)) (node (node (lf 647179) (lf 109955995041816) (lf 647179) (lf 647179)) (node (lf 4228259887) (lf 1008923972329013334) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229187940496) (lf 7453367408067613327408) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 7986798647)) (node (node (lf 116558702747780) (lf 900805695434719260) (lf 116558702747780) (lf 116558702747780)) (node (lf 34638576148527) (lf 693629115311538184) (lf 34638576148527) (lf 34638576148527)) (lf 1558297154224275482) (lf 3211553)) (node (node (lf 6375612447) (lf 119854821228596) (lf 6375612447) (lf 6375612447)) (node (lf 118210990497987) (lf 7305676342096147333132) (lf 118210990497987) (lf 118210990497987)) (lf 15772475619) (lf 3211601))) (node (node (node (lf 13221601413) (lf 9060614196) (lf 13221601413) (lf 13221601413)) (node (lf 1450149) (lf 8486511190180933402696) (lf 1450149) (lf 1450149)) (node (lf 112713566560397) (lf 8560054946807259938842) (lf 112713566560397) (lf 112713566560397)) (lf 130857656139946)) (node (node (lf 927837191354318982) (lf 109959216431128) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452263) (lf 1035951067114553440) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 8560181070686570725444) (lf 1744981) (lf 1744981)) (lf 991345)) (node (node (lf 48929945346069) (lf 1026906484464451612) (lf 48929945346069) (lf 48929945346069)) (node (lf 12752126112) (lf 7305793433487435923464) (lf 12752126112) (lf 12752126112)) (lf 1843357) (lf 3457325)) (node (node (lf 14966841503) (lf 1035937872303685686) (lf 14966841503) (lf 14966841503)) (node (lf 40136939708425) (lf 5903633724897170210836) (lf 40136939708425) (lf 40136939708425)) (lf 127558718603460) (lf 3490139))) (node (node (node (lf 9739988966106397196292) (lf 116556286296075) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 963882478497087564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 8560172043696106668064) (lf 7449862223) (lf 7449862223)) (lf 16040943791)) (node (node (lf 10805715081) (lf 1026943867054456856) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 6051162634893771505672) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 1071967769371279434) (lf 135804653068487) (lf 135804653068487)) (lf 3326217)) (node (node (lf 85232590957989897410068490) (lf 954857687056285740) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734143692867) (lf 5903624713299868942348) (lf 46734143692867) (lf 46734143692867)) (lf 15101321423) (lf 3424567)) (node (node (lf 1335331) (lf 125351842578486) (lf 1335331) (lf 1335331)) (node (lf 57730333745161) (lf 747678907909849108) (lf 57730333745161) (lf 57730333745161)) (lf 128108608643239) (lf 3309929)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 10773348923200854310916) (lf 954865383637680186) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829174300739) (lf 1044916484390453268) (lf 58829174300739) (lf 58829174300739)) (lf 62129454243941)) (node (node (lf 112711552868493) (lf 954848888546885656) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 1008922872817385556) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298454544) (lf 8560172046994641551398) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2023651)) (node (node (lf 1220629) (lf 85769960456220) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 5903633718300100444168) (lf 34638576050203) (lf 34638576050203)) (lf 53332287332377) (lf 3490073)) (node (node (lf 88521223397517) (lf 109958679560244) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670170696942895236) (lf 675616915825278988) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15101206689) (lf 3342663))) (node (node (node (lf 2483101701) (lf 112159246352408) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 918844283200045128) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921925) (lf 7674737329858134196246) (lf 44535388921925) (lf 44535388921925)) (lf 128108541542600)) (node (node (lf 647215) (lf 7516618776) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 1053959968065929302) (lf 7449468971) (lf 7449468971)) (node (lf 5704933443) (lf 936845485422542896) (lf 5704933443) (lf 5704933443)) (lf 16577781975)) (node (node (lf 84022336846697872777953286) (lf 8486457122796149047324) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1432179319744348190) (lf 8781370829800298774536) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 14967070875) (lf 3162407)) (node (node (lf 4228112407) (lf 1035953265466703924) (lf 4228112407) (lf 4228112407)) (node (lf 127007486173379) (lf 792710506137124876) (lf 127007486173379) (lf 127007486173379)) (lf 15772442787) (lf 3375445))) (node (node (node (lf 7231862348606289805445) (lf 9060614198) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1908901) (lf 8634103157169387765832) (lf 1908901) (lf 1908901)) (node (lf 13758931085) (lf 7453376403172240179226) (lf 13758931085) (lf 13758931085)) (lf 1957999)) (node (node (lf 3288473613) (lf 963886874261880856) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672337) (lf 123153356292192) (lf 62125695672337) (lf 62125695672337)) (node (lf 1531270608053633044) (lf 936856480538820676) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3187075)) (node (node (lf 18143619751945) (lf 1053928082228723740) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033746499) (lf 7674737322161552801800) (lf 5033746499) (lf 5033746499)) (lf 1008926177527169180) (lf 3244337)) (node (node (lf 53328528777241) (lf 1035944469373550646) (lf 53328528777241) (lf 53328528777241)) (node (lf 57730333745223) (lf 7231817312605183361044) (lf 57730333745223) (lf 57730333745223)) (lf 127558718357668) (lf 3318163))) (node (node (node (lf 9740205143287027277830) (lf 117655797940235) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 129205167038635) (lf 1008918474770874444) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040730831) (lf 8560181050895361425440) (lf 16040730831) (lf 16040730831)) (lf 7584211049)) (node (node (lf 14027071633) (lf 125351842578456) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 630578720528236552) (lf 3959873587) (lf 3959873587)) (node (lf 999917328870719638) (lf 1044957166320730200) (lf 999917328870719638) (lf 999917328870719638)) (lf 3162383)) (node (node (lf 102815008776339) (lf 1008900882047959084) (lf 102815008776339) (lf 102815008776339)) (node (lf 55531042086981) (lf 6493920523659648335884) (lf 55531042086981) (lf 55531042086981)) (lf 14967070927) (lf 3473723)) (node (node (lf 6644097059) (lf 128650377510966) (lf 6644097059) (lf 6644097059)) (node (lf 110514274869385) (lf 7674638249566820237332) (lf 110514274869385) (lf 110514274869385)) (lf 135805324288199) (lf 3457387)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 15369347237) (lf 981886981401952314) (lf 15369347237) (lf 15369347237)) (node (lf 99740291233317385788735498) (lf 8560009908611962896406) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 62129454243913)) (node (node (lf 918820095555379332) (lf 1035913683047514136) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 96768634470564) (lf 1035944470581657684) (lf 96768634470564) (lf 96768634470564)) (node (lf 123709085556937) (lf 936839987864404006) (lf 123709085556937) (lf 123709085556937)) (lf 1859763)) (node (node (lf 46732801187861) (lf 1035913683047727132) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276715) (lf 7305586267904576503816) (lf 105015911276715) (lf 105015911276715)) (lf 66526963769417) (lf 3277083)) (node (node (lf 10805813397) (lf 1026937269984591924) (lf 10805813397) (lf 10805813397)) (node (lf 47834058006599) (lf 7305604284502109274124) (lf 47834058006599) (lf 47834058006599)) (lf 7181475939) (lf 3195211))) (node (node (node (lf 4630618117) (lf 126452897726488) (lf 4630618117) (lf 4630618117)) (node (lf 11208532105) (lf 954873079682203720) (lf 11208532105) (lf 11208532105)) (node (lf 1495239061920104516) (lf 936831191771381782) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1630363545429098538)) (node (node (lf 1433745) (lf 8053506072) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 1008926171352268890) (lf 11879702699) (lf 11879702699)) (node (lf 6107586579) (lf 8560172060188781084734) (lf 6107586579) (lf 6107586579)) (lf 16577847519)) (node (node (lf 84023517546408279781031942) (lf 963856090218020892) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564847) (lf 7305658325498614562824) (lf 1564847) (lf 1564847)) (lf 122610245001371) (lf 3309863)) (node (node (lf 10805829783) (lf 126451891093556) (lf 10805829783) (lf 10805829783)) (node (lf 8486430125394151096454) (lf 891789697939456012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 57731139018789) (lf 3490133))) (node (node (node (lf 319495) (lf 963880280480464968) (lf 319495) (lf 319495)) (node (lf 15637815433) (lf 1035937872975020104) (lf 15637815433) (lf 15637815433)) (node (lf 5436465223) (lf 7305649331493499338784) (lf 5436465223) (lf 5436465223)) (lf 110620845065368920025317422)) (node (node (lf 5435957257) (lf 116555749425176) (lf 5435957257) (lf 5435957257)) (node (lf 1369155862660497424) (lf 1053967665184194660) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1761367) (lf 8560289157077627813956) (lf 1761367) (lf 1761367)) (lf 3318163)) (node (node (lf 10330573015638421454868) (lf 94565516607532) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 14161584323) (lf 909801897425715208) (lf 14161584323) (lf 14161584323)) (lf 12913153249393756520526) (lf 3375413)) (node (node (lf 10625756950164750401552) (lf 117655261069366) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 57729796874309) (lf 7305631310497920057364) (lf 57729796874309) (lf 57729796874309)) (lf 61029942616103) (lf 3391845))) (node (node (node (lf 221195) (lf 123154362925152) (lf 221195) (lf 221195)) (node (lf 1053944579064430763) (lf 1035940071998275660) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14966972615) (lf 7305658340891777351716) (lf 14966972615) (lf 14966972615)) (lf 62129856716849)) (node (node (lf 1543675923) (lf 128650914381848) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856932) (lf 6051198663690790535176) (lf 169328347856932) (lf 169328347856932)) (lf 53332287348821) (lf 3293455)) (node (node (lf 981886983952629915) (lf 1035922480349102124) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 125907840311491) (lf 7453151215494289850380) (lf 125907840311491) (lf 125907840311491)) (lf 8265145767599913156766) (lf 3244351)) (node (node (lf 15235063971) (lf 7896107285733515526202) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035269) (lf 7453367392674450538516) (lf 128107132035269) (lf 128107132035269)) (lf 127008828350631) (lf 3244399))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 8633977048683239768122) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476249747592) (lf 891794095985967124) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 9076870068535266394310)) (node (node (lf 42333143932933) (lf 126451354222603) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055131661) (lf 8265105231896812109908) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434569) (lf 7305766427282834440228) (lf 62127843434569) (lf 62127843434569)) (lf 974947)) (node (node (lf 14161191059) (lf 774704905331245084) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 7231790284410349322248) (lf 34638307581975) (lf 34638307581975)) (lf 66526963769431) (lf 3162391)) (node (node (lf 18143888236557) (lf 7516635188) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571875973) (lf 8781316788803793485836) (lf 125907571875973) (lf 125907571875973)) (lf 53332689952801) (lf 3457347))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 30239724199971) (lf 1026922977138868282) (lf 30239724199971) (lf 30239724199971)) (node (lf 129207314768067) (lf 7305658333195195957270) (lf 129207314768067) (lf 129207314768067)) (lf 66528037642313)) (node (node (lf 385041) (lf 94565516541976) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 981902374027870294) (lf 1433647) (lf 1433647)) (node (lf 941365585509941392) (lf 8560199070791429079082) (lf 941365585509941392) (lf 941365585509941392)) (lf 8121147479)) (node (node (lf 116558702747794) (lf 7822320292945868685340) (lf 116558702747794) (lf 116558702747794)) (node (lf 104466155389082) (lf 8781325793804024987656) (lf 104466155389082) (lf 104466155389082)) (lf 1794139) (lf 3490077)) (node (node (lf 2214846491) (lf 117655797940276) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821732469624815622) (lf 738667310608580620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15772459235) (lf 3457357))) (node (node (node (lf 13221568645) (lf 85769423388683) (lf 13221568645) (lf 13221568645)) (node (lf 1368201) (lf 981894677446475848) (lf 1368201) (lf 1368201)) (node (lf 14027432139) (lf 720660608680460314) (lf 14027432139) (lf 14027432139)) (lf 131407411765419)) (node (node (lf 1433759) (lf 1008916274136809496) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 119854821408858) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 7674737355146901635140) (lf 14430134467) (lf 14430134467)) (lf 16510599358)) (node (node (lf 117658348609670) (lf 1008892085954936860) (lf 117658348609670) (lf 117658348609670)) (node (lf 1564833) (lf 792708307113869320) (lf 1564833) (lf 1564833)) (lf 1794205) (lf 3260715)) (node (node (lf 14966579355) (lf 1026922976333217846) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 8560226075896518934540) (lf 44535120453701) (lf 44535120453701)) (lf 128108474425541) (lf 3359067))) (node (node (node (lf 1630343) (lf 116557293158484) (lf 1630343) (lf 1630343)) (node (lf 58827831894059) (lf 954875278705459276) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 7305766425083811184672) (lf 7449731147) (lf 7449731147)) (lf 131407411994831)) (node (node (lf 10805715085) (lf 117655797940248) (lf 10805715085) (lf 10805715085)) (node (lf 11879686289) (lf 5460866824533992112136) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 999907975236354118) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227913)) (node (node (lf 32437539397651) (lf 918828889500385324) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161633475) (lf 1044909887320686600) (lf 14161633475) (lf 14161633475)) (lf 123710025195735) (lf 3522869)) (node (node (lf 15100813469) (lf 123152819290166) (lf 15100813469) (lf 15100813469)) (node (lf 57730333810761) (lf 7674584206371291693076) (lf 57730333810761) (lf 57730333810761)) (lf 108203214782563847118798918) (lf 3408231)))) (node (node (node (node (lf 548875) (lf 3473779) (lf 548875) (lf 548875)) (node (lf 29140078338053) (lf 918836586618650682) (lf 29140078338053) (lf 29140078338053)) (node (lf 58829174317131) (lf 936830092259754004) (lf 58829174317131) (lf 58829174317131)) (lf 9076870068535266164902)) (node (node (lf 81000834017446539126980612) (lf 774704900767711256) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351106279510458380) (lf 981901274516242516) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62128917192777) (lf 999889283538681892) (lf 62128917192777) (lf 62128917192777)) (lf 811059)) (node (node (lf 12013756563) (lf 1026906483658752028) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 666607517547266056) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 66526426882073) (lf 3293463)) (node (node (lf 1279039888305635340) (lf 954873077803057204) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8412670172896167502018) (lf 6493929530858903093260) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15101321425) (lf 3227975))) (node (node (node (lf 1089541) (lf 117656804573195) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109417990) (lf 1053944575440011322) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1053962173263995074) (lf 855766398478565398) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 15638257893)) (node (node (lf 385031) (lf 117653515960344) (lf 385031) (lf 385031)) (node (lf 7449485359) (lf 1026938370301657174) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 7674737344151785357360) (lf 1728595) (lf 1728595)) (lf 7986667575)) (node (node (lf 1237015) (lf 918820093407363100) (lf 1237015) (lf 1237015)) (node (lf 34638576148511) (lf 7305631303900850290696) (lf 34638576148511) (lf 34638576148511)) (lf 1558297154224209946) (lf 3244321)) (node (node (lf 2080595991) (lf 1026943867054456884) (lf 2080595991) (lf 2080595991)) (node (lf 118211393167559) (lf 7453250294686092181516) (lf 118211393167559) (lf 118211393167559)) (lf 15504007363) (lf 3244369))) (node (node (node (lf 11074183301) (lf 7516618763) (lf 11074183301) (lf 11074183301)) (node (lf 11879620745) (lf 1008916275210747976) (lf 11879620745) (lf 11879620745)) (node (lf 14027432133) (lf 7305703371390492999706) (lf 14027432133) (lf 14027432133)) (lf 130857655943338)) (node (node (lf 1187857) (lf 954875276826345496) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 1035951067651424352) (lf 16040583343) (lf 16040583343)) (node (lf 48933972254741) (lf 7674755369545411149892) (lf 48933972254741) (lf 48933972254741)) (lf 991329)) (node (node (lf 18143619768329) (lf 1026906485001322524) (lf 18143619768329) (lf 18143619768329)) (node (lf 1597507) (lf 7674728314962298044424) (lf 1597507) (lf 1597507)) (lf 1745101) (lf 3522861)) (node (node (lf 1318945) (lf 109958679560246) (lf 1318945) (lf 1318945)) (node (lf 48933703852103) (lf 7010438369321756573716) (lf 48933703852103) (lf 48933703852103)) (lf 127558718603428) (lf 3539291))) (node (node (node (lf 79791760533807327459983364) (lf 1008923973335646294) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884532267569981440010) (lf 981896876469731404) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 7453376406470775062560) (lf 14027448523) (lf 14027448523)) (lf 16040911055)) (node (node (lf 11879456905) (lf 123152819290136) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 6272523563778688778248) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 999913472794493008) (lf 122609976533143) (lf 122609976533143)) (lf 3178765)) (node (node (lf 102815008792731) (lf 963864885774172204) (lf 102815008792731) (lf 102815008792731)) (node (lf 46734412161093) (lf 6051198665889813790732) (lf 46734412161093) (lf 46734412161093)) (lf 15101321375) (lf 3359035)) (node (node (lf 2617548835) (lf 125352379449398) (lf 2617548835) (lf 2617548835)) (node (lf 99135754527527676485877828) (lf 6494019607249497178132) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 135805726957799) (lf 3342697)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 963872582355566650) (lf 11611185315) (lf 11611185315)) (node (lf 99739700883462732043010058) (lf 7305604289999667413014) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 66527500755045)) (node (node (lf 95118293049477) (lf 963856087935844376) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 1026937270790029396) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461164236816) (lf 7674737338654227218470) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2023635)) (node (node (lf 29139004497941) (lf 837755296490635292) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414164371814629418) (lf 6493929528659879837704) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 66526426865737) (lf 3162395)) (node (node (lf 10805813403) (lf 109959216431156) (lf 10805813403) (lf 10805813403)) (node (lf 8412670172895966150788) (lf 6125012663782550487052) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 123709957996704) (lf 3408201))) (node (node (node (lf 4630585349) (lf 116557292929048) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 7896161336625625464904) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 891795195497594902) (lf 44535388921869) (lf 44535388921869)) (lf 1925227)) (node (node (lf 81605370723245044590002182) (lf 8053489688) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 1053959968602800214) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 8560226095687728234544) (lf 6107619411) (lf 6107619411)) (lf 8121147497)) (node (node (lf 84023517438318590189256710) (lf 954848890426392604) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11732412989545260630046) (lf 6272631650169745866760) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 14698504347) (lf 3211559)) (node (node (lf 6375596055) (lf 125351842578484) (lf 6375596055) (lf 6375596055)) (node (lf 127008023044291) (lf 7305766414088694906892) (lf 127008023044291) (lf 127008023044291)) (lf 8634112179769926238370) (lf 3391829))) (node (node (node (lf 1105927) (lf 9060679734) (lf 1105927) (lf 1105927)) (node (lf 15637717129) (lf 1026930673720262728) (lf 15637717129) (lf 15637717129)) (node (lf 936861435992506508) (lf 7674737332057157451802) (lf 936861435992506508) (lf 936861435992506508)) (lf 62129856929895)) (node (node (lf 5435957261) (lf 1008922871206674456) (lf 5435957261) (lf 5435957261)) (node (lf 1369121227842879504) (lf 1035953266137808996) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1531272257522401300) (lf 8560226106682844512324) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195139)) (node (node (lf 48930482233365) (lf 1053928082765594652) (lf 48930482233365) (lf 48930482233365)) (node (lf 97322144410151951708749891) (lf 891787498916200456) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 1826911) (lf 3260721)) (node (node (lf 10625473221738958618640) (lf 116555749425206) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 48933166964745) (lf 7305604288900155785236) (lf 48933166964745) (lf 48933166964745)) (lf 1892455) (lf 3342687))) (node (node (node (lf 13490069641) (lf 119854284357643) (lf 13490069641) (lf 13490069641)) (node (lf 129205167055019) (lf 8486529206778466173004) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893198023) (lf 936836689329520672) (lf 13893198023) (lf 13893198023)) (lf 62129856913489)) (node (node (lf 14027202705) (lf 125352379449368) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 5534689829625983565832) (lf 12550824099) (lf 12550824099)) (lf 1108007568553951382) (lf 3211535)) (node (node (lf 120409073868947) (lf 1008900882584829996) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681079912863791333380) (lf 7010429357724455305228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 14967070879) (lf 3506491)) (node (node (lf 11208532131) (lf 128650914381878) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035271) (lf 792714904183635988) (lf 128107132035271) (lf 128107132035271)) (lf 128108608413863) (lf 3506539)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 8486511182484352008250) (lf 15369281669) (lf 15369281669)) (node (lf 129206509478091) (lf 8781370837496880168982) (lf 129206509478091) (lf 129206509478091)) (lf 66527500755017)) (node (node (lf 918828891648401540) (lf 85769423388696) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 792728653582860428) (lf 1053958868554301524) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724066449) (lf 999890383050309670) (lf 114912724066449) (lf 114912724066449)) (lf 1728691)) (node (node (lf 83418980732527781374738436) (lf 85769423601692) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015911211163) (lf 7674521149379438624776) (lf 105015911211163) (lf 105015911211163)) (lf 53332287234073) (lf 3293467)) (node (node (lf 10805813389) (lf 1035944469373550644) (lf 10805813389) (lf 10805813389)) (node (lf 56630151028807) (lf 693631314334793740) (lf 56630151028807) (lf 56630151028807)) (lf 7181492323) (lf 3244363))) (node (node (node (lf 4630683653) (lf 9060614168) (lf 4630683653) (lf 4630683653)) (node (lf 15637733541) (lf 954873080219074632) (lf 15637733541) (lf 15637733541)) (node (lf 1495239061920104460) (lf 8191291199919214952470) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1630363545428901930)) (node (node (lf 1695889) (lf 102262098051096) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 1026940569324912730) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 7674737351848366751806) (lf 14430150867) (lf 14430150867)) (lf 16577847487)) (node (node (lf 118208171532435) (lf 8486484144393913319452) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564831) (lf 747672310840082440) (lf 1564831) (lf 1564831)) (lf 999919527894007962) (lf 3326247)) (node (node (lf 12819112095) (lf 128650377510964) (lf 12819112095) (lf 12819112095)) (node (lf 8486466154191170060422) (lf 8191246158425383026700) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1603338648727339076) (lf 3539285))) (node (node (node (lf 581639) (lf 1008916276754251848) (lf 581639) (lf 581639)) (node (lf 1908873) (lf 1035937873511891016) (lf 1908873) (lf 1908873)) (node (lf 6376005711) (lf 7305658338692754096160) (lf 6376005711) (lf 6376005711)) (lf 13503521126143666798638)) (node (node (lf 3288604689) (lf 116556286296088) (lf 3288604689) (lf 3288604689)) (node (lf 1369155862660481040) (lf 125352379547748) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 52232775721031) (lf 8781695121958818873412) (lf 52232775721031) (lf 52232775721031)) (lf 3514795)) (node (node (lf 10330573011789929414664) (lf 94566053478444) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 15235326147) (lf 936823495189987336) (lf 15235326147) (lf 15235326147)) (lf 105784551419033653416149022) (lf 3391797)) (node (node (lf 10805829789) (lf 117655797940278) (lf 10805829789) (lf 10805829789)) (node (lf 44535120437257) (lf 7674566191972782178324) (lf 44535120437257) (lf 44535120437257)) (lf 57731273252903) (lf 3424613))) (node (node (node (lf 352267) (lf 123152819290123) (lf 352267) (lf 352267)) (node (lf 1053944578930204834) (lf 1035940072535146572) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 16040714439) (lf 7305676355290286866468) (lf 16040714439) (lf 16040714439)) (lf 7584161873)) (node (node (lf 1812127763) (lf 8053981208) (lf 1812127763) (lf 1812127763)) (node (lf 169328347856916) (lf 6124985639985762959368) (lf 169328347856916) (lf 169328347856916)) (lf 48934106603593) (lf 3326223)) (node (node (lf 981886983818403986) (lf 1053936878858616876) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 125908377182403) (lf 7674512144379207122956) (lf 125908377182403) (lf 125908377182403)) (lf 1843297) (lf 3277119)) (node (node (lf 11476983971) (lf 8043681238323460374586) (lf 11476983971) (lf 11476983971)) (node (lf 114912455598217) (lf 7674728321559367811092) (lf 114912455598217) (lf 114912455598217)) (lf 135805726941383) (lf 3260783))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 900822187572265018) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044949476249731208) (lf 8191246162823429537812) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 9076870068535266394278)) (node (node (lf 42334217805837) (lf 126451891093511) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 8412679184486756958292) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 7674737337554715590692) (lf 53331750395977) (lf 53331750395977)) (lf 974931)) (node (node (lf 10403111059) (lf 774704905868115996) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 7305577260705321746440) (lf 65424633159703) (lf 65424633159703)) (lf 53332287348761) (lf 3211543)) (node (node (lf 15944730714125) (lf 8053506100) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377247941) (lf 5682272791614206427148) (lf 125908377247941) (lf 125908377247941)) (lf 53332287299617) (lf 3227973))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 1026922977675739194) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982156300482) (lf 6494019608349008805910) (lf 981897982156300482) (lf 981897982156300482)) (lf 13282160193960349040712)) (node (node (lf 647185) (lf 94566053412888) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 981902374564741206) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322190992) (lf 8560226092389193351210) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8121147447)) (node (node (lf 116558232961156) (lf 8486403079600620503068) (lf 116558232961156) (lf 116558232961156)) (node (lf 102816283967642) (lf 5903651732698609958920) (lf 102816283967642) (lf 102816283967642)) (lf 52232909840411) (lf 3522845)) (node (node (lf 2214846487) (lf 1053962166686400564) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768226848774) (lf 8560027917512914272268) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15369789635) (lf 3490125))) (node (node (node (lf 10000375941) (lf 85770967646236) (lf 10000375941) (lf 10000375941)) (node (lf 1908903) (lf 981894677983346760) (lf 1908903) (lf 1908903)) (node (lf 114912724082829) (lf 7305649328194964455450) (lf 114912724082829) (lf 114912724082829)) (lf 129207851638955)) (node (node (lf 1695903) (lf 1026930672914726936) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 1026943867859796064) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 891820484265033796) (lf 14430134419) (lf 14430134419)) (lf 15973728446)) (node (node (lf 18143619768341) (lf 1008892086491807772) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819243169) (lf 7305766411889671651336) (lf 12819243169) (lf 12819243169)) (lf 1843413) (lf 3375405)) (node (node (lf 12819095703) (lf 102262098051126) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 999876089399148556) (lf 48933166964805) (lf 48933166964805)) (lf 125909316706469) (lf 3440987))) (node (node (node (lf 1122313) (lf 116555749425163) (lf 1122313) (lf 1122313)) (node (lf 58827831861283) (lf 954875279242330188) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989319) (lf 7305793446681575456800) (lf 6375989319) (lf 6375989319)) (lf 131407411994799)) (node (node (lf 11879456909) (lf 1035947767908483096) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 5682227753418909384712) (lf 11879686289) (lf 11879686289)) (node (lf 103367511405016791359471638) (lf 1044943972181147718) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260681)) (node (node (lf 50031738724379) (lf 918828890037256236) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 5534689831825006821388) (lf 15235375299) (lf 15235375299)) (lf 15101321435) (lf 3359031)) (node (node (lf 15100813457) (lf 123153356161078) (lf 15100813457) (lf 15100813457)) (node (lf 48933703852041) (lf 738671708655091732) (lf 48933703852041) (lf 48933703852041)) (lf 131407277777123) (lf 3211625)))) (node (node (node (node (lf 286739) (lf 3506547) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 8265096210403906191418) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829040083011) (lf 8560226080294565445652) (lf 58829040083011) (lf 58829040083011)) (lf 9076870067985174806694)) (node (node (lf 95117487743109) (lf 85765531074584) (lf 95117487743109) (lf 95117487743109)) (node (lf 1351104630041640972) (lf 981901275053113428) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553310987325458780586000) (lf 1044925280483475492) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 679987)) (node (node (lf 14161240211) (lf 1035913683047710748) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 8191020976244990836744) (lf 1531963) (lf 1531963)) (lf 53332287332425) (lf 3326231)) (node (node (lf 1279038238836817932) (lf 1008916274136809524) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7822338331541218279556) (lf 7010438364923710062604) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15101321377) (lf 3260743))) (node (node (node (lf 872488965) (lf 85770966892568) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 102262635364410) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173398212802) (lf 882787996242837526) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 15638257865)) (node (node (lf 385055) (lf 125351036878872) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 1026938370838528086) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 891809489148756016) (lf 5839167571) (lf 5839167571)) (lf 2023655)) (node (node (lf 30238650343447) (lf 918820093944234012) (lf 30238650343447) (lf 30238650343447)) (node (lf 11732412989545260630046) (lf 720650713075810312) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1558295504352788506) (lf 3277089)) (node (node (lf 4228112411) (lf 123152819290164) (lf 4228112411) (lf 4228112411)) (node (lf 127007486189767) (lf 765688908372852748) (lf 127007486189767) (lf 127007486189767)) (lf 15504007331) (lf 3293521))) (node (node (node (lf 13221666949) (lf 8053489675) (lf 13221666949) (lf 13221666949)) (node (lf 15637815461) (lf 1008916275747618888) (lf 15637815461) (lf 15637815461)) (node (lf 114912724033677) (lf 7305793443383040573466) (lf 114912724033677) (lf 114912724033677)) (lf 129207784521898)) (node (node (lf 1140957193) (lf 112157702848536) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 1053965465624068192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531272257522516036) (lf 8560199085085080240196) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 925793)) (node (node (lf 48930482233367) (lf 1035913683719208988) (lf 48930482233367) (lf 48930482233367)) (node (lf 4765294659) (lf 882780299661443080) (lf 4765294659) (lf 4765294659)) (lf 1745053) (lf 3178801)) (node (node (lf 18144022470681) (lf 112157702848566) (lf 18144022470681) (lf 18144022470681)) (node (lf 57729796874311) (lf 7305586274501646270484) (lf 57729796874311) (lf 57729796874311)) (lf 1044961022799544484) (lf 3162463))) (node (node (node (lf 9740205138888510980100) (lf 117656804786262) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816082665643) (lf 981896877006602316) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448519) (lf 7674737335355692335136) (lf 14027448519) (lf 14027448519)) (lf 16040911023)) (node (node (lf 14026940553) (lf 123153356161048) (lf 14026940553) (lf 14026940553)) (node (lf 3959857203) (lf 6493884492663606050824) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 1044949469739286608) (lf 135804116066455) (lf 135804116066455)) (lf 3195149)) (node (node (lf 102814874558611) (lf 963864886311043116) (lf 102814874558611) (lf 102814874558611)) (node (lf 55530505183301) (lf 6124985642184786214924) (lf 55530505183301) (lf 55530505183301)) (lf 14967070935) (lf 3391803)) (node (node (lf 2885984291) (lf 126451354222646) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614661) (lf 765693306419363860) (lf 114912455614661) (lf 114912455614661)) (lf 131407277777095) (lf 3359083)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 15369281699) (lf 963872582892437562) (lf 15369281699) (lf 15369281699)) (node (lf 99740291179273090748661770) (lf 7305631311597431685142) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 57731273498697)) (node (node (lf 112711552966797) (lf 1008892084880637976) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 1026937271326900308) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858317001) (lf 891803991590617126) (lf 114912858317001) (lf 114912858317001)) (lf 2023603)) (node (node (lf 46731190542357) (lf 954848888547098652) (lf 46731190542357) (lf 46731190542357)) (node (lf 1414164371814629402) (lf 7010438362724686807048) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 48933972287513) (lf 3195163)) (node (node (lf 10537361549) (lf 112157702848564) (lf 10537361549) (lf 10537361549)) (node (lf 8412670172896167501956) (lf 7010456379322219577356) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1859683) (lf 3457353))) (node (node (node (lf 1409392645) (lf 117656804573208) (lf 1409392645) (lf 1409392645)) (node (lf 11879637157) (lf 8265096218100487585864) (lf 11879637157) (lf 11879637157)) (node (lf 42336231399437) (lf 8191246163922941165590) (lf 42336231399437) (lf 42336231399437)) (lf 61030076604459)) (node (node (lf 1187975) (lf 116553870131224) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 117655798153302) (lf 7449468967) (lf 7449468967)) (node (lf 5839151171) (lf 999895880608448560) (lf 5839151171) (lf 5839151171)) (lf 8121032793)) (node (node (lf 84023517546404981246148614) (lf 954848890963263516) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819325103) (lf 6493992579054663139336) (lf 12819325103) (lf 12819325103)) (lf 122610245066955) (lf 3227943)) (node (node (lf 6375858207) (lf 125352379449396) (lf 6375858207) (lf 6375858207)) (node (lf 127008023109831) (lf 7453376395475658784780) (lf 127008023109831) (lf 127008023109831)) (lf 1876069) (lf 3424597))) (node (node (node (lf 73735) (lf 8053506059) (lf 73735) (lf 73735)) (node (lf 1450121) (lf 1026930674257133640) (lf 1450121) (lf 1450121)) (node (lf 1695823) (lf 8560181047596826542106) (lf 1695823) (lf 1695823)) (lf 13503521126143666995278)) (node (node (lf 2214731785) (lf 1026937269984591896) (lf 2214731785) (lf 2214731785)) (node (lf 1369155862660497452) (lf 1035953266674679908) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14295802005) (lf 999906875724726340) (lf 14295802005) (lf 14295802005)) (lf 3227907)) (node (node (lf 48929945329673) (lf 85769960947740) (lf 48929945329673) (lf 48929945329673)) (node (lf 13356277955) (lf 8191246156226359771144) (lf 13356277955) (lf 13356277955)) (lf 53332690034775) (lf 3309873)) (node (node (lf 87046200935750735069642768) (lf 116556286296118) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57729259986953) (lf 693635712381304852) (lf 57729259986953) (lf 57729259986953)) (lf 65428391796839) (lf 3514795))) (node (node (node (lf 900799099506311300) (lf 119854821228555) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 837765199746654370) (lf 1026932872743518284) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14966972619) (lf 1044923081460219936) (lf 14966972619) (lf 14966972619)) (lf 62129856913457)) (node (node (lf 7674638256168252833928) (lf 126451354222616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550824083) (lf 5682263782215928414216) (lf 12550824083) (lf 12550824083)) (lf 1108003719927611542) (lf 3244303)) (node (node (lf 837756402579759250) (lf 1026915280557473836) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 117111478853827) (lf 7231790286609372577804) (lf 117111478853827) (lf 117111478853827)) (lf 14967038159) (lf 3522875)) (node (node (lf 11476967587) (lf 8053981238) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614601) (lf 855765298966937620) (lf 114912455614601) (lf 114912455614601)) (lf 131407143526599) (lf 3539307)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 1008908578629353530) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206375243971) (lf 6272631657866327261206) (lf 129206375243971) (lf 129206375243971)) (lf 66528037642341)) (node (node (lf 918828892453732493) (lf 85769960259608) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 96768634470540) (lf 1053958869091172436) (lf 96768634470540) (lf 96768634470540)) (node (lf 123709085524113) (lf 7305703380186586021930) (lf 123709085524113) (lf 123709085524113)) (lf 135255098540210)) (node (node (lf 83418980840614172431630340) (lf 85769960472604) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 102816351084699) (lf 675614716802023432) (lf 102816351084699) (lf 102816351084699)) (lf 66526963769369) (lf 3326235)) (node (node (lf 10537312397) (lf 116555749425204) (lf 10537312397) (lf 10537312397)) (node (lf 56630687899719) (lf 7231844329804901122060) (lf 56630687899719) (lf 56630687899719)) (lf 6913024067) (lf 3342667))) (node (node (node (lf 4630814725) (lf 8053260295) (lf 4630814725) (lf 4630814725)) (node (lf 1450151) (lf 8265105225299742343240) (lf 1450151) (lf 1450151)) (node (lf 1495237412451287052) (lf 1044917583902081046) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1630361895557480490)) (node (node (lf 1302663) (lf 102262634922008) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 1026940569861783642) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 891817185730150462) (lf 14295916739) (lf 14295916739)) (lf 16040845503)) (node (node (lf 86871553228934) (lf 981870488190664732) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819325103) (lf 6494019600652427411464) (lf 12819325103) (lf 12819325103)) (lf 1843419) (lf 3162411)) (node (node (lf 14966595743) (lf 128650914381876) (lf 14966595743) (lf 14966595743)) (node (lf 8486466157489772093574) (lf 8560181039900245147660) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1603338648727339044) (lf 3359063))) (node (node (node (lf 1122439) (lf 109959216431111) (lf 1122439) (lf 1122439)) (node (lf 1044931881714614408) (lf 1053952271484534856) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 7449747535) (lf 7305676353091263610912) (lf 7449747535) (lf 7449747535)) (lf 13503521126143398363182)) (node (node (lf 5436088337) (lf 1008923970718318616) (lf 5436088337) (lf 5436088337)) (node (lf 11879702701) (lf 1053968764695822438) (lf 11879702701) (lf 11879702701)) (node (lf 52232775720983) (lf 936857580050448454) (lf 52232775720983) (lf 52232775720983)) (lf 3383707)) (node (node (lf 1269787) (lf 94565516623916) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 8191291192222633558024) (lf 13624729795) (lf 13624729795)) (lf 12913153249393756454942) (lf 3424565)) (node (node (lf 15100813471) (lf 119854284357686) (lf 15100813471) (lf 15100813471)) (node (lf 57730333745221) (lf 720657310145576980) (lf 57730333745221) (lf 57730333745221)) (lf 61029808365607) (lf 3457381))) (node (node (node (lf 614411) (lf 123153356161031) (lf 614411) (lf 614411)) (node (lf 1053944579064422562) (lf 1053954470507790412) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16040845519) (lf 765702102512386084) (lf 16040845519) (lf 16040845519)) (lf 7584161841)) (node (node (lf 10134659219) (lf 774704901304713244) (lf 10134659219) (lf 10134659219)) (node (lf 1387137825643986964) (lf 6272559592575707807752) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 66526426882133) (lf 3178773)) (node (node (lf 981886983952621714) (lf 94566053969964) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 125907840344261) (lf 666609716570521612) (lf 125907840344261) (lf 125907840344261)) (lf 53332690018385) (lf 3309887)) (node (node (lf 12013854883) (lf 8265042167208377647162) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035209) (lf 882786896731209748) (lf 128107132035209) (lf 128107132035209)) (lf 135805726941351) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p30224 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1941df43b980ca0ee2692c35f1a4933ee0318cfa9c730b346eb473f8e7e09aa0eac1d500d538de0dd8d8d80c23632039c58707ce01ca71ac5b1005538ce22784a4859f19ac167474b900a1d2a6dfc0d91b7d38b62d2864e9bbf01847164dab8556037416a47378e6e204c3bd83328e8336ac3a04dbd835e016c1828dde9afb1b3c0ec471b80f61c6a1e0c06507811c6e0b5826d1b7a1c6a3bfc0f309491cee3e9877e8e3b1c7439d4335856a06bc1898d7d066a1cdc409877a8f3f1e043cf471590421c526cccd7d04c63662718c027072938be0e28e229c5b06ec09f4e2b8376032a6e8c3b109ed343e6e8826c8df30114687422b80b608aa05ac6f9016938a602d83051b49389e07a8e2588de032a711c0f51c4311c40654e1f85c2032a70ec0571b39386e33d84909c3301f46e248098f121b823f2c7170f1517962f288090fc9160e2c184929bbb37740ec4e1786a637ca6d2cda5016938561578d7c9c2703d47074e118f161e6e411879a9c1f0aec06546f380ae02d437988210dc201bc00288249c1b03c40f44da78b06157a3c6c0b51b4e04d237bc0b50de61bdc41088130dc21e3403680070741381605a86f30dee208440986e10f1a38141d04e0b80c60af40654e0987ba123a039c0731b960762701c1af00f6380a703c0571c0b001c0374d8b860a362a701c0fd1c030c146e24dff805e02323a1cdc90e8537f606c84611bd937ee22c805706a60f441d146e58dca204c3a982da9bf31ea424846fd8dfa02d26fbc0b50de62084370806e9beb015c0a681349be718dc20d4df18b0a345a6f7cdc90f5937b61eb86d980ae1b626c0c6f3016920966c0822a9013209440486909bd3015c6f44deb80ae01ca6f4c03300d5379e0a680d70552362a6f2c057006a0f8c0364daf8b0a124a6c5c0571b5e1f4c39d8229001e00146c54daf80ae1ba43868dae9b4b3694116477d8ffe1df26c7c0b51b1e07626c8c015016a364436a478790261e1a6f1c0ff1ba51e4e3c087928e3b1f4c38e4de19ae2376237ac6f50169345e05a84931a2e1bca0eacdcb03a9377e07e813284d301f4134476f904a1dba6eec7090e5936f63ff87448533039c14c8dbc9033206c40c46fb8df602d23dac8250f69376e17782fc9a6f0bbc18b473f8e7e34dc16a4dd985de0bea6ebc47301951b6e07186da9bab059c6e14dd380c2071c09f4dc385de370a6e8c0b51b221d026e7c8210e7d373640987369b971cb46e4c8130dc936fe02d8dbe9b8f05340ea4dc580b202d46d3813a9b870bec6b783168edb209c3b64dc18e8236ac16c4dbf806201aa377c8230ddd35e66bc82d89b0b1a446c287d89b7b012404c4dbb90461d026d2cda50e6d36ce02d8db29b4306940c28733816a022c37988210dd91b6e02080988da71ccc39d86d30db61b843c88da09b731bdc05a46d9816a1bcc37b86d30db21b843c68da19b4201ba6dbc8130f1936d639d87d30f2136ce0f8822a9b630d4c27183a89b5f01ac00181329b5b022416a86ef1b57208c3a84da988da032a6d1cda301691c2640987089b4f1c246d2c8130ded368e37c8d2d02651d5e36d87569b43001c1d1470590421c126cfc0590066035c0a68d9d80d635de05a8d770dc1366e3ff871a9b3334e416a4d879b0e1cca6cbc1ad0265365641087328e2f208c38b478990421e226c9c0b50e2e364641186f49b1f35dc3944d8d81fe04fa385c70b0ffe1ce26c5c13300d636263828d8790421b82380c8230e01361641388069b071b6c39d4d818e7602d436d86fa9aff0b1413d4d7d83e208a26bdc10702fd35e605a874f1aef20843794d6f9ade1db26bac1ff04021a7a6b9c167031535c640b875d904a1d723b3c8270ecd35be413875a9adb12c42684d6b82620c2a405c80b0d2135a639187b790361eda3e2c7c5104e1c826b3c10f0e27043434f46dd8dba1c4a36fc6df0f8a14a26b2c52b062e358e3e587d70ee9358641387c49abf1ecc3dfc8270f7d3576191832505ea09e26adc2fd1ab31c8c3afc81b0ebd16d601280270b69355e10282c704f135563568507026213926a9c2c504ed12ae16182788943128405e84aa9aa313f46a7c4af099d353600c8027071d07e60fc81f7064d352e191832703ee352616282789a8f0ce41914d4589da13a40884d438206048227cc35f09f1350623a835f085d34fe07f812094eb29d453bca770c26187c53e4a779506185453d4a7594f229dc30c8a749a7b34f45ae83cf16a934f66998b6107a62d4a69dc2d91a731ccc69bc8210e9d1de641087789a6b02f406381e89a670f941e68b589a6301941dd86b3077134be3c78d2d8ffe1c2a695c3bb1a5317a42f9869e9a4f030c01541fb83f207ec34f4d2580ca11d41dc4d2388fe032a690c6930d3213d268fc1bf0af534763588aaa8f9f20843e74d1b8672288268cc59108e212a268bc8210f513456357863289f311d421344f389f21a542794d13837e163c0f44d0d86b23432688c46f00ca0fbc1ab83ba9a1f017c07783fd00ed3436221846d084d342e23783f707713426163827a9a0f07f413b4d05882218f23edc8250fb5340e208852e9a03180467d4cff8932127c0654cfd821e05e2260c4c1152213fc55444c18a0a144454444bf897e13040154cfb83fa0b0c11a4cf9896a14a267ac503090e33d267bc489091a29ca67ac39f07d9) (q (ReplayFast.packedGroup 6 0x1a9c17982fd1bea0c2a78dc18717453c662b7853c8407080c102869e9e2f01f415386fa9c2311841a983a91c22106a78ac0f5094d1b4602d81ed0da139d61ab8e749e2711941a985e307513c462f183a69e1f03f43c64f0d8852150c2174f0b80fe118c3eb4f09856a06dc6dc4b5f8b02161c5af4f078afe1582782c1c3063a05da76dc0f11db53c0e07881bf01953c0623e83be9dff0aec1498efd83ee09da77dc04300ed3be6311861f14b53bde30c861d0c2a2952776c0611dd93bd62cd85c09de733ec12f4435886a10cc5bb4e8f9d1e0e82778cb7f02a22d9a777c14902ae30aa776c06509e53bae23e86c09dd303cc0728b7c9d33116c1e88e99074d3b9e31b8e849dcb180411a4ee39c2e1bc232ec6370cb93b8616280ca9dbf03ec07e8b689dbb04340bf4edb837a032a3c6c0590f191d0e3a182689db30a1476bc1f104d11cde15881f1060a1cdc1174ed585ce024c14f4741854e0b543a0826884d70a9c0f7828304d53b4e23485d907453b4633d82da9d9f070408381408fbb11d43ee4ecd863a354a765c5990b7d04ae25784fb09a10496095801902491f761af83ba872f16f43ee87f0871b0e3400e83969d93012c2258ec786b20e3a762c76505f53b0e3da87db0b7a1a2c2674ec187023afe25e84d89d7b0e1c2e84ebb9ade376a75cc273064d3ade2d286489d6b16a40154eb380f601fc75284b10f8e1edc2684de78b52379a758c2cd0ce13abe08d818e911307340c6488591122212390c76d0e413ab6139864a9d5716942e64ea985de0c62444c6cb11113a9e2cd863e9d4b12c429746c98d621b22751c05b0f2236dc6c18db9001608aa750c0e501953a7e025809a9d3b0d4c1eb8e9b87463a66404806e83c711ec0dc84e91c1214e40f1857a9d2f06fc0798e209a5f0164271880f1a5e04ea74ac03501b20f8c0374e938b561922197c2ab0df61cec1974e91806a0f2c1d18e8f901201b2746c04101353a2e0838dde9d1315ac2b380cb003e05e2743c1c1020e05da704c53919f9370e35886c28b3f070409f41d583520752259c1b3060a04ca08fce09055e07c402b807d006236fc07d86e10dc61b446ca8dcf0e0238546d9826d0d560c0c182859f1b860c5c08f877109661fe2742c28303de3702741c0c909493a0626f813a9c6b16cc71a4e7f8bee17f434f436186c60d8434f4d0f80fa0ac41898d0e9b0f361c1154dbd860a36f438582289cfb11bc1dd4e7b8ff21f1c2944e79896214a273bc1ed1bd2361c1144e7587e20eea739c061038e032a738c6b10ad21b12737c6eb0f62124a69fc04d1a7d39b60e4813e9cd719a43604e698b4a172a715c0611c55399e2cc85c09ccb14940b54e63857e072c7114d238396348a71cc1c700c238e2730c22b00260e8a72fc2a90bb619dc32d435586aa1e12691c2cd1a45397633d865c9b97372c0eb4e5b85de0c5272cc4390115395e23783b89b6303946d8419f81d2067c228809a9cab0d5c1c74e5387d637aa728c3e71bd534ee15485db0cee34ec1154e4f826a1c1437f4e4d89c604ea6fcc7d71bf1392e1ab83c09c93136c723c5d5078139160fd82209c8737240374e4188fa0d5c1dd4e0981b20a9c1418e089c7f11bc1e04e3d8d621b0271dc2cd1c4f11f40654dc1854e370413543938b920e4a70bcdc900d538260f7803304d61d0c035473f80fa0a0c0f7873e9c0703cc0f44dff86ba0d6c34f4dfd8d6215a43604df58ece1d6a6f9c2a91b4b034c01c82891b49379e2d3802a9b6b05346cb4db18b2612a26d7c22d1b5b36d41d14d9980b63662039c05700e51cfe153873e9b4b01e46d6482580b620926d0c05b1b49367e0688da09a5701946954d8180fe37f2369c05d0da534f60d38d9e866b016c19a4d3381b63822413c45d1b5d208e15582da904301fc6f9481b80fe385a409c46b0ac5204615a8e02901f118c6d8480d8c2234f2405c0651c4d20160d38df49007069c6f3480180f237fa3ffc3e71a6501be02b806e80d7015c035407180ae01c2036c05700d908a602d8228811b01e4046426b80fa09aa0b5c07b02d50e9602e83a4874701741d1408980f2022220bc07f082d0e8602e83a0875301741d443a780ba0e9a117c05b045d08b602d822c8277016409d413580b204d209bc059026d04e602c813882670164099441580fe105220cc07f0831022e03c808a84db01f4136441b80fe106a3fcc81b10151f0640d87c08ed7206c3b547dd90361f7200ac81300291fa640987e88e07204c38147d790423602368c8210da11e6641087f88f0720843cc47778f061dda3b2c7830ec91d363c1874c8e4f1e0c39347cb8fae1f2a3ddc7d70f751e9e3eb87a68e4b1f5c3924355900a0d523f9c8050fe51e9640287a48f2f20143cb47df900a1f7a36bc8270dad1fbe41387ee8f031e0440147ed8f021fb23eac7810fa91f0e3c087c28f631e043d847d38fa620023f5c7d30fd51f463ff87d08e5f1ffc39746d590461b52398c8230e611a464088690900f203c3484785901a1a4236bc8070d210d563c28354802b1b5c00a46d58daa0052368c6d10029075606b805703a9385602d8e149b2f03f402c8d969a8701346a14d0b80ca342a68cc0f31a3134060318d00846b018c11a43bb80ca0eea09fc061027d0516030814480ef017c03b414380c2050a0a0c06102810ef603283bc877f) (ReplayFast.packedGroup 6 0x19402f880d16c918361e883d719dd00e61e180390c1a2f3c60183d107960f547d48cd70b1a334a670c1f11049332679f85c2980700e43068bcf078601946018cc907c20f9c7d48cc4999301941e18cdf07ba3ea46634c03807218345e7858d180531ee1578db29753198c749480181b201940318c7b175200cc1448ee31001300e1e1806519ca0f841f38cc9180633827d6c06510f6096465683e7195d32de6798259196d3eae0d98d8a979f183401c83c300ca017c5e78fab16aa2d4c1ec8fa916953eae02f83c31f562d741e28fa9169d3eae02f83c3079a0f1c5a68fa98046005c26b8fa78a920e3a3a8c7310ea13e9605b80c3094938ce5ac83c716a132266e6822a979f18342c68bce98d3053c0d381d8980f198c3614c038046005c22684d7071d2f3e02f8b6316423bb441b852110e12c4663383d118d1183630683938726220242ec06500c6325c42e8c94961f32241f38c8690f721ec1f383e919cd21ee66f83eb19c50e4e365887a807300e4032805f160e0e4c57bcc0307ce30121c9c05f00ca00e45838c0700c22f3c1e180c3016e2bf42c88c0502a20f845fc8b0f106e13f441a854115ee38cc0328bd507262f6a587c05f00ca2c1c0308bcf180a05442c88bdb0046005c2a38565071e2bdc2278bd5072706841c98b7895fb0f0c7c5403980720f0c57e8f8b16130f541e88c0c95fb00e41ea83d1182216346064af7817e007c2a581788727061441740398c1a017c5878fa700be3ea41e683d3078e2c2c5888b0515fa00e441c8521110100e602f83c300aa008c00b85650a8e3e946868393071e2be45848afb0862113c7cd807f08c22b9401c8af69f53017c5864fa780be2c3c1e18fa710622c327d3c05f00c22bd47d28af91f4e2c3257ec05f00c62bf4154825916013e9e0a784e1106d3e962c88fa3961a0f34585460d8afa183261ec3c91699183630683c3018602dc2548c3c9b3f168c2e640398072367a6d2c6990d2613da61ec48d00be3e8c5ae4bc3856a362a306cfa707aa18347d2848d0786030c05b8063187a12a464d8253191600cc0f68259196603641548bc300d639dc3708cc31b2a08aa5e1c06319360aa40308c3b017e02dc0a68c7503d206040cc8da517853e9e7d1848d07863e9a5abc6b316ad3e9e06180b700ca12a466f460d891a0f0c032860d1f4e0fac7c58cde9f4f3e8c0328ce68c1b0f541eb848d07863e2c67746098c1a1a4c3044fa5891a0f0c06180b700ca3e942548c029f4b12341e183d51f1630327d1c51b0a1e140c4348b2710e10e4e01180170725310e00683a897372e6c621818717412e6e0c4818317353e860a68bd09f3f01940308c1702922f6a7cbc4210c9112362468f969f3b07b47c24f0f835a3c3a7cdc0bf003e15440bc4b278d622d5a574cae715f22b940c28af695cf2b9c5748187164d2b9e0c4818315cd3e5e366888a90a33e5c4284e9b8026001474d4f998b3216f27cbc48d10a53d36032806107a230d40a68c709d230d3c748485d80ca018c02f83cd07ce2cea42dc85d09f6143c42d485d90ba13f44364cf19e9a3b2a661c06500c230ec66f83050bc6330c35f8cf0906320c47cb886d0a3a216a7cbc5070a162172418c8391062140c41b4b5780ca018425e84f696430194030805f16c62c842708b56987b018403284f3018602dc2548ced187a33841ea84e110b53e56117870b02753e4e19c834a9f2304646ed87630f763cb27c7cf251bb53e362d1860a9f17030c05b84a89f131b9c3c783d10742001c0364f878c8a191c3024f8585522092369c6d304553e0e1a783c707413e060f68f7f856e08aa7bec1270a9e04827bdc48f1c87390c3d64f798082038c03b4f77803a008c01484bf09b13dd623e83ba9ee7112c7b8c359084d14e629c817e9edf149c0b54f6d835a03f409d4f6b80b206d437d4f6986ce1a7a7b3c53b09f13d96157822e9e8706cc09d499b88f219041b3842892633414486c7f30f9122be3f7875a8d131a8c35286a70d121a1c34286cd0d9622bc3fb877713ca276c4868e7106520ce44e3831702ce24c2457c9e513b639c46fe890d115e24c62a5891c915f0ce44e38329115e3d0c3e6490d8a7e277a457c2cd0ca60cf419c89ef10a6271c33686630196059c4f98f210c76340c4af82611daa273a2dcc75b0eca1b5c40f85b90d712266457890d11320464498490d822a046c46b48af915e243408b899a9ec701840654f618d5e1b0271fc4031c7e101a7afc59b0b793d7634386891e513d6e0de8ee09e93168c7a44f5988763d5e3d387e09d8f17342e580511d8d0e5e2cd83970c713d5632a859d0c713d4e1bc8385005538c600c8e309ea3012c0504f4f8b3616fc7a6cec50fc5361e6c3806e9e97045c7964f498c56172a7a3c3290d85201e4038f458f76133a7a1c77702ce0c5a7a0c1cd03153cfe3ef87609e7b0bb408a82fc9e770bb417e4dd18d66374279cc465172f197c3e986fa972b2e1c5ca8305172d3cde194834a9e6b104431c4f338b36098c31d4f31882214a2797c5131ad935ae3568d6a9e5b12bc28084d089cb1ab40988501022e13946afcd5f09a13cae258851302323ca62688f2785fa3c963b287bc9e47155436245e78bce1a7a790c263063218ec3f987729e3f1f7c2de4c4b84c6059c6254e9d88c23a7270bc76f0ed11cb670b872c9e3b))) (q (q (ReplayFast.packedGroup 6 0x22c04682530302061c6408c4d050e1bfc64f8e771e0a0c14654411f8786047c08e8039011200c4209814901f60c1c1b5885d1b7e1b8c3808453016e008c00b809b071e060414c4307882603ec0a4806500c60d5418383eb193236fc370870509660d14660430782920d14183444b8046005c2218d0d0a820e3a1aac4130292036401883c300ca112c42e8dbf0dc21b8c38286ef0e62094c587835517720f9c5dd435583da008c00b8355051210c410985b70721112e06180b7094a110c218814901b200c403586e10dc61c14377825310020aa41aa8d1908950d560328021011602340c3885b05020a141aa8c471d9a31f2225c06500aa2ef45db81b51e15104e06c803100ca0f0c0308c3507ce055c1f58c3300d630e437186ef06d62e447d28431011a0a241298c2286d7030c6d8435580ca01846118c8501f612ca08fc11d0112019408f859315f90c1e06c806500c6018461a8c97197e0aa47d54295852a0f741f18ce2852b33141f48cca83b7092c2e6411f823e0f9c1f08cc4823f331c1ee8cde823b0224032811f023a31840ed806507d631c20edc25918e5047601c806500c2047c60b80fb00c6317408980891f3e02fc00f8dbf05521b846e787050966319408e818103b62e845cd8f0502ee317c1878ed883b700e4044811f00ca04740c081131f3e018c62e8dbf0dd21d5c15480d9016e005c04c828105a904760328061182e03ec0898f9f00c631746df86e10dc61c0437780d900620f0c08e84cb03b631bc14a8c6707c60db41b58c7301162e841298c5b0da201fc415844718d90a560328023002e0e3c218844f01162e820edc06501b20f0c011801709020f74588838f0862022c2298ba0823f00e4044806500c6018406b81530daa047c14a8307034e30946198c29091a36fc373872f03b50c1e044803902a6035c018806500c601841838c95186632b407d8dbf0dc22c14382857d100a2fe466f4307811200e40a980d70062123457b42998996047214ac6d51805047e36a80890072054c06b80bf016e01940318061003e005c0c081890306047c64a8c33177231540d3809902ee0a04187830705320a546438ca31bd207b41578742860f007c05f8177061e01840328c3300c6325465686ff1b7e362c3708cbd1b9e3c1476b8ca2823f00e40c481810112054c06b8065016e018c030801707ba0fa4225811f184a2e4461c80990502096461486ff1b7e0c0e374875705a9047e36a885d034e00e407d8181003e02241ee83e90896060c0c4815301ae00c403280550e062efc12c8bb10dfe36fc4018d8b0dc21b8c1838303176a1c147828805175601f408f84cd0fae12dc20985a106a91c0e05b8017013602fc00f854302f11bfe032801f05520ad41578ca91e0a327a225c1830302054c06b8065016e018c0308055002e2e6c6248c15189e315c04d81a70896314c12c807f08b231346df82a91aed1b5636a81a700c201940d58c370b1a2bf236ac3c3018602dc25480890072054c06b80310e5a15f4044803902a6035c0eb80bf0302007c03280390daa2e6c29f81788dab060405b80170a92026a044c06500be00e461e808916a911460c48450899b01f40f886d488a30344045408980be01941e180bf016e008c00b80890996143c2668b4b071e114437f854903d11bfe02f806500c22c6c0a580bf003e1c0c41b8839165213cc2b2817888a30f0c04484cb0046005c032805f099a2d2c2a8838e8113017c03280611636052c430808915e202dc00b86ff0136019402f845108a62d4c1ec8b4a8e07017c03280611636052c5968183105d1bfe02f806500c22c6c0a5854f1069022602f806500c22c6c07d8089165206b47278f4c811300dc02f806500c22c6c07d8063167602fc00f817902fe060408e86ff0e061c1437884b3026a2d1c051831d01122ce45a0486180ca01842a0886109e61594431c8630a3621a261ec05f00ca0f0c61e8c7516a62d541ec8dcb16953d3601b81870239372e01180170a8e3e9a63acc3d0786030c05b8549094930f602f806516aa2fe6281850911012d0e2ee82a901ba3a8c1d4800d00263e1259cc285050e2d0c1258b3896bf0f3c61e4b07860a200a582c14d15ef372c035486d8dc201aa42dc289011920b60f6822883371ef43b2830080730f0c011801f002e00e42a4854b0a8e0e3c4168129033520b600f80170252019402f882d160e0f845fc482d87aa0f1c582419b80ca017c5868c0507962ffa01cc3c31f1600e42aa8eed00ca2bdc7d1819b105a2d7c42d8cdf18e23d342c2883890b70f0c032806110b60f841f38cc51866135c26f8860905b15547d1819b1dda0f0c02f882d10b60f541e684dd078e218426b8b4c905b2f3c2aa8eed00c6018443683d1193630ec63a814d105a0964659419b817e02dc0cd81e89f47007c00b854b0a8e048a416c46700aa06d4271882d1dc7036415487d70f1a1b84001806a96130f4c1ef8b4a95ef01947718b0915ed3b8e032805f1f462c1a5e7c06500be18344068bcf079a2d826d9cdb3198e0fac6654db387c20f8c6734ce587960f5c1ea8cd88c1b0f54306486d8aaa3bb4030805f165e2d7458f858509c621b25afc5551dda0194030805f165a2d545af8b1b09be21b2601c2d100ca017c12c8c030ffe33947d68b5299cb0f4c1ea8b6098072f3c3068fac979f) (ReplayFast.packedGroup 6 0xca43b3830898e71a5c6a34c7188da10a25dac11b176931be1b98d4e98db1acc3024c6786be11d4214483990721b123e2c7c51d4931966b4812a98c31ac434f4c45817602f462249c59bb60bf417689c4918f231c524852111d5231e28d851f118d317e30f862114c131766b1831898b7316c36786cb1525316e54886cd1541315e24e80ca98ab0b8c1514c539ade396a627c7bb0fc13136357860e98930d9c1ac85ca988f08140fb85cc988b09fc014842e987b144428a8a4c98731a6434984f0986f0dfc7a44c358b4618b43024c2f8382041c0bc4c29902e1d743da82fd184b1a3c2684b5f86722d7a611c21b0ba5305e171821b05452e863558ba0982b143c2684c038a0a146c51a4bf980560bdc2b2c4c70d3d14e629c8564979f03846fc4bc78ebe1f1a3e2c7c51d5d2efe1d88702977b3aa45ddcd6f1bb12ee63fc87f10c7d2ede1bf85d0976b1d9479d421f843e17425d8c95702362a825d5c75f05f92e863fc87f0973b06e406548978232046c44b4b918eca376a0cdc19b09a92d8e0fe82c304fd2d7e36386c50d5e1d0a5abc50f0a2213ec5214b478a0a234a5a0c21905452cee17282a29673073479b4b2d8c2633c2595c0db1ef52ca60d78d0e80e7036c03946ed8d4a1bb2246c0db09190f1e23c83c6964f036c7c44b2181c23b4258ec05b1e111cde0d98736963711747834b1981b63a62588c1b51a5d2c3e0e28e88960b0ad46de45a18902168257ec3d716bd2bde6728db295e306c47b74ae7836a3a0256bc4691e21294630a8ef881ab035472c4a23857e3b6a272c4af09c9209e06f882690470374411482188ca208240dc4611035204e0db8812901f0174407441388b2104a01cc1c50071233e3098eca91270b2c772459f820e167a255c1c5095522060e28e08833f011c0cf487b8c86355a431c2c31a0d218616386c690bb178c369485b80f601f4754485188fe0b1c065483b8d2e1b0a41cc697064120de107828e906b1a3417d483382323cb2418c3390d851bde37b8001001a3a3a417c3611cf920ae0a68bc290533624036480d869e0e92400c0e9013d1ffe1418daa8e8711e416386450ce11b4e74d86d28e5b07c47b247038d62130c2b784f08e03013409446ed895e1bb427f8d5e8dff187c30c8a228de30dcc77a46ed89fe12bc27346d59126224428a889e8187030c78d8c448da323cc467837311b51836310861b0c4a2b5a2d0c3d1052914e629c880c8b1b0c9c1498d4a8acb14e45b087ff16c914e6306887a899b184c310861f14b912de52b8ef714a112ae0878538891b0f9c2c3849288a31c2c09c444d83da0ad4114444b81c63a32223c5af005510561ab8e5688270d44219841487ff17bc7ba43c78c8a3c321cec0ef07fe01da1cdc1fd09550dd635884f086d700fc1ed85bb06e90d560838dd2860f16c420f8648853307d411a422584e60a6a0edc2ab01c2075e3408d16823f1404283850d152502262f18f7e804701841e180890046047c1ea83d118763e2c03080230112047c1ea83c30796372c617411f80c2017c1e18b1f079a0f1c58e8b191b962bf208ec4b1099d0306292857a80ab09640ed40398a7605e201bc1a701ba1e32011c03901f60224031802307aa0f440a48037179e326c12c8cb301b236fc15486e10e0a36541298c8b1cee07b4115808d198633b201bc089006e00e407d8023029201542c680c0818706240c18b9c81830f0c04483d50796335c225811d01120f5c01c803107aa018c6798c9d178e33a465b807906a636fc37086d104a6323202ac55509c63bb441b4037806e008c01c8149108100de01c802302921b3441c40238112017c01b83cd078e01545a680c1023e0f0c011801701862c9c1c7411f878620c2060c089006e00e40a584e100ca018441b856909e5015601c80370296022427080c100a9030e2a688630a1e145444040c180ca018441b84f30b22030a02ac14b09c20f0c0328061106e13cc06185470aca01540118017023a03047cd838e818720e428d88408183044c02f8ae7034220ba02ac06100ca20dc27981131d7e20d42878569107100de01c80fb01120f0c02f811f044a2cbc0d3803708b60e741cd846116ba20ec41b813516b62d5c383844b106a1bbc5a7836d007a20cc228844715e500de08f805f007208944148b2f00c62cf404483c3018602dc02a81d701822d941e48b4f089604745ad8af306a600dc0c48431105e152c25141d780be02241e18b5d078a12345a78dcb107103060d3806300be2cf407d80c3016e015412c8b450552037405a878d0e5e138c59084a9018202fc05b805f0afa075c0c081831d122caa112c089044a00e407d811f00be2d7422d806300be2cf402a8349068a2d145a482a901c20c140d988291b4508961e180c3016e022408f84a900be16447768b6309c620da08fc05f011200e41e18147165e047c5a783c516ba164c7c5411f80be00e40a38b2f00c62cf41e1811f16ba08941a28b49060a2142112c3c31b95047e6e580c3016e11342514037806e01e407d81a708a2034437886ed0e1200543eb82250265047606180b7089e372c251408d836a022e27181348113047404480390786030c05b806500c20d2408f8eef195e0f9c1f58cad19621294032836b1762033c018843101161b8c035408b819e01940308c2900c63244018801f0dde)) (q (ReplayFast.packedGroup 6 0x3a3a787c07b1e1d0b7e17382df0195407e2b48594a03b0ce41a582e718e516b62d683b8a0371abc33786c2a033172c6798f52a02f046c6ed501581e6375a809cd731ab2376a808c6c3058e35a4192810d02f1403e0f39008a01b27d436589f2a0170b047815009867a0cec065500788e61b02802c2a305420b7c13f4b3b81222cea801c64b10c6183a5aacaf7169e2d545b250018d2a1a5c088409d81c602727f5c5d30b9a169c1c74fa18e2e1b8a650c5ff0d3d320e25884d2988f311c13f4127809e049a0b7c02b02de396263fc263051522be457863a97671d9440f86b88acb1acc2b24baf83960c8a5d2cba519422ecc1438c82974b2e941418289175d2e965d2828518fd03561318314807700ec06a4c2d83ee09f260ccaa71fd62ad2597c3590055283e59789ff0a2a283a597c5111859054e0a98bdf1f422c3258fc13500121f5a07dc0fb0269054e0a38b1f02a630620a3c14702922cba7d3c2c504fd0d961b284269dc711ec1dd4df989c63c3a5aac3c916a9335e7ec8cd7151d2d265a48bf69b7f37e46df4c2d8a3627e2601c10b0d3d28de23884a2918b2314460851f146d231628c851111891a1e02d8ee2899f1a1c2674a3f980628fc7d38a929547133c08e84af15452d26616814916911bde02e86f6820b040c082869e93870bbc17689c29fff042427b4b2983e22ca2287c4870a1d3ff62a285510b4a09cc325864f08f2109c1ac8ffb84361742287c36d0a1e334a7fcc09105ce0a7a7f9c50d11b5142e2858ff30a2e14045214ff7954223f42808ab69feb145429088d28a172a2c46e850b14793fce46584fd11c9332666482fa9cdb13dc73684f09fe3185430f89b8937b1b2c4de4fef86ae0ef27f6c59b0c71185e30b8ae09fd710445354fe9902e1ae27f3c4b1095e2a927f2c59b1f993f6e1b98fda9fc70ce47384fe192fe083c4e04fdf8a963a6a7eec34102da0c8a7edc37114653f6625884b5151535a619f8d69064124364868d029deb3bd417d44478d661a7c2d684469f9b1a9c7e645af8b5e08c43054f7b8aaa3dea7ebc8af1f793f561d884008de30dcc63e86f09fa71b3c56e4fd18aee1b027e7c0e10cf60ab46bc4fcd85da1b5c40385b9102a0bec2dd86b891bf146427f88de9f973c942694f8b9f161d6a7e4cd2f01953f1e1b9837114613f161768ca89e53046428b8f289beb37d417e4ef59e7e3bd236fc6df0fb13f0e05a87d10ab93f06176811905f93efe17686ad0ff13ef62cd863a8e9b1d343f14fbb841e3d3a388c75d0e213ee62bb83ad09e53ede23b857a9f6b11e464b842e98af125c62b4fb3921a18e2713c0651c4d3ec61d68670989f134c6278f5e9f5f0dcc66f4fad85da12c47944fab823232da7d4c6a9095e201a7d3c51d14793e9606482c71f47370c2bd86c69f3f13146304f9b88da10aa7c5cd610a55355625a85571aa9173e1c285ce995304646544f4586d23d1274dce9b02e231ca7c4c40d0c713da61b68d509d373da47c489b19d3626c27c4cf691d1b1b347464f7b8ca61b027b4cf691ef63dfe55d86cf15893dee36686cb15713da62a785511ed23dec3678ae318b62a0c25884111c9e1f1c3db88fd1e5f04647974f7b8a9e2a4c5398b5715a2279c20882ed1c9e23bc3e3811917553da636686cb1e223da47b7c51911d93da636686cb159e154478884b114e2104472787c70f6e13446bbc11911d931ce6398d769ecb0ec42024f4d83ee36c27a2c2090b9d3d062d185ce98db0ec46364f2d85da0c2a793c6b11aad393e2948e4f0a5d3c6e36b87f90eb61e843f882fb087e0a1c31f4f118a9e316a21dc4b10822143c1b68487099e10ec784c7a50f713c1e258852a9df312c46814ef7803600a41c74eef843a174a601cc03147d3b9628885150a3223124e9c6a70d46274a76dc5a9042e174276cc37f1daf18c42e54c038a26145c5274b57957612c45494a3f91de232c28788dc8a0728fc5ab8c030a053b466de8320947f3b5c51f8ed09daf2a145498509146d28fe27f8515147d3b4652784fd1555140e545850314793b0e74c8eb58d9a3a6e36789c09d3326c4746c6cb135d393e0af8e4e9d13167432a863a9d03092c1a549918c4a26424c7c98f0c4a26ba72ccdbd0645393e2aa8db29c1311fc68f4df98a3e141428d88c29b9712f46304dbf9b7e14342908a3e9b7f231428488de9b7b0bd417b802a986704c46194db398e6355a6d8c2bb04f135de19c8d5d064a35a616386c29abf15ec6adc47f0d8521ee190887b0d3d355e19c86c49a970d642144d4985ea16a434f4d2f83c20d2a65ec47d0771294e65e861f0c4a294a65ecad90c46297a5afcb5f1979345e1938d490645343e34d83209a0f0bb408a8d5b031d33ce2d482170b9933b6359869e99d30bac17e4ce58ebe326266fcf5f1e8a1f8266bc4af154d331e47586cd11e933161b98ec29987009413c4cc181ca026265fc4e3170132f619c8838996f3c9c26a4cb38fd61e4263ecc7d0fc132c617686ab0dad260e35189828713174c2e683891d6932be79f8300912304644484cad8e4a3d02654cf271065328e35983b109e1327e176820f05f5327621f8f570b81326e02480a099330bb417d4c9786ca3da264ac087087d32461078087051d323617682fe9917012404d4c87861237d479d4c8584360a6a640c68f09a531f63dd84d498eb) (ReplayFast.packedGroup 6 0x35e40f581f10fa60a045b8865b1d9a354c31a831b1a2d35962ed8d871ac943860d180b106aa120486f8ee916d606940d590e0a1bf11d403286770bb60aa47708b7103e231ec69d873d1b2a0a0c3c086e116da196c31a8c6708862ddc74a825115c90d560588b7d16422de486f90e306aa2dd2871c1b7035e43865c0853b16d1437e1af84750cee13e421784310c6a124472f90dd8fa61eba1aacb7d16422de40d1835516d206b40d88b671702436e276814486ab14ec5c081b506aa2d9a86cc7810cbd435e5b580f70352348c5ba4d878002002c6c350d580fe116437950d383662d9c2768ece9b172d9c7788d8a9dcb124c2bf8b7e96432c842ec82ad0cf6116c3a787990cbd381e5b982ad0cf6116c07083d11dca2e0c86987910dd2381c76950d38bb243463e9865e9dcb0ab407083d110ba2dbc33d823d16da00cc372c6e500dd0f361e68b7e87a7071c09f801916fe0f341ea83d316fa2b941ce8b829d770f545bf4dc79b8e2dac6ef810716d206bc737c34516e9371e0d28dc18b3e2da26bac6bf170930860448b788ffb0ae422f83b90776136c27685d517022dfc0db865f16361f443fe4c098cea19dc5be8b73057e202a134c5e3069e11a41d4421183de0a0c108826917973aec69b45ed88be036c33d8e6f1bd5179e2f685e6971b0fc41ff4a3f947e23164628ee50a42146c46a4b89897a13d24acc4e909d635d2480c0e11b8123fe0a8815702b22f2a451c0d71b8d0a1e451828705062e32451cb89050a3082450c4ef0d3d223644688a11202046447f48a1822a045c4ac488d9146223408d88a08de3083c3784439886a2ff2219c433181210dc5be4433887210cc5bd5057862609b2721c0db1c8637ba7d9c1a709c204e279ac45b0b0e0f34249493388be24ca027c04f025137be21990569acb0adc379493381b60f9c2498def00d91976159865c921f0c9c0e183209137226c4998119121d33b60e2853302f52f8e0b38d64878b0f441e28b5097af3b1c1c64bd58b3a3cd25cdc4bd19d92cfe25784ff09a12cde258811709a1030e0618bd68a5310447d985288fdb0a1c1428be28c531a5c34d8604819f00bc31480cf0fda1baa59ac08708812bbe2ce8295896a32c20b2c61107ae0a520b0c16102ca3642576cb9b17a92bae5768b3515d60a0c5774b35850a0a1c59b480f85062dca2ddcb6d0b762dda3f2c80f0fca2bc2576caed166a0a2459f50998d5e16ac84c50cf898614f2866c029004e0be27dfc4b508223efc3f88638843f0e2c10f50cb84e60894864c2a1218f039c04d50c5863e1a7a861c56f1c79430636686cb13c942ee2bb90088e9b0a443a685c0916f1b3c47748a9a1762682447c8a9116e046c447441d883a192285fc61511ed42f66c4813693673fc44d98619136942ee1b98998a17311047ab85c29f930b7c7e450b78d9e23f285aca8b0d962a22859c5991b0b36142de50b1916a1b2c45950af94761b2c51e40e388061014071844f889e3a7a856c4ed20d142ae2cc8cb0a1531b3c52750a791e2429630c88f2a14722d410788f49edf24dc08c891291c314447b748d3952a185454c48ad8a322382071c0e901c6101244ac8ad112a046c46950a1837e06e46d9509f863e220443d509d8b56198c325509b839615ea7a3c6531e8d42663318604a12f23b436588eea12b03ac0f4500b88fe402a849c6b10af21b12848c47f08ee3a4a5d7c1c5175d423e35786630c0d42362618364a0d70364340906a92930c0c6f4409d8c3e2522020c04101391b7e258859b06e616f420886de9e6312d4798403984e60c94190869b021a00e4327508b858e4052844c2b5045936be2ee90649883177415a8dae9857191413c485d88d22172067c0cf00dd2f7e338847f0d892e7e163827e9733402436241898312061c0c18b9e83132e640c48c4097ab2f545bc4bd796fe2f5c0c28bde97ab2f6c0c28bd4968b00cc0364b15962a05640a68c2a962b2c540a78b44a10f00940905085920e1b2c48250838d9624a2840c2c11c4541fe1018276a0fb14940bc507b8172031c2524d4b88da352a83cc087114d41be00c906ea0ef0bcc18b507583920512839c75710454156028802b06fa4152838c1ef05061d0239fcb7316da1cfc5b8506f804e0e426ffc029004e0be46ff506d834e3774099506b854e0b6a834c47506be0f02833c5db1f021cf43f68626a0cb3a8c1d19063801a41860098824a097168c825505f88d6198282ec0ff0285416e0e38144a0b3046c79d496592ce1b2c4b2505788b2124282ac0510441414e11980caa0a31ac4360856f209f11dc213504d8d3a1a5c27a504b8c5a1732824c4c709ed411e0288b2e9ac7358c2954e1b81c2386a6fbc0571bed41162fa8e74a08710cc1b540fb836a137c07d504188b613847c1503f81de017c0e58e20a07b0b0c065503b88c20d4c1d05039835a04d2726c1b51c9940de3188eaaa06b18c42d2903384361732818c5a50c951e563da87949e470ca4791502f81b201ba816c6e700d940ae0af8d36a05334b409a50278c6a19c2812c3cb19a9222e1c986cf111537d61768df50619408e04d82a29d5b3ab41398d0e96430ab45904f3980fe3ce26d1c0591b450cbe0d4832e9b3309946cc4dad8bc636b4044502187ba00d40364e8f8e721b9c035800504552c9e0a68b2707a234b440280110006)))) (q (q (q (ReplayFast.packedGroup 6 0x3b3c0758efb00ee2db42dd801d005a3dd42ea8c7b0e6a1cc41098257101d38ee71d8ecf96fe011412e8b8301d601dc37c83f316fa00345bc4e3b84ba2e0c5b78b8516ee3b3c5bf83df04a238ea767c25d170619dc87b4e3b96da16ec8334ae787860f8c1dd835716ed20b623e80eb00be3d6c1638b75019638ac15a81bf03722d9c5c083051dbe2b9c3868d83105a36b2573cae716fd35d62ee85db16f238ec5c24b9785862dc403e82bd16e60b2c5c28059054a038422f867b172d1ff65c2867b08be03842ea82a50192136c1d887fd16ce01640d98c0316de0b0c5b890d11e2d300e0d98059060a00246dc8dc51b9a003c11740098012002c7ca42558cf6038415282c9058a2dbc5b8825516da31ec69c8cb28ffb0ed43fe4bcf80fa07c47c24b45854a0af415f8b6f16ea07c4182822f0e163db258cc67b179d12365c2846908d611945bc8b8116f61234371c5ab0c9512362b78d408563448c0ec41ef8c022de42f88b83019a02f405c80bb03de2b9407780eb221a2df45b58b730d020a9c14182d90eb21ec479a41ef83de08243008b790be22e0c2ea80cd017a00cc1eb806f1d3a1b8437186e916f6373c15887310eae2dcc153828304d6084c16c86350b761a041ac8b7d088610a2158c0f516fa0ac422d845f16f218045c242b181e22dac07a8b7d019a02e401985d500fa12345bc8b1909b62d1415882b316ea2e142fc85ff18062d9c2718d3d8d7e2e02601c1410212300a5a2c0571a7a1f5c5b381a51d9e2da2246c0f116d603d45be80330bea2e0c1f481db0baa1b843758d950f622d145b786010bea2e145c18675091a2dfa5a2c1ef055e08aa4acc0ed15ca03c45b580f516fa033405d912516de2564893823492b303340768ae501ea2df40788b6b224a2dbc05d8b4516f2256411a4b4581e22dac0768ae5029a069c03e805701ea2df406683d1164e138c5a28b810dc237243eb9107056635d45ba4959819a03b457280f516fa03c45b5912516de00a40a681a7017a0eec1e083c309b625645bf8b451702161c37087cf0ac1449e22c845b08ba2dec5bc8b8112b241a2892c07d029a069c1578d3d1786117422f8b751aea2e02891c14d224304fc5b3511f854e0a0c4a4511d9c0e2b9288dc4db09c643ea745c1b5036206ac5b38b691d162daa88cc7891a0233ec5bc85d50be20e9c1eb8b82a22f13b45c04df188ba37c288ac3c3019a2df477480ef16d62b945bf911382b237aa676c45f16f931166228b6f05520c740e5847b0d7e2e142998ced02fe35ec0ca854b0aa203e45b38b6b0af613e426d8b7b16fe01fc232814f006d311618e81fd16c6224c67d8e931ece154467644a380ca128a389c34316e5191e11c8b6c89470c74255847b03963b842518b7b1a4a14ec62284eb02fe191c38944a388f6072c77084a316fd444631a827e8947033402c845900fe02d4397814f0b0e076207ec4db056e03bc2518b7908de03f488885db042309745c140fd80be1cd439c8dbb0e6234b409c8135060a000c07e8edf16ea09440e18ee116da032c5b882bf04222dca888cf811b5b09445b640118022004c09a870b0455128e26d8dad01de0adc2f18469221e3c4c13483a916f62ddc1a6846d088601141c785470945443e3c787911a5a360c09a9029801e08aa6d6c3c307ee0ff45bc8b77069e11a41348dad0f1e003c8144b1f8f5a1ea43848b1ea21b017c07680caa2170c3c0c08176a21306a415587d6a20f01f41588db89c270aa41578b731c262dc279acf3516fd441633d8d74a2071afc5ba50f58552116c02e80e108fe11e45c08b7b00fe43d45b581ab1b7236dc1e69102a1eb01fc22d805d079a43d46db8db9036a06c45b38e8b16d1440e876903aa2030a0c5b850ff81d63ba457283cd0066076a87ec0331d3943ee0a08b66a1f3117c5c24cbf9a4632fa81fc467207e2e0287ad03b09b63d8c5b390f1837605127b1c4e116fd076e06d806e801b03ac1e6805f08b6017487a800d00260d4c5bd90f921e211e47b185dd16de0b2c06581a3037e06f45c08b750afe076c87b4f6381d60f3402f845b074e136c27084dd16ce2e040dd8ecf1ec6402c6918b6905962dcc5ba81af16de03847c250f5a1ea43e65c28b2121ef095c5b950f581d60f3422d90f107460e842ee84e109ba2dbc5b38b81059606ec23f8f62a1e303ac1e6805f08b61e446db8d830f5a43d412b8b7321e243ca87acdb70f5a1e446c1878f0fa20f3422d847f170213742bf90f316e609345b6824116de17740f6822b015e2c6a879c0e10d02124a878c57f170206fc06582a5058e0b2c5b88b6f03e217741154cb385060b621e4c5d916ee16ec1e48ed31966189a877c5d90c6e3844876c4dd16fd43ae12d860899c301f467050e98bc611a46db8dcd0746439e009808884ab2c845c190e504aa2b92872c0e1056e0f4442e50e396ee352e2218d4aa07f116c81f8b7ca1c3028c2ed8c7b0e7a1e0476686350c6e2dec8708d409f9f19dc2ed82a900b607ac0058013000a07c45b882c504f209fc140831d05b22da43a98db71b923b4c0378b7915ca3f3c5c0846b036235e27e7c065058a11ec0e5903f1dc22df4075845f1f9e06945b54ecd8cee176c154865884f719dc2ed82a91af201f403d800b16e22da469d822b063a0b14140873d04f61e0431a865a9af30aa402d88250df6) (ReplayFast.packedGroup 6 0x11346cb8b6b01ae2c1c73b8d74849f093c5b6444d8e1a360c05f8b6f060a2c145c181a31786113406c8d7596da34c61278b72960b02fc5b78d3101ae2dac0dd81b9037a2d9c5b48b75060a3db46cb8b050e1a34b40028d830dce43842ea90889a6335d405f8b6f034634c45bc85dd07ae419415a8b752072022c884cd891bd534c67b68d30a07306f40e38b6b029a2d9a698cd3116f601fc6ba8b7f105702fc5b7882b17020fac6f586e11b921c1458e8b75038e070c5b38b6909be3b7c81c4d31817e2dbc6ba81a31a620f0c1f78b77006a44945c290fd055e2dc43229108a1fb3db405f8b6f00b6068c6ce807b16d207040e190fca24b0adc6b25109888a319a698c35f017e2dbc30880c70fba34c42ea910916ee00d41f1806f0dc2365463d8b71224a3c32893c20304fd44962d586450c0d442606380b9088535d606380b9014e20ac5c0846316f635d41e183e316ee110e22184a49aeb441c5c280a710562e042338b791aea1b847b68dea905702fc5b781a30392072c0df8b6710562dd2883c0a7016602fc5b781a308d62e040e481cb21fb362c5ba50d1816602fc5b785dd08ce08b45c081c903962d9c82bc30516e935d66ca87150e0a02cc05f8b6f20ae175463d822b045a2dc40f5800f21a22d9c1828b75037a072c5b58d75170143460d180c7018a07040e48b691702118c5bd835f0c8a399613f842f061e399282bc7051b9e029c05f8b6f0346415c5ba8f95170207240df8b67105720ac5b55057837a071c0e181cb16d62d9c76f8b81100a118c26d906916f53e5605380b3017e2dbc0d180c708c62dec1af8d8b03822da478683c70c6a2dc40f890569c773bc45724dab87d2434205fcecf1eda02fc7ad4c2ba212076205fc0bf105b037406c82d596d600fc57240bfa20e068c0628245048e08e45728b8316da015c87e8f950dd22e043ab882d16ea0aac7858b7b017e2d9c0dd8b6b0ffe36ac70e8b7105022e140fe8c2a817f09144168b7505562b9487e86e90eae091c5c18f95170208e45b691070e0a02fc71d8b8516d606e476f82d5011a0a0c5bc8d0116e120b688387050346071c0e1808b16ce3b7c5bc80bf026a2e144168892a21316045bf408b8346071c0e181cb16ce3b7c0458b80a20f1b8487e8ece9c3b0ab470e50fda1fa2e0c121823d16e62db406c8de8a1fb3d6c06c8f351bd54386035807101b60f8c1eb8b7d16ee34445bc4d97837606e45b38d9716d13a9e0de81c703862dac7538b66a1bf08f45b650d188ba37da833c1c50d893e560e581bf1c762daa406c80d16ed1d3e5bf8f6d15ca00fc5b5814f16ce0704122825d04ae2da45b78b8316e601ec02d80dd22121d3c33f88229f0b1f443c74f6d96fe3bc40ac81bb16d53dae1238b6e8fd7138c1d340bf8fd606f45b580bf029a3b3e1228ae48fd7091457287eb00f62da40dc8b6b029a3b3a3f5cae516ea0ae40d187eb029a2dac11f8247047206fc5b98b8316da2e0406c8677006611ac7b58df70fa60f5c1f183e90cbe2de45bb8b7d0baa34423f5cae516ea0ae47678b6b037206fc5b48b8108d63db40198b6d046e1fac06c8b729edb06fc5c0846b057201640d18d9d01b23d6e11f8b729e6b0fac5bf4ecf9c7634e61238b82817f09140e58b8108d6070c5b48ae501ae02fc69c4e3b847e38ea753cdb516d138ee71d8b85018a2dcc72fcae516ea0aac06b823916da00cc4a4828105062dc40fe8d0119f609e45bc85d50c8a3a745bd4e3b95ca035c5ba823f16e619dc4118753047237246f48b6c9c3b19dc16d47eb80f6068c3f58e1c817f031c05c80bf15ca029415982b9055a2dc45ba8b731eb6071c0e181cb16d62d9c76f8b81029a08dc5b6803300d61b843828d75997e201269ccf0f197f137c5bf4c4180ca032c77082a505920afc5b88b6f16e601f40f88d75045603647c2873d21c21e041f48e5f16fa18dc86f8b7a92b30adc22b865e905b07f45b881f516da0084416860103de32fc5bc482d89b600a43c48f6316f11e2623e83c085330f5c05980a5054a018c1a9882d0baa33ec11a829916e200945b682a700662dcc03786e10f120e8426d8c4116ce138c4ac8d23170131060e38140905b029474e87eb8066191a398c0a5054a03d4705880b08e611b45bc8b8516f617641208ae5046e43f45b64657846e2db22c1c0f11c5510fe22d803307d2076c37587b10dd21fac37087990f12036c2c18b850cea176476984910c4e37ec1a7843f0f421fbc32b865f05663a9a2c1c45b00660fa40ed86eb0f62036c23f8b810cfa160a1e4c3f917050cd65bb834f07910926120824916e62c845c1425b96e6096c5c1403f848a00365bf8e3b16de09745c180eb00be3b3c5bb83df001a2df4239833516f20d3c01f8b711eb60b1c5ba8e971c562e045b38467060a310201fcb6f04ba2e0c19a8b790bba38ec0068b7d1d9e2ddc1ef80eb00be00fc06282cd16ea1cc463d8b670e7a1e4c406880f89b60512398c3051c2a1cf43c984e110190cd60068b7d07ee1cc201fcb6f08e60cd480a400d9d9e38ec5b7825d170603ac02f800d16f211f44168b71007e032c19ace2b037a06e45b38b7516d20c1419a403f9c762dbc12e8b8305822dcc070868104a200fa3a8cd391c2900fe0f882af16ee2db42dd803f050632cc109c75104251cc65b78e3b105a2dc40f8825d1706)) (q (ReplayFast.packedGroup 6 0x203c7e144dd8bb60adc115873d0f0225620f5c3f51cad0086012800d22421754010823116dd008626e80df03d6008400682b709d601f403f8b7116f60aec0fb847516da44340658ae501e22dac115814d1b2a1b846f444eb856e117c06f81eb1049137601081b5034e06cc5c08b6b16ea11ec51144a988be11a45be880b16f1128e5b6823d1705125622f82b91b7111463ea879316ee11345bc845b20823e0c5b384db09ba41d45c0444d8786161c06f8043170211740d5882721e6123c33d8b8308622e1427c85ef0a4a41a426d855c80872ddc2c3804307f2128c5728b85006a056433d893280870d7c23a80650786161c06f8481001a2e0c203868121e6125422f8431170a319c27c84510c6a1914734853716da2dc402187890cce1132021c0430d0213ac0fd889304422dbc14081f11201128e2c381cd01be120423e806505a20fe42f78e7515ca2ddc0ac90210dce1cbc86b81d88907037c2408b7b08661164247445180ca120c1fc81cd09020b442284483839a120403282d10906114686b845089072e0c10483c300ca0fcc5bb85bb09062dd403a8d2289071a042c380df0902208c3a987550eb21fa439787b10c4e31a424a85d516ce42b4219445195ca01ce0ac8072889b01d406543c788fa0034160910c86d7177410842d58582375a127c0d702b201b2126c73d1b2a1e4c37083a3000e01c20e4cb83087e2db2045c21101160d7c5bd835716ee0d340e48b7d08aa10cc22c8b7d07b6037c01f8b6b16fe161c24787ad0f0e0dac5b6824d16e61a0451841c9811600740d1c0ef00ed022e23d803f16d6017c0068ee30772136c2768b7f16ce022c5b786010bea2e145c181a302722df407790528273117c09c41a3801a0a9415681c88273069c02c80df0b0e19d41f28b1f0925022e09c808b16fa11ec01f8b6b001a068c15282a9039344345b941a39dc6175423d83b909b613b45b381a701fa2dd406f8ce11e1e2dc42518b688273022c5be803f16d611ec1dc84ed16ce069c26d8ee30baa117c5c2910301fb0c142289088811700fc5b5847b077213b45b381a709b63b8c2ea805f001a03bc0458b850d7e2dd418280cb02720b1c3868b71017f360c396408b807e2dac5b381a701f900360d180bf16de093c5be80df001a0f1c572803f16d6022c5c081c9039607145b38b7516d23b7c15a830500f60b546d1848320d90b560458b8103922d9c1e38ae504b700fc1a78b6a81170f1c572800d0786093c5be80df01162de405f8b6f0346031c05c845d1df601dc5b6801d008a0eec5bb85d507b60b547ce825a878f00341278b7d03770f9c5bf400d96fe02fc5b7824f16fa003422e8b8103962dd40e48b67060a06fc5b581c51dbe037c2c3814f20d900361278b7d034600345b581bb16ea071c0e181cb16ce3b7c5c08585069e2dfc26f81350e1e1ec43e188270d96148a0ddc24f16fa037c0dd82d5001a2dac05f8b6f00b6068c15a80b50e5e0f1c5b381c9170216143a781d8878f02fc5b7824f16fa037c16a81a3056a38a21a7c14f16fd0b561278b7d01be02fc5b7807b01522da40e081c3038a2d9c5ba8b81197e300a006c24f16fa037c0dd80bf16de068c00681b9037a2b945b48b7500f60ad437940df81b6037c16a4227807e2daa0ddc5d501162de41278b7d017e2dbc1138ae5007e2dac1a783f907e62e0c5bb8b7f0bb6161c5c281bb01162de41278b7d017e2dbc02d81a3089a41a426d83c7016a1f5c3e887a9091e10c427c85250ae215745c043c781162de41af80bf16de0abc1e38b70889b093c5be80bf16de016c0d180c516f610cc1a8848f0f5a1eac3d487870f361f5c8218417055e0aa45b6863516e22dcc0fb829304f10d3e0458b79018e02e41dd801d00ed089e1a780bf16de0ad41138b7520724424753434f8baa022c5bc80c716fe3db41a78b771cea2e0c415800121f90d3e01a90fc837701fc03d8b7b16d241a40e190928117093c5be845b01162d9c0e08b6900f6068c05f8b6f00b606ec5b580df038e2dd415a80b50fa207245c08b7f09ba2c6a045cb7f049e2df422d80bf16de13840458b6b001a06e40de8ae516d22dd406d88108117093c5be81a301be161c0a78ddd0115093e1a78b73049e0ff612b8ae48117053c05f8b6f1f66022c82b434f889a2e0c1278ae5007e2dac05f8b6f03460aa406e84a907860fdc1fe8b7f16f22ddc2ee834f20ca4344233873d17021e4c0e483a509c22d9a254c0c7017212a42a4907a889b093c12e8ae4849f02fc5b7805b03462c145c1844d16ea06f40e381c3039640e45b58b6716d23b7c5c080d700f620a41278b790e5630ac696880509b6096420a8b7316ee0aa401a8d9c98572c145c1844d16ea072c5c09039038e2d9c0e18edf037a2dac06b8829049e2de43958b6900f602fc5b7805b03461b9c6f48b6d185602d2395c46b08c62e143958b7a985702fc5b782a91a61093e2268b7503862da403d81bd16d6035c0e58b81038e2d9c76f9039160a2e0c05f8b6f0346119c271808d0d0e34b45b986e71bd2093a414c3c307f60fd45bb8b79006a20a4046472b86be0ffa226cf6d089a2d9c0dd8b6b01ae07245c081a3185611345b381bb16d6035c0e08b6900f607245c080bf16de0ad402d81a30e561ca46dd87d7220e119c5c28f9516f111367b680bf16de0c1415a8b051706) (ReplayFast.packedGroup 6 0x2de45c08b7b0a4e2bc41a9824e874f02a45b7805b020e2da403d8109002a03e40128329035e104c2ae86031b360e9c22b847d08fe11e437e8b7917022dec3cf852715e20d4c18985f908350e9e3018d9b082615740838b69065202a45b7810b0212009427785d51cfe2de437a83a716e11bd60d7801501f2009c0f8831319c231ec0b584610e6a14945bd8dbb085e18d413643a78cc60e9a277c027082613bc2ae810716d200540d780a916de042408586f50c061df419480250e3e0e9c5b8831306611c7e02d86350d761a7c321871e89df104c2ae810716d201ec00a81af01522dbc02d80270212042c37a86fd0f3e180c6cd832901f200945c0873116f6149c578831316e20e9c32186350d3e106c1a98b7909de1e22398cb691e1a016c31a86450e3f2ca45b846f58dea2e04233846316f22dec38ac7890f02228237ac65716f21bd42308b7a8caf13b43c44603882615740838b69035e02a45b7805b00f6042c0848015004e007c00686e7016a115c06586571702180c22d845916f22dec2768e7f20d1180e01381090216104c373810716d206bc03d801501522dbc02d855d016a007c00684570196195c5c08739065200943018b7908c22dec37a85d518f62dc432283a68deb19c436cc6410d761a7a32bc45d08ce2de4301ce7f222a3dd22aec01f001a033406f80cb08e62df2209c10716d202a45b7801f001a2e1420980cd01be032c5be846f08e211b45bc8b8116f6149c876855c8bf318d41d38b708abb3c4c7c2881288272e140838b69035e02a45b7805b00f600542fc85fb016a36e43e88db70826136c2ae8b790bc641841d4455d89b6041c5b481af004e007c00684ed17022dfc4098b1b0a4a149c5be8b7b1cfa315c27c4413820e2da403d8015035e02a45b7805b0bf61bf43cf86fb0fa6009c83a8b810aba178c2ed8b79170641a41de81eb16f60fc45be852708262dda2aec01520be18d42ae45fb8212041c235846908ca2e045bc8b7b1a8a41a22fcc6af0bf115760838b69035e0ca40548b6f00b6042400a80250ab917e62ea8b85020e2da40d7832901522dbc02d810b02120054012869f0b5615761d38b7103e20c4c2ae826d0c6e2dec67085eb8212041c013801f001a115c235845f08d210a45c08b7d16f2315c6a28e568abb01ec00a80f90e8a36ec6cd86f502d611a4232852516f235045bd43a7864609fa159c46904922b9470383d104861b642ec8b828153042c0848025046a02a45bc82278bf6180c34f40a9821604240128235015a2e142ea810716d20054113824515ca02a423480f9004a037c06c8b7d16e611b4238824316f62e045c183530a4e0f5c1d190ef0f162dc438b879b15e2093e20d830f222102a612280a915c9089e0858109004a08d40568b85003e0034065822715ca09240778b7c844f007c00680cb019a042c0848025046a041c5b48015015302b45c284690baa01ec00681450d661a7c2f58b8307ae371c36c4015804a0a9400a8227170a08d40548b670212042c05640a9854a007c00680a9044e2e140128015046a199406585f1170617541278b79016602bc07c82b30aba091457283d70abe04c40a683a716d61e4c11c86eb21fe2db22afcf63026915767b1813a85670a9400f800d0152089c5c28025002a08d433280cb0be22e0c2ea824f16f202cc052870f1a5a1e4c37382af079e3d8c1d342af96fa3ba40778b6b15ca05341eb8dea849f00541208227170909060128892844f00541568f5a83df007c0778e248153005415280f9003e00340548b8505720acc1568b7516e22dcc5b1839b063a0c3c1498b6916da090c17282411706032c572873100662df41f4843f03b62de4370847b08ea1c545c08af116f502a600a82a5004a08d43368015054a007c012800d019602a413f8b71054e2dcc33881ef0cad02a6152801f002a009c00c8dbd015219c4056c5f9194102a6013801f003236f41878015054a03e4012810b0992043c5b3842f16d22dec11a85d50c022de419187e51a79005605282a501f2009c00c801f001a2dbc15b82b505520abc5c28b7516e62dc43d58b7d002a288c8868b6b15ca02a41878dbd063a2da4056858d16da1afc338803317021af42c28227021613245b3842f029a2dec6f48fa115e1089e2ea80b3014a1a7c73f85e716f22e0c1e88e9d16562dec218899a815b2dbc15a8b75056e2e1469e8b6f055e2dc415b8b850c8a2dec31a82b516ea02a418e8b69061e0aa45b9800d054a00548868ae5003e288c5b587ab16fa02cc05780f9004e16142938af10e321c7c6e4879f0faa106c2ae800706a6136c5bc8cbd16fe0f0c12740a996de0aa45b9800d054a005415a8b75003e032c1578b71004a0b9c6a9401596de0adc5c2847916f611f45bc835308fe2e0400f87ab16fa0abc5b882a916e60ad45ba80b3015e02b405482a501f20094334827904fe0a4c187831d16da2da40f6852715e21c6438f80150faa00cc2af8ae50b0a089a3d5c2b7170a00342398e128f0f1af4321869e8f0311e43a7c6411e191cae5bf81590b770d145b54571878615fc22e80df0f621f54247843109f21494745855c8ab72b941f3857f01be37ac22e80df0dc21bac3e787b1091e10c427c85250ab5148e006814089d7015c2bf845d01be00346dc87d71b921ea48108d3309063bc421884f90a4a))) (q (q (ReplayFast.packedGroup 6 0x2e12085c7091b9a04ec724872c820f3bc46f540dd8e3237340f880d7860a08a2054c01501f2009c083810902162da403d80a901ba035c5c282c1059a0b1c1658b7316ea2dc45b7882d0626016c1ce823b16f2195c5c0871516f62bc42318d92847702a406b8b8505962dbc11d82c716e207c400a82c116e608ac2ee8b83059a2dd40838b69062620b4129907116d908ee05480d7170a0b2c5b7805b020e2da41668b75058e2dc418981f105822dcc41680dd019201ec00a80f9004e1cd46e68dbb0e2e36e4136816b08c218d411d439d8152035c5c282cb16de0b1c5b881f105822dcc41682cd16ea03240838b690216042400a85d51cfe2de437a871d0455035e05480d716e60aec15e8b7116de0e7439a83a70baa31ea1d3c39d0e6a02a406b8b73057a2dbc15d8b7103e2308405480d716e6041c15f81090ca6032401383c11a8a1b221cec10716d202a406b8b73057e2dd415d8b7106260af45b781f101ba032400a80f9004e36ec38b826d02d618d431b823b8a4a10bc5bd40d781ae2dbc11d8ae500ae041c5b480a905922dd41618b71062620b406e807b002a08cc2fd86fb0eae20b48388e1d094508ee0838b690152035c5b782c916ea0b0c5b88313105a41c411d8b6c81af20b406e80a90192041c5b4807b004e035c5c0846b073a2b941e98b79074e17542ed83c907750e9e41683a687a720b42f183a79f3a36b21cec0dd00b6041c5b4807b002a36e46db86fb1b0600341ce8b790bc60224009880f07510e7606e810716d201ec00a80a90192042c084802703420f0c69583559e6a2e0a0d0c6f31bee44942ea8035170639d45bb40d7801a035c23490db16f1035e02d882d01ba02a40838b6900f6042c0848015004e006437d87571b06035c5ba81a115ca00fc5b588230cee19ec5c1839d16f9068606e805b020e2da403d80151b7202a4064802703422de475d90e8834313b41e083b90baa0f0c37940d7905a032405d82c504f62dc45c181f104ba022457280d716f1037605480c90176041c5b4810b02120054013801f014602c40d881a5035e2e045b58b751a4600fc1648b8515ca2dbc06b8b7901b33aec42e40d7801a31042768b831a520f02054c10716d2042c0848027003e00340548b6f01ae032c06680d9170a06845bd80dd16f2104c5b580f30b062dcc1d381b1170213b41e083b907860d546948b82874f007c00680d70196104c5b58ee901b22e142c18b730cf6117c06683a716ea02a45b7810716d201ec1e98d78882703745bc81a116f603645c280a9004e104c235845f0bf617ac5c08b7d0b5613b40f5908e8827041c5b481a507a606845bd80d9170a007c00680d7019603340548b6f00b601ec00a80f9004e009405a86fb1b361f4c670866116e218d473243d381ba2de40d08b7b01b22e1406b80a916de041c5b4807b0212005401385d50bb641a41dd8b831a8a0f0c73a83f507f22dfc5c08b7716fa13ac57240dd81b22e1400f800d01ae032c06683a716ea02a45b7810716d200542f1846901b9068606c8b85003e003406b80cb019a0e9c5ba80a916de041c5b4801508ca06845bc85e301bb0f4c5b581a501b90f4e066803f1dd2093e1e6885d15c9068606c8b8508ca007c00680d7019603341d38b7501522dbc02d810716d2042c0848015004e06841e083b90baa1abc1e1869f0b5617a45c18c091e72197c0d287fb16d637342c1822b1f9e2dca0d0c0d9170a119400f800d01ae032c06680a916de016c0838b6900f6042400a84db1a8a2e040d88527016a1f442b140dd87a6419206cc01f001a035c06580cd074e2dd40548b6f00b6041c5b4807b0216042400a80f9004e009435e86bf0d3e2e040d8874f16f6118c29380b50dfa366c3e8879f15e2158c18784db01b209fc5b88ce10baa19c206cc6350b56106c3c4835316f1035e0548b6f01ae093c5b881f108ae0e9c5ba805b020e2da403d810b025a005407c80d916f211ec23a847d170214f45bd8b850362149c31b86fb08261c6c6c18e15134e3c7456140d981b22df40548b6f01ae093c5b8845700b6041c5b4807b002a03745c2847f08f22e045bd81b10a4e02d43e88da681bb07c422b810716d2005404485e30e7a33843c981b10bf22e041a9847716f5036606b824f16e2115c05e83a716ea02a45b7810716d200542378e3908e22de45c28b810bc606c467040d7874e2dd405481070216037c2ae8b7d08e211b429e80dd15ca036406b8b73068e2daa06ecb6901be2df42368b7b08e22e04293846f170a00fc5b581a101ba2dcc875803f16d62dbc06f8b7d08de2de42f1893d03a2239a127c45701522dbc0838b69002a093c0d881a517022dac23f847b08e200fc5c28b7916fa2b942f183cd0da5093e22b80a916de016c0838b6900f6005405a86fb1b721bf46cd8d831b6e1e7c1278b8509de11d42368b7916fa178c87385f988ae0f341d144ef820e2da403d801508ae02a45b7805b016a366c37e879f049e2e146dc8db7074e2dd407c802516f6104c13f830f15e22e0423d8b790bc60d4c1e983a288272dec5c2845700f6005402d86fd0f3e36e46e48db70df61f4c31a8eb70826149c5c0847b08e22de45be85e306a6196c1d18489082d104e22b80270032106c20c835306a210c45bc8b7707220f0c1f98ae50e5637aa127c45701f2009423e847f08f2) (ReplayFast.packedGroup 6 0x3d8c6e2408b82be00245bc80a916ce007c006861100da0b2c045845708b6032c5be8ee901ea03bc5b58b7315ca053472f408b815200240af861100da0b2c2ae85d501522d9c0d6807b00122de400a82451bda2b92036d0010c52181434c8110801302a45b38059002a01b42ea808b00122dbc30085f5170a2e0c09a8b6900f606b40f186fb0fa608fc5b986770cbd078e036800916de08cc00f800d019a037c065846f16f904d6086810f044d002600480a916ce0c1409a8b75034e16ea09ac0a916ce00241828b750e2602a45b38009060a2dd40f18ae5011601b42ea801501f2009c41681eb08fa0d145b5814d1d1e34b409a84db07720f0c117cd870de507ae00a882d011601b42ea8ce116e202a45b38009060a2dd40f78b8504f62e0c117806d0be617a45c280270032007c012867b16fa0fd40f58bf904fe37f425084451d2508be4168d7905b6002c644875283df0afc1628b7316e220b467041e3801202a45b3825b04760034036808b01522d9c01f8b6b034e078c0f78b7d01be175412b825104ba2dcc5b68b831f3a09ec03d8b8516d217f42fb8d6683c7175415f8233058a2dcc5b78b71105a2f3a045c1e315ca00240548b67045e022c12dcb75060a08ee1228b6e8117078c572845700da009c00f800d0116032c77082cd091a2e146858cec811701d4077808b16fa11745c0422f83c62b9401f8b6b01520d3c5b341e381523bc40f180a70162115c03685d501522d9c00a80f9004e37ac1e183b909b604d46968e8f16de17d41aa41e3801202a45b381e316fa117c22e8b851702106c5b7822d860a440a0f1c02708ae03e405880a916ce1b84382813509b60ee4004800d07ea2dfc5c184df170204e45b981e3093e15ec2a0909709f6141446e41e38dd21d5c3708d95014e115c03681e316de180470e8b8483c701b42ea800901522d9c00f800d060a31ec0d1cb751dc22dc209cc0a916ce007c00681e280db02a45b380f9004e01b41e083bb09b604e45be83f715ca3bc40d180b1014e04d46c484a28347009c03683bb02722df41fb8ae507de2ddc01a80a91de20f0c1e084db16ce03e40d18b81036a04d469686e700e1068e09c8b7d00da00240548b67003e00340d18b7303c7398c07a8b751c160c145b741a3804e01b41dd813916fa0fdc57283f5170602a45b3801f001a20b40d181a703662dac5ba8ee91a4631045c24139804e01b41dd83c301522d9c00f848101be078c5c0813915ca3bc411680b1034e06cc0d68b6b16ea2da45118b73188a2dc411783f116ee408437587b1220a12442188f67086508be57280df07862e0c6f586e90eae41aa116c02700da0f04054813915ca3bc406f83bb0786136c5b380f9221204d209cc02700da0f045bf83bb0786136c0548b67002a03e401f83f907e6096c5b58b8316ee069c2c38139026a2e1438783c70f621f545b9844d0905078e06f8481004e01b41dd83c30782136c0548b6700b2005407c8555036a11740d18ae5007e0fe412d8b6b17062dfc2ca878d163e209c2c088850c32220a0d1c02700da0eec1e183c109b602a45b3801501f2068c09a878d1a5a000481641a381523bc209bc01519f62dc403e8df680db02a45b3801501f2115c23d847508de2e045bd8b7d036a01fc06f806d0f1a042e1ce8b6680db02a45b3847b197e2e02004c0a916ce005407c800908ae11ec23a846f17022dec5be81b500fe037c65f8dc4801300640f1800916fa01b40d18ae480db01b45b9882d004e078c1dd85d5077202a400a8b7f1de204dc69686e71d1e2dbc2fa8e53170501b60048b7d004e078c1dd83b9003e003408580f505aa383c2464009804e078c1dd85d5077202a45b3801501be00245c08b7f08262b9411681371de20f9c5b9870d1a5a08ec6c186e716de01b4002822e882700fc045814f16d508b601381e307722dfc05481371a5a3bc41f386e709dd002606f802703c60eec2ea83b9098e136c0548b67002a03e40da845d1b8a01ec0048b6916de043411341e381520f0c0f18d2d0dce104c572822d16de08ec5b98ef109df20b46f544b3a08a2e0a251c3f507de3bc45c18de516ed106e012845f11262e1211dc00d02160af4254823a845b104c57281e31a5a1b9c3868d83078600541e4822d16e6029c085441383c61c3c3d883c3007e0fdc1f98b6b16fa2ddc5bf8587090611445b9810b078e43e2116c3c3002a08b403743c9a05e08b6002822883c702a45b38027001a104c5ba83c90162069c0d68b6b16d200fc086810f15ca078c5b78137078208b473f8b7d1dd22e141fa8c41170504de0548b6701f2136c7788136845b042c5b98015004e0f042ea8e7f045a2e1439e867b21b1078e05182c903c50f260548b6701f20f22209c0a916ce03e40d983c982660e7612d8e3a821702a45b38059002a03e4013839d05820af415f82bb170a2dbc5ba8b71036601f40858db901be2df41e483f51706176c3968d8307ee1c345728ef109650f261dc83bb09b617547a183a78e161cb21cec0a916ce005407c8027003e0034065880b221a03340788b7d15ca2dac0a681a70266368c696807b00021b9c5b4806d021a043c1e183e91a562e0a0f1c01f001a032c0548b6701f2009c0da81a7035a2e045b58b69007e078c0868ae5044e0f041dd84db07863bc485e8dea848308fc5b7423b8482)) (q (ReplayFast.packedGroup 6 0x2fc0448b81011607ac0568b6f00122de40548b67002a04d45b581a7164e01b41b58ae4826b00245bc83cd01ba2e140448b81007e2b940548b67002a01640f580bf011605ac09b8e0481bb02fc0448b81003e004c5b480dd16e638bc5be800916f202b45b785e3011607ac0548b67002a01b40d38b6b007e093a06ec00916f202b45b785e301122e0405f808b03d602a45b38015003e01b40d38b6b007e3a5c57290e516f902fe0f580ad16de00245bc80a916ce005406e80bf026a2e142f18c0316ea0afc1628b7316e2095463d8b7d0e7a1e4c789826916f634345bb40bf819207ac0568b6f01122e040048b7901522d9c07c80a301be20b45be8b7302720b0415d813b170a2dc438685e3017d04d60f580ad16de02a45b3801501f20b341638b7516e206cc1828e1881bb07ac0568b6f01122e040098b6901522d9c00a80f90a762dec03f80dd026a2e141668b750366380209ac0dd00262da40448b810a762dec29281eb015a2dbc0048b7901522d9c00a85e3180638445ba8637058a2dc206ec0c903d602245c080a916ce03e405180df105a2df45b9813905820aec09d8b8516e21c1c3cd8134815b02245c080ad05862dc41658b8500fa005415e8b73105a02a45b3805905922dd40d986fd0f3e04d43eb87290df61cec6dc8709019203e400680dd16d607244028ece839306cc26d857b0afa07640988332826b004c5b4800916f2149429d881b16f503760548b6700122de47b1803f15ca02b415e8b73105a02a45b382c916ea06cc1618b7100fa005406e40ad80262da4087810d004a04d45c280ad046904de0d99102826b07ac09a80891702022c0048b7901522d9c09b8ae5164e2dac09b8ae500122de400f8e07046e090c0e48f0283d700245bc80a91ec62d9a09bc00904922de209ac0891702022c0048b7901522d9c00f800d16fa3a5c2388b6b0196069c0778ae5029a3d8c0448b8100262da40048b7901522d9c00a80f90f1a1bdc03f83cb16f62ddc29d8d0c8117007c00680cd01be032c2388b7c811302245b780a916ce06d40048b7909c6005411f8b73105a091411c808b15ca2db4019806f0dd604dc6fb87930baa310a045c247048a2e0c1eb8ae4811304d45b9800916f207ac5c285e3011200245bc80a916ce03e415d82bf16e22dd418283a71c9902260548b6703de022404541ef80122de40f58b850bc602a45b381b509c6005403641eb826a2dcc0548b67036a00245bc84e3002a03e4160855d02d637140f5830516d60d1c5ba416b80262da4013802500fa01fc5b8816b16f507ae09a8b73058215740548b67036a00245bc84e3002a03e43c6814d07f904d60548b67036a00245bc84e3026a2b9401f8b6b168608420f1c5e300d904d641680a916ce06d40048b7909c6004c5b48015004e009403685e3170a04d403e807f16e22dec163816b88f2191413f8175085d04d60548b67002a06d40048b7909c6037607c8ef10f1901b675190630751004e06e8013170a01b45b780a916ce06b403d800916f2005407c801f001a0b042ae81350196443407880f515ca2dac5be814d08b637e46d1822d170104d60098b8501522d9c0d6807b00122de402c801508ae11e423f84730dfa2dec5c08b7d0f2605aa06ec013170a02a45b381ad00f600245bc8059002a2dcc41681350dfa1e4c06e847908fe11cc5bd8b8116fa05ae1a984e3079a0e8206ecb73105a02a45b381ad002a01ec02c81350dfa1f540368b6f01ba0c145ba8013170a1afc5c0800916f202a45b384e3035a009c2b185610a4a149c5bd8427068a2dac2c2844516f904d60548b6700da2dbc06e830516ea004c5c2800916f2119c69e40dd96e603740368b6f00122de40548b67003e00340b58b75026a115c22d903f01963ba4572880316d504d65b9882d026905ae06e882d00da2dbc09a800916f202a45b3801f001a115c22d80cb16fa03bc7748ae5160e2daa06ec82d00262e140368b6f01522d9c0d6800916f2005407c802701920b341638b7516e20c1418980dd026a05ac230852516f619ac217401380da2dbc0548b67035a00245bc80150bc611a400981eb16e620b40f1830503de2dd20f5c01300122de40368b6f0bc602a45b382bb16e23d8c5a2401380122de40368b6f0bc602a45b38013105a022c5b98089860a0d0c5ba401380122de4234806d16de178c0548b67035a01ec02c80150df61bf46c1879303c607ac5b983d301122b940098005075204c46ce41eb81522d9c0368b6f00122de423481ad002a01ec02c86fb1b06178c1258f8116d9078e0048b7908d202a45b381ad002a01ec0368b6f0bc63682045c00916f202a45b380f9003e003406680df01962df4238846d17022c445bd406d804a01b4045882d16e60af411a408b80da078c0548b67035a01ec0048b79002a022c5c28247048a2e0c57285d91bd9022e03680250115078e0048b79004a11a45c2808b859608d2036c15f01520024045824700d9022e0f58b7d02be022c16481e301522d9c0d6800916f203e400f800d0be211cc80a8b8301962dac15780ef0dc22b94382814d0abd07ae0af808b0592078c2ea80a916ce06b403d800916f2016400a845b05661bf45c287930be22e0c1e787eb1a79078e00480a9105a15745b9824300d9022e0458d38826b00245bc80a916ce01ec0d680f9002a) (ReplayFast.packedGroup 6 0x19dc12886f90669016e077825d1706017c00685dd0bb22dbc5c282cb1bad010e11d825d17061a0401f8b6b001200340218b670356016c5bc80ab0eb21ec45bf83e5104e02fa055c03f16d600244118dd316e9016e154845b079e177487987ad1b6e37347304043855220b412e8b83007e2dac0d3804316f2116c1e78dae808706ac5bf80ab007e2dac0d382a900b609745c18681105a017c1f28df11702104c03a83f30392117c22c8b8516f6348c0218b7520e61eba0e4c2a900b6075a055c03f16d6069c154805b105a09745c1807f0156002c5bd835f08ea2dfc1f2814f21e61eb458f8dcd09b6391c11541ab807e2dac2c38b7e834b2de45b790f5170a4394590821115c901765c2847916f611fc5c083cd06a601fc02e80df08ae002400681fd16e20a9c7458db91b6e446c1d0416b96e61a04416847d08ea2e145bd823503ea07f45b68ee716e104ee1f4805700fe0ab422b8b191bee10d401683571a4d04ce03786eb0f623b92054c23f16fe0f9c23d806300ae00345b980a9078213b45b38ef109de372409d8133019504ee06f82c905860b2c5ba8b71170a06cc03e849481530d5c5bb803506be2dec5bf83e708f6037c0378e430d0219ec5c18b85059602a2099c009001a2dcc099823916da033467d8139a23e2dc209bc009001a136c27090fa826b20b4004800d1b9237ac099c13f1de1043e1ab882d21e6124c5c1867b171a2e12086cb77006a0f9c2408067220a390c5bd810d080e1f72086c6eb0f620aa441684750fba41a473a84db08a215c45b58b8109da39bc056cb670366362a054c6eb0f621b843c184591cea2ddc21a83511c36105c8138b84814f0f541f08b7916ee11bc73a40a58b4a1742046c5ef1cea0ffc31983630ba1008e5c18f6b170601c45b9802316d620b402d82a904ba094c5728b6d03da2dfc0ac8de90dc21b9c6ca872f045602342ea8b750d7e447c5c08b710152028e3a18b7a811b05640d4858903b1008e5bf80f3105a11cc01180a516e21b846e780a316de0b2c04640a5807e2b942398009014a37ac6ef8ef0814b0f841ea8b7716f217bc73a40a38012365470a8ddf16ce0c147374023807e2b940798473001a0b1c8458e2b00ca008c5b38b7916fe3bc42708deb101240ec5bd87430c8a17546a5880c811b003403185f1207a08f43388b7116da18d4135407184b22e0a008c82d16e6037c5be800d00ce03e44058b7916ce3d8c7788b67105a2dcc06f8b7d001a019c07c880b16f20f5c05380a3014a01c45c08e2300c62dbc2ee8011221e0e8a038cef116ce20b45b980df16fa003403380f910162de41eb80a700e202b43f580630bba2dba038c3d70f1e1e4c69686eb011a000c03840f995ca20b45b980a70012003416082bd05762e145b78b710bb631ec39e879301f22de41eb8ad7049a136c0a08ef081f32b9407c80fd8012003409f40f996ce3bc44168b73057a2dbc15f8b75060a0b045c285db05762dc463d8d950dc21ce469680df16fa028c07e813309b6000c03883c307c610545bb40ad801a033406f8b7d105a2dcc16a8b851016032c5bc846d015a0d4c5bd40dd82fe2da2056c3d71da502260068063207a2dc437087990196382c1658b73170a19dc232865c80a70fd45c183ef16ee2b9402b8065001200345b787ab00a62dec0448b85006e2dcc74a86e11b2a02b45ba80dd16d6422c5b88e15060a377c5b340dd905a015c004800d035202a46c580bf970213b40a040ad801a019401b8b73105a0b3480a8b6b1a7a02a60d58f0a8113014c5bd807f00ca2dbc3d58ae507de2ddc1fa83c308de120400684650112032c0668ee903422dac0d381a51b822d9a044cb8316de176c232835100fe2b9401a800d017631045ba808916e20aec5b9882d0342022e0d98dc716cd022600681f118f618dc39a8d951b761e6c370826d104201c418783130a4a3bc46bd8b6880a701945b787ab15ca0fbc5bb83f50812014c5c2808901160b845b9408b97062dbc2ed8ae505a220b474a867704be1b8437482091b2a1e643ab8c7b04560b640f9828f0e8e1fbc31f865881130fbc5bb803507ea2e0c1e1846f00ca0034065880b18ae03345b98c6700de18d437087991d99014e1af80650f560fd45c183ef16ee2b942378009001a00dc0298b731d2a1b846e78d950112315c2138c67133618d43228b7103e231ec13685d5061e1e2426186b118c207ec17c408995ca0fd45c183ef16ee0034032803716e63a543708d951b9220b416682c716ea2dc403e8c7b1c2a17541828b670cae2e0458e8ae5014e02c40598009001a11ac2318b8516f6014c11c8b6f01120b345ba813f1b150226006806508d62e1405383ef16ee00d41e1806f0dce1cbc0588b7f202a2dac0ac858103b1014e1af8065006e0fbc1fa846f04be014c16586010056315c3c4820103fe4234630403781ea0b52009cb6b15ca05340099103014e02c4031801597862dba009c00d21022dac5728b73002a2dbc35f8ae50026053405380b31cbe08e45c18b6d0be2252467d9100802b2c1c881401385960b345b78b0716e90026013800916f2004c5b4810d021e005422b846908ce11845c28b8116f614ec36c842e802b004c5b480a916ce005407c801f001a02245c081eb017e03745c2816b08fe032c0458b7d1dd238bc0778b6b16e62b940a680368117))))) (q (q (q (ReplayFast.packedGroup 6 0x10c032803f15ca00440108b6f001a3b846208b7117060fd43ee85d501be31ec5bb8d95006a1b8481783e116fd010e0038b7900ca00440108b6f055200fc572882d001a115c07e80ad1de22dd47708b7100862df402e806d170a34442328b7716f600d43ee806b07ea1b845c18d950bb631ea021c043170200440108b6f055220b401f8ae501fa02b45ba800716f2019422f8d23170901b6006800716f2019402e8b8508ca2dec22b801100422dbc154882d007e2b9407e80ad16ea3b845b885d5091a31ec6928d950dc2128a02ec043170200440108b6f055220b401f8ae501fa02b45ba800716f201946914043802200845b782a9105a00fc57280fd015a2dd40038b7900ca003422e846b08c62df45c28b7b059a36a2003c009001a010c058805d000e136c0a0404380422dbc0218b7d00da0044154803f15ca20b405f408980120034097912080db178c044400780ba01840368461000e2dea036c04316fa00440108b6f055220b403681e3011317740118b84800f010c5be803f15ca00346d48ebb00862df4008802116de0aa401f8ae5105a21745c28023058e17745b88c7b0e7a36543c986e1074a001c817405d80862df4008802116de0aa401f8ae5105a2d9c02e85d501122e1401183d70392119c5c08f6322060c1484487391b2a34b43708f43000640ba044c03f15ca00440108b6f055220b406c405d96ce00440108b6f055200fc572882d00ae01745c285e308d2078c44288251b421f5c002813110d901760218b7d002200845b782a9007e2b9441680230bba0f5c6c08b7b0e862dc463d8d950dc2041a021c399002200845b782a9007e2b94416800d21ca06941e8845b170a1b4c2ea804316e20b1c065806116ce0174044807f0145022602b87d71b7237dc70286e11b9a00146f58131045101760d9808916e9010e0108b6f007e2b9400890e5170a0e640d2804316ea0b3402e80891ce62d9a044c1b51a79018e299817880bb00845b781f100fa116c01f8ae507a20044154882d00ae002400687d71b7238143708dcd09b637ac114813121f5010e0108b6f03e201f422d803f15ca0f4400882a9105a015c004800d011636e47028dcd09b608a418290fa80430044168803f15ca01741658b8501f22df40108e0716f10086123802100ba004407c8b7d05862dc4152882d007e2b945c183e9026608cc5b687dd0111008602e82cb170a004407c8b7d0cf6117c1618b7100fa0b245ba82a500c620b401f8ae5001200341e1813316da07d409d8b7900422e0c0218b81015217541d8814116ce06cc5cb4043807e2b9402b8009036e36ac3eb802d0f52010a09dc2d1007e4472010c03f15ca17d401080a9170104ce0198283060601ba07cc05d05862dc41658b85002220b401f8ae5048e2e0c33b823916da3a1409986350c6e1d4c5bd8dc91a963a545bb408983ea004401f8ae500ba0b0c5b882cb170a0324031800916f618dc0448e9516ee0144015835706ba2de432883d70bb208cc52c405d80c6003402e8b7d1b522dec09d80f916f104ee02e8b7d00c6003471240f980ba2df4031800d01f238845c040f9807e2b9475d846100fe01745be8063002220b401f8ae501f22e0c0118b85055a3a2c6fb803321bd03e6008803f15ca00340658473170a17641568e8b1b010176031801105a200341238b83019603e40b58b791642017411a40f9807e2b945c18011105a002400681ab16f2180423d8475076e2e145c08b7b0462050407c813a8357175401f8ae500221a044168b21170a11e43328b7b1bf61e443ab906b05ba2dc4140839a82670a9c65940f9836a2d9a008c01116e5037e1fd8442817f3aec369407187a2076a008c01100e1017e8918b6a80430fc45bb8b7f078600fc5728e8b09d500461208011001a176c2ee8b8516f20b04713401180420d0c01f8ae500c62dbc030801116ea0ad4056402180be2e1401f8ae5001a00845b781ab1c1e032c5b880f918f6365437081b1007e3cd4572402183ae017c5c2803f15ca00240068e0b00422de411b8b6d017e0762010c457057a0024006880b08f60ecc5be8b8101be00b40108d2681bf00fc57282bd001a202c5be83e90cea037c09941d783ae09020ecc03f15ca00cc74e8b7b08da10fc5be41d780be2e1401f8ae5001a0adc0d58e0f01962dc407c8c7b1b2a1b840eb8b7908d207220ebc03f15ca2b9c01f8ae5036337ac07e8ef083570adc01f8ae5001a032422b81ab03922de4405847b08ea2df45c08b7b0cea0fa486a84dd036206dc0f88b6916ea2dc418e8eff03da2db20e4c3d70da506ae01f8ae50012003405fc13f0021017e01f8ae5001a00dc1608b7d0196037c22b847d08f211fc5bc8b7b170237ec03f87911b6e360c74e803316da08dc5b78b1d18f62dd45b886691dfe0c7418d858c80b7445c5b3404380560d5c1af8b7716f60f6c6f7403fa1ee094405f8b8500be010c5be80ef001a016c23780cb16da08ec12e8b830cee0a94416803f16d6176c0f6822b1a763734141875316e2208c1628b74817f017c0218b7d01de003402d846f019620b4168800905960b1c1668b6f16e22dd41288b6d0e7e41c46cc80ab860a448202dc04316fa03bc01f8b6b00be00345bc805b01562e1423980cb05960b1c1668b6f16e22dd463d8dcd0ea61ffc6d640ab96f2010c5be825d1706) (q (ReplayFast.packedGroup 6 0x46005800116de00140078b73000e033401f8ae500ae367401680350066017c5bb40058012003403e807f00f62dc45bd8b69063a14d40bf400181fa00fc5728ef1001603f45b38007019a00445b980010dce1ba41a2872f0eae2dac16d81a71af9000600380cd007e2b9403580150002001200ac00701fa2d9c0d38b6b1dd2033401f8ae5037637aa002c01116e603f45b38007019a02f401f8ae500ae1f5c6dc8d9d0d0e1b846e6800509b637ac11583c3073e17541df8b7880230d0c005400f81fa2d9c00380f116d6069c07a8b7d019a00fc57280570fae1b84008400b81fa2d9c00380cd007e2b945ba81b300162dcc0788b6b029a00547ad800b800e033401f8ae500ae03f45b38b750366002c6dc8dcd0e121f5c39486e1017a01745bb804316de0c145e18da10792035c02d85d500d2003c0388f4316f2136c725404381fa2d9c5ba81b3007e2b9402b8007019a002c3eb86e100ba2ddc021802d0066017e5b681f5000e02ec05b803f15ca002411a85d500562cbc1ab8b7b047a2de46c08b82808703f45b38b75036600fc5728057000e033400587d70dc201745bb8009001a36748918b6b1dd208e40218b6c80bb00fc572803500bd002e5ba80fd16ce001c05b800900fa01fc000800b16e22dec02e8b6d03ee411c5bb805f0dc2365406b823916dd017e00380cd007e2b94004800d00da01ac774805e80bb03f45ba8007019a00fc572805d015a2dba02ec00716ea01745b58ee9007e2b9400080cd048e2e0c34083e90dc9017601f8ae500f62da400080fd16ce06cc00380cd001200340a681d51bd2060437081770ef20c3c1984043807e2b9400380cd017a01bc87f804280b703f45b381b3000e033401f8ae500ae00240068b7d1dd203d45b58b731b6a0cbc5b4910b1145010e5bc83e90965008607e810a80232dfc1f39112800f00fc5728011000e2de402e8b7d004211ec23e8b81170a010c5bf83e70afe17b2021c089000e2de4010847b170206dc5ba803f0e562b92010c03f15ca016c778800716f200fc572801100422dbc044805b16ce06cc5ba8043001a01940da8b811a462e146208b8300ba2df433d8ee116e20aa4416808b0dd21d5c659825316d9016e02d80090a45022e02d805d16fa001c5bc803f15ca0044416806d1bd62ddc1e183570771016e02e8b7d000e2de4032803f15ca00440108b6f105a003402d8b751dc22dc404585d518f636543708b7f0e563942045c05b16ea022402e8b7d0086001c5bc8065007e2b94008802116de20b4006808b16ce06d45c08d2316fe3bc45c283e7188237ac5c18e750219022e02d8b7509b601745be8043000e2de4008882d007e2b942768b7f17021cac1f3857f0ab604d45bd87ad091e043c21a405b8112001c5bc81b3036e016a044c05d16fa010c0038b7900ca00440108b6f055200fc572882d001200340458b7101122ddc01a83dd00da37dc370807f001636545bd822908ea3b840558b748113022c5b8805d16fa010c0038b7900ca00440108b6f055200fc572882d00ae00341ab80891b7201fc5bd84751dc2032c5ba82c7170a028c2ea87fd1b0e0f0c69240a3800e2de403f8b7b08ea00845b78e75110a176c5c1408981162dc402e8b7d000e2de40328011001a022405183bb1dc2032c1dc8b75058e1ff2051c08900ba2df4021800716f200440108b6f105a11f423a8b8516f619ec03f80a3077a175405f8d7916e9028e26d801100422dbc154882d007e2b9402b8043000e2de423a8b7b00fe1bf43ea847b170201745be8b1b16fd022e02e8b7d0086001c5bc801100422dbc154803f15ca20b402b807d19c23c5c6dc85d50fa637240368b7706ae02243ee8f7516f62e1431b8e5c811300fc5728011078604d2036c03507ba076a02ec043000e2de4032801100422dbc154803f15ca20b402b800d08de017401180cb058e2dc403e806d1b7233846e485d51d2a34445bb406d80ba001c5bc806508de003406582cd16ea06dc0d78b8121a62da202ec00716f211bc032803f15ca00440108b6f105a003403680a301163b845b880a70baa34445bb803500ba1e746e48dcd00d6022470a405d80da001c5bc846f014e17541dd834d00ba2dec5c2800d00ca028c0458ee116e218dc02184170862129206cc1a716d5029e02e8b7b170a001c5bc846f001a019403680a301163b845b8863700422dbc0f8804300220aa40048c7b0e6a36ec3cd826d061e129421884190a4a05a406e40a380ba2dec03f800716f211bc0218065002200845b782a9105a00340518ce1017e068a051c01100422dbc154882d00ba2dec03f803f15ca010c5c2800716f211bc0d080a3170617540538b7e817f010c008802116de0aa44168009001a02ac6d040a380da01745bd8b85000e2de42378043002200845b782a9007e2b944168057001a19dc2ed8c411e72022e5ba81b703522e0468c8b6a80db2e140038b79008600440108b6f055200fc57283c307ea04d45c187fb0cee176c32f405d970a010c0038b79002200845b782a9007e2b94416805d16ea01b483487dd07860fd45c180ad1aca13b40db8b8080db0084006800716f200445c2805d16ea2dbc154803f15ca20b400485d500da0ec40a080ac80db2e1402e8b75000e2de46928043002220b40108b6f0552136c60180fd16cd01760038b7908de) (ReplayFast.packedGroup 6 0xfa00fc0870521005e00b801f0d9a151c1c9401f802e1b2c42980170d9620f400f886f10ca3f14425401f802e1b341978392802f222c00b832f10e1005e42a854b108e018400f80170a8e21a44208123022e04ea055caeb174a054405543518a4a109a1a7cc8105f90d3632a816a812f025c151433586d20662199c38103310cbe2b48eec8637166430985bc86271b345264307949e18845694303896a2f8a0dbc1b716c2409467142e58c92193c163907e85bb1b3c4ab41b78b4206dc5ac42d98d9e28ba16ac6cb143d0b261bf85ca8587045c59f42bf9a922fe20c1cc6b18a2060c60042bd94a62b6c62f8ae285772b4c61e8a90856f021c00042b3932a1b2c4c942b18d96296a157c53708ee0d92156c6cd158d0a9e15390dd08be0ab433d865e801f004c00742a788be19ec24942a18b3a1954294404f8e02013c2e8429988a63a7a143c5a51ff50a163178c6c850713045698ab709f62a8213dc15118f109b6139829e84d713fc7f9417582ea132408842699bc21ae212ec61519bd096e19c8320842308446904255808a0e52127c021113a046c459424d8fda0002124cca7178a0a1465a42438d86402c362403f86e631f401f4241896a059c078423d89fa35443ca83ec847711e47b840a98152183a103c2710b66081a11bc1c502f508ce08c81f284632ecc6ed41c98d620d5c0e483ba845b18ac6cf422b960605445e64229829e2bd2113c44b053904a6013801d025108467718da4825f059c80b8d59025d08066b1907683ff046c0f941fd842a086401541f59a9a013a0dec1bd212507ce7c78d6c83e307c47b78117022a26820f8c8dd113e046c45a41ef943e186450e4015802a23f20f5cad30a262a820f1ca111242046c4c441d98ba20fc42e641d79e4a0bfa0eac6970d3a449a0e4c5771dd5070636686cb155106ee3678a82811303fc04441b7879e0f120d2c0c5034906c62d5908e8333169476b40fb829603ea035c19900d506b60e08d7a835703a422741a7867e40420d2c33b1f49051e0a58146821f043c28541a381ca3a7a008c53b002104de2cc861509fe04da0d0c131187505fe35886c5194613c419d8fb0826f04dc6a74177880e392c202416b937a26fa0b4c2f31ad5010e3188042828318c4611413b826214045e8413986e631bc09bcf1f0f7104d61718c848267046c26a412f8236062a08fc11f019615d45cc411f8ae639aa087c10f0a123fd2087c10f0a1a146451a410f918213fc46140ab81560a1c5c5410da19a0d82085c4f701fe39b2083c13100c903f617782fe81f332bc46740f5859208d2078c411121a18e206fc599007d037610787db0eba20d42df40d99f8e28ec1b78a6481af05340a78af2817f16643548690816f0bbc66440b38d5e15ac058c66d0d8102be1bf85d2815b185467840ab81020a1c60f8289184d02a61b083b8814f226c0538117023622c2053c8d9022a2672051c11b0335022e35786c4811341746f19093027d01f657f8b0105062bea038c2631d1101be1b98c4e80db04040bc406b81ca01a6023809a80cb04540ad87111e75017e32782a108f23dca001c0030c1a017c311861d15a9017e3068add0b6e183430b405d805209dc13e82c7060d016e13982a080af0d9c21640538d121ae2021d01919e6379c7a98eee807f0dcc2de40358b4618ac2e7402d85ca097a011c027003a0482010c021022e04644884021926a04544cf4013823e004c28c851f150900564ab81151381004e08f8aab023e144c545400f801e23bc46e84fb11c900460e28fb6801f003c46f88d4801f14445a3400d82363e3c26a400b89fe31ba004c2730c9d001e210864e800b086c8254003896e29442668a62800300040048b6f00062dd41558f5a800700245b7823f00122dbc07e8b67007e2b940028b6b029a00040598007019a2dcc07b82ad054e000c5c28b7116f2008c67d82990c2217542ff8b7b1d223e1c871400980020ad45ba82b7170a001c05b87ab16fa03f45b3803f15ca00145b5814d015e0334004800d00162db46f486e70e5e1afc5c085850561002e00082a904962dca002c001000e03c45b982a716e20ab45c282a916de02cc01f8ae500062de400286e1223204dc5bf4005800e03c45b9800316f200041548b6f21fe191a001c001054e2dc41568b85055234045b7400181fa001c066803f15ca00040018ee908ba117c0078b81170a2dbc05691028007000401f8011000e03dc0028b7b16d6002c5bc80fd16ce2b940098b6f00061b843828d9500a634943ee84db0baa40a4402400581fa2d9c01f846508c60012001cb6b00262dbc07e8b67007e2b940a68011000e03dc000800b16f20334035805d0946000c5bb8d11082a175426d8e8f1a5a2012009c64701fa2d9c01f8ae5029a00445b98007019a37a409c86e90eae1b843cc801116e600040058b79000e033467d8d010baa17d45c28b830cee0b64140839b0c6a1962008c001016203f45b38007019a02ec01f8ae5001a03d407884a916fa2dac5c2845d001e05345c08b6f0d7e2f0c5ba400f80162de401f8ae508ba117c5c08b850c0202a2005c0fd16ce001c01f845b08d2119c5be8ee9000b2e140098b808003008407e8b6700220364003801101fa2d9c0d68b69001600045b78005001e2dcc066803f15ca002400a8b71223e191a00ac1e11e09))) (q (q (ReplayFast.packedGroup 6 0x1b2c159819b076d0ace0cd855f0c220acc2d186cb0ae5161e1b48f408ae7273449482ed023615cc65b419b8c4a066c2c386cd0a9626ba2c3c19b0c4a157c30886cd1b3e08242a586af1d3627944b98acf143e326413187610eb61d2c3f9876d18fe396c09d82d10652406c361834b1a5e19b40df80ca833718942af86cd033624444ad89af0ae208742a489970142161604385808b0737fc1c74581849e15fe09280008337157c3128571041215fc051819b113915fe2d186110ae70da42e545718c22367a2b0c95f123a15844e74563823a26a22b0c087023600021d9d01702360ecc3b1455f806e189431188f3152a26d44f582ed0d9a3ca456384b10a7e2af2248c6cd09211576290851511ad156e0f28e9a8a7728a430e8a068a6f15ac065437b86f6172a29ac075080d14ce8188e2d0a4f19a4213452385be079c1a5451f849e3f9c2684511870e172a285c50b0c322642285c9930c3a26e2282c2c71df9066e08c8519033513ee4708a910a3e236a277c99702d610444d444ed843a085c01544eb8176032425342bb8a360aea270cc8b053d08462d382108947128c4568a8689bf3d44020840689bb029c30a8898899b151474390ce89930da46a744c18c12181c23d85ac897f187c30a84b2896f0bbc25790170b720032259c6cd159512ae3668944895312a4554850d11d912a628f850511c5117e22f8dda8947143427f88d6892b19bc33680ca805b01d401644938d960ab20ebc4af0236075c2684491949218945634415898a1052247c26104122eec72d448d89623f2c6ed420182ce12d41004425884a19221d1c3a31d25120e04381671a0d11a6131846888eb080c13e446f84c62ee2236c2ed015911a620884b502ce317429744678d9a292a231c6b10ade1b12083c1d30a0e041a22dc2f71cd900de01b845b14c61b342a38a4c88c3376c25a845f82ce3e2a22ec53f1489116e01b86cf0d9611662a38a4e88af2f7c361445581763a0a228c16d05bd05c60f081dd1a3e005c0b88324889f15dc0654243868e090a226c3450d85111e2b684458ce21b1a058c6b10aee02c2221c6c51c121b0a1c8cdff072110fe58a8c62886b385c0b4442f8cc63422054c6990d3a02a2210c3c5112100de01b90ae87f70ce46af8d56806f00dc1d083a881b30ba41fd4037806e3f8c087854901b1106e440817905ee21ea1c9c1e7019503661c9854b024a0364841892a81b30e341e28bff06be1b2c06c40e781ce027a20ccfb508a9005e00b8850882f005c5ce42bf802e0afa121c017048507f600b81fc823f005c08f4415802e111a209c0172175102e00b8fc887fb005c5fc43fb802e387a1fcc01717310fde00b905487eb005c84543ef802e3b4216fc01705bd0fb600b900887af005c8074043802e010a0b7c01702dd0f5600b8b2e87a7005c62b43d1802e39621c4c01707110f3e00b8ea0879b005c74b40cb802e032a1e4c01719fd00ae00b802a878f005c25f43c58236045c45543c18b623e7a1d9c7bb167d0e8e692860e806f00dc1d183a9a152298a1d1c03707431b2c18940378a7e00da1baccc51fd10c4600b86af01662e6205fc765017d0b1613f8b9f058a1b0a15ec5ab2005097619483a4836b1fcc7de4037806e06d412e8a62855f152c854425d8a9242a20dac0370d9606b62a4831281f710441cb4037874642bc0da838d01f61abc0d6839306e600dc5228a5f14c612c42cd825d0d6e1ad41d0880684bb10441b9825c806f0e7400b81b5071a03ec1c98373055e0af430f84110d9e293c059842b0cfa19fc3398ccd1956334483d8036855f0dcc15784111ebe0e5c33c8f58855f1b2c530425d8dbe3dec1cb41ad940a28044fe8a07141210441b984b10c3e0e5c7d78653078103ee0018633055e0e4c1b980fb148a297c5318a5b0962104409b825d072e290461e86531bf903ee1ce83a906e60c6c1d98c5101f606b461842af940a28044fe8a07140610441b98655072d06d615781b50cc616ac35786c10d86072c2558edd0d3d06d61d190af055e18cc00181ad02be0e341c98373186206d41b98a4514b603ec7cc41b5835a0dcc61883a906e6057c18d839d01f71f843dd87d91ac212c4752811d0a56134c20584df036a03ec38787d50ac22c6c2be84a119a90abe1ba83110cc62ea434a82af0d810f064fc8a0f09fe37f44fd43a7a1320e6627c8ba886230e8c8578375000618cc34c84ad071a0e4c1b98c5106ca0e9c3248a4506220e6435f8cba86cb1a541b282af1cd50e8617989cc86eb0dd435785ab0cc62ea434f84f90c52091c6264375874642bc3198003071a0f1427c839306e631441d083c107660dd21e2c63300060e341c9837318a20e9c52283c1940e298c0b383b992520ede366854b14990e9e1ce837318a20e641d383b382ce1b3c3658a4f0a9624aa1d4c6cb14b90dd61b98a0914060e9c09b837513f50e9e1b98a0914061b3409b89ff0ad227ea1d2c6af180d0c465038a6314b60c4435190b2874728cc3658a30874329141cec6cb148d0e6e3658a3a8733336c667852718a10e4e52b86cb14a90dae1398d0f00110d8e0508f51009202921b0c20f16590d7e51e8fdb14ad0d7600b8e3486ab159c36043538ad639aa197c33f062b19ac36142918ade13d209dc6af01161b041948653062a1a3431d41238cc63d82030c519022e) (ReplayFast.packedGroup 6 0x14fc54640e1836a27aa032c5d50252025c30880e106d2074411786af0d6e1a2404b83c300ca075a0e8c6b70c22025c09480e1045e0da40e8422f9c623d9435983b10b4209520e8c0670d12175404b83c30d5e08bc032c2ed036a07441588065151108be05986af0d1227ac4ea89db096e0ac44e382eb03560ce46a38d690ada148c58740e18d12175409480970786184435b8fd501c21abc0eb82ed036a0744010806515122acc4b686f114d1075e4f5900d13aa273c4af811b0de10386308809702523f5417181250502019c34485d50252025c1e186af01c20bb40da81d11e7a1d8c03287bb151204cc53440659f8a299454e859b00c9074646d86d1056106d654a88f31f8a2ab2070c6890afa025c1e189eb201a27544e788b913b6046c1b98ca9001612dc5fe8bf105e21ee407082a70e8206d20d5c3390115019e365809700ce06ac1c081290c22101c12885d2835706ac2f841cf88963bca0d5c6b700ce025c0d584b30d461b3462d83d313ca2b3c08d905905da16743b0875b196e1b5c3f98369096212bc0a08ab9038225cc2b790c31e4e194c0eb41ab80ce025c3668c5b07a6279408d82ed196e0da47a440678be2019c2dc415d958e18545654067835615342ea8129012e0f0c30886b50d9a1adc1e989e5159e2b1c53886af05da166c4768f3d022a1d6c3b186d70dba12b403281c107623d9427b8067025a0572032cf3d0ec61b743ad87670ec21fcc08a82ed026201946fa81d1039e35ac0ae8329056a1b0c11786531f1106ae2f882ad05ae13ec3668c5b13ca2b3c7f284b10a862ae2094c1290a8e06aa0f7c94f0c2a252a0d5c6b70d9604a42a681ab0252200436683d314e225cc56780870a823e6c2b88ab883af18ec13181ee8253075c04b812909363a320ebc0970252126c0eb83d38d9612aa0ebc6b7012e04a424e849b092e18441e986cb0d9a316c25989e5159e16e417690590b3a02bc1bf85cb0eb608243498cb103ae0fe425881c10ade2ae21e9c0970252127424d8497035630dc35783f907da406c1e981c50af231cc35a86cb0d9a07041568a1f096e316a094c6cb035620042de812912b6265c2c289108b7b06ac4008a6512d224d4043812511b600840004129812e04a427586b70b7a173c49c8fc51139173e82c811b0ec61eec59f8d6d0a7e2a922dec1ab100204942b044eb8932173c2ee41298356200436686b718b625cc4f289af14e22514043905902361d8c00087250f7604a47578d6d09a22cfc638815f157212b478c81c089bb27ac30a89ee85af0ab435b85bc854b046c59f41ab812e06ac04b84eb0932127c15283ed1ce10a962758547012e13ac24c849f05020fb42f182e30696049426e81df0b220f240a286c7054a0b2c16386b717ee2f445f58bef05ae186439b42d797ea2fdc5e88beb17de0b5c18287508bc7126424f83ed062215b480d83c889d7025c27581ab828206ac60b44eb8d6e1b2c2f185ed0a9a13ac25e86b10bd6449c1568615096602c478a84a701d20a7a2f6c6cb0bc615342f685f18d9a26ba2f6c2ad0c2a12cc35785eb0d9a07044a289e5143e0b8c84b8131022a019459c8f1c8bd713ac19c8d57079a11c478a834a8bc71b2c04b85e3093a125c156861507da12cc171901b01160f341a545e38d96178a2f4c471200d178e27d82ad0b7b1b3462d8a71128a27942de89ae8bbb39c47588dfc8b9f127c1d88e710ad237f471c84f28b7b0dcc2ddc2ed056116e62598615055916b617689c68b430d6c736457b8d4e1a8c4f44215803608548114173804e00641f783d104de05cc0654573822a404a29dc2f31e41142e353898283371a8c0cd417585ee05d226fc027098b1314736446f8396071c27943af875e15ea233c15f111111761b486b7196d0ede40084de82670dcc09941ff85e611ba0cdc6a50d4e276204bc0970a8e0eda04bc19b0c2207fc2b980370a16119c10d85d306d214ec22e82e3012d14ee0cd858905da1adc15844e189c20a6a158c11b196d025e04b82a3012a3faa0ffc19b0a1614ec0ff819b08ce3f7c0cd858908ba0ac436690590c3229343ad8a5f1fc614fc63985491ac23f9c522815f1a0628c229dc6b70336142c0ff819b1fbe189430e89ef05da2a644a784b3023632dc1b6854914f507fe35b81fe88bb249c30c892883ff066c28583b70a9615cc1db819b08ce066c29d82b10c3224a40ff845c8a7714ec30c8a028b13272c30c89cc8ae71adc2b9819b0a1515ce30e8625076e066c2b982ed1532152453d836d196e046447b45738c3a18940cd89ee88cf28e430c8a3a876f0edc0cd84670c320c4a1dbc19b0c3a189425943a181ca0a7a0cdc19b0a8e0edc1d0457188222f021dbc19b0a8e0eda288cf9302da0362248c6af067231cc29f8d570d86106e0e2841a876f0edc0028611076e066c2d185110c4a124474d86cd12e62794538898f11da25140438d0702be31ca2afc5210a3623b2248c19b0a9e18441db819b0b46144431286cd12e627945388a1f131e23b44a280871a0e059c2a08ab8876f188c248416582ca2bf45a583db16a50e6e0748c8a8337157c002819b0736066c1db854b18b50ede0cd862512d2267c4ea8a9d0abe24d43668a910ae2082464c87610e961abc2a48a65010e0a3c1308263142231cc12d853f1aae0bdc0e28178856702cc065419b8d6e)) (q (ReplayFast.packedGroup 6 0x3247b845818bce39fc2c0468784e2017a18aca0d0822286a13ec31504f91a0633190308cfb23a420888d08c9b33f461784f488e311cc23886c6802300445af433fa142151c2a08d350c9a0fec3578670859f1b2c5384275867e09d416746058cd619a406543af8d9613ea0e5c6af1ec231b4361860503960eba33dc6cd12e510ee21d8a62858b080c16246798676406a33ac3191d4a19be1308665881238b22ffc6af0cc617fc5d444778d5e198c5d481230d8611dc84d4661959a1b3c570465f8d9e2b222f6c3730bd919763678ab685b30b64510465b8d721b2c40b8a11198a282a32cc6cb1529195e4b7808714d519361a28d351a3e1b1a323c08714dd191628f834a8c6f255c3678946837706ec539462b8c2239a40064447818a031c19e84468c53069477e462795260dcc539435d8cc60d72312c67718fd091e12383a68c3b130c63045818806160224dc38d006e128451f849a8b9f0e0431885d286bf173c1af4619810e42e230bc38d006e140c250849a8c1f193c324866b1df90d6629983591c5918360438c9c8a4f149c32743c5898e0f12165c96b14ce021c49b40f5846a03d416546099936039c36d809f0142097c05d801b04690ed66848d7f0d850c5613b8d530629007600e801b0cd619a413b84270c9d0e8e325864d0b62109a0e1c17b0386419a123cba90b561abc331862f048e0e8c62683b520a1108e21186690c91181e865804700b5129e20383ad094d180e1268be0884b1aec827864886bb0d74212802a8bff14c436041298dfe04a22fec253047206c2193c5ab18d9081619382051a2e17f40364327864e243c03645fd818a09e448745fb875613ca113c257044d17e636584a88bef075c7fb45f58fba390432445f3819208d2287c2df04bd126e28785cf19a501160228076883f2a7c24d8a1280bb16c402e841e8bdb12bc85945d9a1920a6a2e7c5cf0bb22a5a2f5c8d3154117661b6837114f1173e1b7837114cd16f667b85bc8acb184c47e40978c3e025a29dc1670a7513162e18ecb06e629ea09bc6d111c623dc46d813711e512de01383ab098910e635886691fa1107e20f864e83d707ac47e43e5952a35b455e43df8d9e2aea1eec3dd09e90a9e60982a716c90f6e29c8e5507b30f641ed83eb07be0f945a6443396aa2bdc58484b6882b0eec0b243e99bfa11cc2ee43e38daa145c2908936879716ac1f4418995da2ba41e5818900020f8c0c28bd287d3159420a802a87cf10cc21c8bfa87c72f641e58bda87c316ac5cd43d987b60f8c1f083d916c10f8e5a883e719a90f760638d8c81af2e4c06b8ba287b70fa41f183db07ba2d921f1cb5d07c633ba2deca631466122c52745b9833a0d2a2d3c9e70b431b3c4fb45939a4a3c0475b43d5814a0f54716450f99ee2a0c550850f15a5161616382768b03059401b414d98ee2d940a68c3e87d3336466983e9169d15c62c98e0281a303446c745618d961b34567451f817603140f4451b8d96273a149c2931e9906de4bf86cf12e900c645b88fc805f00c4017800082cb05940db44b795ee38ca256c6cf155512ae04584448937098c4b54487890e2a0a24bc2c10ce11176244836d1669113e57186cf15a108f630d848906da08f201fc6130b3200fa15dcc3d057628ea165c2cb0d850a4626186b1052110ae13783c888432ed43f14413855a2322200c5a317350f162da8c60849f093c01088da876715e42274389878a1084485437b8d9a26b21b3c08704c20a3a108c5a3042107260e48fee863b0e24178c5a706f5058603d816085af0c7484f405f80be192a046c47d0119069e06281a685870d9c3a740a98d2a02a215bc6cb03ad0ad61b8836f11990ac635983b1097a39b2156c5150a42236a153c149187d09ae6df8547021d095628d8521212d08be1a08baf011507be1d886b3097a042c75f41d18826370a0dac33908ad04a6514861514490036365800d0a9e06d409484fb001a1b3447689e5135e046417682fd0ec61eec6b68545157106d662d81298a96003204bd0bf11e5019e4ea851911710036365800d012e019c2a38129122226e44cf824f036a01944d141b5933e05ac2ce88b3130a0b0c09887b90dda1fcc2ec853f0c721524277409d9222265c4ad8585133d025e36580670a8e0034033899f024a22cc12785190166152429f84ef0856302a01dc1ef0c320272006c0670a8e1b2c01d8067001a04a404b8611126a247444e824f05da14647e28cb7127217741b483ad080100ee00680670076275454e8a9911b6167479e875b196212b404b81b5151215a40bf8dfc8077019c2a4824f00ce003409480970c2200ec17686b7196e0da40e88401075a17720e8d0590ec61eec29f851e8077019c09489f31172273c01d89db00cb15a473883450b2900ee1d982c31952271c3d982eb1a8e14fc6b0815f1df2277a006c6cb0d6e025c1e185d500ca16dc31387e70dde30dc0338005006a02840948611024a003449a891d049e16041768cb700763032006c125000a30dc01a80a1001a236c532896900420ada01ac21d006900360928c37000a00341b48f411faa087405085cf0ac10036158800d05da12444e340658d9604a404b861100ca24d448e895312960bb42cd81d112723f54127845c83a313fc2578fcc80cb074403241d784d62a2428c88e283a3152403341b5896a) (ReplayFast.packedGroup 6 0x862a38095003a008419f86cb01c10086010801d012a00343088183012e075e84c853f0731060e30f800d1fe222cc4d1899f130a244427285550245025604a801d004200340c181d58cc637f20c1c6cb214e226454a81830a321d8c3dd853f07c9025600e80210c4600dc0068611012a025c2d586b3064e0ec4333860b07621844122823f1eca0f240ef846f0695025e30f8a750076025c26e85eb06e614642dd4095801a18447f88663064d00862a386cb00420074127806103ae075404a82e30d1202cc33c805f0672081c118865a812b075400e8061004212441278689012a1d9440f86b9040f17dc15684eb00c9075e54a88f305f2252a0eac0210d5e198c1aa8246839f0ce41d24061936a267c488899700c222ca09bc20f010e2e9a010c6cb0a8e1a2409b8021055a093c2fb8067039e3cec176875b0ece1ac46fe85691ce20ca419e830b061204b41118fb90bf6413427a85dd098e31543028207011e00aa0e7c99f03371464459418391e6252c4da8f3d13d504de2a3801d00a6205c3ae87b5026e226436581d5136904de02988170eba1ed4365824f03aa267c166899681df0b8c62a81cf0535016e02d813e814303bc25240218a8e008204ac6990602083c4e24021812a00740928021056e01943588fe3023a11cc3bf853f038600dc319838d0aba0f8c29082b50305008600e80a1023a14fc010411d9ce2019419d833d0791028600e86330c12014c40b87b50a7e1b2c12780a10239025604a801d0a8e37f41708567056e37f4010c19b0d72205c3ae87b50d9604dc01081d685c31b1c19d833d068a0f242ca4095812a0ba417083430d8e15b429b4095803a18cc3048dfd0a8e043c04a405f80be0d2a04ac12501290aa62db82a88727158422743858b62108a161c479058505c623f817086eb1454076436b8ada148c065435b84e600e441c434f841e11b219fc6cb13690be628c80ec85cb09cc1b583251d5a11e422842cd86e6133c1ba42a986de00da12fc2cd0695087e8668c9682df1b2c1274047808e104a082c11b069d025665c8c8f18262f24144888c809f0414027405f83be0e4a019c38506f205ba00ec01d043e430200ec0330a9e025412f805f003a087c09a81a5188e09fc3188ef71db50256019801d05c631540ce8f9280bf00cc2a78033003a3ff412f85a5014a017c34382e3206e31546a680951d920be40158eb706b61e1c2dc425f8a8a00ca00ec0330a9e097c10f801d00663a6c353869105521b2c366856118b619ec5388a1f15720b9420884b10c6207fc2cb85cc8553087c746425f8a821a4410f801d067e0aa412f433f9d1a1b2c172c2bb0da61b346bb8c5a8553130c2b7817f2185097e36586cd18b607042f88fc511d9007601985450a9e40dc00e86d5067207840ee81950c0a20ec6a3421f8a9600ca10ac6cb12e5084e2b1899e83db1b2c4cb40ed82363d7461486b881b715bc79340c982363f2c82c403581da0a8a019c5b7006a0a0462a8135000a0b8c2258cfb04be18c40648125042a128451f86cb049e2c346068beb17ea2f9c06d803303da0aa410982da842b032401a8c5508960b8c002813519f6097c31886910a7e1b2c12782ad0d121ae440b875d0f6a075e08e81d59e760bf461289d4823b267c6b689a8819300d462a844b05c6001409a8cfb04be18c434885470d9604742af85f100a60b8c00281350a82069406481350a82069440e8797102e1dbc13082e3000a075413f85a9042a3b6c6e580e506d21a141a583291cb50476365803518aa112c1718005026a33ec12f85470c62098434885a5014a09cc138821f06fa068c01583c70abe17d42f88053103a1e5c40b876f06d20d2c17283291cb61a12064c33908ae0d2c358833e806b1ad434880350d9617c404ec4fb0da100d608e80c90d6a1a443658035013a028436f81d681431b6412780a10da62474043895e8da70bb436982fc814304941278000806b18c405080350c111b7e2b48dfd02fe131c021411d823a1ad436582ac823b1ad4348811d0db71b2c2f886d1a182014c40b83d30eba416462d411d8d961ad406486910da21b6c36c853f02391b6653289cf0db224b236dc9cd147624a436cd0590da735c4029411d8da627cc4ea891d12be277c1b68411023a3c2464a46d380a6205c3ae824f1e751b464cf8911132e264c1b6853f132e26a43688f0902391ad635a85cf0d96151c2afc6cd0abe293235ac69100a6151c1e988170eba151c35a46d192b613bc64a40c98b4a029481b86d10da6032477b8d4d0aa61876358856f0c3a355c17c40c98a821b44052837d071612f42d286b11b960afc06446d3a06e1b442a380a51a9a3bdc2d28fe3003a0be430e46d18da240dc13546d18da614fc36846d3a06e0294369801d1a9a154c36a90a10b1e05e46d946d58672169402ac05506951b4e2a386d19d5618b4348819b0d721b2640b875d0d770f4c35ac6cd0d9643044768f3d135d1a7e0848c6087ab09cc02f405b898e0b92025d0cb0096016a172c6b11ffe3182064c69d0d2e16941728533084e032483f401d814a169477b8d4d0bce19ac00e827707a91a664ad890512be3cf445246859416287c50a8a2919ea281a209c5d900d202ec13f42ad88260ab428c8a3a80c3018428c868506e91a463088eab00191a36533808712d5179e8188eb704ee)))) (q (q (q (ReplayFast.packedGroup 6 0xf12054c5a30d020af4848886320fe3bf40ec84e901510e8649d839f12550e268468388830726cc0c141d183a238f21ccc591146d08ee11d85e6871313e4278437b88fe032a1a7c34f214a23d21a7c6150ac907ae27d81ea863b083c2df8f3f1bb10bc617884ed06390d0e1c488c1124a04544c6432d84360d0c2e982e306590d0e2a8800506861a4c2d281350a920d3c13781b4869f16a42d282e3026a3e9c322827e8687086c2e8825906590cfe5d889c0865b114c1514225a02e1d6c6b0876d1d4a19bc754412f82e6032c0bc826f064903463308549067e04bc0688a2b068629f41ad8adf0cc208943ad8d610a7e3f8c5608ab1082212d47274225867e25444dd834f13e104be06883391455034657089bb067e254433086cf0a9214fc2a38a7d15822a6c112816701a234dc3b887750f6e1c943e58c83031e10dc75240d18a7e2b04258833f12a2059c4dd89f1110e2214194832d065639c45588fc51e7604bc22f87630ab21c94068818e86df045479e81d304610d0e1a1866086ab0ce4192434f9e7a23e21a1c34f156226ec4f8854706850d3e2a4833f12a227c44dd88f90a7e2b044bd8a7d010e341c0b38fe314550d0e54d8fc511f10cfe2a58660867b0984332852e864f226400581f08307060c4db4099896a026210ac2150c050c5e00d9086862727dc00589ea86171b2c02543098d9e012a0d6c1e51d01012e53183b91326298c18985471476298c0c081ad0042082408d83010ec61eec15283090d9a2934738853f0d6215a41948a451aae012a0d6c1ad14c50b966298dda8097375450340078b4a3ff413980a507aa001c025419d86720b943618d570616125c05d82c706960a7c0ce8d1286170b9422b430994821b2c52142f9822a074c80942e59ffa0d6a170c263115e376a0a8c14f02a22cc215fc3d91cfa10ca082c339020a0d6a004ceb90d360022115c4bd06fa0e2c15f4229841e261a0aac20f1ccd054e4538263117d051e0a988ff0452051c0aa8b12845323fc1148af882972d24115815702962c5a167c3c709b105be0b781f0859b428c4534221804a006411042b594d613f451942a1959a2b4c55d8b5705422b42156c0231eed0a161d084e084db07ec09b41fd83fa0a72126c2611d1102662ab85288093026400c8049063908fe2ce85e4846335640c842259536046c4a842238d9e25fa10ac001049a0a245f64207920e0454453420382ce34da0f6c1ed01fa0824151829b010209840c887211cb507b63ad87630eda1c9472d819103af0984040829e839725d445381d3120d060e4e086131375059627e8fa882bb16f4569848714c504de10185d881c3013411040b78c660592005c00b0a96038431185b7006e0034308800b097e151405b40e180161544070413388f611f4363410585ca09b2070c00b01c2152c365854f09f503be2a58e8c81c3002c070854b00c103860298817001633142a58f10813b181420e400b813a00343118611001616dc01b8549097e198c2d58f97016f198c2d581ca813b002c2a680e1016e1b2c04e40e19d1a02de2a4800a815b014c4cf89a9102e12c43da824f09a1002e2db800a8077009c0bc400b8076002c030c6cd059d00ee01d800d0c22002c0eb8a76807700ec00580610042082428d82ed0d963d3c53f40618076002c030802104121b2c49686630d5e0e941aa8329067229b46ea8a0a80c300ec00580210412146c17680ad0d9629ea01dc1ed001700ec30a861f001a008400586cd0bfa2b2a005c03b0016018430a861f001a1844010820903ae27bc64c87630f761adc099854711a5018601d861f001a18447f881d70be100ee00580210076018410486cb0d9a43041768c99015a3d3c3b08acb0ac21f7c2d586630b860dcc1b78c5b006e150431781ca80cf0bbc2d640618a8e008410486cb00c202dc07089d500ce03b2070c2ed19323d3c3b087df0b860dcc1548a9d0c5e075a05bca9913de108426240618d9602b476582ed0fc21f8c4ea87bb0eca0dcc082403b9d1a1b2c2a380608017002c1e9800d0c22075c01d400b81c2002c2a383d28017008410483d30016326436587610fbe170c1b989348017245c1b980b70b8624543f08fe30f76002c48c40e18d962442023c047200903761b984d2812b045428686a5046100b6331809480430074010802d0925025e1bd86b9102e1d7436680e0805b03bc04b80dd0042007412a8037026e18bc17186790d5e0ce40d586c3069642841e681e901d600b43008404826f007401080dd01de095401b80970bf218bc17186790d5e2efc1d883a70b5e09fc14e822701c5025e00e802101ba03bc12a8037026e003430f809709f504de06e80ef003a008412a80370c5e0edc74686cd0d960f4c538813712e503be01080dd01de0b8c103815d0305081e19c82250696428428f8d3508ae19c43588fa30a82003a0aec6cd13861b2c1e986bb09f623b450f875b0ec6150408a876d0e4a2ae46b98167039a3cdc18b40ef80421b3474686cb218225cc1a78aca81bb03740ae8611001a03bc2ff824682bb0084364805281bb008400e80dd0d9a187c006861102ba26bc4b989e50d5e06c4331820f0d4e0bb464c82230d8631d43ad40dd8d9a060c0108053102e037410a418380423a32070c8eb12863cf44f14097895212f46e882b102120f8204ac5ab0509) (ReplayFast.packedGroup 6 0x6a034c4a70805006e2a7854d00423afc08984bd0a8e150414d82a304c201ac1a583290036181c4d882e505b1006e151806b00d202e4036901d0d62006a014c0290b6609c420d40478bb2401413f80bb0531006e023801b026d0bee17d822e8837149c32540359ef200d403b43dd85f63a620a8ca4704ce26545048a4f05f224aa0a6c14d02a20f72150c2a114e50eb634e845a87570ba469741c788721ac41fc81d10cd60eca09fc6b1098615bc14890c30e06355c36281c707560eb42668543027e10a4320869e840f081c4ae437b837e0dea1fec1bf21290f7659181591835042e1ee810a8287050c1f08019218d03be44780ef122e046448443dd804604941dd8ee3097a0f72085c10b02490f6e130825a8783009400c85b507f90efe79f831a877b0ef41df80290be50e6615b800d069f014c40b875d060211ea19fc945157221e404142b78bf2151c15b43239bb611e2190c2531cd10bd61a788f711e20b5e30f80d0821712f4085427b966609ec60e405180a239120ded0c113cd016e2b481bd1872016c27942b985da321a14ec8bf0d9622f2133c30b11950996176836083771a9c796406180c206ea11bc0f3073108be05689c0845b106c11b417f82fe38f2102c69b0409089e3498424835f0f0c1ed417183ca05c20d4c251044d065e08d84b102ce117c7918bca831b086c196801c830f0dd462d403984e6355c19c81050072065c19240d386d23b5a054c6630d5e20c405440859a5e0d2c0df8494810710440b390131796376c0d487610eb61d8c3f98d610eda1c94681852d1d52063c34584b9097609941338085010618e42358d90807b083c2cd82ef04c637645de8ef50ec21d6c01e874b0fe61db441b8c7f0c7618fc72d80d3030e10dc15c8465035e1cca095c33913621b3c4e189e71a360cec19488ef0d8204ac4a3818d15560ecc0488c1715922cb41048b3a831b3e44788418b8d622e220b6d0cd078104ae17781151e7a2f2c3ad81670ece2aec6b590c31555018e33c89b10d5e0ce40d586c30cda198c031812b128e05b4639815f038a279c47781151e7a03643b18cad1f2505b603186af0cf206ac19c86c30cda198c0958947136205b40af81c505be3e4c0e688ef022a062c391875f1e76279a0b6c0630d5e19e40d583390d8619b4331812b128e0e4c32989b1064a09844f388ef000a3cf47eb8ac882570e4c19c86c30ca6155474d840b02da15e42ba8551064a2aac55d81bb04c224c479840638d5e0ce436186630cda06ac33c86cf031a2b742d1812b00c60bac1908323045e0b5c20582f482571b3c0c68add0d5e0ce43618663035626c4104812b12ae08b4639841b053a27da116c6cf031a001456e412b8d9e0e4c2a885450a9e06ec5628c5b045a10ea031c6cf0d5e0ce436186630726194c4d882fb0ec21d8c3f987bb00c6098409585510a8a06ec6828ac482571abc19c86c30cc60e4c329863b0d161b3c0c68add0356121c0dd8d05158a15bc2a08ab718b60cfc09544878d9e30dc2a68a6318b60cfc60a42f59102431216bce9b05ae31ca031c6cf0d5e0ce436186630cda06ac33c89b104b60c944fb82f700c63a6c20d8957053b15bc2434063838a102c031418d8d9e1abc19c86c30cc60e4c3368653035619e44d885b70b360bd44bf84a5053a0bec77a87610ec61fcc3928fed0c760984192815f038a125420582df1daa255c7c981bb039a10dc0c6429d8b361abc19c86c30cda194c33c820905c627dc47e8f9321420f3c205829d12ae09844578f3c894b12a44d842f58d5e0ce436186630726166c2db86cf035626c4140820f1d3631cc0af82f5094a12a61768312894b155417d875b1ac21b5c2958ac50ade27dc3568ab685eb1b3c4ab820f0502166c19c86c30ca61a3c17d87610fe618ec130825b13ee1a6c17a82f708361874243cab7020e23f223ecf331e8e035223dc6cb015911e616a8a2088df25844ae896b0192241a236c6571275114e18d80d0869b0d344e04451956e35544fb444f9356250479e89e082b725744b7815b12c108a6114896082b70bb409882fd0eb61d8c3b386dd1ad62ce40ad4433810e0dba211c115128d10860af8008883b3af400e4413870218aa1f2c47b1dd50f8e2c285e682a723ec1b383b702a62eb21f0d0f120b60d2a1a1c4f3209a17bc41740a78686029c1cf889487ab25544a08411125d0ede33e88fa82cb0bb40b24315862a28b21b3c8d120f2227a112c167044908a611489ec8567079c0ef867905650af62b680d884270ec435990490561066e36685a0822f07c42bf40ef822e04544c040ad87aa26a41db899f015a1edc746854b122222cc28c8b36815b02b44c482bd0336261417983d513520edc4cf821302ce03bc48842138f8e1dc433a40a98cc619e409186af0151066e0b580ad13120f544d483b7133e3a34077891102ce066c3e38ef90a92265a0cdc00d076e267c40c819b00a502b605682bd07c205ac003c21b000d02b607783b7133e02b427f89a31fc63a32056ce8d1222256c1f0816b07aa0af41db80ad0d2218ac104836904261ee43a58549132e0d9c1ac40ad87aa0edc05643e19d1a18d400683d50a9213bc1db899f07aa26a42588fe31c9e268c3e384ff1032014a1eac53f1d190f261b4862a877309bc19b8324876f151c74642bd801626d20ecc13f0212)) (q (ReplayFast.packedGroup 6 0x3fe10b86310b4a066430782c9047503f63678abb041225c450d8ac3185a098c63f8071051e0b4433f868301a202042f1824881ef18c475580af158629bc13180870b9e2a3c80b87610e961e943f9828d00e21a0c0688587166903d61048217043a03f4089811b151e0e0416740e381c61b2c55f40e3801627841768971041e327c59687610eb603443f9876d0d5e18bc0718ac308fa286c19c8d5718e61b0c23f81c50ca603647de808504c200c2071c6af0cc606c436186e30672218a06bc6cb1355033e3598f8c817f3efc4b340b79d32270c1ee40b180ce0bea049c6cb0965024629f8ac880f30acc2ca403182f605e400c803a800f00c42a380470a7e23a42a488d10a96227c00388fb216220fc46e81f101060a7403c875f20b222ea03dc62505c100f6023803c80f314fc47487c7000e15242a383b711ba12c47274007a16e001c477407586c6045a003c079113e001c14e807511ea42c42a3853f11ba0894474407980f223f2003c8fd000e01e62a588b6800f01d447a88fd000e01e41b3836300f6045a03cc09311f901d647e90b10b6e01d445d8079053a0ce41ad82cd19ca1c8c3a480910127152445b40918b6e0b344538339113e42c446883671922007c13082d1064a119c7c94079917601d444f88fd00f2198c09186af0d860ca42aa86cf11de14fc2b488e90402239203cc8bb01a21aac2db82f521620bb403a889f11fa0d8459688a70412315404888e50012071c46e809300f22342048d0b105da01ec46e9059095e02fa03dc547116d01e62cc90b105de0dcc6c286cf096223bc29f88e880eb22ec8588075053a0bbc47e8079114e153c46e855111a20dcc03d80d10636166459687d9196208242578b3b038e239203dc6790d5e17f41238b3b023d01e645d90b100ea0a7417788fd193e0d843ad80d10eda198c35786c30652396c130909c80eb16dc47e90b1067222ec1768069059a2cb41d280d080d30ce4082827310723ab40488325038a181202bc9991226021c4ae404d84a2011c0118d431a7e0134090810100ea01e4092854d062e0f1c2e5854100f639a402b85a30d2616dc0898e3f080e13d4034819f040a092c11c847500fe3a0419486bf016242c414e81530d961b342b0833f00c102c61e1854d0b6e053420980d1016202dc2ed834d0bae0ae42d340b784f6053c0ac8b248163035c21f80b107aa02dc63c818518b102de33b85db019e2cf2058cb5b19d619dc067407f8a3e0f3203dce690b461a4c12882bf04ce040c0a6800d02a216347c9407989ae049203ac5470249011e03c807b10ea213402386cd10fa151c2a5886700ea211203dc0470a7e01e4366887c80f31b2c023407580f601fc03c87c4808f01d4023854710d614fc424807b00fe01e443b8ea50f9a1c9c757884e80eb152c023c843008e220c43b884f016201d443540b18232144c75940759106213c03c854f10920dbc42b404780f601e4441884f008e216442d87750e4a15144248eaf0a8221aa023c0db10e6011c2a28848808f213c03d80790a8221ac08d8c651d5d00d619b864480530c8c74c40098a9e00e40e382e70012023c5a04009807200240b68439003615042a6842717520eec0e382e70a8e1ac401484a1053e14cc2258037072202da014c0750072071c2a68541005210e400485470d62006c213802b17520eec01a84bd0d7e1e1c084818a806b2ea41738eb7006e0e4402382a3006a03a405b404785ce0a5c1288345008d01d601c854d087200242a386b10036370c84986c5094219ac33182df06960a141fe83cf0c860a8c6e58c1704a60864866803707221052004c54d0a9e150401c82730d6210e41ad83a306821afc3268389001100e601c854d0a9e008410d80390016151c24940398a9e00e2023c4a101ed00e625e86b1008e00e4162854d00ea023c17184e080eb0b8c14f404780721ac4793856f0af215dc10c81a70196023c62a40398a9a151c358801b097a0b8c01c8f931e4e0ce411b90a103d24254072856f1b86305c01d804707a20ab41ab84de808f1ac40bc831f004e0f04837858080770fbc01d83248073006c171854d0a8e1ac425e82c50a8206a409a81510722176414f839b04a60f6200dc4bd0a9a006c1c180390a9e1acc1588213076200942cf813d02120f2c0588d4705be0b1414f844b0c5e038a01cc54f00d2002c068859900360e0c1bb83690a9a12f4358854704da03d401580470872071c01c80b905ce01d407f82090b821f8c4d882d90eca376207fc00b01a20da462a850f034618441f8834b1f3213c435f812b0fc626c416c80151721011e034800b0a9a153c2a386b101a2166400d838306ee0e041b48025078a0f041758047041217043f18ec5136101a607f854700360e04358813f0a9e00e46638493159225340e989b7129a2afc5138069202503fe2a7801b0d6212f41c0817f0af2076427b83f30a8e0e0c66380ff028e040e28f834508ad03fe0908103078901a608a854f1299006e75f84bd003601347be80ff0282153c1718d430412044c0f785470a82153435883c5007231840e3859700ea01a409b8611080e067c079829f06960984194806b06021d6c3b68e5b05b104de104811300d60c043b087df0b7e0b6447a8ac9129a0be455f406b8016124a034d0b1030609441298069080e03cc0a6401b85c6) (ReplayFast.packedGroup 6 0x183c006834f054e029c673406b8022151c02e800b00aa007410e8693071e019612985ca80bb002c02a801d043a085c00886b103be05140f381e50d261a5c0078ed70a8e0de4092805d0672096c07e8d1310c209e202ec17b200200aa02ac5490021014e02a85ca8023002c032801100a60cec35e8eb720623bf400e84490149014e008800b00ca1a4c007806b0016019434980531cd2015612985d080a71a4c032800b0d623b64008805d00a61a8434b8695001e0e1c2818055017205ec0a2809480ab1ac4005869300ca3b641c3850300aa004402e80530d421a5c34a800f0126347c363866b082e38ac04ac125022213b434880948127031c04e406b80d6007202ac00b0d260152008c00b00ca014c34b8d470d62004475b800f04b61abc35086930daa428407e909507ea09ac2c980930d22107404ac10d0d71024e1298539061501ae30786290a66094c62440538d9a002c2a8801d0412153c0078c5b1d321ac436590c1050632643b187650f76207c55183c900a5019600786b10d5e0adc00686a10d72205436686cb1d1a0e4c860809303822bbc55c405f9ab61b12018c2270d8d008636186c71f460e14113400b80d6152c00780950042002c0358031078600cc2a3854900be0474251405f864e025c30883a70cb226cc0f98128806301ac02f80210a9200c41f4806480bf003404a800b00d601e415b805e80f315a42f18078806300340a74021801e0ce409980210d5e19e40d586c30cc631cc0e28102804304cc0108c73067200c406280c7038a1112018c1330672002c007815900420adc639800d006205e40128279034a017e2a380ec804301ac0998339001e15240108221049608e406b827502f2017c2b58db2826704cc0accfe300d504ce19c835b001a003c15b81330d5e06ac0a983fb01ae0714005832505260564010413386720d6c04a800f02fe00840c381750d2e096c137829304a2094c0c581330809062e19c805f0075061e19c847106b605d434b803b04b6111c215417f86720d6c007817505c615241a58d35007505d60d381b482b31534076c6cb129602b40768a94829f0adc04b413f8582097a04bc0210412054204ac097001604fc01b800f00061b2c189894b157a02b40a78a25012a2ab43588547032e2a5204ac003012a23ca0a7c0ad1fc62ab42848053102e1d7479e88f2812f04fc001800b0af6231c04b413f827e01ac33c800f02b2198c0a78339035635742b68102829f003c00581590cc6003409f86af029e070c21786cb12962af45128ad9189625da0acc00b00d61abc0078f610d8637f42aa832906721b2c056806712962af45128303155904fe03586af029e04fc7b08dfd098208e42a48020827f01ac09f8153816619e419c836b035504fe331800b001a01ac01b85490042082409f815180a6205c058c6cb0eba02c20a6c2df05ce05320a7c00b092615241298020829b15b41fc413f8aba151c463413d81b20d2a007c00f001614fc24940b1816202b2086c817021a0f4a095c2b70db504363da81c118b60a9474640db8d963a341e981870095003e2a2812b0436150c2a080db001e1ac48618703052215bc09f810d099a0ffc1618ec6801f036c2a0813d024a1504007812b0a7e094c1258c1307c218ac0068bd10b8e02a4307853120d2304460284e30381036e09e8541001e150c092812b01b60ce45fb824b04a208e410e82171d02094c1f080d717d615c4609817517a206bc006804306ba0c142c4413d8a8214fc09e400f8a7e231409f800e827b1b347468137912e316a077c6a701dd04ae2a1801c816f02dc02940e1896a038a028c1fb00a2038426c412193420a0462d89d705da2a8409081d50a9203441b08a970a960b2c03a41219342316c4eb82ed1bfa194c73883290a7e2a3c7f18a1305022a7c20f80d50ee61fcc682811f8a92299a082c6b11e4e31cc19c80db1d36069c2bc810382f2330c0184047808e0cfa041c047010502d602380b482032a044b38263141903de23c86cd05b1038e3b68d6102ce0cf475440af8a2e3eaa019c033015e2b1206bd0a11f2502de36688170eba02da057c9a9009602bc19c800b13be2af4071801d0412035c7388aa501ea24fc64c87630f760a942a38a8c81eb0ce40d640af815e038e3668549157102be05780d78d9a2ae2057c00b157a0074057811d154902be50c89a9041237643b2881f0ec61eec0578053082618ac2648a8c815f136c15b40338d9600ca01dc69704b6069435783390ce21b1c5d78fa2806700cc06b803b14360f7c7f189e105da038a01dc0d7148e0f7c2a582ef0a8e2a3c01d8941202e1d6c3b680af01c7151c07b8a8e815f39c42b484eb0a920ca42ca8e5b068e0984142403b87be40d455f8549007501a619c806906b500ee2a38a8f14de0dcc4f080071f823f143b08aa70fbe0754229403381ae0e7407180f506721b2c01d80af042e00cc74040af800e27843188eab0b9e3a6c5478fe31f8a2a9a01dc6cb12e22784318894100763aac0578c7314de057c0438d07000d00ee4a089710672085c10e8e812142330407e803b04f206942a381170a92191a07ed0a1067218c419985a50592154c2c781e70c0a1b1a019c0330332156a07ac0f50d961b3c2a58aba81ef2a9c654800681eb038c31886cb12e2286c4a080f701ea1d843a587f301fa))) (q (q (ReplayFast.packedGroup 6 0x1abc358800b01a22a3c4d08a8b13ae2a840108a9f0b3a19547df811e804300642a58025001626844eb80190a7e2a3c3588cd7126e00c450980e30eb60082018c549005f004c36a4027803215242a586b10d263fec8198c170c623de40a181a3000e04940a340258d62006429f800b1342275c5478a970d5e03442cc8a8b052a1d6c2a5893700433cf400340198016169c00c86b11556008462d402380263e4a00ccc5b003200864d8801d9f8a001a00cc6b10cb9005e2cc859d15b5004e19c80130a7e07940f380171aae1b0c0d3837a802f004c0f2800b0a7e003419c8fe303ce001c850869704b6351c0368179004a0064013809b085a151c0f88117002e04bc60b8471072a0f9c4cc89d114d63f14533401780160b2c6d8805708da14047e2815b13a2021c48f40138026153c69a800d0026005c2a083390076110a00bc0090209004e19c800d00261ac423180170016018c0ba401780263c9c00683391b861ac4121805f020a428400581e10816021400b8173077206740c9849b096e07f2009c0131b66065419c80130d8e20e416381ab001a34d433840138aaa002c0038339001a004c74d81710d861a5c35785451a8e335c150815f0326305c30b83c3006614ac3e387c10d9e1142009d0f10016001c009833921420c3c70683fd03d201fc09281f1019a03940a58bd117ea2c34606805903660aac01783310ef61df46e48755016a076c24282da801b00343578663089900360068545001a07941a2801d03ba1814010400d803a0d1400681df0c0a163c363401193ba2adc4b78265155d003600e800d0016001c1a48345039a07a469a90a1037e06e436383f90d2a26c400884e10e8614f401180311276285c17c8aa6804711e44a3800f20262aea00ec00d21e2002c00381e701e600744d2822f1d32261c4cc85070916068200ec0e503c2079c006800b000e03440e68011182e3154104801d006224ec55b8aaf022a03e200ecad3001e03e45644011800e007400880228063168408382dc804727445398107125d004600886cf0c6e041c4fb401d895a2ada008c00f00390036005800706920d140e681c708c639c405d80eb03c203940068069002226c4030800b003a1b3c4fb8957086625fa00ec9e7128e25d479d80870461004600583451ce2001c00a86cf001f108c74c400d800e07340068abb08f23a642b98946801b073400681cd0d62001c00484bd02da41fc2998051001e1474019801101562bac71b8157042900464ae8963120e081c809400f974a088a006c1f10d9e08bc517895720262b12005c00b031a00742a4800b003a00c4007800d06fe18c429a400d803a008c2a68551001a036a007c03100160074021800f00461544006801103a2011c2a680da808f0dfc76c86310d36012420c4031803a010c2a880110062074423983f90766344c09f403181e603a4174801d093a00c40088023076a003c2a881c3008e153446281250d9a2e940618902808f008c00e8031093a0034104854d118a0542021c023003a1544023854d0085011e2a4801c808700340954031804600742a88011001e0ce46ab8c73045a1b0a011c00b0b4a00742a88011001e008c19c8d570d8608b46a382f700623b641788253011a0eb2018c01d0016152419c8011001e110c36a4023801600742a880a900461a442d28bb7083a00c436580ad00ce010c2a482ba808702b400e85510d72205c3ae824f05f900c635386a313a6142c48d83751395008e005801d0b4a183c224832100150076008800b001e007401180310b4a183c1b2821f03f609f429940318086151c0058043004600741048011008e15ac1f2854b0bd200c402d8594808f008c0058043003a082402a85dd008d0156021805507ae002c00e805d00d60874032406ba03e010a032c0230086017403c800b014237f402a800f003a0f5c2b4854b193600440e185a30652082411c804f00ca17242f78343025a02c43b486cb015a012c0dd8189123901962d180cf1caa172a02ec00b0046010c00e8209008d01560058043004600741048e71008f152c018c39901de00c2021c00b00ba010c02a8023001e019400e85c7001a082405b8e8d056e3afc36686cb07260184089804705a9019602e8043001601941c08ed680cb002c00e802300ba003410480b704aa0c2a02ec00f00160074011862900220172021c0230016010c00e4055801e002c00e80230c52004402a805d8b4a183c10f853280ab008c005801d0a9e010e104800d075e02da011c00b003a004419c8d570d86008c0218e9b065e1b540f0837a8087002c00e802300220ce43618d57001e08b46a38c7303f20bdc2a983f70641008e00883390d86017c6ab800b001e03d42b681a7045a032c63981e70da90046008802280631b2c05682b7001a0d3c13481e28023152c008402380ba002c02a801d0412004435886a10d26003c64d8031004e008c032854702fa010c08780c300d6183c1298ec680d7003436580ad04d22482018c05d0016015400e80110d5e1ac40078065006214cc223817b028a0adc006801d04120d3c089900109d900c60058055003a003c77e8c2d03ee161419d803080cb0ce4740405d80221ac40ef814503ce07940058055003a1abc3498697001e087402e807700d6009c01181790a8e09ac6a38065003a08242e481c917ae) (ReplayFast.packedGroup 6 0x5461f5801c829f0e7c00e414b8c4200720a3c5250aa50516292817a806714f401941438aea00ca0a0c4c3006504167f181048273054c09c413f8bfe11da09cc1cf092100e601c81338a923b0a04cc547015500e601c80271d6a054c74c4039818e00e400b8ec300d2175429f854b02e900e61178069000e19542ce80390a8e033c74c809900dd04be3d28e2d081210f2096c141001504ae04d80c712ca166418e412982ce035a090c2ef05da024a08fc56f00650476208806e80bb3cac012400b80160172028c00b00a10166005805880ab002c02a40118016004208dc00b024100860058020801f002c0074117801618da080c00b0201015e005805680c7002c0314115801611b2088c00b022d043e005868c821b002c0e54103801606da07fc00b1fc103f6005849a81f3002c5d840f58016189a079c00b02b903c60058306802b002c00a40ef80163f62076c00b1a3903a6005887e81cb002c55b40db8016277206bc00b142d03460058aaa819f002c4d240cd8016299a065c00b13a1031e0058998818b002c53540c380162a0a05fc00b14e502de005892e816b002c4a340b18016255a057c00b131502b600589868157002c4d040a98016275a053c00b12d5028e005897e8143002c4ba409d80162b4a04dc00b1419025e0058962812b002c517409380162722048c00b142502360058960810b002c4fb40838016248a040c00b12dd01fe005895c80f7002c4894079801624ea03bc00b123d01ae0058936800f0e4c005807712aa05ac003806b145a0ce42a489f51502004c1a582d105c6019c4be406b8a8e002c29f803302d601dc4aa806b153d01de2a5839280eb1514019406f8a8200ca036c36d003901767e98ac90a92152c02e894c80d7005c0cb405d94f2001c4db806b12f2021c4f684331a0e0244019805d02ce289a035c007136e2b744f682ed1e7a1d6c3b682e300ba289c36780910066059c68381d70631017653c89b70672004c1a582d105c625e4033805d1299019e79e80870ec2341c3a5815f051a09841aa406582362f2a02ecadd0a96197a02dc53f0065016611489f713da03e44c3405580222692028c723031e059c16c404f8b36376c3b0874b05de083c03d8fba8097150c01940498c360072023c51d003900ce00580330a963dfa01fc489003900ce023803f07be151c0238049157e26ac4f082ed151e00cc1b880af000d0126023804b14de012401f404b808e00fc1ef8047009625c4023804f0a8e2a3a027c033008e25044d589e105da00fc08d845d17561e8a025c047007e012c53780330912305c0408007089e1b3c3b08abb0f4a151c220836d151d012e01f8047009315241ef40478d9600fa021cf57166900fe0058ac48077013c000403780162a82018c61305ad009e00580d0804b002c003401d8616012c4ca80251256009c0188a3d006e1b3c00e8017149e291c0cb8a090672355c2a486c3045a004c36a8c728063012c3678458804f00941848a4f004e282429f806902a6151c00b8174804f0c2452780251256265442f802714c214fc2a48a470a8e28cc041811b1479009e1848a4f0a8e28f4012892b132a00dc29f8225148d0096157804a8043001409a824d01a1007629f83a880333a6472d8478802f009401d801d00421abc35880d1002e060c4cc89a5136e166409c8501000d005e013801d003200ec00b854b00ae01d2012c47b003b002c00b80190a7e007401d8025014a40dc1ac8ef70062009c1f14025803214fc00b801d0436009401880fe804b094c00c801d0076086c104853f002e1ac466b86af01a2008473483690a9607d41b180250236000423780a3010e0ad2012c93b12ae24bc1d0823d1255007600e86af01a200843588025006e3454001839f00760d7c1c68d5119961ee478083bd0fbe33746498f990bbe010a012c0190a7e0f0c019801d0d62335c35780d100421a840038119106614043d98549004a27b44fb803f13a100963df876705da0a54098830d0bc2139a00ec6b1003214fc66b86af01a2008435089dd155e0bb42cc86d70eb63f0400340178042006429f86af0d621a5c00580d119ae007400b80250092011c55b8613155d012601080190a7e002c00e80250d5e03443588cd7000e152408c8017009220cc3d98cb1201a27b403789d080932ad4557806f14d5011e005800710663e443dc87b30fe632c480689f713920f6c744404393da05945574025845e002c00e89b7003214fc4d586af01a205ac32a86130a9222a407d8998803b0064010853f0d5e1ac4350869301a2335c00e8ae3045e27dc55b8ac50b3a0bb4658875b0f6600ec54184111ed2012c318903312fe32647a28f1a803b00642a48025003a009c4be4025803214fc00e86b119ae1abc06886a1004a009c4ae40258caa167429f804305da1e143f98e891eaa098460c8135017e0092021c53f13c2010c4e8401d803214fc3588cd70d5e03443508697003a261c4d5834d02d616742a48999082203c40ff815f1a8e262a00ec0190a7e1ac466b86af01a21a8400e900d13c2010c2a489d0808719542ce8bd508221fc43fa87f90f960bbc72789c8803b006429f86b119ae1abc06880210d421a5c176803b0086007455a40438b3a1e143f98e891eaa01c4130825b062900ee2a48018804b00cc561861b073e08fa010c0190a7e)) (q (ReplayFast.packedGroup 6 0x83c04380790ec21d7c3a5805100ee007a03cc00b02063b0c107807905fe1b3c17681bc80f3002c07f822f191a021203bc2d10045010e00d854d0a8e3b0475f854f00160da47a88077004e166408181171d860184043820f008600043a68683002901de75f83691d82002c2a78547003615341d8862f01cd01ce00786cf0029017602e809d018602c403980a280bb027400e809505de153c01b805d00e901ce042806d8866009202dc54f006e01d401281eb04650166357802680af16745d08f54805f000c761401d80ea016402d801d0a963a6c204869b0c9219a402b854f002e355c2a880231e2a00bc06c825904ae03f42bc8176805f154400e854b005e3a6a02dcfdd0a9e005c00e854b1d360ce441883ab0c09016602c801d0a9e152c00b8e9b0672154402f8325001a144202cc01d0a9e01042a58e9b04c23b0c08185511c9e003401187c905a21d2c145820f0daa002a02bc54b00c5010625880ef0236029a00ec55100270b8c01140118d9e0392001c01300061524003854b003a01ac008809f004a023c02d802300da04843b0875b0ec61e943f987670eda1c943dd8057065235fc101810f1ad602cc04d809701ae341c0c884110a8e056c08d8163087a04940208c9b166e01cc03e4057800e1b1c0458653004e16745ea81010c75004e2a480030a96007403580110026015c19480bb017a12aa02bc05b000e01fc056822f0622009c223859d0caa14ec05783391b6620e4363907d058e330a001c549002200342ca80110006151c24f8499002e0fe2001c54b00d6200400e800302ca0232001c08f004a01ac2a5801d013e008c00881230902000c02d907b028a1154400805700da1d843ad876d00b202cc070815680b3200424080251a0e00040b38317013609dc0974057813e008c02d854b003a01ac008808f0026015c05783290002059c0448317046a2e52001c0270016000c02c812b05523e643f087e30f4e1d942208f3d00ad00760358011013e00942a4801d000e421403d8077016202dc0478f3b0ec21d6c3f9876d00b6008c20880831eaa098c09d8026803b421405b807b011e01dc0588f3b0ec61eec02d8123004e099400585a502a601e42a3811b003a034c641406b8a9602040358549016d01ae0408011004a152c01c808f01221d843b187f30f760264003805b0a8e024c03540998a9602c4010800b00b6166c20886391eaa194c7b0802681233cec03b40818a8e004404f80250072023c02d85490046005c03686c50eb61d8c194876d0f76080c04d80910962320c00e80dd06d204b201cc54b00710046008854b007200442a585490aaa027c012808f0102026405b8f3b0eb6358405480070a8e033402d84b11cf2117c29584090842026a054c08f1e761d843f980c30042002c2b4811d01890266012809f0a920044040854b0152001c2aa808f00b615a4011841100da04443ad81cd1ac20264296812900f102a6176808f0a8e016c2c7834b06523cec3ad87630ece1eec2b48d6b216a024e258801d01ba40d400540818a96155404780770a8e02a402d858f0962117c7c980928023152404f802500220204063807f015a016c2b68569004641d406780af0a9604c4179807b00ae05142348167000e0d8c5c340818a92027c2a580db0a92155404f8025011e016c2b48023010204cc2b481148267016c0478133016e1184062413380b6120c0a98078822b009406b8fc50a8e024206dc555011e01dc02d856901b612d422f802301250266047805b1f263cc45e3806c802315242aa80250ad202642a5805b026601e406d81150022341c0b380270272035a099c05b0016023c25a811d00ee016422f80270272024a08ec05b096a0bb479d86ad0eb61d9c85586d71ad6009c2cd811c813315a42aa8025015a033c2a5807b09ca0262040d085012e118404041118eb61d8c6b0872519f2035c6b98078821f01dc10180928167056404b406d9bb63cec049401d803a01b426a409f813e0ba405983ed057a022a04fc02705d20b8c012854b029a152404f815502ba04cc2a38111021e021c7e280ca826715242a582e305d2027c099415d85c6152c174809f02ba04ce2a3813282bb0b8c174809f02ca023c79d8d6f02b9059606580870a8e04420aec2e305d2027c168802502ae056c062806701ad056e2a38fe302220566043809a82af016c0b382031a0e0ca4738811482ab0ba4047807b016201dc79d87610fe6054c03c8fe3038e020c038800682a701ec7e2854700d505362a482e30a960ba404f854700fe0094047808d1e761d8c3dd908500b6005c0538111032e3d2c08a8fe3012d04ce171854b00ae0442047c54b011d047612e800681cf4264003859b0206045c7618061041e047430640ab820e0092021c04302a9004e0568057018e039c0558013015d039e01280ad00fe01ec2188087015602bc6d983391e4e3e4c2cf80cf01ce04c45c740ab80b601ec0b390770eea1c940c7808f8a8e05ba01cc03900b63b0a01cc133018e00e4057807b02ce3b0c2a380ab002e12c40a9816b02ae009c1a980ad0d5600e405782f3001a005c0a6834b06520fb483b87710ff2165c2cc800b0436305c81b8ffb011e160a0abc0b31752087c1a84153845e00e405784111df21f243e687f30eee3d5401380b3056605341a5832920ee02b200ec5170039) (ReplayFast.packedGroup 6 0x1854d0001000e0178003000215440058007000a005c19c80631062017c013800d00d2002402a400d97be125c01a400b804a316c00b80f70002012c08c8ddb0ec61eec79781970169001e62d80170002001c05a800b08f2065c025400b800e00140688001065a0022003c001004a316c08c8017000e355c2aa804b1e5e1ecc3de8d610eca3c1c0af8ce91a8d001e0128c5b0a26046400080f703e6012a002c00318b6000426d8003004a005c7c880f7067232a46ab805f05d62ebc060804a800300143678001000e004c117803705de008a003c013001e004411780e5000e00340e382e706960ca40058b3b091e3fe2005c00f000e003400880e5038e0b9c1a58329000200dc11780c3002600142be80b101f2051c80b81ed00ca050408f87610b1606140af87a5002a10f2003c013002208bc002857d00b6001c0008011006e03941178013061e003c00b80b101f2405c0cb87610282047c3f982c51c7a1b1409a86530652002c5e58fed02be0056204803280231b3c002400f800a15f476180050d9e00142be805c800300140008011000a15f4761854f004a00142be81170d9e041c0424005800a000c04e4005801e01ac00780190026007c1778015000e0c3c05f8005004e19542ce801b18b600740688021082212c402b81bc8043005c0a082c50269007632a859d0036316c00f82ef095e1aa43fc87f10041006e000854f00de034412080b4800b003c0028019801e01ac00c801b003a0344000811f0282328c07e401d801e007c03581bd003a316c7e28024803b0064037401b8032003c00f8013001601ac0de80bf05de009c01886ab003617b40378c5a8037005400380270caa002c0188019001e007c009806b017e03440768001023e050462d80f50d8a037c1cb83290fb210243b6902b0065006600a8007001e007c005806b037a02fc2cd8019004e00c432a80fb1f7e00b407a4019802a001c007801f0026002c03581bd017e166c17786af004a0064068800118b603d408c848c8033104425a86ad1f7e3dec73d400f802a001c00980031d32028417782630032006c01381bd001e007419482e501aa1dc43b58025023235ac0168c5a803b1abc04586c302860eac24a400f802a000c003801301423a640de826301d202fc18780b5010e003c01482e50ec21d6c194832b0e961fcc3b6802b051e0a34754863d041a082c169840f081a0582007c00f0049006e00c80150006001c00980a11d3219542ce82e100ea01bc09b4019802a006c00180070026028474c826305de02fc1878411003a1fc43fb875f0eee376400c8209065206f4015904b004e167402b8fbf008200b600080d08057194c32a80590d85007600384110026098c18780711a0a009c32986af186a18b41da8c670ce6329200dc013002a001c00580031d3203a4050803d009d005600d806b00260c3c00a8663175204fc0b69050802b006c00f801d002a0344013800d05c640d40de834b20b6009425080f30b26053c6194015803e000462d9035050e12840798014803f00e474c401d8006004c005801b001a00740008c5b01ea009407e81bd005a3f041df8026803b0bbc187813f01a2009c596820905c60a6c0de834b004a098419484350031006e009830f003a0bbc00180a10036002c1b0820f004e376435786630b561d6c36181bd0ece1db4194801904c2194410f905101a205a4012401b803a000c00f807500de028405f80b5010e04dc00d401f8b4a007400180a1001a004c187801f01a200040e38439023602e409e816d065200941a881190c9e0984172401f803a000c05f801305de12d400f80b50a9e316c011cca90049007e050830f010e08940718c5b0f420ccc00f401d80063a62009c02b0026000c00e81168037005c2d283630075004e01580130046000c1688025003602fc0508e9900ce06f200dc02b004a004c001801b1d86066c21981028057000c07b401f807e2cd421e836905521024208800b000e38b405285051d6d006e0098009018a031c05580ca802701ac00980f6802b353451f84cb004a049c08c8c0c801300747f18015010a000401b800901f2006c0f58fac802b1b3c00f8015001200040828fe3039e006c08d8117037a009c0208fad04ca03240058335147d007e7f180a08037047c79340158012000404786cf026d00267f18ec280031534012801b000200542a78547001600240a580a301e202c411780850866030a00ac01b002a151c2a680f2802b1534004854f0002002c00d8547022e040c03082a91d86018410786188003010c00d801f0a8e153407984a1002a3de41288257048a305c2e9804501d600ac0008be517e62fa45ee82891be60604086402b804a151c2a78072802b006c0128043003e151c2a680f309423afc2a7838b06fa33cc0268015001e011c6778b5d00920524015802718760424200404d961630340a88c0e8087007c02680431d7d01362a3854d00c1010e2e280430a8e0134042822f00a20024051405180da0272026c06f0a8e1b3c74c81bd00121ac4050822b08f2120c01240438a9e151c08b401f8036153c26b801f0ba21a4c2d1810a803f007c2a78d3e803f135c00d821100a5006e00180430036153c318804d0b9d006e021811300361534005854f00de040c7618061022e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30224 : (runProg 6 (evenMask 217) (s30224,get4 s30224 0) p30224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h64 h69 h84 h92 h96 h108 h110 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have u90 := (R u96 (R u92 (R u84 Z1431 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1437 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s30224 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),Z5526,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1865 u108 108),Z7150,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2658⟩,⟨⟨Z247,(R Z4666 u124 124),Z247,Z247⟩,⟨Z1076,(R Z5748 u124 124),Z1076,Z1076⟩,⟨Z2030,Z7515,Z2030,Z2030⟩,Z2897⟩,⟨⟨(R u65 Z418 65),Z4927,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6737,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2246,Z3413⟩,⟨⟨Z652,(R (R Z5317 u90 90) u91 91),Z652,Z652⟩,⟨Z1752,Z6898,Z1752,Z1752⟩,Z2461,Z3613⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z915 u90 90),(R Z5570 u124 124),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1905,Z7204,Z1905,Z1905⟩,Z2678⟩,⟨⟨(R Z298 u69 69),(R (R Z4768 u76 76) u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5786 u120 120) u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2077 u120 120),(R Z7639 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3018⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4976 u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6761,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2262,Z3451⟩,⟨⟨(R Z699 u94 94),(R (R Z5380 u90 90) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1787,Z6939,Z1787,Z1787⟩,(R u57 Z2524 57),Z3671⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4042 u76 76) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1002 84),(R Z5677 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7299,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2757⟩,⟨⟨(R u71 Z328 71),(R Z4839 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R Z5830 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z7780,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R Z541 u76 76),(R Z5034 u124 124),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u127 Z1595 127),Z6822,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u126 (R u110 Z2380 110) 126),Z3519⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5415 u90 90) u120 120) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1817,(R Z7023 u108 108),Z1817,Z1817⟩,(R (R Z2585 u54 54) u58 58),Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4554,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R Z5703 u124 124),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z7437,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2851 u63 63)⟩,⟨⟨(R u7 Z344 7),(R Z4870 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R (R Z5866 u120 120) u124 124),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2198,Z7824,Z2198,Z2198⟩,Z3351⟩,⟨⟨Z602,(R (R Z5220 u91 91) u124 124),Z602,Z602⟩,⟨(R u65 Z1700 65),Z6876,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2426 u63 63),Z3568⟩,⟨⟨(R u96 Z798 96),(R (R Z5486 u91 91) u124 124),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1833,Z7083,Z1833,Z1833⟩,Z2629,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3835,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R Z5530 u124 124),Z864,Z864⟩,⟨Z1871,Z7158,Z1871,Z1871⟩,Z2662⟩,⟨⟨Z268,(R Z4703 u124 124),Z268,Z268⟩,⟨Z1088,(R Z5758 u120 120),Z1088,Z1088⟩,⟨Z2042,(R Z7548 u108 108),Z2042,Z2042⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4937 u90 90) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),Z6742,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2250,Z3425⟩,⟨⟨Z663,(R (R Z5337 u90 90) u120 120),Z663,Z663⟩,⟨Z1757,Z6903,Z1757,Z1757⟩,(R u64 Z2473 64),Z3642⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3895 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),(R Z5578 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1920 u69 69),Z7241,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R Z2692 u20 20)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4784 u76 76) u90 90) u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),(R Z5799 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2081 u120 120),Z7698,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z491 u90 90),(R Z4999 u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1553,Z6772,Z1553,Z1553⟩,(R (R Z2316 u46 46) u61 61),Z3469⟩,⟨⟨(R u7 Z713 7),(R (R Z5394 u90 90) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1791,Z6964,Z1791,Z1791⟩,(R u121 Z2542 121),Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4115 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1006 84),Z5687,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u110 Z1955 110),Z7325,(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u71 Z332 71),(R (R Z4846 u76 76) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R Z5841 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z7800,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z548,Z5042,Z548,Z548⟩,⟨(R u96 (R u92 Z1649 92) 96),(R Z6852 u108 108),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,(R u126 (R u110 Z2388 110) 126),Z3530⟩,⟨⟨(R u71 Z749 71),(R (R Z5429 u91 91) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1821,(R Z7032 u108 108),Z1821,Z1821⟩,Z2602,Z3738⟩⟩,⟨⟨⟨Z156,(R Z4582 u124 124),Z156,Z156⟩,⟨Z1044,(R Z5722 u120 120),Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z7463,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 Z2865 127)⟩,⟨⟨(R u71 Z364 71),(R (R Z4881 u76 76) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z6716,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2226,(R Z7837 u108 108),Z2226,Z2226⟩,Z3357⟩,⟨⟨Z615,(R Z5274 u120 120),Z615,Z615⟩,⟨Z1712,Z6885,Z1712,Z1712⟩,(R u127 Z2433 127),Z3574⟩,⟨⟨(R Z806 u76 76),(R Z5494 u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1837,Z7102,Z1837,Z1837⟩,Z2642,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z885 u20 20),(R Z5548 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1879,(R Z7167 u108 108),Z1879,Z1879⟩,Z2666⟩,⟨⟨Z287,(R Z4739 u76 76),Z287,Z287⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5771 u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2053,Z7581,Z2053,Z2053⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z436,(R (R Z4949 u90 90) u120 120),Z436,Z436⟩,⟨Z1459,Z6746,Z1459,Z1459⟩,Z2254,Z3433⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5358 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1761,Z6910,Z1761,Z1761⟩,Z2489,Z3649⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4002 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z947 84),(R Z5660 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1924,Z7270,Z1924,Z1924⟩,(R u84 Z2708 84)⟩,⟨⟨(R u7 Z315 7),(R (R Z4794 u76 76) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R Z5809 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z7716,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z503,Z5015,Z503,Z503⟩,⟨(R (R Z1577 u32 32) u63 63),Z6791,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,(R u110 Z2323 110),Z3489⟩,⟨⟨(R u7 Z720 7),(R (R Z5401 u90 90) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1799,Z6985,Z1799,Z1799⟩,(R u121 Z2550 121),Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4342 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z5693,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u110 Z1965 110),Z7375,(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 Z336 7),(R (R Z4857 u76 76) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z5848 u124 124),Z1182,Z1182⟩,⟨(R (R Z2159 u46 46) u58 58),Z7807,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3317⟩,⟨⟨Z555,(R Z5049 u124 124),Z555,Z555⟩,⟨(R u1 Z1666 1),Z6861,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 (R u110 Z2394 110) 126),Z3546⟩,⟨⟨Z769,(R (R Z5462 u91 91) u124 124),Z769,Z769⟩,⟨Z1825,(R Z7049 u108 108),Z1825,Z1825⟩,(R (R Z2611 u118 118) u122 122),Z3754⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4614 u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1056,(R Z5735 u120 120),Z1056,Z1056⟩,⟨(R u71 Z2012 71),(R Z7470 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z2874 u120 120)⟩,⟨⟨(R u71 Z368 71),(R Z4889 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1244 57),Z6724,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2236 u108 108),(R Z7845 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3375⟩,⟨⟨Z635,(R Z5290 u124 124),Z635,Z635⟩,⟨Z1726,Z6889,Z1726,Z1726⟩,Z2440,Z3593⟩,⟨⟨(R u1 Z823 1),(R (R Z5501 u91 91) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1847,Z7120,Z1847,Z1847⟩,Z2646,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z902 84),(R Z5563 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1895,(R Z7198 u108 108),Z1895,Z1895⟩,Z2671⟩,⟨⟨(R Z294 u69 69),(R Z4745 u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1114,(R Z5780 u120 120),Z1114,Z1114⟩,⟨Z2061,Z7616,Z2061,Z2061⟩,(R u121 Z2961 121)⟩,⟨⟨Z456,(R Z4957 u91 91),Z456,Z456⟩,⟨(R (R Z1472 u30 30) u61 61),Z6756,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2258,Z3445⟩,⟨⟨Z689,(R (R Z5371 u90 90) u124 124),Z689,Z689⟩,⟨Z1765,Z6924,Z1765,Z1765⟩,(R u57 Z2509 57),Z3661⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4022 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 (R u84 Z998 84) 92),Z5667,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1937,Z7276,Z1937,Z1937⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4810 u76 76) u91 91) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R Z5820 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2100 57),(R Z7728 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R Z3095 u28 28) u58 58)⟩,⟨⟨Z518,(R Z5026 u120 120),Z518,Z518⟩,⟨(R u127 (R u96 Z1583 96) 127),Z6799,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,Z2334,Z3503⟩,⟨⟨(R u71 Z733 71),(R (R Z5409 u90 90) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1813,Z7017,Z1813,Z1813⟩,Z2563,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4415 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z5698,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u7 Z1981 7),(R Z7394 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2847 u63 63)⟩,⟨⟨(R u7 Z340 7),(R Z4863 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u20 20),(R Z5857 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7813 u108 108),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3322⟩,⟨⟨Z564,(R Z5198 u90 90),Z564,Z564⟩,⟨(R u65 Z1692 65),Z6867,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2412,Z3551⟩,⟨⟨(R Z783 u32 32),(R Z5476 u91 91),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1829,Z7074,Z1829,Z1829⟩,Z2619,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4661 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u69 69),(R Z5741 u124 124),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2019 71),(R Z7485 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u64 Z2886 64)⟩,⟨⟨Z387,(R (R Z4896 u76 76) u124 124),Z387,Z387⟩,⟨(R (R Z1282 u90 90) u91 91),Z6733,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R Z2240 u108 108),Z3386⟩,⟨⟨(R Z647 u69 69),(R Z5301 u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1741,Z6894,Z1741,Z1741⟩,(R u127 Z2446 127),Z3606⟩,⟨⟨(R u65 Z845 65),Z5522,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1854,Z7145,Z1854,Z1854⟩,Z2652,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z5527,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1868 u108 108),Z7153,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2659⟩,⟨⟨Z262,(R Z4667 u124 124),Z262,Z262⟩,⟨Z1077,(R (R Z5750 u120 120) u124 124),Z1077,Z1077⟩,⟨Z2035,(R Z7518 u108 108),Z2035,Z2035⟩,(R u64 Z2898 64)⟩,⟨⟨(R u65 Z421 65),Z4930,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1355,Z6739,Z1355,Z1355⟩,Z2247,Z3415⟩,⟨⟨Z653,(R (R Z5322 u90 90) u91 91),Z653,Z653⟩,⟨Z1753,Z6899,Z1753,Z1753⟩,(R u64 Z2462 64),Z3620⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,Z5572,Z917,Z917⟩,⟨Z1909,Z7208,Z1909,Z1909⟩,Z2680⟩,⟨⟨(R u7 Z304 7),(R Z4774 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5789,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2078,Z7668,Z2078,Z2078⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z488 u76 76),(R Z4977 u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6762,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2267,Z3454⟩,⟨⟨Z705,(R (R Z5387 u90 90) u120 120),Z705,Z705⟩,⟨Z1788,(R Z6942 u108 108),Z1788,Z1788⟩,(R u121 Z2535 121),Z3674⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4043 u76 76) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1003 84),(R Z5678 u124 124),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1951,Z7300,Z1951,Z1951⟩,Z2758⟩,⟨⟨(R u71 Z329 71),(R Z4840 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R Z5833 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),(R Z7787 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z5036,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u96 (R u92 Z1637 92) 96),Z6832,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,(R u126 (R u110 Z2382 110) 126),Z3521⟩,⟨⟨(R u71 Z745 71),(R Z5424 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1818,(R Z7027 u108 108),Z1818,Z1818⟩,(R (R Z2586 u54 54) u58 58),Z3732⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4562,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,(R (R Z5705 u120 120) u124 124),Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R Z7440 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 Z2862 127)⟩,⟨⟨(R u71 Z361 71),(R (R Z4873 u76 76) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R (R Z5869 u120 120) u124 124),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2207,Z7825,Z2207,Z2207⟩,Z3352⟩,⟨⟨Z603,(R Z5233 u124 124),Z603,Z603⟩,⟨(R u65 Z1701 65),(R Z6878 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2427 u63 63),Z3569⟩,⟨⟨Z799,(R Z5488 u91 91),Z799,Z799⟩,⟨Z1834,Z7084,Z1834,Z1834⟩,Z2632,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z869,(R Z5539 u120 120),Z869,Z869⟩,⟨Z1873,(R Z7159 u108 108),Z1873,Z1873⟩,Z2663⟩,⟨⟨Z269,(R (R Z4722 u120 120) u124 124),Z269,Z269⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5759 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2044,(R Z7557 u108 108),Z2044,Z2044⟩,(R u57 Z2945 57)⟩,⟨⟨(R u65 Z428 65),(R Z4940 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),Z6743,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2251,Z3427⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5338 u90 90) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1758,Z6905,Z1758,Z1758⟩,(R u64 Z2474 64),Z3644⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3931,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z940 u20 20),(R Z5579 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1921 u69 69),(R Z7244 u108 108),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2695⟩,⟨⟨(R u7 Z310 7),(R (R Z4787 u76 76) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1137 7),(R Z5800 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2082 u120 120),Z7706,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5000 u124 124),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1564,(R Z6775 u108 108),Z1564,Z1564⟩,(R (R Z2318 u46 46) u61 61),Z3470⟩,⟨⟨(R u7 Z714 7),(R (R Z5395 u90 90) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1793,Z6975,Z1793,Z1793⟩,(R u121 Z2544 121),Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4302 u90 90) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z5688,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1957,Z7341,Z1957,Z1957⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4847 u76 76) u124 124),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1174 71),(R Z5844 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z7801,Z2136,Z2136⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z550,(R Z5044 u120 120),Z550,Z550⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z6856,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,(R u126 (R u110 Z2390 110) 126),Z3531⟩,⟨⟨(R u71 Z751 71),(R Z5449 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1822,Z7038,Z1822,Z1822⟩,(R (R Z2607 u118 118) u122 122),Z3739⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4583 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1046,(R Z5723 u124 124),Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z7466,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 Z2866 127)⟩,⟨⟨(R u71 Z365 71),(R Z4883 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,Z6717,Z1235,Z1235⟩,⟨Z2232,(R Z7839 u108 108),Z2232,Z2232⟩,Z3359⟩,⟨⟨Z625,(R Z5275 u124 124),Z625,Z625⟩,⟨Z1714,Z6886,Z1714,Z1714⟩,(R u127 Z2435 127),Z3575⟩,⟨⟨Z811,(R (R Z5496 u91 91) u120 120),Z811,Z811⟩,⟨Z1838,(R Z7103 u108 108),Z1838,Z1838⟩,Z2643,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z887 u20 20),(R Z5549 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1883,(R Z7168 u108 108),Z1883,Z1883⟩,Z2667⟩,⟨⟨Z289,(R Z4741 u76 76),Z289,Z289⟩,⟨Z1103,(R Z5772 u124 124),Z1103,Z1103⟩,⟨Z2055,Z7610,Z2055,Z2055⟩,(R u121 Z2955 121)⟩,⟨⟨Z440,(R (R Z4950 u90 90) u124 124),Z440,Z440⟩,⟨Z1461,Z6749,Z1461,Z1461⟩,Z2255,Z3437⟩,⟨⟨Z680,(R (R Z5360 u90 90) u120 120),Z680,Z680⟩,⟨Z1762,(R Z6913 u108 108),Z1762,Z1762⟩,(R u110 Z2495 110),Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4006 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z950 84),(R Z5661 u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1925,Z7273,Z1925,Z1925⟩,(R (R Z2713 u120 120) u124 124)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4796 u76 76) u90 90) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R Z5811 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2091 57),(R Z7723 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z3058 121)⟩,⟨⟨Z514,Z5016,Z514,Z514⟩,⟨(R (R Z1578 u32 32) u63 63),Z6792,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,(R u110 Z2325 110),Z3498⟩,⟨⟨(R u7 Z722 7),(R Z5403 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1803,(R Z6988 u108 108),Z1803,Z1803⟩,(R u121 Z2551 121),Z3707⟩⟩,⟨⟨⟨Z87,(R (R Z4358 u91 91) u120 120),Z87,Z87⟩,⟨(R u92 (R u84 Z1011 84) 92),Z5694,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u110 Z1968 110),Z7377,(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z2825⟩,⟨⟨(R u7 Z337 7),(R Z4859 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1198,(R (R Z5850 u120 120) u124 124),Z1198,Z1198⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7808 u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3318⟩,⟨⟨Z557,(R Z5051 u120 120),Z557,Z557⟩,⟨(R u1 Z1672 1),Z6864,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u110 Z2396 110),Z3547⟩,⟨⟨Z771,(R Z5468 u91 91),Z771,Z771⟩,⟨Z1826,Z7060,Z1826,Z1826⟩,(R (R Z2612 u118 118) u122 122),Z3756⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4615 u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1058,(R Z5736 u124 124),Z1058,Z1058⟩,⟨(R u71 Z2013 71),Z7472,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u64 Z2883 64)⟩,⟨⟨(R u71 Z369 71),(R (R Z4891 u76 76) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),(R Z6727 u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2237 u108 108),(R Z7849 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3382⟩,⟨⟨Z637,(R Z5295 u120 120),Z637,Z637⟩,⟨Z1729,Z6890,Z1729,Z1729⟩,(R u127 Z2441 127),Z3594⟩,⟨⟨(R u1 Z827 1),(R (R Z5503 u91 91) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1848,Z7123,Z1848,Z1848⟩,Z2647,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z903 84),(R Z5564 u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1897,Z7200,Z1897,Z1897⟩,Z2672⟩,⟨⟨(R Z295 u69 69),(R Z4746 u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5781 u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2067,(R Z7623 u108 108),Z2067,Z2067⟩,(R u121 Z2962 121)⟩,⟨⟨Z459,(R Z4961 u91 91),Z459,Z459⟩,⟨Z1484,Z6757,Z1484,Z1484⟩,Z2259,Z3446⟩,⟨⟨(R u110 Z691 110),(R Z5376 u90 90),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1770,Z6925,Z1770,Z1770⟩,(R u57 Z2512 57),Z3663⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4030 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z999 84),(R Z5669 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7283 u108 108),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4811 u76 76) u91 91) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z5821 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2102 57),Z7774,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u127 Z3254 127)⟩,⟨⟨Z519,(R Z5027 u124 124),Z519,Z519⟩,⟨(R u127 (R u96 Z1588 96) 127),Z6811,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,Z2336,Z3505⟩,⟨⟨(R u71 Z736 71),(R (R Z5410 u90 90) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1814,(R Z7018 u108 108),Z1814,Z1814⟩,Z2576,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4478,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1015 84),(R Z5699 u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1984 7),Z7404,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2848⟩,⟨⟨(R u7 Z341 7),(R (R Z4865 u76 76) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5858 u124 124),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2189,Z7815,Z2189,Z2189⟩,Z3326⟩,⟨⟨(R Z569 u28 28),(R (R Z5205 u90 90) u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1694 65),(R Z6870 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2422 u63 63),Z3563⟩,⟨⟨(R Z784 u32 32),(R (R Z5478 u91 91) u120 120),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1830,Z7075,Z1830,Z1830⟩,Z2620,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4662 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1073 u69 69),(R Z5744 u120 120),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2021 71),Z7494,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2888⟩,⟨⟨(R u1 Z389 1),(R (R Z4899 u76 76) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6734,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2243,Z3388⟩,⟨⟨(R Z649 u69 69),(R Z5305 u124 124),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1744,Z6895,Z1744,Z1744⟩,Z2449,Z3609⟩,⟨⟨(R u65 Z847 65),Z5523,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1856,Z7146,Z1856,Z1856⟩,Z2655,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z5528,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1869 u108 108),(R Z7154 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2660⟩,⟨⟨Z265,(R Z4699 u120 120),Z265,Z265⟩,⟨Z1079,Z5754,Z1079,Z1079⟩,⟨Z2036,Z7532,Z2036,Z2036⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z422 65),(R Z4934 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z6740,Z1358,Z1358⟩,Z2248,Z3422⟩,⟨⟨Z654,(R (R (R Z5324 u90 90) u91 91) u120 120),Z654,Z654⟩,⟨Z1754,Z6900,Z1754,Z1754⟩,Z2463,Z3627⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,(R Z5574 u120 120),Z928,Z928⟩,⟨Z1914,Z7220,Z1914,Z1914⟩,Z2683⟩,⟨⟨(R u7 Z305 7),(R (R Z4781 u76 76) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,(R Z5793 u120 120),Z1129,Z1129⟩,⟨(R Z2079 u120 120),Z7676,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u57 Z3021 57)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4992,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6763,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2295,Z3456⟩,⟨⟨(R u7 Z707 7),(R (R Z5388 u90 90) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1789,(R Z6955 u108 108),Z1789,Z1789⟩,(R u121 Z2538 121),Z3675⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4111 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5684 u120 120),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u110 Z1952 110),(R Z7303 u108 108),(R u110 Z1952 110),(R u110 Z1952 110)⟩,Z2761⟩,⟨⟨(R u71 Z330 71),(R Z4842 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R (R Z5835 u120 120) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),Z7798,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z5039 u120 120),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u96 (R u92 Z1638 92) 96),(R Z6835 u108 108),(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,(R u126 (R u110 Z2384 110) 126),Z3522⟩,⟨⟨(R u71 Z746 71),(R Z5425 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,Z7029,Z1819,Z1819⟩,Z2589,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4578 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1038,(R Z5714 u120 120),Z1038,Z1038⟩,⟨(R u7 Z1993 7),Z7454,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2863⟩,⟨⟨(R u71 Z362 71),(R (R Z4874 u76 76) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1220 84),Z6713,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2212,(R Z7827 u108 108),Z2212,Z2212⟩,Z3353⟩,⟨⟨Z605,(R Z5265 u120 120),Z605,Z605⟩,⟨(R u65 Z1703 65),(R Z6879 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2428,Z3570⟩,⟨⟨(R u96 Z800 96),(R (R Z5491 u91 91) u120 120),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1835,Z7090,Z1835,Z1835⟩,Z2634,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3839,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z881,(R Z5540 u124 124),Z881,Z881⟩,⟨Z1874,(R Z7163 u108 108),Z1874,Z1874⟩,Z2664⟩,⟨⟨Z270,(R Z4734 u76 76),Z270,Z270⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5765 u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2047,(R Z7561 u108 108),Z2047,Z2047⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z430 65),(R Z4946 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R Z6744 u108 108),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2252,Z3428⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5353 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1759,Z6906,Z1759,Z1759⟩,(R u110 Z2482 110),Z3645⟩⟩,⟨⟨⟨Z35,Z3939,Z35,Z35⟩,⟨(R Z942 u20 20),(R Z5582 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1922 u69 69),(R Z7261 u108 108),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u84 Z2696 84)⟩,⟨⟨(R u7 Z312 7),(R (R Z4790 u76 76) u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1139 7),(R Z5804 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z7713,Z2083,Z2083⟩,(R u57 Z3034 57)⟩,⟨⟨Z493,(R Z5009 u120 120),Z493,Z493⟩,⟨Z1565,Z6786,Z1565,Z1565⟩,(R (R Z2319 u46 46) u61 61),Z3471⟩,⟨⟨(R u7 Z716 7),(R Z5397 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1796,Z6976,Z1796,Z1796⟩,(R u121 Z2547 121),Z3691⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4303 u90 90) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),(R Z5690 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u110 Z1961 110),Z7346,(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z334,(R Z4849 u76 76),Z334,Z334⟩,⟨(R u71 Z1175 71),(R Z5845 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2151,Z7803,Z2151,Z2151⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z551,(R Z5045 u124 124),Z551,Z551⟩,⟨Z1659,Z6858,Z1659,Z1659⟩,(R u126 (R u110 Z2391 110) 126),Z3534⟩,⟨⟨Z758,(R (R Z5451 u91 91) u120 120),Z758,Z758⟩,⟨Z1823,Z7044,Z1823,Z1823⟩,(R (R Z2608 u118 118) u122 122),Z3741⟩⟩,⟨⟨⟨Z163,Z4594,Z163,Z163⟩,⟨Z1049,(R Z5729 u120 120),Z1049,Z1049⟩,⟨(R u71 Z2007 71),Z7468,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 Z2868 127)⟩,⟨⟨(R u71 Z366 71),(R (R Z4886 u76 76) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),Z6719,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2233,(R Z7843 u108 108),Z2233,Z2233⟩,Z3372⟩,⟨⟨Z628,(R Z5282 u120 120),Z628,Z628⟩,⟨Z1723,Z6887,Z1723,Z1723⟩,(R u127 Z2437 127),Z3589⟩,⟨⟨(R u1 Z814 1),(R (R Z5497 u91 91) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1839,Z7107,Z1839,Z1839⟩,Z2644,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z891 84),(R Z5556 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1893,Z7181,Z1893,Z1893⟩,Z2668⟩,⟨⟨Z290,(R Z4742 u76 76),Z290,Z290⟩,⟨Z1105,(R Z5776 u120 120),Z1105,Z1105⟩,⟨Z2056,Z7613,Z2056,Z2056⟩,(R u121 Z2956 121)⟩,⟨⟨Z452,(R Z4952 u91 91),Z452,Z452⟩,⟨(R (R Z1469 u30 30) u61 61),Z6753,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2256,Z3441⟩,⟨⟨(R u110 Z682 110),(R (R Z5361 u90 90) u124 124),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1763,Z6919,Z1763,Z1763⟩,(R (R Z2505 u108 108) u128 128),Z3653⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4010 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z969 u91 91),Z5663,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1928,(R Z7274 u108 108),Z1928,Z1928⟩,Z2719⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4797 u76 76) u90 90) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z5812 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z7725,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u64 Z3076 64)⟩,⟨⟨Z515,(R Z5018 u120 120),Z515,Z515⟩,⟨(R Z1579 u63 63),Z6794,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u110 Z2330 110),Z3500⟩,⟨⟨(R u7 Z723 7),(R (R Z5405 u90 90) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1805,Z7002,Z1805,Z1805⟩,Z2556,Z3708⟩⟩,⟨⟨⟨Z88,(R (R Z4362 u91 91) u124 124),Z88,Z88⟩,⟨(R u84 Z1012 84),(R Z5695 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1973 u118 118),Z7378,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2826⟩,⟨⟨(R u7 Z338 7),(R Z4861 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5854 u120 120),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7810,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3319⟩,⟨⟨Z559,(R Z5052 u124 124),Z559,Z559⟩,⟨Z1680,(R Z6865 u108 108),Z1680,Z1680⟩,Z2401,Z3548⟩,⟨⟨(R Z779 u32 32),(R (R Z5470 u91 91) u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1827,Z7061,Z1827,Z1827⟩,Z2613,Z3757⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4639 u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1064,Z5738,Z1064,Z1064⟩,⟨(R u71 Z2016 71),(R Z7479 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2884⟩,⟨⟨(R u71 Z370 71),(R (R Z4892 u76 76) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),Z6731,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2238 u108 108),Z3384⟩,⟨⟨Z644,(R Z5296 u124 124),Z644,Z644⟩,⟨Z1735,Z6892,Z1735,Z1735⟩,(R u127 Z2443 127),Z3595⟩,⟨⟨(R u65 Z840 65),(R (R Z5504 u91 91) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1850,(R Z7124 u108 108),Z1850,Z1850⟩,Z2649,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),Z5567,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1900,Z7201,Z1900,Z1900⟩,Z2674⟩,⟨⟨(R Z296 u69 69),(R (R Z4748 u76 76) u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1125 u118 118),(R Z5783 u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2069,(R Z7627 u108 108),Z2069,Z2069⟩,(R u121 Z2963 121)⟩,⟨⟨Z462,(R (R Z4963 u91 91) u120 120),Z462,Z462⟩,⟨Z1487,Z6759,Z1487,Z1487⟩,Z2260,Z3447⟩,⟨⟨(R u110 Z693 110),(R Z5377 u90 90),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1771,(R Z6928 u108 108),Z1771,Z1771⟩,(R u57 Z2518 57),Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4038 u76 76) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1000 84),(R Z5670 u124 124),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7284,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u71 Z322 71),(R (R Z4823 u76 76) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R Z5825 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2112 121),Z7777,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u127 Z3255 127)⟩,⟨⟨Z532,Z5031,Z532,Z532⟩,⟨(R u127 (R u96 Z1589 96) 127),(R Z6814 u108 108),(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,(R Z2347 u125 125),Z3506⟩,⟨⟨(R u71 Z739 71),(R (R Z5412 u90 90) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1815,Z7019,Z1815,Z1815⟩,(R (R Z2581 u54 54) u58 58),Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4486,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z5700 u124 124),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u7 Z1986 7),Z7416,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2849 u63 63)⟩,⟨⟨(R u7 Z342 7),(R (R Z4866 u76 76) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z5860 u120 120) u124 124),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2194,Z7817,Z2194,Z2194⟩,Z3337⟩,⟨⟨(R Z570 u28 28),(R (R Z5206 u90 90) u124 124),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z1695 65),(R Z6874 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2423,Z3564⟩,⟨⟨(R u96 Z787 96),(R (R Z5479 u91 91) u124 124),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1831,Z7077,Z1831,Z1831⟩,Z2623,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4663 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1074 u69 69),(R Z5745 u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2022 71),Z7505,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u64 Z2895 64)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4901 u76 76) u120 120) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6735,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2244,Z3390⟩,⟨⟨(R Z650 u69 69),(R Z5308 u124 124),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1746,Z6896,Z1746,Z1746⟩,Z2454,Z3610⟩,⟨⟨(R u65 Z849 65),Z5524,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1857,Z7147,Z1857,Z1857⟩,Z2656,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,(R Z5529 u120 120),Z859,Z859⟩,⟨(R Z1870 u108 108),Z7155,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2661⟩,⟨⟨Z267,(R Z4701 u124 124),Z267,Z267⟩,⟨Z1082,Z5755,Z1082,Z1082⟩,⟨Z2041,Z7547,Z2041,Z2041⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z424 65),(R Z4935 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,Z6741,Z1361,Z1361⟩,Z2249,Z3424⟩,⟨⟨Z657,(R (R (R Z5325 u90 90) u91 91) u124 124),Z657,Z657⟩,⟨Z1755,Z6901,Z1755,Z1755⟩,Z2472,Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R Z5575 u124 124),Z935,Z935⟩,⟨(R Z1919 u69 69),Z7227,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z2689 u20 20)⟩,⟨⟨(R u7 Z306 7),(R (R Z4782 u76 76) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R Z5794 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2080 u120 120),Z7680,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u57 Z3022 57)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4997,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6764,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2310,Z3458⟩,⟨⟨(R u7 Z710 7),(R Z5393 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1790,Z6957,Z1790,Z1790⟩,(R u121 Z2541 121),Z3677⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4114 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z5685 u124 124),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1954,Z7313,Z1954,Z1954⟩,Z2764⟩,⟨⟨(R u71 Z331 71),(R Z4843 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R Z5840 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),(R Z7799 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z547,(R Z5040 u124 124),Z547,Z547⟩,⟨(R u96 Z1640 96),Z6849,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u126 (R u110 Z2386 110) 126),Z3527⟩,⟨⟨(R u71 Z748 71),(R (R Z5428 u91 91) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,(R Z7031 u108 108),Z1820,Z1820⟩,Z2596,Z3737⟩⟩,⟨⟨⟨Z141,(R Z4579 u120 120),Z141,Z141⟩,⟨Z1041,(R Z5715 u124 124),Z1041,Z1041⟩,⟨(R u7 Z1995 7),Z7461,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2864⟩,⟨⟨(R u71 Z363 71),(R Z4878 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1222 96),Z6715,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2213,(R Z7828 u108 108),Z2213,Z2213⟩,Z3355⟩,⟨⟨Z609,(R Z5266 u124 124),Z609,Z609⟩,⟨(R u65 Z1704 65),Z6884,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u127 Z2430 127),Z3572⟩,⟨⟨(R u96 Z804 96),(R (R Z5492 u91 91) u124 124),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1836,(R Z7091 u108 108),Z1836,Z1836⟩,Z2640,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z5544,Z882,Z882⟩,⟨Z1877,Z7165,Z1877,Z1877⟩,Z2665⟩,⟨⟨Z285,(R (R Z4736 u76 76) u91 91),Z285,Z285⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5766 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2052,(R Z7562 u108 108),Z2052,Z2052⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z431 65),(R Z4947 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,Z6745,Z1447,Z1447⟩,Z2253,Z3430⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5356 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1760,Z6908,Z1760,Z1760⟩,(R u110 Z2484 110),Z3647⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3974 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R (R Z5584 u120 120) u124 124),Z943,Z943⟩,⟨(R Z1923 u69 69),(R Z7268 u108 108),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u84 Z2702 84)⟩,⟨⟨(R u7 Z314 7),(R (R Z4793 u76 76) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R Z5805 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),(R Z7714 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z499,(R Z5010 u124 124),Z499,Z499⟩,⟨(R Z1574 u32 32),(R Z6789 u108 108),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R Z2320 u46 46) u61 61),Z3472⟩,⟨⟨(R u7 Z719 7),(R (R Z5400 u90 90) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1797,(R Z6978 u108 108),Z1797,Z1797⟩,(R u121 Z2548 121),Z3694⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4307 u90 90) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1009 84),(R Z5691 u124 124),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1963,Z7370,Z1963,Z1963⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u7 Z335 7),(R (R Z4856 u76 76) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1177,(R Z5847 u120 120),Z1177,Z1177⟩,⟨(R (R Z2157 u46 46) u58 58),Z7806,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z553,(R Z5048 u120 120),Z553,Z553⟩,⟨(R u1 Z1663 1),(R Z6859 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 (R u110 Z2393 110) 126),Z3545⟩,⟨⟨Z759,(R (R Z5461 u91 91) u120 120),Z759,Z759⟩,⟨Z1824,Z7046,Z1824,Z1824⟩,(R Z2610 u122 122),Z3750⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4610 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1051,(R Z5730 u124 124),Z1051,Z1051⟩,⟨(R u71 Z2010 71),Z7469,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 Z2869 127)⟩,⟨⟨(R u71 Z367 71),(R (R Z4887 u76 76) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1242 57),Z6720,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,(R Z7844 u108 108),Z2235,Z2235⟩,Z3373⟩,⟨⟨Z631,(R Z5283 u124 124),Z631,Z631⟩,⟨Z1724,Z6888,Z1724,Z1724⟩,(R u127 Z2439 127),Z3591⟩,⟨⟨(R u1 Z817 1),(R (R Z5500 u91 91) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1845,(R Z7114 u108 108),Z1845,Z1845⟩,Z2645,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z894 84),(R Z5557 u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1894,Z7195,Z1894,Z1894⟩,Z2669⟩,⟨⟨Z293,(R Z4744 u76 76),Z293,Z293⟩,⟨Z1108,(R Z5777 u124 124),Z1108,Z1108⟩,⟨Z2057,(R Z7614 u108 108),Z2057,Z2057⟩,(R u121 Z2957 121)⟩,⟨⟨Z453,(R Z4956 u91 91),Z453,Z453⟩,⟨(R (R Z1470 u30 30) u61 61),Z6755,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2257,Z3443⟩,⟨⟨(R u110 Z687 110),(R (R Z5370 u90 90) u120 120),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1764,Z6923,Z1764,Z1764⟩,Z2507,Z3656⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4014 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z997 84),Z5665,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1931,Z7275,Z1931,Z1931⟩,Z2735⟩,⟨⟨(R u71 Z319 71),(R (R Z4803 u76 76) u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R (R Z5814 u120 120) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2097 57),(R Z7727 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u64 Z3088 64)⟩,⟨⟨Z517,(R Z5019 u124 124),Z517,Z517⟩,⟨(R u96 Z1581 96),Z6795,(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2332,Z3501⟩,⟨⟨(R u7 Z725 7),(R (R Z5406 u90 90) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1808,Z7016,Z1808,Z1808⟩,Z2560,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4363 u91 91) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z5696 u124 124),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1977,Z7381,Z1977,Z1977⟩,(R Z2846 u63 63)⟩,⟨⟨(R u7 Z339 7),(R Z4862 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5855 u124 124),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u110 Z2180 110),(R Z7812 u108 108),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3321⟩,⟨⟨Z561,(R (R Z5054 u120 120) u124 124),Z561,Z561⟩,⟨(R u65 Z1689 65),Z6866,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2402,Z3550⟩,⟨⟨Z780,(R (R Z5471 u91 91) u124 124),Z780,Z780⟩,⟨Z1828,(R Z7064 u108 108),Z1828,Z1828⟩,Z2618,Z3763⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4643 u124 124),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1070 u69 69),(R Z5740 u120 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2018 71),(R Z7484 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2885⟩,⟨⟨Z386,(R (R Z4895 u76 76) u120 120),Z386,Z386⟩,⟨(R u121 Z1280 121),Z6732,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2239 u108 108),Z3385⟩,⟨⟨(R Z646 u69 69),(R Z5300 u120 120),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1740,Z6893,Z1740,Z1740⟩,(R u127 Z2444 127),Z3596⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5506 u91 91) u120 120) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1851,(R Z7141 u108 108),Z1851,Z1851⟩,Z2651,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,(R Z5569 u120 120),Z909,Z909⟩,⟨Z1903,Z7203,Z1903,Z1903⟩,Z2677⟩,⟨⟨(R Z297 u69 69),(R (R Z4749 u76 76) u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5784 u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2074,Z7636,Z2074,Z2074⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z464,(R (R Z4964 u91 91) u124 124),Z464,Z464⟩,⟨Z1490,(R Z6760 u108 108),Z1490,Z1490⟩,Z2261,Z3449⟩,⟨⟨(R u110 Z696 110),(R (R Z5379 u90 90) u120 120),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1773,Z6938,Z1773,Z1773⟩,(R u57 Z2521 57),Z3670⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4041 u76 76) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z5673,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7288 u108 108),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u71 Z327 71),(R (R Z4824 u76 76) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R Z5826 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),(R Z7778 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5033 u120 120),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u127 Z1594 127),Z6818,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u126 (R u110 Z2377 110) 126),Z3517⟩,⟨⟨(R u71 Z740 71),(R (R Z5413 u90 90) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1816,Z7020,Z1816,Z1816⟩,(R (R Z2582 u54 54) u58 58),Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4505 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1019 84),(R Z5702 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1987 7),Z7427,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2850 u63 63)⟩,⟨⟨(R u7 Z343 7),(R Z4869 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 Z1210 96),(R Z5864 u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2196,(R Z7823 u108 108),Z2196,Z2196⟩,Z3341⟩,⟨⟨Z599,(R (R Z5219 u91 91) u120 120),Z599,Z599⟩,⟨(R u65 Z1698 65),Z6875,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2425 u63 63),Z3566⟩,⟨⟨(R u96 Z794 96),(R (R Z5485 u91 91) u120 120),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1832,(R Z7078 u108 108),Z1832,Z1832⟩,Z2626,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4665 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1075 u69 69),(R Z5747 u120 120),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u71 Z2023 71),(R Z7508 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u64 Z2896 64)⟩,⟨⟨(R u65 Z415 65),(R Z4921 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6736,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2245,Z3412⟩,⟨⟨(R Z651 u69 69),(R (R Z5310 u120 120) u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1750,(R Z6897 u108 108),Z1750,Z1750⟩,Z2459,Z3611⟩,⟨⟨(R u65 Z851 65),Z5525,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1863,(R Z7148 u108 108),Z1863,Z1863⟩,Z2657,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30224 ok30224)
