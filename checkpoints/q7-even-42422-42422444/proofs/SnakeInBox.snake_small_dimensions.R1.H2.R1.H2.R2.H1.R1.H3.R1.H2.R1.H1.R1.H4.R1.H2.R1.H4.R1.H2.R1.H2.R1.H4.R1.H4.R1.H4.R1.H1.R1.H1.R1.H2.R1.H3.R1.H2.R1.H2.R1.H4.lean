import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s27305 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353654517824) (lf 90117) (lf 90117)) (node (lf 26941055131685) (lf 1117012562409111596) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995510293) (lf 9150593983432754987092) (lf 51132995510293) (lf 51132995510293)) (lf 893021)) (node (node (lf 1138699) (lf 9150404799263056248856) (lf 1138699) (lf 1138699)) (node (lf 101717107859607) (lf 8412697182392592056374) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 828747002958528520) (lf 1843297) (lf 1843297)) (lf 3457325)) (node (node (lf 14161207443) (lf 14227767360) (lf 14161207443) (lf 14161207443)) (node (lf 46734412161093) (lf 1117024657037197370) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642343) (lf 828753600833699860) (lf 66528037642343) (lf 66528037642343)) (lf 3514795)) (node (node (lf 6375596055) (lf 136355146301546) (lf 6375596055) (lf 6375596055)) (node (lf 42336231399437) (lf 1117009263874179144) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792527921200) (lf 8560081977201117233194) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 1105992))) (node (node (node (lf 1335431) (lf 1026932874555457612) (lf 1335431) (lf 1335431)) (node (lf 11879702699) (lf 100060390441014) (lf 11879702699) (lf 11879702699)) (node (lf 15101239449) (lf 8412724223781565628506) (lf 15101239449) (lf 15101239449)) (lf 3482023)) (node (node (lf 112159649513604) (lf 1080947480969412632) (lf 112159649513604) (lf 112159649513604)) (node (lf 136901614297241) (lf 112155286831162) (lf 136901614297241) (lf 136901614297241)) (node (lf 15369789635) (lf 7674728314962298044424) (lf 15369789635) (lf 15369789635)) (lf 3309887)) (node (node (lf 30238650343447) (lf 15435874376) (lf 30238650343447) (lf 30238650343447)) (node (lf 1026932878448541828) (lf 1008918473160097856) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136355549880548) (lf 8191291198819703324692) (lf 136355549880548) (lf 136355549880548)) (lf 3482023)) (node (node (lf 15033680024) (lf 1144014369366392876) (lf 15033680024) (lf 15033680024)) (node (lf 5436465223) (lf 1026943867054456904) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 891820490707484740) (lf 811091) (lf 811091)) (lf 15704612970))) (node (node (node (lf 2483200005) (lf 1117012563684425818) (lf 2483200005) (lf 2483200005)) (node (lf 131953275027600) (lf 1008906378532094006) (lf 131953275027600) (lf 131953275027600)) (node (lf 122610245066955) (lf 9371999957110039068772) (lf 122610245066955) (lf 122610245066955)) (lf 3293455)) (node (node (lf 1433735) (lf 15435874348) (lf 1433735) (lf 1433735)) (node (lf 69823350956087) (lf 139646433034298) (lf 69823350956087) (lf 69823350956087)) (node (lf 128108474425541) (lf 7010429357724455305228) (lf 128108474425541) (lf 128108474425541)) (lf 3490121)) (node (node (lf 13745439023113) (lf 128657088397396) (lf 13745439023113) (lf 13745439023113)) (node (lf 126457663250566) (lf 1008926169741606976) (lf 126457663250566) (lf 126457663250566)) (node (lf 7315742765) (lf 7453250302382673575962) (lf 7315742765) (lf 7315742765)) (lf 3187075)) (node (node (lf 12013887651) (lf 126450682822700) (lf 12013887651) (lf 12013887651)) (node (lf 53331750412361) (lf 1144050653250650184) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147495) (lf 8560226103384309628990) (lf 8121147495) (lf 8121147495)) (lf 119856096297004))) (node (node (node (lf 581639) (lf 10201137176) (lf 581639) (lf 581639)) (node (lf 1515669) (lf 7822338321638029361206) (lf 1515669) (lf 1515669)) (node (lf 1826911) (lf 855777395541000234) (lf 1826911) (lf 1826911)) (lf 3440925)) (node (node (lf 14026940557) (lf 131953610063926) (lf 14026940557) (lf 14026940557)) (node (lf 21475369008) (lf 1053962166686400570) (lf 21475369008) (lf 21475369008)) (node (lf 15638257891) (lf 7453250294686092181516) (lf 15638257891) (lf 15638257891)) (lf 3490133)) (node (node (lf 6107389979) (lf 139652607492186) (lf 6107389979) (lf 6107389979)) (node (lf 99739700883462732043010058) (lf 954875276826345544) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114685671) (lf 855785095276511268) (lf 17114685671) (lf 17114685671)) (lf 1105931)) (node (node (lf 127005875364007) (lf 1008918473160097836) (lf 127005875364007) (lf 127005875364007)) (node (lf 1080978823360118928) (lf 9371954907919625748556) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2039929) (lf 1008906381418037302)))) (node (node (node (node (lf 286731) (lf 112159514787912) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 1053967664244621356) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916741) (lf 9372026969911710318676) (lf 14295916741) (lf 14295916741)) (lf 1720444884832141374)) (node (node (lf 614411) (lf 1116976278525132824) (lf 614411) (lf 614411)) (node (lf 105015642742935) (lf 8486529194683838267446) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321425) (lf 855785093397463048) (lf 15101321425) (lf 15101321425)) (lf 3244337)) (node (node (lf 1220629) (lf 15301640256) (lf 1220629) (lf 1220629)) (node (lf 55531042086981) (lf 116553870278720) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454227529) (lf 7231916391796985692180) (lf 62129454227529) (lf 62129454227529)) (lf 3457381)) (node (node (lf 1564831) (lf 100059450884140) (lf 1564831) (lf 1564831)) (node (lf 100344827939109294114897932) (lf 125351037157448) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175145137) (lf 7453340383171314171946) (lf 16175145137) (lf 16175145137)) (lf 1106006))) (node (node (node (lf 1597579) (lf 116557292945492) (lf 1597579) (lf 1597579)) (node (lf 11745452199) (lf 981884780365168694) (lf 11745452199) (lf 11745452199)) (node (lf 15034122392) (lf 9150612001129799385178) (lf 15034122392) (lf 15034122392)) (lf 3211529)) (node (node (lf 647199) (lf 9150638986443679940632) (lf 647199) (lf 647199)) (node (lf 34638576050203) (lf 123151745286202) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007331) (lf 8191246156226359771144) (lf 15504007331) (lf 15504007331)) (lf 3440961)) (node (node (lf 84023517438318590189256710) (lf 17046683720) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1630279) (lf 1144026463994478656) (lf 1630279) (lf 1630279)) (node (lf 58830516477995) (lf 6494019608349008805910) (lf 58830516477995) (lf 58830516477995)) (lf 3424627)) (node (node (lf 1335331) (lf 116553870164012) (lf 1335331) (lf 1335331)) (node (lf 6375989319) (lf 1035953265466703944) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 936857586492899398) (lf 2023651) (lf 2023651)) (lf 16643981323))) (node (node (node (lf 11074084997) (lf 1080987065200279648) (lf 11074084997) (lf 11074084997)) (node (lf 3959873587) (lf 1116992771199598646) (lf 3959873587) (lf 3959873587)) (node (lf 122060489179290) (lf 9150666050922397696102) (lf 122060489179290) (lf 122060489179290)) (lf 3211543)) (node (node (lf 1695919) (lf 17046683692) (lf 1695919) (lf 1695919)) (node (lf 96114251522628260181950494) (lf 1026932871938015290) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 127558718603460) (lf 7674512144379207122956) (lf 127558718603460) (lf 127558718603460)) (lf 3342667)) (node (node (lf 12416393367) (lf 14630469718) (lf 12416393367) (lf 12416393367)) (node (lf 40136939708425) (lf 1026943867054456896) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693645) (lf 891813891624452122) (lf 7315693645) (lf 7315693645)) (lf 3416479)) (node (node (lf 1315075282931302404) (lf 139646432968748) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 62128917192777) (lf 8486457149184428113996) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800663) (lf 8191291225207982391364) (lf 8523800663) (lf 8523800663)) (lf 126453166161964))) (node (node (node (lf 1630343) (lf 119856968712216) (lf 1630343) (lf 1630343)) (node (lf 1499191) (lf 8486421108292781178934) (lf 1499191) (lf 1499191)) (node (lf 69825364451415) (lf 104465953628222) (lf 69825364451415) (lf 69825364451415)) (lf 3195173)) (node (node (lf 1450129) (lf 589882) (lf 1450129) (lf 1450129)) (node (lf 5033746499) (lf 1026943867054456890) (lf 5033746499) (lf 5033746499)) (node (lf 15638257831) (lf 8560081960708442816524) (lf 15638257831) (lf 15638257831)) (lf 3424599)) (node (node (lf 86871821664394) (lf 136354475212896) (lf 86871821664394) (lf 86871821664394)) (node (lf 120410282221763) (lf 1026932871938015304) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114685615) (lf 828755801064947750) (lf 17114685615) (lf 17114685615)) (lf 10201653272)) (node (node (lf 1035927981531652230) (lf 1117004865827602476) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5839167571) (lf 9371972922318135263308) (lf 5839167571) (lf 5839167571)) (lf 206716307144808) (lf 119856096297018)))) (node (node (node (node (lf 548899) (lf 123154362794056) (lf 548899) (lf 548899)) (node (lf 11068532859376786243596) (lf 1117019159478976556) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 117112082825364) (lf 1026943867054456918) (lf 117112082825364) (lf 117112082825364)) (lf 17114783935)) (node (node (lf 1663115) (lf 1143997876692058136) (lf 1663115) (lf 1663115)) (node (lf 7010591510958326464662) (lf 9371972910223507357750) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1859683) (lf 936849886690279432) (lf 1859683) (lf 1859683)) (lf 3424567)) (node (node (lf 10268876947) (lf 16643981376) (lf 10268876947) (lf 10268876947)) (node (lf 125907840311491) (lf 125351037042752) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835916005) (lf 936849887495585812) (lf 136904835916005) (lf 136904835916005)) (lf 3359083)) (node (node (lf 14966579355) (lf 954863182198259756) (lf 14966579355) (lf 14966579355)) (node (lf 114912724033677) (lf 139646433149000) (lf 114912724033677) (lf 114912724033677)) (node (lf 974965) (lf 936849889374634032) (lf 974965) (lf 974965)) (lf 15033491552))) (node (node (node (lf 7158066364012550996100) (lf 1080980468130512980) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433767) (lf 1080963973643714614) (lf 1433767) (lf 1433767)) (node (lf 136354475966616) (lf 9372063002007264231514) (lf 136354475966616) (lf 136354475966616)) (lf 3326217)) (node (node (lf 1187975) (lf 524332) (lf 1187975) (lf 1187975)) (node (lf 11585104751532957843482) (lf 112155286896698) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876069) (lf 8560289124092278980616) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 100615985504407) (lf 126457528238156) (lf 100615985504407) (lf 100615985504407)) (node (lf 98530627489893313900199942) (lf 1026937269984591936) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772442827) (lf 909828289865531414) (lf 15772442827) (lf 15772442827)) (lf 3252619)) (node (node (lf 87650737709102135901454371) (lf 131948912001068) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1712335) (lf 1144039658134208584) (lf 1712335) (lf 1712335)) (node (lf 1859763) (lf 1044946176573243466) (lf 1859763) (lf 1859763)) (lf 17046790270))) (node (node (node (lf 13221601413) (lf 1144040758250029158) (lf 13221601413) (lf 13221601413)) (node (lf 1466515) (lf 100061330079798) (lf 1466515) (lf 1466515)) (node (lf 6241869901) (lf 666609718516678668) (lf 6241869901) (lf 6241869901)) (lf 3326231)) (node (node (lf 3288473613) (lf 112162400469046) (lf 3288473613) (lf 3288473613)) (node (lf 139650796011694) (lf 1008922871206674490) (lf 139650796011694) (lf 139650796011694)) (node (lf 127558718357668) (lf 6272586616372495335436) (lf 127558718357668) (lf 127558718357668)) (lf 3178833)) (node (node (lf 1253525) (lf 15704342614) (lf 1253525) (lf 1253525)) (node (lf 57729796874309) (lf 1117018059967332416) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114734827) (lf 8560199061995336056858) (lf 17114734827) (lf 17114734827)) (lf 3539325)) (node (node (lf 125355399856260) (lf 119852807815212) (lf 125355399856260) (lf 125355399856260)) (node (lf 123709085573325) (lf 9371900864724097204300) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986667575) (lf 8560289158177139441734) (lf 7986667575) (lf 7986667575)) (lf 139646432804875))) (node (node (node (lf 79791760533807327459983364) (lf 131951596797976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 65425170161703) (lf 8265096208204882935862) (lf 65425170161703) (lf 65425170161703)) (node (lf 140202833862815) (lf 828739306377019400) (lf 140202833862815) (lf 140202833862815)) (lf 3260711)) (node (node (lf 1543675923) (lf 15301640250) (lf 1543675923) (lf 1543675923)) (node (lf 15235326147) (lf 1080989262411497530) (lf 15235326147) (lf 15235326147)) (node (lf 16577781959) (lf 936849886958714892) (lf 16577781959) (lf 16577781959)) (lf 3440987)) (node (node (lf 1812111373) (lf 131956697071716) (lf 1812111373) (lf 1812111373)) (node (lf 129207314768067) (lf 1117004865827602504) (lf 129207314768067) (lf 129207314768067)) (node (lf 1144046262452797614) (lf 891813892429758502) (lf 1144046262452797614) (lf 1144046262452797614)) (lf 1138732)) (node (node (lf 90067113590792198824411146) (lf 1117009263874179116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839151123) (lf 9150666036628746534988) (lf 5839151123) (lf 5839151123)) (lf 136905708339384) (lf 131950724382778)))) (node (node (node (node (lf 1204357) (lf 139647037456456) (lf 1204357) (lf 1204357)) (node (lf 4228259887) (lf 1117024657037197356) (lf 4228259887) (lf 4228259887)) (node (lf 12618104422856248672326) (lf 1080992560946430038) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3195139)) (node (node (lf 81000834017446539126980612) (lf 981868287690866712) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651826838) (lf 9150666024534118629430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6913024035) (lf 7305766411889671651336) (lf 6913024035) (lf 6913024035)) (lf 3473723)) (node (node (lf 117108257235077) (lf 704584) (lf 117108257235077) (lf 117108257235077)) (node (lf 125907840311429) (lf 136347495497792) (lf 125907840311429) (lf 125907840311429)) (node (lf 1117024664621465828) (lf 7674728321559367811092) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3285391)) (node (node (lf 15100797081) (lf 1035927976698888236) (lf 15100797081) (lf 15100797081)) (node (lf 112713499443340) (lf 1053962166686400584) (lf 112713499443340) (lf 112713499443340)) (node (lf 974931) (lf 891817192172601406) (lf 974931) (lf 974931)) (lf 15301959780))) (node (node (node (lf 4630585349) (lf 136348502523990) (lf 4630585349) (lf 4630585349)) (node (lf 11215908654132681342992) (lf 918834384642506806) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 50033349713947) (lf 9372063005305799114848) (lf 50033349713947) (lf 50033349713947)) (lf 3162383)) (node (node (lf 1302667) (lf 704556) (lf 1302667) (lf 1302667)) (node (lf 35738356244527) (lf 126450682888250) (lf 35738356244527) (lf 35738356244527)) (node (lf 59930430971973) (lf 6124985642184786214924) (lf 59930430971973) (lf 59930430971973)) (lf 3227975)) (node (node (lf 819738705199775878) (lf 119860995244116) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 98531217821735768159698950) (lf 119852807929920) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129207784521898) (lf 8560181045397803286550) (lf 129207784521898) (lf 129207784521898)) (lf 3449251)) (node (node (lf 15235063971) (lf 112155286831148) (lf 15235063971) (lf 15235063971)) (node (lf 14966972615) (lf 1144040757645852744) (lf 14966972615) (lf 14966972615)) (node (lf 958565) (lf 7674728344649111994430) (lf 958565) (lf 958565)) (lf 9328656428))) (node (node (node (lf 1105927) (lf 10200907800) (lf 1105927) (lf 1105927)) (node (lf 1466533) (lf 1053942375476953142) (lf 1466533) (lf 1466533)) (node (lf 794717) (lf 855760903269236748) (lf 794717) (lf 794717)) (lf 3277083)) (node (node (lf 5436219409) (lf 123157516910646) (lf 5436219409) (lf 5436219409)) (node (lf 1144019320927797406) (lf 139646433148986) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 65427854647335) (lf 6494019602851450667020) (lf 65427854647335) (lf 65427854647335)) (lf 3375445)) (node (node (lf 1253513) (lf 125358956118106) (lf 1253513) (lf 1253513)) (node (lf 12101532530700077006856) (lf 1144040757645852736) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16175128783) (lf 8560054952304818077732) (lf 16175128783) (lf 16175128783)) (lf 3441023)) (node (node (lf 10847144907794593103878) (lf 128649974579244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 132505178579089) (lf 8855419052257054507084) (lf 132505178579089) (lf 132505178579089)) (lf 17114783975) (lf 954863185621057590))) (node (node (node (lf 684626317392527492) (lf 1116976278525018136) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 101717107957927) (lf 1026920777310191670) (lf 101717107957927) (lf 101717107957927)) (node (lf 1144037465621479582) (lf 7674512142180183867400) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3195179)) (node (node (lf 12013707411) (lf 16643981370) (lf 12013707411) (lf 12013707411)) (node (lf 14161633475) (lf 1117019159478976570) (lf 14161633475) (lf 14161633475)) (node (lf 1908841) (lf 8191210129628363997196) (lf 1908841) (lf 1908841)) (lf 3375457)) (node (node (lf 2080595991) (lf 131956831289446) (lf 2080595991) (lf 2080595991)) (node (lf 8634058124478159274122) (lf 1026937269984591944) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1144042963649282222) (lf 1044936279760633894) (lf 1144042963649282222) (lf 1144042963649282222)) (lf 1138746)) (node (node (lf 1053937981793255562) (lf 131948912230444) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698569923) (lf 1117009263874195540) (lf 14698569923) (lf 14698569923)) (lf 1007675) (lf 112159514787904))))) (node (node (node (node (node (lf 155653) (lf 126452897726528) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 1026943867054456876) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308438262509879364) (lf 9150611997831264501844) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1711434936395595868)) (node (node (lf 106507) (lf 9371765728147973521432) (lf 106507) (lf 106507)) (node (lf 135802102669479) (lf 8855419040162426601526) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585320401457348688) (lf 828752500516749320) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522861)) (node (node (lf 12013756563) (lf 704576) (lf 12013756563) (lf 12013756563)) (node (lf 55530505183301) (lf 1144046255204073530) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243913) (lf 7231871355800711905300) (lf 62129454243913) (lf 62129454243913)) (lf 3375461)) (node (node (lf 6375858207) (lf 136355548954736) (lf 6375858207) (lf 6375858207)) (node (lf 44535388872717) (lf 1144030862041055304) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792259289136) (lf 936849888971980842) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 1138760))) (node (node (node (lf 1597575) (lf 1053954472319729740) (lf 1597575) (lf 1597575)) (node (lf 11879702695) (lf 918834384642457654) (lf 11879702695) (lf 11879702695)) (node (lf 16711852185) (lf 9150593986731289870426) (lf 16711852185) (lf 16711852185)) (lf 3514795)) (node (node (lf 253969) (lf 1143997876692123672) (lf 253969) (lf 253969)) (node (lf 16711622809) (lf 116553870213178) (lf 16711622809) (lf 16711622809)) (node (lf 15369789603) (lf 8191237149027105013768) (lf 15369789603) (lf 15369789603)) (lf 3350935)) (node (node (lf 47830836387863) (lf 15704342600) (lf 47830836387863) (lf 47830836387863)) (node (lf 1026937276495052932) (lf 1053954470104891456) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 8560226080294565445652) (lf 1925227) (lf 1925227)) (lf 3506545)) (node (node (lf 15033680016) (lf 4295442476) (lf 15033680016) (lf 15033680016)) (node (lf 6376005711) (lf 1035951066443415624) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 936856486981271620) (lf 811059) (lf 811059)) (lf 16107233392))) (node (node (node (lf 4630814725) (lf 1026943869671735392) (lf 4630814725) (lf 4630814725)) (node (lf 131953275027600) (lf 1026920777310011446) (lf 131953275027600) (lf 131953275027600)) (node (lf 122610245001371) (lf 9150666049822886068324) (lf 122610245001371) (lf 122610245001371)) (lf 3326223)) (node (node (lf 1695879) (lf 15704342572) (lf 1695879) (lf 1695879)) (node (lf 69823350956079) (lf 954875276826345530) (lf 69823350956079) (lf 69823350956079)) (node (lf 128108474425509) (lf 7231790286609372577804) (lf 128108474425509) (lf 128108474425509)) (lf 3162443)) (node (node (lf 153933305774088) (lf 131955623329876) (lf 153933305774088) (lf 153933305774088)) (node (lf 1035941177349128326) (lf 1026940568519524416) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584194661) (lf 828759098794573850) (lf 7584194661) (lf 7584194661)) (lf 3219847)) (node (node (lf 15235113123) (lf 128649974513708) (lf 15235113123) (lf 15235113123)) (node (lf 53331750395977) (lf 8043735291414593568844) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147479) (lf 7674737355146901635140) (lf 8121147479) (lf 8121147479)) (lf 123151745122315))) (node (node (node (lf 1122439) (lf 112160387203096) (lf 1122439) (lf 1122439)) (node (lf 12416491669) (lf 8043699250522946633782) (lf 12416491669) (lf 12416491669)) (node (lf 53332690034775) (lf 855780694075883568) (lf 53332690034775) (lf 53332690034775)) (lf 3490077)) (node (node (lf 1187977) (lf 136351656640566) (lf 1187977) (lf 1187977)) (node (lf 1597507) (lf 1080983764853276730) (lf 1597507) (lf 1597507)) (node (lf 128108608643239) (lf 8560054939110678544396) (lf 128108608643239) (lf 128108608643239)) (lf 3539285)) (node (node (lf 50031738740763) (lf 125359358771296) (lf 50031738740763) (lf 50031738740763)) (node (lf 99740291179273090748661770) (lf 112155958018120) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772475599) (lf 891813892295540772) (lf 15772475599) (lf 15772475599)) (lf 100064618266635)) (node (node (lf 819750800901554310) (lf 1026932871938015276) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1080987069898670224) (lf 8634103159368411021388) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1693419988264583272) (lf 1035927978913873974)))) (node (node (node (node (lf 548875) (lf 116557561364552) (lf 548875) (lf 548875)) (node (lf 11068532859376786292772) (lf 1080989262411497516) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916693) (lf 1026940568519524438) (lf 14295916693) (lf 14295916693)) (lf 14093884496544902398014)) (node (node (lf 1155211) (lf 1143997876692008984) (lf 1155211) (lf 1155211)) (node (lf 135802505322663) (lf 8634103147273783115830) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843423) (lf 882806691161735176) (lf 1843423) (lf 1843423)) (lf 3309873)) (node (node (lf 5704425491) (lf 15435874368) (lf 5704425491) (lf 5704425491)) (node (lf 55531042021381) (lf 5771952192) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500738633) (lf 855785094202769428) (lf 66527500738633) (lf 66527500738633)) (lf 3506533)) (node (node (lf 1826975) (lf 100059853537324) (lf 1826975) (lf 1826975)) (node (lf 114912724082885) (lf 126450683002952) (lf 114912724082885) (lf 114912724082885)) (node (lf 16174948529) (lf 855785096081817648) (lf 16174948529) (lf 16174948529)) (lf 1138774))) (node (node (node (lf 1335443) (lf 1008922874092453972) (lf 1335443) (lf 1335443)) (node (lf 12819226795) (lf 1008906378532044854) (lf 12819226795) (lf 12819226795)) (node (lf 136354475966616) (lf 9150621008329054142554) (lf 136354475966616) (lf 136354475966616)) (lf 3227913)) (node (node (lf 647215) (lf 9372062965723380514840) (lf 647215) (lf 647215)) (node (lf 32439015923739) (lf 125351036977210) (lf 32439015923739) (lf 32439015923739)) (node (lf 15772442819) (lf 8560181037701221892104) (lf 15772442819) (lf 15772442819)) (lf 3473729)) (node (node (lf 84023517546408279848181766) (lf 116561923440716) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 56630151028807) (lf 116554004594752) (lf 56630151028807) (lf 56630151028807)) (node (lf 13355992207901063921738) (lf 855785094336987158) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 3473779)) (node (node (lf 2617548835) (lf 119852807700524) (lf 2617548835) (lf 2617548835)) (node (lf 14027448523) (lf 1053967664244621384) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 999907981276201030) (lf 2023635) (lf 2023635)) (lf 16644137080))) (node (node (node (lf 13221568645) (lf 1053967666459263076) (lf 13221568645) (lf 13221568645)) (node (lf 3691405347) (lf 1144014369366474806) (lf 3691405347) (lf 3691405347)) (node (lf 120410617757850) (lf 9150666053121420951658) (lf 120410617757850) (lf 120410617757850)) (lf 3227927)) (node (node (lf 7600842271574581133446) (lf 12214288438) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 140200551833775) (lf 1117004865827602490) (lf 140200551833775) (lf 140200551833775)) (node (lf 127558718603428) (lf 8191020978444014092300) (lf 127558718603428) (lf 127558718603428)) (lf 3391821)) (node (node (lf 1253527) (lf 15033172054) (lf 1253527) (lf 1253527)) (node (lf 57729796874311) (lf 1144037459110920256) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693613) (lf 936849887898239002) (lf 7315693613) (lf 7315693613)) (lf 3441021)) (node (node (lf 10773348923200854310916) (lf 112155286896684) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 101553310987325458780586000) (lf 8634031101774372962380) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800631) (lf 8560226106682844512324) (lf 8523800631) (lf 8523800631)) (lf 128652189450284))) (node (node (node (lf 1122313) (lf 125354526933016) (lf 1122313) (lf 1122313)) (node (lf 34638307680295) (lf 9150503894947532996662) (lf 34638307680295) (lf 34638307680295)) (node (lf 123710025195727) (lf 122058139672670) (lf 123710025195727) (lf 123710025195727)) (lf 3162407)) (node (node (lf 1712273) (lf 13690830906) (lf 1712273) (lf 1712273)) (node (lf 13356277955) (lf 1117015860944044090) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 855785093665898508) (lf 128108608413863) (lf 128108608413863)) (lf 3490135)) (node (node (lf 119857371897994) (lf 139653010145376) (lf 119857371897994) (lf 119857371897994)) (node (lf 129206375243971) (lf 1035940071326974024) (lf 129206375243971) (lf 129206375243971)) (node (lf 17114652879) (lf 828759099599880230) (lf 17114652879) (lf 17114652879)) (lf 83565836697611)) (node (node (lf 8486322024707295297670) (lf 1144026463994478636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107603027) (lf 8855491109851092566092) (lf 6107603027) (lf 6107603027)) (lf 16712130793) (lf 123154631229498)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154631229512) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 1080992560946429996) (lf 1433647) (lf 1433647)) (node (lf 52232641470535) (lf 1117015860944044118) (lf 52232641470535) (lf 52232641470535)) (lf 17114587327)) (node (node (lf 1155085) (lf 918817891968155672) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925158) (lf 8855473083357955145782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913040483) (lf 999900281473581064) (lf 6913040483) (lf 6913040483)) (lf 3359035)) (node (node (lf 117108257235091) (lf 17046683712) (lf 117108257235091) (lf 117108257235091)) (node (lf 125908377182403) (lf 126450682888256) (lf 125908377182403) (lf 125908377182403)) (node (lf 136905372803303) (lf 1044936278552674324) (lf 136905372803303) (lf 136905372803303)) (lf 3391851)) (node (node (lf 12819095703) (lf 981884780365135916) (lf 12819095703) (lf 12819095703)) (node (lf 114362968260804) (lf 1008926169741606984) (lf 114362968260804) (lf 114362968260804)) (node (lf 958563) (lf 1044936280431722544) (lf 958563) (lf 958563)) (lf 15033171979))) (node (node (node (lf 872488965) (lf 119855827861590) (lf 872488965) (lf 872488965)) (node (lf 1564847) (lf 1116992771199549494) (lf 1564847) (lf 1564847)) (node (lf 1794139) (lf 8855464099248444571744) (lf 1794139) (lf 1794139)) (lf 3178765)) (node (node (lf 1302673) (lf 589868) (lf 1302673) (lf 1302673)) (node (lf 11585104749883086422042) (lf 116553870278714) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 59930430972003) (lf 5534689831825006821388) (lf 59930430972003) (lf 59930430972003)) (lf 3195205)) (node (node (lf 100615985488019) (lf 131955086458956) (lf 100615985488019) (lf 100615985488019)) (node (lf 98531217785703672605851654) (lf 1053958868151468096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442795) (lf 936849887629803542) (lf 15772442795) (lf 15772442795)) (lf 3375481)) (node (node (lf 11208532131) (lf 136347495383084) (lf 11208532131) (lf 11208532131)) (node (lf 13893198023) (lf 1053968763756265544) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 999913478834339920) (lf 1728691) (lf 1728691)) (lf 3892674567))) (node (node (node (lf 11074183301) (lf 1080992562758418538) (lf 11074183301) (lf 11074183301)) (node (lf 12282388643) (lf 981884780365283382) (lf 12282388643) (lf 12282388643)) (node (lf 761947) (lf 666609718919331852) (lf 761947) (lf 761947)) (lf 3490073)) (node (node (lf 5435957261) (lf 116560447045686) (lf 5435957261) (lf 5435957261)) (node (lf 139650796011678) (lf 1117009263874179130) (lf 139650796011678) (lf 139650796011678)) (node (lf 1892455) (lf 7010501415318493364236) (lf 1892455) (lf 1892455)) (lf 3211601)) (node (node (lf 10268876937) (lf 16107044950) (lf 10268876937) (lf 10268876937)) (node (lf 44535120437257) (lf 1144039658134208576) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175161551) (lf 828753601907441700) (lf 16175161551) (lf 16175161551)) (lf 3359103)) (node (node (lf 1368103) (lf 123151745351724) (lf 1368103) (lf 1368103)) (node (lf 132506252353743) (lf 1117004865827684428) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114800375) (lf 8560289163674697580624) (lf 17114800375) (lf 17114800375)) (lf 139647305891884))) (node (node (node (lf 9740205138888510980100) (lf 136349643374616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11437512784544503578662) (lf 8486457137089800208438) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202699612319) (lf 828743704423596040) (lf 140202699612319) (lf 140202699612319)) (lf 3309863)) (node (node (lf 1812127763) (lf 15435874362) (lf 1812127763) (lf 1812127763)) (node (lf 13624729795) (lf 1117018059967332410) (lf 13624729795) (lf 13624729795)) (node (lf 16577781927) (lf 1044936278015803404) (lf 16577781927) (lf 16577781927)) (lf 3473755)) (node (node (lf 156136825372692) (lf 136354743648356) (lf 156136825372692) (lf 156136825372692)) (node (lf 8043708269824413548682) (lf 116554004594760) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080992568866095278) (lf 909828290939273254) (lf 1080992568866095278) (lf 1080992568866095278)) (lf 12214255627)) (node (node (lf 90068884478223274941366282) (lf 119852807929900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 9372026965513663807564) (lf 14698586323) (lf 14698586323)) (lf 1040507) (lf 136348770959418)))) (node (node (node (node (lf 1335429) (lf 954875280517398604) (lf 1335429) (lf 1335429)) (node (lf 3154468903) (lf 1144046255204073516) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672278) (lf 1117024657037197398) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3252619)) (node (node (lf 79174300680324) (lf 1026904284635660312) (lf 79174300680324) (lf 79174300680324)) (node (lf 9076653868811560468630) (lf 9372026953419035902006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181459523) (lf 7674701293364533772296) (lf 7181459523) (lf 7181459523)) (lf 3506491)) (node (node (lf 14295441557) (lf 14630469704) (lf 14295441557) (lf 14295441557)) (node (lf 125908377182341) (lf 139646433034304) (lf 125908377182341) (lf 125908377182341)) (node (lf 131957033582820) (lf 7674737328758622568468) (lf 131957033582820) (lf 131957033582820)) (lf 3408241)) (node (node (lf 15100747921) (lf 1053942375476805676) (lf 15100747921) (lf 15100747921)) (node (lf 114362968211596) (lf 1080983764853276744) (lf 114362968211596) (lf 114362968211596)) (node (lf 974899) (lf 936853188446388286) (lf 974899) (lf 974899)) (lf 15436144742))) (node (node (node (lf 1409392645) (lf 139647037456470) (lf 1409392645) (lf 1409392645)) (node (lf 11216124826914795126800) (lf 954863182198341686) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 104576584825608357357961290) (lf 9150621013826612281444) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211535)) (node (node (lf 1433739) (lf 14630469676) (lf 1433739) (lf 1433739)) (node (lf 69823350956091) (lf 128649974579258) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731139018789) (lf 6272559594774731063308) (lf 57731139018789) (lf 57731139018789)) (lf 3260743)) (node (node (lf 819742003801809030) (lf 123159530176596) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 113263053914246) (lf 123151745466432) (lf 113263053914246) (lf 113263053914246)) (node (lf 7584194667) (lf 828753601236353050) (lf 7584194667) (lf 7584194667)) (lf 3473785)) (node (node (lf 11476983971) (lf 116553870213164) (lf 11476983971) (lf 11476983971)) (node (lf 1695943) (lf 1080992560946430024) (lf 1695943) (lf 1695943)) (node (lf 958549) (lf 8560172060188781084734) (lf 958549) (lf 958549)) (lf 9328721964))) (node (node (node (lf 73735) (lf 100065759117336) (lf 73735) (lf 73735)) (node (lf 1466517) (lf 1080963973643829302) (lf 1466517) (lf 1466517)) (node (lf 6241820749) (lf 792723702222815268) (lf 6241820749) (lf 6241820749)) (lf 3293467)) (node (node (lf 9731940489) (lf 125356540198966) (lf 9731940489) (lf 9731940489)) (node (lf 175926223028272) (lf 1008926169741606970) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400238713586335814) (lf 828755799320117260) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3391829)) (node (node (lf 1515673) (lf 126458467762266) (lf 1515673) (lf 1515673)) (node (lf 1663051) (lf 1117021358502264896) (lf 1663051) (lf 1663051)) (node (lf 16175128751) (lf 828759099465662500) (lf 16175128751) (lf 16175128751)) (lf 3473791)) (node (node (lf 10847144912192639614982) (lf 131948912115756) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 132506252353681) (lf 9150566957436944203852) (lf 132506252353681) (lf 132506252353681)) (lf 17114783927) (lf 100064618528822))) (node (node (node (lf 79174032212100) (lf 819738698957897752) (lf 79174032212100) (lf 79174032212100)) (node (lf 101717107957911) (lf 1035927976699150390) (lf 101717107957911) (lf 101717107957911)) (node (lf 9371954918371161129118) (lf 8191020976244990836744) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3244331)) (node (node (lf 14161191059) (lf 17046683706) (lf 14161191059) (lf 14161191059)) (node (lf 15235375299) (lf 1144040757645852730) (lf 15235375299) (lf 15235375299)) (node (lf 62129454243941) (lf 828744804740546580) (lf 62129454243941) (lf 62129454243941)) (lf 3408225)) (node (node (lf 4228112411) (lf 136354877866086) (lf 4228112411) (lf 4228112411)) (node (lf 1679437) (lf 1035944469373550664) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 828759099868315690) (lf 1974385) (lf 1974385)) (lf 524295)) (node (node (lf 128654538793098) (lf 136347495612460) (lf 128654538793098) (lf 128654538793098)) (node (lf 14698569875) (lf 8265123246295321624660) (lf 14698569875) (lf 14698569875)) (lf 1007725) (lf 116557561364544))))) (node (node (node (node (node (lf 286725) (lf 131950724382784) (lf 286725) (lf 286725)) (node (lf 59926672416811) (lf 1117015860944044076) (lf 59926672416811) (lf 59926672416811)) (node (lf 12544308438262509879316) (lf 9150639019429028773972) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2089087)) (node (node (lf 221195) (lf 83567179153432) (lf 221195) (lf 221195)) (node (lf 135802102669463) (lf 9371927874227233570870) (lf 135802102669463) (lf 135802102669463)) (node (lf 193520556818524) (lf 828753600028393480) (lf 193520556818524) (lf 193520556818524)) (lf 3178801)) (node (node (lf 14161240211) (lf 14630469696) (lf 14161240211) (lf 14161240211)) (node (lf 55531042054213) (lf 1144050653250650170) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755017) (lf 828759098391920660) (lf 66527500755017) (lf 66527500755017)) (lf 3391845)) (node (node (lf 1302683) (lf 139654083887216) (lf 1302683) (lf 1302683)) (node (lf 100344827939109294114947140) (lf 119852807929928) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577312604388730732592) (lf 1044936280029069354) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 14228185172))) (node (node (node (lf 1204363) (lf 1080976070084001868) (lf 1204363) (lf 1204363)) (node (lf 12819243183) (lf 954863182198292534) (lf 12819243183) (lf 12819243183)) (node (lf 16711950489) (lf 9371954915616207143002) (lf 16711950489) (lf 16711950489)) (lf 3383707)) (node (node (lf 647185) (lf 9150503878454858579992) (lf 647185) (lf 647185)) (node (lf 136351858475160) (lf 5771886650) (lf 136351858475160) (lf 136351858475160)) (node (lf 15772475619) (lf 8560172030501967134728) (lf 15772475619) (lf 15772475619)) (lf 3375425)) (node (node (lf 47832447000599) (lf 16107044936) (lf 47832447000599) (lf 47832447000599)) (node (lf 8412670172895966150788) (lf 1080976068271767616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930565173291) (lf 828747003898052630) (lf 59930565173291) (lf 59930565173291)) (lf 3359091)) (node (node (lf 123155906756752) (lf 4832313388) (lf 123155906756752) (lf 123155906756752)) (node (lf 5302214727) (lf 1080987063388209224) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 1044942878038360132) (lf 679987) (lf 679987)) (lf 16107266160))) (node (node (node (lf 9463472261) (lf 1035951068926492768) (lf 9463472261) (lf 9463472261)) (node (lf 16107577488) (lf 1035927976698970166) (lf 16107577488) (lf 16107577488)) (node (lf 122060489244874) (lf 9372063007504822370404) (lf 122060489244874) (lf 122060489244874)) (lf 3178773)) (node (node (lf 1433759) (lf 16107044908) (lf 1433759) (lf 1433759)) (node (lf 34638576148511) (lf 981896874993221690) (lf 34638576148511) (lf 34638576148511)) (node (lf 125909316706469) (lf 7305577262904345001996) (lf 125909316706469) (lf 125909316706469)) (lf 3195211)) (node (node (lf 10268893333) (lf 136353669906516) (lf 10268893333) (lf 10268893333)) (node (lf 44535120453701) (lf 1117012562409111616) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584194637) (lf 7010555466210603302938) (lf 7584194637) (lf 7584194637)) (lf 3375485)) (node (node (lf 8338730055520019054755) (lf 131948912050220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62127843418185) (lf 8265096220299510841420) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147447) (lf 8191246189211708604484) (lf 8121147447) (lf 8121147447)) (lf 123154631229484))) (node (node (node (lf 1237127) (lf 116558433779736) (lf 1237127) (lf 1237127)) (node (lf 1351829) (lf 8265060179407863906358) (lf 1351829) (lf 1351829)) (node (lf 69825498701915) (lf 936845487368699952) (lf 69825498701915) (lf 69825498701915)) (lf 3522845)) (node (node (lf 11879456905) (lf 139650191573046) (lf 11879456905) (lf 11879456905)) (node (lf 4765294659) (lf 1117012562409111610) (lf 4765294659) (lf 4765294659)) (node (lf 16577798375) (lf 828759097855049740) (lf 16577798375) (lf 16577798375)) (lf 3359063)) (node (node (lf 85232590957989897410068490) (lf 126458870415456) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 99740291233317385788735498) (lf 981896874993221704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772475567) (lf 936849888569327652) (lf 15772475567) (lf 15772475567)) (lf 112159246352395)) (node (node (lf 1035923583015338118) (lf 1053954470104891436) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1080987069898653840) (lf 8855464088253328293964) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1693419988264583272) (lf 1080963975456096310)))) (node (node (node (node (lf 286739) (lf 9060401224) (lf 286739) (lf 286739)) (node (lf 11068532859376786292748) (lf 1117018059967332396) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 117112149942421) (lf 1080983764853276758) (lf 117112149942421) (lf 117112149942421)) (lf 1720444884831944766)) (node (node (lf 1269899) (lf 83567716073496) (lf 1269899) (lf 1269899)) (node (lf 135802505322647) (lf 8855464076158700388406) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101321425) (lf 891813890416492552) (lf 15101321425) (lf 15101321425)) (lf 3359031)) (node (node (lf 5704458261) (lf 15704342592) (lf 5704458261) (lf 5704458261)) (node (lf 97926681079912863791333380) (lf 119852807815232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 882806691967041556) (lf 66528037642313) (lf 66528037642313)) (lf 3539301)) (node (node (lf 10671579287) (lf 100060390408236) (lf 10671579287) (lf 10671579287)) (node (lf 114912724082829) (lf 131948912230472) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789224625) (lf 882806693846089776) (lf 132506789224625) (lf 132506789224625)) (lf 14630838362))) (node (node (node (lf 1597587) (lf 1026937272601968724) (lf 1597587) (lf 1597587)) (node (lf 1433771) (lf 1026920777309962294) (lf 1433771) (lf 1433771)) (node (lf 16644735128) (lf 9150666044325327929434) (lf 16644735128) (lf 16644735128)) (lf 3260681)) (node (node (lf 81605370723245044590002182) (lf 12214255660) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11585104751532957909034) (lf 126450682822714) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15772442787) (lf 8191291192222633558024) (lf 15772442787) (lf 15772442787)) (lf 3506497)) (node (node (lf 84023517546408279781031942) (lf 123158993305676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 56630687899719) (lf 981901273039798336) (lf 56630687899719) (lf 56630687899719)) (node (lf 13355992207901063921706) (lf 882806692101259286) (lf 13355992207901063921706) (lf 13355992207901063921706)) (lf 3506547)) (node (node (lf 2885984291) (lf 123151745237036) (lf 2885984291) (lf 2885984291)) (node (lf 14027448519) (lf 1080989262411497544) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 1044943977549987910) (lf 2023603) (lf 2023603)) (lf 17046683655))) (node (node (node (lf 10000375941) (lf 1080989264223535204) (lf 10000375941) (lf 10000375941)) (node (lf 1499315) (lf 918834384642572342) (lf 1499315) (lf 1499315)) (node (lf 6510321755) (lf 9372063010803357253738) (lf 6510321755) (lf 6510321755)) (lf 3277079)) (node (node (lf 1187857) (lf 12214337590) (lf 1187857) (lf 1187857)) (node (lf 140200551833759) (lf 1144026463994478650) (lf 140200551833759) (lf 140200551833759)) (node (lf 1044961022799544484) (lf 8559955859918876213260) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3457357)) (node (node (lf 10268893321) (lf 15301640278) (lf 10268893321) (lf 10268893321)) (node (lf 44535120453641) (lf 1053967664244621376) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315497005) (lf 1044936278955327514) (lf 7315497005) (lf 7315497005)) (lf 3473789)) (node (node (lf 15369281699) (lf 116553870278700) (lf 15369281699) (lf 15369281699)) (node (lf 101553901283135817486237712) (lf 8855392030659290234956) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986798679) (lf 8191291226307494019142) (lf 7986798679) (lf 7986798679)) (lf 131950724382764))) (node (node (node (lf 40133852209157) (lf 126454038577176) (lf 40133852209157) (lf 40133852209157)) (node (lf 30239992635415) (lf 9371864823832450269238) (lf 30239992635415) (lf 30239992635415)) (node (lf 140202833862875) (lf 127555697860712) (lf 140202833862875) (lf 140202833862875)) (lf 3211559)) (node (node (lf 14027202705) (lf 14227767354) (lf 14027202705) (lf 14027202705)) (node (lf 13624713411) (lf 1144037459110920250) (lf 13624713411) (lf 13624713411)) (node (lf 15504007367) (lf 882806691430170636) (lf 15504007367) (lf 15504007367)) (lf 3359067)) (node (node (lf 119857170497674) (lf 126459138850916) (lf 119857170497674) (lf 119857170497674)) (node (lf 129207314784459) (lf 1053954470104891464) (lf 129207314784459) (lf 129207314784459)) (node (lf 17114652847) (lf 855785095410728998) (lf 17114652847) (lf 17114652847)) (lf 83571943997464)) (node (node (lf 1400875) (lf 981901273039798316) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 9150639015030982262860) (lf 6107619411) (lf 6107619411)) (lf 16712130745) (lf 125353654517818)))) (node (node (node (node (lf 1106053) (lf 126452897726536) (lf 1106053) (lf 1106053)) (node (lf 3288719403) (lf 1117021358502264876) (lf 3288719403) (lf 3288719403)) (node (lf 65427317907527) (lf 1144039658134208598) (lf 65427317907527) (lf 65427317907527)) (lf 140204243140798)) (node (node (lf 42334217707533) (lf 954846689523990552) (lf 42334217707533) (lf 42334217707533)) (node (lf 9076653869361651925142) (lf 9150620988537844842550) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181475939) (lf 1044936277747367944) (lf 7181475939) (lf 7181475939)) (lf 3391803)) (node (node (lf 14295408787) (lf 13690830920) (lf 14295408787) (lf 14295408787)) (node (lf 125908377247941) (lf 128649974579264) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803301) (lf 8191210134026410508308) (lf 136905372803301) (lf 136905372803301)) (lf 3441003)) (node (node (lf 14966579351) (lf 1008906378532012076) (lf 14966579351) (lf 14966579351)) (node (lf 936861435992506508) (lf 1026940568519524424) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007735) (lf 7231979457584931782704) (lf 1007735) (lf 1007735)) (lf 15301927012))) (node (node (node (lf 1409359877) (lf 123154362794070) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 1144014369366425654) (lf 1450033) (lf 1450033)) (node (lf 51133398212635) (lf 9150612004428334268512) (lf 51133398212635) (lf 51133398212635)) (lf 3195149)) (node (node (lf 1433745) (lf 13690830892) (lf 1433745) (lf 1433745)) (node (lf 1564735) (lf 119852807815226) (lf 1564735) (lf 1564735)) (node (lf 57731139264581) (lf 5682263784414951669772) (lf 57731139264581) (lf 57731139264581)) (lf 3227973)) (node (node (lf 6715326495144419672198) (lf 136353133035596) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 98531217821732469624815622) (lf 1117009263874179136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772246187) (lf 1044936278686892054) (lf 15772246187) (lf 15772246187)) (lf 3408249)) (node (node (lf 11476967587) (lf 139646432919596) (lf 11476967587) (lf 11476967587)) (node (lf 14966972619) (lf 1080990361923141704) (lf 14966972619) (lf 14966972619)) (node (lf 135255098540210) (lf 1044949475108126800) (lf 135255098540210) (lf 135255098540210)) (lf 3892674571))) (node (node (node (lf 13221666949) (lf 1117021359777448042) (lf 13221666949) (lf 13221666949)) (node (lf 12282388627) (lf 1026920777310076982) (lf 12282388627) (lf 12282388627)) (node (lf 6510321749) (lf 792710508083281932) (lf 6510321749) (lf 6510321749)) (lf 3195163)) (node (node (lf 3288473609) (lf 12214517814) (lf 3288473609) (lf 3288473609)) (node (lf 139650795946142) (lf 1144030862041055290) (lf 139650795946142) (lf 139650795946142)) (node (lf 57731273252903) (lf 8560027917512914272268) (lf 57731273252903) (lf 57731273252903)) (lf 3244369)) (node (node (lf 12416393365) (lf 16643981398) (lf 12416393365) (lf 12416393365)) (node (lf 57729259970569) (lf 1053968763756265536) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175161519) (lf 828755800930730020) (lf 16175161519) (lf 16175161519)) (lf 3383707)) (node (node (lf 56628540137507) (lf 125351037042732) (lf 56628540137507) (lf 56628540137507)) (node (lf 132506252353741) (lf 8265123241897275113548) (lf 132506252353741) (lf 132506252353741)) (lf 16712130791) (lf 100064618414134))) (node (node (node (lf 9740205143286557491204) (lf 139648178307096) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11437512784544503578646) (lf 9150539923744552026166) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1144037465621479630) (lf 7231790284410349322248) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3326247)) (node (node (lf 10134659219) (lf 15704342586) (lf 10134659219) (lf 10134659219)) (node (lf 14161600707) (lf 1144039658134208570) (lf 14161600707) (lf 14161600707)) (node (lf 15503777959) (lf 7231979437793722482700) (lf 15503777959) (lf 15503777959)) (lf 3490139)) (node (node (lf 156136825372684) (lf 139653278580836) (lf 156136825372684) (lf 156136825372684)) (node (lf 8634004080183119200394) (lf 981901273039798344) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1144046262452601006) (lf 936849888703545382) (lf 1144046262452601006) (lf 1144046262452601006)) (lf 12214951990)) (node (node (lf 90068884532267569981440010) (lf 123151745466412) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916739) (lf 9372062994310682837068) (lf 14295916739) (lf 14295916739)) (lf 1007723) (lf 139647305891898)))) (node (node (node (node (lf 1597573) (lf 981896878281670732) (lf 1597573) (lf 1597573)) (node (lf 4228243499) (lf 1144050653250650156) (lf 4228243499) (lf 4228243499)) (node (lf 12618104419007622332438) (lf 1144046255204073558) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3318163)) (node (node (lf 918813498284261508) (lf 1035911484024619032) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416639129) (lf 9372062982216054931510) (lf 12416639129) (lf 12416639129)) (node (lf 15504023779) (lf 8560145008904202862600) (lf 15504023779) (lf 15504023779)) (lf 3522875)) (node (node (lf 14295408773) (lf 15033172040) (lf 14295408773) (lf 14295408773)) (node (lf 1026937276964839618) (lf 954875276826345536) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136355080093924) (lf 8191246162823429537812) (lf 136355080093924) (lf 136355080093924)) (lf 3441009)) (node (node (lf 10604445840) (lf 1080963973643681836) (lf 10604445840) (lf 10604445840)) (node (lf 1695823) (lf 1117012562409111624) (lf 1695823) (lf 1695823)) (node (lf 1007715) (lf 999903583229689918) (lf 1007715) (lf 1007715)) (lf 15435874315))) (node (node (node (lf 2483134469) (lf 1026940571136852058) (lf 2483134469) (lf 2483134469)) (node (lf 11879694480) (lf 100061330014262) (lf 11879694480) (lf 11879694480)) (node (lf 104576584825608357357961242) (lf 8855491123045232099428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244303)) (node (node (lf 1695883) (lf 15033172012) (lf 1695883) (lf 1695883)) (node (lf 35738356211759) (lf 131948912115770) (lf 35738356211759) (lf 35738356211759)) (node (lf 107598678076773038304280644) (lf 6493920523659648335884) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293511)) (node (node (lf 819742003734659206) (lf 125358553464916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1035941177349128326) (lf 136347495612480) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742821) (lf 6494019610548032061466) (lf 7315742821) (lf 7315742821)) (lf 3506553)) (node (node (lf 12013854883) (lf 5771886636) (lf 12013854883) (lf 12013854883)) (node (lf 1827023) (lf 1117021358502264904) (lf 1827023) (lf 1827023)) (node (lf 2023543) (lf 7674737351848366751806) (lf 2023543) (lf 2023543)) (lf 116553870049291))) (node (node (node (lf 188423) (lf 10201022488) (lf 188423) (lf 188423)) (node (lf 12013838485) (lf 1116992771199664182) (lf 12013838485) (lf 12013838485)) (node (lf 761941) (lf 101166210834470) (lf 761941) (lf 761941)) (lf 3375389)) (node (node (lf 1187981) (lf 126456051843126) (lf 1187981) (lf 1187981)) (node (lf 21475369022) (lf 1026940568519524410) (lf 21475369022) (lf 21475369022)) (node (lf 13208400238713586335782) (lf 7010528436916257636364) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3424597)) (node (node (lf 12416393353) (lf 131956025983066) (lf 12416393353) (lf 12416393353)) (node (lf 58829174317131) (lf 1117024657037197376) (lf 58829174317131) (lf 58829174317131)) (node (lf 17114734799) (lf 7010555471708161441828) (lf 17114734799) (lf 17114734799)) (lf 3506559)) (node (node (lf 10847144912193109417990) (lf 136347495497772) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1080987069898670284) (lf 8412724216084984234060) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16577781943) (lf 981884783653765174))) (node (node (node (lf 83572078723204) (lf 819738699360550936) (lf 83572078723204) (lf 83572078723204)) (node (lf 105015777091751) (lf 1116992771199778870) (lf 105015777091751) (lf 105015777091751)) (node (lf 1144037465621381278) (lf 8559955857719852957704) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3309867)) (node (node (lf 10403111059) (lf 589888) (lf 10403111059) (lf 10403111059)) (node (lf 1613893) (lf 1117021358502264890) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 7231799298206673846292) (lf 66527500755045) (lf 66527500755045)) (lf 3440993)) (node (node (lf 6375596059) (lf 139653412798566) (lf 6375596059) (lf 6375596059)) (node (lf 44535388921925) (lf 1053958868151468104) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454063665) (lf 7010555475006696325162) (lf 62129454063665) (lf 62129454063665)) (lf 524299)) (node (node (lf 128654337392778) (lf 1026940568519524396) (lf 128654337392778) (lf 128654337392778)) (node (lf 981901281160872082) (lf 8855419056655101018196) (lf 981901281160872082) (lf 981901281160872082)) (lf 1007709) (lf 119856096297024))))) (node (node (node (node (node (lf 548869) (lf 139647305891904) (lf 548869) (lf 548869)) (node (lf 24741897609229) (lf 1144037459110920236) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308438262509764628) (lf 9150666041026793046100) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 1720444884832141406)) (node (node (lf 352267) (lf 83567716024344) (lf 352267) (lf 352267)) (node (lf 100617327796375) (lf 9371954895824997842998) (lf 100617327796375) (lf 100617327796375)) (node (lf 193520556802128) (lf 828759097586614280) (lf 193520556802128) (lf 193520556802128)) (lf 3211569)) (node (node (lf 7748434236364146507923) (lf 15033172032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 46734143692805) (lf 112155286896704) (lf 46734143692805) (lf 46734143692805)) (node (lf 66528037642341) (lf 7010555462912068419604) (lf 66528037642341) (lf 66528037642341)) (lf 3424613)) (node (node (lf 1302679) (lf 139654620758136) (lf 1302679) (lf 1302679)) (node (lf 100344827939107644646129676) (lf 123151745466440) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175145169) (lf 7231979454286396899370) (lf 16175145169) (lf 16175145169)) (lf 14227767307))) (node (node (node (lf 1335435) (lf 1117004867103031372) (lf 1335435) (lf 1335435)) (node (lf 1450159) (lf 100061329965110) (lf 1450159) (lf 1450159)) (node (lf 16644833492) (lf 8855464095949909688410) (lf 16644833492) (lf 16644833492)) (lf 3178761)) (node (node (lf 253963) (lf 9150539907251877609496) (lf 253963) (lf 253963)) (node (lf 34638576115755) (lf 119852807749690) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504007363) (lf 7674737322161552801800) (lf 15504007363) (lf 15504007363)) (lf 3408193)) (node (node (lf 84022336846697872777953286) (lf 16643981384) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1026937276964839556) (lf 1117004865827602496) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 59930564976683) (lf 828753600967917590) (lf 59930564976683) (lf 59930564976683)) (lf 3391859)) (node (node (lf 15033630864) (lf 112155286781996) (lf 15033630864) (lf 15033630864)) (node (lf 6375989323) (lf 1117015860944044104) (lf 6375989323) (lf 6375989323)) (node (lf 111830139851395718072385586) (lf 909835988728627270) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 16644104312))) (node (node (node (lf 10000343173) (lf 1053965467436007520) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 1080963973643763766) (lf 1466419) (lf 1466419)) (node (lf 122060489244826) (lf 9150639029324633423974) (lf 122060489244826) (lf 122060489244826)) (lf 3162391)) (node (node (lf 1695903) (lf 16643981356) (lf 1695903) (lf 1695903)) (node (lf 69823216705591) (lf 1008918473160097850) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474179749) (lf 7453151215494289850380) (lf 128108474179749) (lf 128108474179749)) (lf 3244363)) (node (node (lf 10268893321) (lf 139652204838996) (lf 10268893321) (lf 10268893321)) (node (lf 57729259987013) (lf 1144034160575987776) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584194605) (lf 882806692369694746) (lf 7584194605) (lf 7584194605)) (lf 3391869)) (node (node (lf 1351717) (lf 136347495432236) (lf 1351717) (lf 1351717)) (node (lf 62128917192781) (lf 8412670172889455689804) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800679) (lf 8560181070686570725444) (lf 8523800679) (lf 8523800679)) (lf 125353654517804))) (node (node (node (lf 1368199) (lf 10201251864) (lf 1368199) (lf 1368199)) (node (lf 101167016476820) (lf 8412634131997808754742) (lf 101167016476820) (lf 101167016476820)) (node (lf 69825498701911) (lf 1044931878828441648) (lf 69825498701911) (lf 69825498701911)) (lf 3391779)) (node (node (lf 14026940553) (lf 524346) (lf 14026940553) (lf 14026940553)) (node (lf 5033730115) (lf 1144034160575987770) (lf 5033730115) (lf 5033730115)) (node (lf 15638257863) (lf 7010555458514021908492) (lf 15638257863) (lf 15638257863)) (lf 3408215)) (node (node (lf 120407194820755) (lf 131956428636256) (lf 120407194820755) (lf 120407194820755)) (node (lf 120410416455883) (lf 1008918473160097864) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114685647) (lf 7231979450987862016036) (lf 17114685647) (lf 17114685647)) (lf 9060401163)) (node (node (lf 1035927981061849222) (lf 1080976068271767596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 9150611993433217990732) (lf 1728595) (lf 1728595)) (lf 206716307161204) (lf 9328721978)))) (node (node (node (node (lf 548883) (lf 119856096297032) (lf 548883) (lf 548883)) (node (lf 11068532857727317475340) (lf 1144039658134208556) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295802005) (lf 1117012562409111638) (lf 14295802005) (lf 14295802005)) (lf 17114783967)) (node (node (lf 1400971) (lf 1116976278525181976) (lf 1400971) (lf 1400971)) (node (lf 135801968320663) (lf 9150611981338590085174) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843409) (lf 909828288926007304) (lf 1843409) (lf 1843409)) (lf 3408183)) (node (node (lf 10182981044251920580612) (lf 16107044928) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 117111747289283) (lf 123151745351744) (lf 117111747289283) (lf 117111747289283)) (node (lf 132506789404901) (lf 891813891221798932) (lf 132506789404901) (lf 132506789404901)) (lf 3457383)) (node (node (lf 12819095707) (lf 918834384642424876) (lf 12819095707) (lf 12819095707)) (node (lf 112713566560397) (lf 136347495612488) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506722107568) (lf 891813893100847152) (lf 132506722107568) (lf 132506722107568)) (lf 14630871130))) (node (node (node (lf 1597603) (lf 1035944471856726100) (lf 1597603) (lf 1597603)) (node (lf 12819226791) (lf 1035927976698921014) (lf 12819226791) (lf 12819226791)) (node (lf 16644833432) (lf 9372026973210245202010) (lf 16644833432) (lf 16644833432)) (lf 3293449)) (node (node (lf 1187979) (lf 475180) (lf 1187979) (lf 1187979)) (node (lf 11585104751532957909018) (lf 136347495432250) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8634112179769926238370) (lf 8560226073697495678984) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522881)) (node (node (lf 100615582834835) (lf 125358016593996) (lf 100615582834835) (lf 100615582834835)) (node (lf 56630687948871) (lf 1008922871206674496) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288167125515646877738) (lf 891813891356016662) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3539315)) (node (node (lf 2886000675) (lf 125351036928044) (lf 2886000675) (lf 2886000675)) (node (lf 14966989007) (lf 1117018059967332424) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 936859785516154954) (lf 1859795) (lf 1859795)) (lf 17046683659))) (node (node (node (lf 11074117765) (lf 1144039659006836836) (lf 11074117765) (lf 11074117765)) (node (lf 1466531) (lf 954863182198407222) (lf 1466531) (lf 1466531)) (node (lf 6241869909) (lf 9372063014101892137072) (lf 6241869909) (lf 6241869909)) (lf 3293463)) (node (node (lf 1140957193) (lf 12214403126) (lf 1140957193) (lf 1140957193)) (node (lf 105015575691422) (lf 981901273039798330) (lf 105015575691422) (lf 105015575691422)) (node (lf 125909249589412) (lf 7453160222693544607756) (lf 125909249589412) (lf 125909249589412)) (lf 3490125)) (node (node (lf 12416393367) (lf 15435874390) (lf 12416393367) (lf 12416393367)) (node (lf 57729259986953) (lf 1080989262411497536) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175161575) (lf 8191210137324945391642) (lf 16175161575) (lf 16175161575)) (lf 3506557)) (node (node (lf 15369281669) (lf 5771952172) (lf 15369281669) (lf 15369281669)) (node (lf 101553901350691461298454544) (lf 9150539935839179931724) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798647) (lf 8560226107782356140102) (lf 7986798647) (lf 7986798647)) (lf 136348770959404))) (node (node (node (lf 9739988966106397196292) (lf 128653061865496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 34638307581975) (lf 8043735279319965663286) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195679) (lf 5460866824533992112136) (lf 123710025195679) (lf 123710025195679)) (lf 3227943)) (node (node (lf 1204243) (lf 14630469690) (lf 1204243) (lf 1204243)) (node (lf 14161584323) (lf 1035953265466703930) (lf 14161584323) (lf 14161584323)) (node (lf 15504007335) (lf 891813890684928012) (lf 15504007335) (lf 15504007335)) (lf 3391835)) (node (node (lf 981871590588432522) (lf 128658162139236) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 120410416439491) (lf 1080976068271767624) (lf 120410416439491) (lf 120410416439491)) (node (lf 1144046262452797646) (lf 882806693175001126) (lf 1144046262452797646) (lf 1144046262452797646)) (lf 83571944112152)) (node (node (lf 58827831877675) (lf 1080980466318344236) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839151171) (lf 9371999943915899535436) (lf 5839151171) (lf 5839151171)) (lf 16712016057) (lf 128652189450298)))) (node (node (node (node (lf 1138821) (lf 128652189450312) (lf 1138821) (lf 1138821)) (node (lf 3288719399) (lf 1144042956669141036) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 1080990361923141718) (lf 52232641372183) (lf 52232641372183)) (lf 3187075)) (node (node (lf 5167751181) (lf 83568655663128) (lf 5167751181) (lf 5167751181)) (node (lf 9076626847213796245654) (lf 9371981917422762115126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181492323) (lf 7231979435594699227144) (lf 7181492323) (lf 7181492323)) (lf 3440955)) (node (node (lf 10268876933) (lf 14227767368) (lf 10268876933) (lf 10268876933)) (node (lf 117111747289221) (lf 131948912115776) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117024664621465828) (lf 7305793440084505690132) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457387)) (node (node (lf 14966841503) (lf 1026920777309929516) (lf 14966841503) (lf 14966841503)) (node (lf 114362968260748) (lf 1035947767908483144) (lf 114362968260748) (lf 114362968260748)) (node (lf 974947) (lf 882809992917844030) (lf 974947) (lf 974947)) (lf 15301640203))) (node (node (node (lf 2483101701) (lf 131950455947350) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446957) (lf 100060390490166) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232909840411) (lf 9371972933313251541088) (lf 52232909840411) (lf 52232909840411)) (lf 3244301)) (node (node (lf 1695889) (lf 14227767340) (lf 1695889) (lf 1695889)) (node (lf 35738356244535) (lf 125351037042746) (lf 35738356244535) (lf 35738356244535)) (node (lf 59930162520133) (lf 6051198665889813790732) (lf 59930162520133) (lf 59930162520133)) (lf 3162439)) (node (node (lf 711652314142883974) (lf 139651667968076) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 98531217821735768226848774) (lf 1144030862041055296) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129207851638955) (lf 7674728322658879438870) (lf 129207851638955) (lf 129207851638955)) (lf 3424633)) (node (node (lf 12013838499) (lf 4832362540) (lf 12013838499) (lf 12013838499)) (node (lf 1695947) (lf 1117019159478976584) (lf 1695947) (lf 1695947)) (node (lf 991349) (lf 7305793463174249873470) (lf 991349) (lf 991349)) (lf 9328607276))) (node (node (node (lf 13221798021) (lf 1144046256076603504) (lf 13221798021) (lf 13221798021)) (node (lf 1515699) (lf 1035927976699035702) (lf 1515699) (lf 1515699)) (node (lf 6510321741) (lf 792710508485935116) (lf 6510321741) (lf 6510321741)) (lf 3244315)) (node (node (lf 5435957257) (lf 119858981978166) (lf 5435957257) (lf 5435957257)) (node (lf 1144019320927797406) (lf 131948912230458) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 56631493189671) (lf 828753600296828940) (lf 56631493189671) (lf 56631493189671)) (lf 3342673)) (node (node (lf 12416393353) (lf 17046683734) (lf 12416393353) (lf 12416393353)) (node (lf 57729796874249) (lf 1117019159478976576) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114734823) (lf 7010528450110397169700) (lf 17114734823) (lf 17114734823)) (lf 3408255)) (node (node (lf 10846928735012479320070) (lf 126450682888236) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 123709085556881) (lf 8412697194487219961932) (lf 123709085556881) (lf 123709085556881)) (lf 16712130743) (lf 918834388870463542))) (node (node (node (lf 9740205143287027277830) (lf 83567715909656) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11437512780695877238806) (lf 9371900852629469298742) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926708908190) (lf 7305577260705321746440) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162411)) (node (node (lf 10403094675) (lf 16107044922) (lf 10403094675) (lf 10403094675)) (node (lf 15235342531) (lf 1080990361923141690) (lf 15235342531) (lf 15235342531)) (node (lf 9076843046387410583718) (lf 7674701295563557027852) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3318163)) (node (node (lf 1302559) (lf 128658296356966) (lf 1302559) (lf 1302559)) (node (lf 8634058124478226456714) (lf 1008922871206674504) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1144046262184165550) (lf 999900283486847014) (lf 1144046262184165550) (lf 1144046262184165550)) (lf 475147)) (node (node (lf 95668988559498) (lf 125351037157420) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916691) (lf 1080980466318360660) (lf 14295916691) (lf 14295916691)) (lf 1007707) (lf 9060286528)))) (node (node (node (node (lf 1204359) (lf 1008918476045942860) (lf 1204359) (lf 1204359)) (node (lf 4228243495) (lf 100059853570102) (lf 4228243495) (lf 4228243495)) (node (lf 16711950549) (lf 1144050653250650198) (lf 16711950549) (lf 16711950549)) (lf 3449251)) (node (node (lf 112159850864778) (lf 1053925882802536472) (lf 112159850864778) (lf 112159850864778)) (node (lf 16711622839) (lf 4832362554) (lf 16711622839) (lf 16711622839)) (node (lf 15772459235) (lf 7305793433487435923464) (lf 15772459235) (lf 15772459235)) (lf 3277119)) (node (node (lf 954846693886673028) (lf 15301640264) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 954875284410613892) (lf 981896874993221696) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355549880550) (lf 8560181044298291658772) (lf 136355549880550) (lf 136355549880550)) (lf 3457393)) (node (node (lf 123155906756752) (lf 1116992771199516716) (lf 123155906756752) (lf 123155906756752)) (node (lf 5436465227) (lf 1144034160575987784) (lf 5436465227) (lf 5436465227)) (node (lf 1007699) (lf 1044939579503476798) (lf 1007699) (lf 1007699)) (lf 15436177510))) (node (node (node (lf 4630618117) (lf 1053962168901124186) (lf 4630618117) (lf 4630618117)) (node (lf 16107577518) (lf 981884780365217846) (lf 16107577518) (lf 16107577518)) (node (lf 104576584816600607743361050) (lf 9150639028225121796196) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260687)) (node (node (lf 1302663) (lf 15301640236) (lf 1302663) (lf 1302663)) (node (lf 35738356211743) (lf 136347495497786) (lf 35738356211743) (lf 35738356211743)) (node (lf 107598678076773038304280612) (lf 828743704692031500) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342663)) (node (node (lf 1253401) (lf 126458065109076) (lf 1253401) (lf 1253401)) (node (lf 126457193447558) (lf 139646433148992) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315742797) (lf 7010528444612839030810) (lf 7315742797) (lf 7315742797)) (lf 3539321)) (node (node (lf 15235080355) (lf 125351036977196) (lf 15235080355) (lf 15235080355)) (node (lf 1712209) (lf 1117024657037197384) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 8560181067388035842110) (lf 8523817079) (lf 8523817079)) (lf 5771722763))) (node (node (node (lf 319495) (lf 10201071640) (lf 319495) (lf 319495)) (node (lf 1515685) (lf 1144014369366540342) (lf 1515685) (lf 1515685)) (node (lf 761933) (lf 792727000757698602) (lf 761933) (lf 761933)) (lf 3391773)) (node (node (lf 11879456909) (lf 128655075131446) (lf 11879456909) (lf 11879456909)) (node (lf 175926223028272) (lf 1035947767908483130) (lf 175926223028272) (lf 175926223028272)) (node (lf 108203214755541699262988326) (lf 7305676342096147333132) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473749)) (node (node (lf 1269787) (lf 136354072559706) (lf 1269787) (lf 1269787)) (node (lf 58829979623499) (lf 1144050653250650176) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114734767) (lf 8560081973902582349860) (lf 17114734767) (lf 17114734767)) (lf 3539327)) (node (node (lf 127005875298467) (lf 981896874993221676) (lf 127005875298467) (lf 127005875298467)) (node (lf 1008921229322190992) (lf 9150593979034708475980) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1144050661371723958) (lf 1008906381149601846))) (node (node (node (lf 83572548509830) (lf 819738699897421848) (lf 83572548509830) (lf 83572548509830)) (node (lf 105015777091735) (lf 1144014369366655030) (lf 105015777091735) (lf 105015777091735)) (node (lf 1144036915530023070) (lf 828744803935240200) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3375405)) (node (node (lf 12013723795) (lf 13690830912) (lf 12013723795) (lf 12013723795)) (node (lf 46734143692867) (lf 1144042956669141050) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731273498697) (lf 828752501322055700) (lf 57731273498697) (lf 57731273498697)) (lf 3490145)) (node (node (lf 4228112407) (lf 131957099724906) (lf 4228112407) (lf 4228112407)) (node (lf 44535388921869) (lf 1080980466318344264) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792527921232) (lf 7453277332776530870314) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 1138752)) (node (node (lf 1053937981793255562) (lf 1080983764853276716) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1744981) (lf 9150566961834990714964) (lf 1744981) (lf 1744981)) (lf 958573) (lf 123154631229504))))))
set_option maxRecDepth 524288 in
private def p27305 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1940c38147026919e634386789c2712347094f01809e3bfe04580dd01353bf62c38efb891e0f8a0cfc18b0916067a37bc48f03410d0e03483428d4304fc24581a08ce71bdc350465b8cb619ca364c6a30d9138b60248e2c9df300b41924ef7830e032a758c1b303a137e675881f48c7f023c6fc4439887210d46fd40ad8c7e02b277ac3af019519ae33580989de722c445782bb11913bc60438eac9ddf1adc3134e8f9d1e02b273cc21b1cf13bb622f8dfa8d8b1d0c362437781220dda31cc05b015a18e43a0862700e6001473d4e91815a3a440944eeb85120b621bcc09106f13ba6033822301953b9e1a983ca9dc305ec0428ee09dcb0ebc23f4ee384de0032770c0f304de3ab276fc0330131186e06a83a50c353b761cf805b05d20d341994edb81aa0ea426a861a8c7b02b431e862b00e5190e32180ac9db3103c0a284309daf18ac36a461b869e016c30d4e998c7202b273dce7b03b11c9e3a487270b4d232e15d88ca9d07016c01b806e8d1318ac344464f853a0a52006c05b0c9e1bdc33981d7001a0014741464f80b618bc3278e989d1f3a3c0ee4719857628a234fc7190d3d3a1600980ad1d0a186233ec6f70cf907fe04781fe9dab089c2bc473180ca065409b46b58e621ad235fc6a30d7d3b4e2c482428cb71bdc32d466b8cd602b231dc63b01593b4676282e09d1306cc7444ecf8c5618da0f8c2a903e13b3622683ed08c610f2737c0671cdd3b2e04381f09d7b16dc75e4ec985760b6a763c7570d2b1d2434a4ea38116037c7514ec58e6e1aa2761c22303c517962f28ec18c061cd43a487468bcf16dc1f5844f0bcd188e31186e09cdf088c7374ebf87ca121275ec5bf0bc939a63ab86ef8e921bba349c6930eaa39a239bc7390e6d190632080ac9d771bac380875c8db71d2436d462585b61894349460b8b92119c3054eb984920b1c1574eb781ba39ca3a9c7550ea6398a75ac3b10195187606d861c9d67038c0ce4eb1815a3a1433c46778e8219da757c04900f919be398866e8c571cc43154ead80ba02b4748812c9d571d543494ea981d6123c0d246358e8618d2342c685047537ee2d386031bf61c92753ce7f0c153a962db8e631cff180c6fd87528e07169c73f87029d47013c04d4e9d810e017c0d78e9d03e619b4750c7430cf13a3e747866e9d17017c74e466b8c721d04319461d8116011404d46178cd619cc30b861d0c4e1af474546b98c7a02b230dc0ad0c7218f430b861b0c4e1ae4745ce8b00e53a7e39886b89d3b06bc0ec4e9b85d2105c19c4e9980de000c0934e978092381a343c7430d0d3a560488e938756032a746ce8d0159192e398864a9d23192c747c7310c793a3631f8e27024d1a2e30e868a9d17001c1994e73811639ca323c7410c8d39d603780ad1cea189a744c22f00ce09f40f146598e321962740ce810cd53a1e3a0866a80f3018c03c46558e8619520ffc1b503fd1ade3a086b69d0b1d0c31d416b811a05aa338c0b30479193632687190ce13a0e093806f0c8e3a063a086269cff1d5439241fb811e07ea70fc0911c3d39f630e86728e271d243894e7b8ce602b430e864083f708ac0fd4e79835e075a73bc2390d0b02b43428e758e8218e2739c04d013539c605980b505b139be0d981e29cdb0a7c2f84e6b80ce08bc0d981e48e3f1604310c6210e3d38162df86091bd737a42f142d3809638120b7c08d02dd0b462df8dea837f0b4c06282d0837b06f40df85b48bcf101437085e70c47188c39e4e698d4a0b72733c5c10a0a178a732c16102e5398e2df8e509c97392c349461f8e6e187c35482da9cc303ac0d14e5f8b9a0cb420c4e5d832e0b5472dc0c908f939660dc80308c4b18943524e578b96182a72ac6a50d1b1d543464e5389061b6c3a486fa9ca317cc30547298b6e179a13ac12504e91bd639485a68cc3198436ec7390db91bb637687550cb9194e31186528d371bd4380869a9c9f1b64726c7550dd9392e3aa87329c9303a411e4e478c3e1a4413a4e458832390e36c86e58eaa1b92720c5b51c7f00ac01684ae9c7b070c11681f89c7708ac0fb4e39845207e271bc315072538d61b683928dfb120c1f2c7370e721bf21eec3dd016e0f92719c5bb07d2100a718c019005a0c7a717c1b503ed38b603180e500f101f6031807c9c5702dc063819e867701a419d4e298d76389e38c864c9c4b02f406180309c47180c38387390e9506e60db81b90b69388603483b30675387e1da83789c3b174c23a4e1b81c6061c0a3819c9c33163c1138e17877a032a70ac0fb07f9384e1d78e11831611da707c0e300c6055c03c4e0d81c6381a0d3c0b1017e068a0d0c1a701660682705c48d075e0f8a704c0c5034501ee03180e500f5381e031807a9c0702441768e0288f30eb419ec06905d60cf223ac479018e11d2702c06301ce01ea701c38b07560dca700c3ad067537fe30182db0e8e1d243534dfd839e07340184dfb8eaa1d126fcc22d03f537de0dd81f69beb1cd4382c7490e0937ce30186810e421d326f8c5f708a20d7c21f4def89ea375a6f6c44d087937ae2f286091bd31ccc6f3c7550ea537962db85c30bcd378e2d785ab09ee08c40f14de18b6e17142f34ddf87ea0fdc0184ddd918a15044bf4ddb8a8e08dc2c24dd98bf2092415b82ac9baf06ec11481ea9bab11342fb846307da10ea2f1c5b70bc5) (q (ReplayFast.packedGroup 6 0x1bfc3ae4ff98dba1d627fbc5d70a2a17c27fac22d1c5d1c561798342864f1c1c38a431d863a007419345858e5a18842c24ff381c202727f8c2ed063d3fbe2d484ca9fdb14547d54feb84be132a7f4c6e10e8d3f9e2328fe5889a12127d3c53d1f4d3f8e36d8705097a16842014fe187e610427efc2bb05613f761f9831508213f6e36586fa9fb31cb4388852e9faf16bc26584c900ae0bbc18f4fd5849a099a7e9c315099d3f4607b81689f9f1b7434b4fcd86da11127e5c6630e8d3f2636d84670df6120a7e3c4a300613f1636e84049f8716fc3944fc1894612840184fa388b23e8a7dfc3f308893ef60c781689f2f113c7cb4fbb8abe032a7dccec505b93ede11b820c9f6b3b043944fb19f6211227d9c2fd07253ec62d586151f5f063c7bc4fad9d5619727d5c49f09953ea636686f29f4f02240438f9a9f4b1cdc38a4fa3810a020c0ba4fa19d9a1bc47cfc7370e513e761d783db01953e6e24a852e9f330edc2b94f9787d610fa7cac05f0d7a3a7c73e86b9001207627c9c08b01ba032a333c4dd0e1e199a7c8c05101390b2615482c89f1f0ddc1bc82ed07353e360758f149f170ba41a78f8986663bbc0394ef5831603ac77a474b80ba105c3a58e2902593e1e01c80d506aa01ca01fc0d1070200fc04c4045808a02720a3c0fd028d3e160c680fd02d13e0e08181689f0303940258e069eff03dc7bec18502d13dee069803f070602627bcc16902d604142224f77881e10b2700c0e500fd09ee09c827b1c013dd60c981369ee703b41214f718b160f8a781c4ad1e053d9e1138f669edf0ebc23e44ed89da13c42da4f6d89a60d027b5c0e903393da6062819c9ecf162c1214f6581d20674062823c84f709ec14282f785ee0bd42da4df9810e08741548df89d033a040ec464d84de03c473c864d024d3d8e752831e9ec30fac21d4f5f818a19c27aece8103ad3d6e1dc83429eb30bac7004f5781be39ca7aac0650326032a79ac1871e693d4e24f84c8808f011c7034ef7844e08f2769c2271da5385e0328ef6832f065c70b4f51894a14e27a7c2e506613d362a980ca9e97089411e4f4980ae0c7a784c19300ca3c227a3c02d06753d1675283229c2f08cc70b4f4387720d027a0c49f0a713cfe07a81369e7b0ee419d4f3b808e01f276fcedf1cf13ce60ad819c9e6f0eb41ef4f3582920672799c04f05313cc6175833a9e5f0bac18f4f2d805e0c82795c6c30c86189c35f8f2a837306e40e84f2b80e63ca600383309e4f105c0964f258d3a169a791c233059d3c8630981be9e3f117c75c4f1d9d0e3b7c0eb4f1b8c5601ca78cc3bb06793c5e30982d49e2b12340d14f138776032a788c15903393b9e33786d49dc3131c1914edf84d20b3a76dc0e10722027275cc6031d4f1abc16e4ea585e20bbc2da4e9d82fa1b0a74dc18903393a6602380789d1f1d1c37f84829cf703ac1ef429981c2026a148c2910b5a0a6272bc0dd033919ae041866a9c0b017c73d4ded80be3a3a3aac5f31d4d186e044861a8ea3085c76d461780c2185a0f8c08703e11d3e06b8ee68e9b087c770474b874e3a6a3a4c5f31d490b462f982d08e8b020c76f474384363a723a0c5f91d711ce62f98e048e4317cc72b407380b601ca037c05b00dd01d602d807480e3016c038407780b601da297c5f50a5d14b62fa852c8a5717d4295443b8bee10ea0ebc05f03ad0266041809883e7021c0f94165810a059219ac06106690cce030833286c702241b1433180c20cc219cc06106710cde030833683b7017c0ed41d980be07620eec05f03b904b602e812c82530174094412b80ba04aa093c05d024d0d860448360880f16ec20344058b7610120fac08703e90d9604483648c0f17cc30342ad8bf20ab221fc5f7087d10f62fb843c8e2f17dc6f642b38bf20aca158c5f905610abe2fc82ae8bd316dc2f444038b76100a304c5f30c1118362f9860c897b16e425e44bf8b7212fa37ac7390de91ba639c86e88d231ce434847078e721c1a380c7490e8906c63a481b08d971d24365465f8e92197a361c7411d311ac63a086c28d5f1ac4357469d8d621a72341c6b10d05199635886648dff1c0437f46eb8e021baa370c7010dc11b3e38086ce8d831c0436046638e02198a388c7210e2d1c3e390870e8d9b1c8436647098e421c2230cc7550c311b5e3aa87108d471a8c36b40138e86004a359c7430d6519a63a186688c071d4430147478e9e180a3a2c7470c051cbe3a286028e5b1d34301472b8e96180a2d3c72f0b4d1c9639685a68ccf1cac2d346198e4a169a0d8c6670361004e30c80129cf3017c73c4f0f81b6011403c4ec380ce3b0a766c5f71d99182e2f9860a9c7b023c71e4e39811e38e271dc08f1c7538be0478e2e9c0301a47004e0b81d6382a1b9c09106e5028604580a09bdf019c6f741e380ce078a1bac09106e907ae03381ea83cf019c0f341e580ce07920f4c06703d107de04781f683f3023c0fc4df7811e37da0fec08f03f904d60328134827b019409e407f80c601fa04ec08b0139027e045809e826f019409b4169811a05a20b6c08d02d90cfe034833e868301a41a04e2185e6388203dc04900f53c360738e969e17012c7064dd780ce375a784c2331d693c1e0c3813b80ca04ea782c5ef05493c0e25580308273019409c46818e421a02343c1870339026e045809a828f) (ReplayFast.packedGroup 6 0x37326e4c069091209846d54dc5834e31ec2458dc5069a3724871c15121bf103c3f14dc9891e37226e2c0691b8a36ac20781550fc543761308c7a9a3b32541a38c8a98f743743c88c7b00d2122c68e50bb889e348639a86db080d31ee86e879118f60d34245848f1a4131ee0318c7b21be122c85d50e18bc6186439950df80c6056c63950dd8902069a650c3471941436e24a853d097d436624e84caa1af0304058823ca1ab148428f849d099d434e221816ea1a3124c25e4ee3843e3b8a867c55708f943360ad87daa197432c1aa83491b59432e6d0834f1b4943266d490c78692368a770c023002a3b82862c0bf1fa1430e26381d0a1831d8436150bf8b7e181a85dc769085d42d60d590b49cc70aec73147a385d20d823b2c063010602243b28c71071e323a3cac7671d21162610b8589190d1da605f80b10f2a1da42f787810f221e8c21181a48f4701a40318023002a42ec64687a3196142ee0318023002a0d341a28c8b0f471e8c1914f8999623232401c06900c632341a58c948fef115424247d5802200147c44769817e02c43b4876d827e06923b4c7690546200c06180c1017e1db485e90bb05ae20643ea87f7058211f46ce50bd8ba617c23b6c2a30ed931de01c8071061a1acc3144c7580d231d41a683531a2d31d6034806318ee0d1463a4cb1869a0d4c6d048518a8641fa401c79500c617c440190bd10770d341a58cb08f4714543c083c90f451a26344823a906b030c05888349007030c05f8802906b14541f148038ba611f23f1c01f002a047a3cac7950fb304fc3ed47958fb21e5405f80c308fa17bc8408db28fb31da415184230f2a42ec84188030fb21f8a401c795210642ec05f80c308fa108c06090bd05ae3674401883b0b9e0cb441a483b90320b043fb480390060b044284835907620d4414845509061be46f38606a17b01a46d550bb818202fc033806505aa0a4285cc2c10e42397e16d8e538d5e1d7a3efce5308051e563ca87db817e02c40d2479588460a8c3ca47d98faa1f7c3ed8e5f0fb142de24e84f68f2b030c2e980b100d2008c00a85f10f2a0f8c6d490b9064642dc3c4832d0f0142e60318c9100d236a485c8da28f2b174c2f885130a2a008c00a832300d21e243c087850f361e5419683051b4142e61a487809cbf11541f48e5f09061b9437c50b78a221e6a840c0c30162420285ac2171c09185e30b81d8a167395416e4f1b87963c6c36a50b1809601f2775c22f1dd542be1768372a15b122c0d150a9837a078a823c43702c9306602e81810c81305e17d85b4981b3ee42f44bfd8dba1aa25fbc3b70a620bec1ba4ad788a611745fe49f98b82170c2de8c17215230342368615056a158456b8c1913f2180482383f308ba2fda823c59b0b2e111c222815f06b60abc34c852a93f3170c2cd85950b6e411c4fc50ab8e5a1c4429550a98b86165c2cd85c1182e15848548ad68de71c4437950a99832058483389f8a14f057c15750a580ce079401380caa1471cd438284bc8ddb10f43768174a14317042f1509b8a92426a84fc305213b125425e509b8606142c25e50999fea3d0284bc36d07313fc626584c900ae3fc284ac54d012e424e39686cd0711424624b852a9df3006477c508f85820b72846c05101413d46048808f1ea11c766428d6f069235c2383c7070e39422e280879e9d033a0403947f58be617d43fa85510fdd42262db84591f69421e22e810d1ff942161048cda8a5f14fc29750838baa17c2840c58707c53a3e1e38e8ea0ff404424247258e4a41f63708402a0f7116c7da48238a9a208a83cc4610e911f1e048808f0a9214fc3e38f410f950b462db82c705a13576103820119cd334e66982031ab941de048808b07aa0e5a83ac495097d41ce048808d08da1122838c4f90995208e048808f0a82152c411443b86be10ea837c3eb080941b6048808d20d909d62e882749c8711742e88125021a106c72184048a5f12540f7835f0a5d41b61f9844aa0d713842da50698e5a18842bf50678a8207bc159852d0d331c4434c471f8e3e1cb2832c72d0e1212f2831c7110a591f5e15b87d69f170e947c550619cfe1822411c8231e82208282fd05f10a6151c3e5505f8a7615043e6505d8bf2411a425c84b0a8614f4429484b909614ec426505b8d2a1a3a723ce470eb141661f18396a0af00cc0388ecf0e8941563118404a0a71bd43ac4fc59f8a1caa828cfe90805413e01280b9027941361119042a09724f44958303122d412638087572071411e2a081ef0e5e3aac15641c38382070c2da5045810e0854320504383660792820c48b08f940fe04483a70d8540f610f81830d7140ee29181f8a073171c304503781d240d60c480caa06703a4818c18b019540be1dd8340a05b0884717502b9b1e3664806c189201940a62a18ffea04f140428284fd17591d4e3a98732a04b37d42f1502380ae3d12810c5b71d82378280fc2371bfd40767d2852ca037160480cc6210e7539a6734843ca02f03ac06e8cc8a02b10dc1b050139dae0f32808c6ff0e8d403e07880f31969403611282cea01706241675009816a0b3a748c05d1d21401e02b8030a00b129c33cc5dd0b6908e610a82390cf23b2a801c215035a08040f95001831a03f409e471587661c52122c18f04560b3a11fc245016a08fa7ffc493097d3ff61f484049ff7))) (q (q (ReplayFast.packedGroup 6 0x13ec8144da785821c826d0c4551ff9358e0c58f8c8e8b033c3a2422b845638ba3e3c54d0f8d1fd62fc87f49a6f14cc71e4d31845237da697c37706ea0fcc17684109a5b0ef4690c22d019534761dc8f309a370f1c24146238c46379268cc1b303c5345e0d981e68fab3e9439441db8faa076a684c5b109ed34162d982969a07038404f46178faa185a577c5070a022bba20ec3e9083933962848ce499ff0d3463c4cfd924e14044904cfb923e3396286897299430c241828914992706ac10f81d6808b036c0224c8f87e6111a641c1911fa131fe2298e64907312a401848338b7e37ac303480385ce0df41b047db89ce0cfa3cac1bb1c711e3602b81d08edf038c03f4765876a110c23d4571854617c2037c03501aa01ba2b7c56f019215c23b1c22303c91636028809a8097012c03c45898a9212f2195c5c10926428c2f141a7889e0fac2014023889e0fac01141278c0e37a43944015802a20d2087c61f0bd1030e8088486817f3b2c33e904480b309a4122401582b60052020c3ff084d008e36d840280430ff42da4015802a04fc41a4015821e0cac03180150042030c0938c91068a200c64580230082430c641402380461d9403180c30656019463f80f1024e324408783a1068a322c2c68181082e1e3464387630c92200c0338c85018202c402c80bf1dc2320c0d5801305d2323c1c78c7101a63a442c48240817f02fc05881a308421dba011c0630186049c648810f068a322c05f80b10046005418f81a70f2310840ce47658186018c087812719220d1464580830eca31c41bd8cfa8f1b018c0328c7f00ce321410b80d90f29163606180630b191d8e0618063021e0cac0328c7f01e219142c6d0e51925030e08780c3016201a41a6834f0ec6033c2c690cb1b6a33cc1c887908b1b1d8c06a80cf021e0d341a4858d1b2236346508ce48b1b030c058858d0ec6033c087834d0162005404d8cf08ec70cac01a806f021e0d3c1a6832b006a030c06080b100d2019c03280590042189c31486b10ec6432c6bc8d351b6a123c07883df06f60e2c6d883a505d20d8c41c852303f236123b1c6270c8e043c1a6832b00ca1f6c69980f1034e122c6d986458302105c094410f817e02c403488330f1a043c6588da9091e068a087c83300d21e340878dad06ae36a4093c48f034d043e195806500d21e3469780f11066050401a87db1b52035c09386270c8a3a0c0878d62824f1e34419832b00ca01a4697814101e21f6c6d480d7034e122c6d5818107461d8c15a8647024e09a4815806900ce35c402c821721811d8e03280691a5e019c6b880590522366410f826f0ec63a3267dc0b1002a0272087cee107fe043a650c0151db531ee11b82e098f331e41a983551b9d31e66e183571b8d31d60bf8ee29073021c0d78012906f02fc00f8168906720cc41ac0bf01620672419c06300d2056c646482989921e9e2d784108b070c543c4432b9052433441487a70b060cac0348063191a420468e47a78b060cac03480630f4e3234645834519211e9e19585830f4d20a62c1832b1052123c3d3c2610f4d20a62c1832b00d2018c6468c8b068a123c64847e3869632823d3c06318ea31e22c1c7e3091e1f8c3d383550b060cac03488292102432a414c06904c2420468f47e38f4e0d4c2c180691b52098468d47d9841202623d3c0690656160c6d082611a2d1e2624e84c88ecf1cec2f44583869a0d2463d832b00ca160c3c48d368b07123c3ec87a7069e0d341a48c7b065601a43f188292192432c84080671ade105c1ea876f084a20dc3b388390bd240642c1482998f60cac1a487e300ce20a40aa8d0321ae1d9c684482998f60cac1a487e3082e1dba3f1c0651a5a098467e47a786560d241a687a70fc609841a6832b018602c4034879121911f8e68c87db891e42023d3c34f069a0d2419580c30162372c3c8c48f07bd0cae195878d817e02c479c478583de37622c5c2c120710cae63d80690046005474587db063e0e2c1958d0f218a01a46d384610f1a3522195ce8b004600543ed831f0716018c63d846100ca0cac6398c7f191e105c8628c81089210dc419432b98f60ea47458023002a1f6c18f838b08c2030c058806700ca01641a7832b0f0a36c469a8d790112060420b87e307c6162c6c98dc9027e437a3c2c32b069e3a2c01180150fb60c7c1c5832305fa31ec23080650f0a1f8c20b90c51a6234943c6c449086e1e323c2c8350f0a1e9c3c885e908aa34823f1c023002a0c7c1c582fd0fc643142128449105220e441990bb0bd10cae1a78e8b004600543ed831f07220dec63d80c30162019c032805919f6340465f8d13030200cc0678ee119fe0cac682858d8b1a3bea3edce8b00c631ec06180b100d2019c032840f18e6343c67d8d01069e344c24783e30fb6163409f87671a09438e6398d0f069a3442745ce8b21c63442745ce8b00c60d348718c729d1701a48718d0e8ecf0ea402c8181082e1d9c6e4c0d5042e1b0c7488627000601ba3c4c4170f1137160d78e049947086c745466b8ea63af2195c217035608243358099065618dc33781d898f7069c63d80631b8a328c24482611925328e6e28c7b00c637248728cad19260d140aa90df1945439624581a6a0df113c83750dd8a6a07e26e4cdc500c601a486e8c8c9b8b069c63d80691b8a0d4c1a48dc90916) (ReplayFast.packedGroup 6 0x2a928dcc0f901f616d28cbc5bf232d46de0c5847ca36b062416a4cfd99fa24928d9c1af1ab946c615d9038a35f114486651ad8a8a179283dc5b720f546ae1fc8374a137125484d4c1d8b7e170c60e51a9892a14aa8d3c50b0a0e24928d2c4210549468e8a585e2a34311846d3519f844a0b5a59cc3eb07d22ce28cec5b9206d466e17e832aa3230c248c84dfb892a37ea8b4d1690e5d46662e48ebb0c0d465e2e485cb14f946567298608a3270b04753909ea3230c145b843d786120f5a6f8cdab16ad0f5e1828b6487a30f5c1e880ca8de71bcc6f851418b6e42ea41cc5f508a24502253c4a7107144ce8998030861f0c3c208518f80ae0c847cfc02f03a13aee75d841a8ea716fc3a947678ece12fa3acc60b1f3e1d6283ac53d20e91ba61f686e8a31b015c0dc47d586b61f528c5cfa51f3546262a5853d142946162a591848c3f141c11b861e8ecf1c243b350e58a9616e4380872f21ca1c6c36b8581040245f205fc215017d41d62f18df520e91ba62e8812508c61ba28c3c35b1f353ea6184830516dd1ba6374843c870b3ea41c24e698b920fb42348e691ca146162dc901ea30711843aa5181854217c2884c5d7053e44228bfc3c701852826504853b0a8214f4505517d892a14b2711c5f51c464272341c20f0d061c328bdd17105b543e628488b2a0c71cb424a90628dd31ba420d4fdb876e305c1bc4f1380d23c4a385c02f07f91b067ed838486b31c2c36083589bf717446fd4be3a1f22f8a1a1c2f7068545e62dc90e4a0fb0c2483e5177846242a25fecbfd080d45d605b847ca2e71ca46f48608a2e318843554fa18b863e828b7c0c707bd45b61de8476a2d708dc482471f846e1c7a8b4ce4d08793f267e48e328e471bfc391516788c2459615a8eeaa2c70bf40d35161860241428afc5c71715457611b8580a2b71c043ab8606a2b317cc2fa8c4ca2af0ed41ba5155860238ca5eac5f50e01133624e84cc978b2f545e246fd8dfa1ca28a9c3eb0e2d2fee00d802f063d2f165e28457089a2f0a5e2cbc508a22fea8a8c59920a119e624e8678a29f2d8422b8b76a03b40742f14a738b8a170453950598116024405780bd20b145361f490509c9f113c727514b8b7e17142e08a96a293125c29651478b6e3ed28a2c0b708ed450e25181c4a197432c1cc51418e5e39346f84e8f88ae3a3a89fc31517df0bb41ba4a17942e14fc2a089ea942f285c2a68bee8de31bc429f85410a76279a509ca130a8214ec50c513da27a14fc2a089e8a27b28542a68beca27713dc89cc3bb0675397e84f82c11cbd312e29585970c1130f62fb911097d70bec2644a139896151c50a49e5878637e2378c6f117d6153450946f18a8a151c4f246e98dd21bc2504cc3d0a8e150c5044c3d987a152c509513788b205ca89ac54b0655302e2328c0aa2671774898c4a90b69304e2348465182544be22c8453184544b639b90eea2570b043aa4b21a2562c842288b40a257113422b8b1ea253142c47e45e58b6e1792608c4691821449e24e850f0991443e29e910ea24b117c22c8bde97bb11645ee512388b2117c5904bdd88be2f725f0c45908be2f82890c3f300ae014c208511f858237fa88ec45308b22fea30fc61f0bc5446e29e9025213944662a58700a0fb41f484e4e3d860a38f483ed07d0e15445e1f583e9181d12d625a8dfaa22b15241849050a2270c14201437787560dda888c3eb20a13f8e1848fe297ab113c22d845517a90dde1ea8376a21f15044df50e7a21a439a7e3c4d109960c647e3510d844e163a76aced50b1d442e2ee82968fef119c3fb50518b7641423eac7d51f35442628985f0a20f0edc1ba5105809e028260bc2f9182d424639687112121440e0af8446a1f314f487c5101812e0e1a87fc0ed047943f611a90fb877e163a5f1cbe30a9615244f24be3941215345f150f98a8214fc4f146cf812e1d1c3678386a1ef0c7c26750f588ba116422f8bc4a1e7117c5e74b1d88be2c72878c2c11d7143be27e90a0a1db127428784caa1d70eac1ba50e988ce41fa873c3b70af13a9e753875e9023005440850e58bea125429e90e19c4612fa86fc5f5092a14f485550d787560f8a869c50512d943362e484690ea9432e1bc83ab07350f9624283e50bc5302e2338c0a9f3f16fc7cf50c9856e3f62862c2c11fb1430e86a84d0a1831a6c15950bb8b863ed281bc543206d3b4676887289f3714f47cd509f8b960b0430450958eba181a840c5f5092e170487050478dc21c2a822c3b7045a07e40178378a0831404850503d81d60f8a81bc50720571c0439a85e8a053124c27d854320c91e2628887889c9f0fac7cb8e4f080540662348d9c8df3393437c45e7821a179a7fdc0c503491d4e3a987288fef182c7fd87f6a0230c147194fd99f7237827c6c18501953ce62f987010e6a3af278dc7350bc53b2e2dc8eca9dd7174c30a4ee1830a068a763cec70c113b2e2fa853d092a3f62376c4530dd93a2e06b8f1a9bf3117c84a427b829e09ea6aec17b1bf10cae27e832a99a735746694e6580be40f23a5c1810e950b2610e82c88c9b05fc326441d8b86107267fc3bf19fd1f6601e87d88fc70d3c3f14e4382fa411a71ec53d213d38e611290369bef0fa47214deb831641020f8c21d03e1200e1cf88029b8f05643b7476583221d926e1c19121a536c60c98eea9b57)) (q (ReplayFast.packedGroup 6 0x41b420f84768eeb13e485e85f1259602e405e847f01760b5c3bf87750f621de43c7878b056e406241fc7e903de20fa966c459018534262d68d08897732dc25d8cc2a597024404685ab08954b2627c829f21794b162eb92c4a58f103c19152c589f239b2961c7a10ee207bc3bc52c18f9a214c0f787f0a57f02ec05c82d4a57b1e7c3cc84ff0f051e9e18a87a71fa54aee2fa853f08be1c02898c5d922614ae628585c322352b4622c845d15a14ade01683f924fb112c93e8444965f116459752b588a611745674c2588a6116456d4b4188b23092235c45908a62d021b3c36708d61112959c08f01223d02958c5f50a76451a383c5090e0d465615d919523cd4abe22c8700a55b0d6c8d452ab88c23f32954c4431c213bbe7779244a54f3b1487747038e0612f2952c21703b14a8e0bf91f4a473035c91c52a1836a4922711c53d1c453ee62e28fb8a53f04d401581eaa53b177414d529b8b9617cc16390609fef0a7c7fb501d892e140480e529985260a5c0c991d7026d320e2258c8308893cb600d8f2ca52f01340505295847e364a912c3bd24493aee1f992689ca3172475d8e509c8b38cc1f48e44a5270b1c12482ac88770fb421d41c98cda19a40e44c4b81ee03ec2234b5987aa0e4a556c08f045a48ba522cd9909aa35b23adcb59155a0b1c5224593819e01ca295c5f50a761d6c388852b1896164c73f475b8eb61cb42c88608a5230eb41a046259bb20adc312528f86061622729ce53211d4a362dd845d0e014a2e9458973130613ec4bd528ba51625c4280896ca51713f42838978a117422c3d25289850606f2094c0f30251348e0e181f69a3f348c1a68d1ea50f0ed4857528589c616d2941c03300e14a062a3854313a929462e285c314a12fbe1d58beea4ef006493b527f84920aba93ec19102d149ee0ca813a847306b41008238a4f322945e9812514d549de01683209cef021c10a82011ced49d6073807ea4e7127428884caa4e306ec11481e2831b03f40c6526f9f2a0ccc936c00b00223812935c2ed22ad49a61b6844aa4cf11b42235265846207a2931c45d228d1a2606a868900e53f962318fe4a4c30e7c1e6525f88b241fa92ec10d080d496e14f92598bae17c292bc5bf0be6451a92ac5af088e112c17d9156a0a7414c72850fda1fa121a929c3b506e51c1e1e283030afe1c1c2c452518992474c1c58d54a49f114c380524d8b6e117c79c524b849211640ba82b70cba3aac157502b8b6e117c815524980ae47ea21ec69b08794596380907f0d4e11848b282dca0c716e48314e93830a02340758e928c7b016c31e524789d60cf2922c3a505d20cc26e1c0fd1b853c9e0c08f26a48703540394e478b92391c30552419ca6479a766c53506e9346e22b8d1a9d7f058476648198692372a406c80d08ce2062733cebf1ccd48fe6b884171aed428622e85e49beb3ffc6fa90a0a0ab41542f1427384920adc1394f8f8f4e133a1bbc3771f1d48f611681c303f148ee27a91c6859305ec16451a98a7a46a28bec53d22f9447622e911ca08b14d4822509d8a7a42723ecc0d10fb142162f9908495ff17cc57f44398bee10e2428c5b910a13a3602e8e8ca4730d4c01c8070a46f012472c51198b72446291ac4510e5548ce02a8e31023d48c61198eeaa2ab116c8aa431f80aa0c7a917c0eb1d6948b6151819ca4571854805c23320153ee67dc85e2a45308dc16f4fbb8aba3eea8d6c5012359489e22983eb021a10143308c7ea44b089c819448588b21212911c4650e41488605a80b70ae9487e045809107314876046809108953f2622a8fc8a43704bc14b52198b5616b4083521789420c4c264521589a2132c250831e987b113c61e521389e616d243dc2bb10f5355624f8ff11aa9453e8a7845508b62d9a908c5dd09ed46fe22b914082df0fcc1fb816e9ff702d47fd4c23982646fc61151eba3d62d7a8fbc4a323ed483e1269004841707bc10551f984020b6a57fc5f90bea2bfa842c5f70bf22b9a6abc31307ea1042591c54d0a822c8a6aad1e523f133766bd90851aa9334e6698d7d19ba08246ab51fb812247ea4c4c2c105762622906c2bb055d482e22a8486a41316ac89d52078a0a25f2902c47d089147fe06491fe844308840fb520383de0ab28b7c0b322dd06360c68136a403473c77b51ff816e08f28fec1b503f90be617c83fca3f70bb401851f9893e474c8fbc01b005e43da8fac0f1025147ce1e991eca3e30be41b94f75852e3dd414951ef845e07928f6c2330af147ae58282b7153947a62db902aa3cf0aec16e51e5893e14e40da91d2a3c707bc10751e1a2ae112a8efc54d126d47764938969078624d28e1c5dd04a616d28ded1bd2385476e8e685b4a3b30aec51046d78dae14b28e4c8e511f60adc48948cba392232c46651d7852e475608085b49ba702d405982d49ba3374441d8dd2991b0d2c1ab8c8ca3a714e48e8c55503ed4736127825100613ed62db914b1f69094e12991cc9db7014476d51cf816a02dc2bc50818b6e42028e6c2550061472e1d783dea3930b0416388e68f0300543c051c7846207928b9c5bf22e5049e2df81269b93017c6e451c588ae47028e1caaf058e29228e0c3c3090d46fe2338c0e906711844194ec785763b1c1584a2785760b04513488b856e222a51dcaa3058e28ea8dec2c1057628ca8ddcaa708d2) (ReplayFast.packedGroup 6 0x1fc627a8cb9042e134c116855b1976021c0d78e051c1633241cf87eb9c42331a3f4c7e9198205ec0bf8cb51b8632ca3f4c1771e2d1f963ef8cbe8fc3053c65f47df82ee052409d47dd89ca41aa3dbc5f50f6d1f5e2a5854913d51f4e0f790628eb71d6c57d82b7152d1f365488b53056e2bd23e5c7cb14860b1c55547cb85820aec51647698eb60b043b447c98f92262c4d182c713911f264c489a1056e26d23e3c41b1116224220dc41b11051f168de91ea8f8329041638aa88f6f17dc2fc8ae08f63086431e47a1819e415a3cfc37d24c1003e0078330883721ec43e420f85760b045154015802a083c24485f108361e6615184288f1f171c8ca478b8282193236bc6d712511de60ae9274834b1224075815b031606923a4c0e71d31083e00a85510912083a36bc2c123b1181e53b8ad5056e2cda241cad914fe0adc59f441b802a15441d7841f0dae11d48b781911d750d761f68418841f16ac1d78e1d08fa45bc0c89268802b00542a78461041e3d4c1ae841f084a120c2f9841b0c0e1d5c3bc925b0e911dfe22e89cc8e93118430387570be61d2444e8895113621fc2dd83e909261c9c12488868ef32dcc5c487792232273a3bcc45b089e2d8c71a8b848e9311843038757122e17cc1f49199024a29543a4911913191d2622d844f149a38d452944838aa22e0c5c888a324b637dc52f443588b2117c5b3441b8b92457a158c5d72301083e2c7848305fa00542a784610aa2083c1ae841f086a106c44e88951146225c44c85cd0561106e2a8874917062e7c5dc8b9107d6069c2e686d90dca106c092925b14bd1d2611a87790e92181c3ab875f0db61abc0d382e116191de65bd8b730b9a181c3af86af16123b2455947498b8e2dec5cb81a70dc62c4c0618ab88563181c7fc81a6841f154421282b0802b00542a9910d0b1e1d241074769857628ba107c54f1e86083c3b487e30eea372c1a48cae8eeb0d341a28ca48ed3163c2a78f43041e11343b48db5068a36923b4c3470696368a226c0e502ba01fa107c20f002a154c886858f089a32ac63c8749890640ca36bc41f08f919c612f8faa8907005c01492b30f160c8a226c20f0b1e039403f815d1b5910d62c78015083e11bc70c80df086a0db45fb82b8886b0e5c18e90991f550d762a882b18b1e44342a982b085733fc418e42b18ce211f2107c0150aa644342c78081206502ee656834f1b99005600a8425106900562a8876910220054406409588ba117c5e440818ef21dfc3b8877521be02541078081096202ec05c8091011e0234902879f0a8207bc2ab87b105aa0aec6c48d3f086a10dc3a442418a7e20e2107c7750a0a1e0a04ac77f0102437c3ba87990a16113427e820f0bee16dc95e854f0e5e3aac3bc92c3012a0584158420f8a7a152c3e5854f0f91030e3578ec881030204836878e812b4af415d85570f61020605780bb047a1b5c3e380810fea1dd440d8095041e030c048808d0f821edc83987d308920aec83c420f8ffa1fec3fc9073100e16fc83d40c381021b5c3e38091011a13e406184491ac6163a061c6d7103a025c06140f3853a3f52061c7e901021fd440d87750b6e1cb4340872f1d56215c045808f01e620fc6ec820f0fba071c1204095812a071c040881b0dae1f1c3fa87750b6e1cbc75588570116023c3b880c30ffe211c3f581ef1bb21f84120c29d19b9030e36b808110361f1c3ba84f90fea030a04ac6d70102206c3fa87c70eea16dc38086fb09f202543e290fb090d025636b808110361fd43e387750b6e1cb434084f9012a030e87d85b7018503ce959882a812b207c42387eb012e478a040c6d70f1e215c09f87750b6e02ec05c80af09064acc12087df059e413c3e687a10ef21dfc3b881ef0122022c040808f011a08dc04a87d71af902560f78d7f1a7a34a466c8d7d06ba05e4079809505720adc74647cd9062209440287f10fca214c3e6845b0fdb092415b905c8fbf02bc05d82412566215c045808f053a1f7c41292c10f9a025c66d47df90ae0a74047877f0f421dc411b877903de35ea3d0d2b30f41120e416882108b61fb42fc8ce110961dd42db88010e021bec40987df08b602440468449089611841f3848320a20f1c184884c9027338442587750b6e02440469073109e11242df82bb23051b5e36b878f20b20234048808f089616bc29c88128daf1b5c3c747df8fbe1dd2409c0bd017641cc2ba480b88ae45fa3efc8490a0e210a36bc08d01221124230844b07ce41b43ba90770fbe155c417850510161b5c409482f905e1b5c422508b878e121a725c1ef0c4b08dc312482d8eea20c4283882c99c3422c3ba4cd19bc2392c6ec47ef83de1fba415c54f25791fbe048808b011e023404b8ce119a20d7c0b087ee9037117422f8459103641dc415444d88a211344049077102548163d092b30f31211e3ba88472566153c42184fd1089212e7a8884a90470c5490f48218eea209428388208f8f208c3e388b490af02e4057819c90031dd4400850710091fb63ba87ed0a0e1fc2427c77510ae141c42750df8eea1e9428687828fbf02f405c8091011a481236bc4550122022c1cb921f077e0bf43ef467f8b72437a105c20b03de1b5c33f501f8a8e407a1c4c097071140667558dd89a17050468547ab89f20d3c63c47758f564b143ba80b9015e48b23c5c0bd0172)))) (q (q (ReplayFast.packedGroup 6 0x1b24320867d100e1a7c32c80ef00563144174889d03f215e465d86050c1e06bc15482c903e216d46ae816504e209ac24885410871227602f80070a460d942198a770b6a14cc44e4a778c1e11fa526c28f01fa32d404281cb02f6087465c805f005a03fc0808025003e001c06583370c861b24403865901de00ac6658a4d198e10dc72182a9197607e42918a5386ca0ba440d4a4d996a28b4520c44706f128b602f85230a6a22768d98cba866f0cdc66583a910370cfc6624337800e0cfc66283a119920cdc1d28cc6866f0cdc1ec83db22ae154423e4807851e03f465a817b043a32e402f8085020203fc0e580ad100e0e841cf8cc5198e13b438a480781fa32d40bd80850396087465c805f051e02b4012801f000e0e743f5d01701950cde2b985770a62183c2da428f803e009400380cd1002032c1d88cc88513148c0fc8cba843b206c10e421ba0760d920e5c2130056086c0f18289198a072c10d80ab01de0094003826904aa0a3c26984e90ac2158c4128ccd02020fec659847f19963c9c3a58651198e1afc29a833719760d2c4038cc8851f086c109802b03c90a2610d802d1139087601581e2825b0a3c09641cb8436084c077802b03960ec41dd83bd076e33246628ccb198e08740f58269103e0a2465984171e4e0a3e7149244851300ac10d8213043a07ac080828f0512330491e87ea843b072c2b584d3076e331c1de8ccb0776331410d821301de00ac00381f91976087466082d91b6209a4445c74b1965072e10d8213003e00940158007019607e465d821d198207940e5884a905f0794412c4ef2425086e65c821f1982086c65d802b1c75201e445821b19711fe6017833e8fd7087465d474d844e3ad2266c14b1d5109ee04382010d09001e3f5800704f633242668cc5018e0d4c31ccf311985001e13d8cc9000e0e7c66384cd0ff105de35183ca800f09ec66488010e9a001c65c8177105606140c48c6f196a3304042821f0c71200606b882e8e9b134c2668cc5018e0d02266c74d09991fae63780b310491d3613d8cc90742001c65c882b030a062c0c48c6f196a332c66080d7082e1d3213dc27b18de1de465f462d85e61f6a266c187196509ee13d8ccd018e02cc77e427b84f6035465e80c70166123c7b8427b899a001c65c817704f6331426a834f24de087c316427b800e32e426681771c42331c044818919821fac6599139005a09ec65f47eb843e09bc6f684d3205d18b60c48cc0899b062c66583a9198a0e9c3f544bba1ba331a19ac715198d04c606a882e825703547414007830e001a03cc2f70675001e65980b3018a01e40f18007247609a46628a4118de06140c58189196a403c6658cc102563c9a03cc0b3003604c44038078826331bc40081b3196e00dc0dd8cbb010e05dc0598185031232d466082a9043a04c45168f67199a33241ab80d7074618f2098ccbb196e32f410088ae825719243288ea10d7e04ac0d481b3037632dc65d81f10402392465e412b83ca48ec26984e9198a33341d4834f066d01d68168cba800f03140f284e9199a48ec66281e304d2134c0bb80b3000e01d4637834f0316332c1d4881b1966105c19b8e29025501d666680792162012426684bb10d5001e06281e3026232cc00384171001001e06281e3026232cc666826903ca134c0bb812b0ca2389c35f862d100e31bc1a78075000e0cd2520c13f00fd28be7b68cc4866f105c19b4a2d81663b4a515d271010e32ea4c4c26903c5228e06b863c913b13d419f489181d232f2445c215197a03b41d88ee883b70d3c26a81da9107019c14385b51d4a04046ef83fc90ff0e7c173836290fb006c0f2468b82b201fa334c2a902c918be659823b851233020e5c1cb01c631ba0e5c1ad038e13d466284e9199a134c06680b7006e0d3c0398f8b0c4e18a43178cc70cee03a4334868b197a08541009003039608ec29184bb0afa0bb4664838b06e921ee27a8cc490a703fc8ea484f826a32ca41ac4171069051e0c0817d196632d40a387b18f6231ba426c6b7102237bc6eb8cc509a613a419b834f1999212e65f8e89196d039603180e501952126043821d0d71029605280a907420e7c1d18cc5198e332c0488715244a1fc465e473182961cc2423cea5200d211665f8843850232ca41fc0fd026d20c60d5821701b20ef41db8ccb198e02241d08061103e20c435e8e9f1cfa1ae40eb818102fa09a4659814719691ec640f8061197a036401b80730c4e3a1c3d88cb9042e06ac0eb8269077a0edc6658cc7207e06040be8cb3200232d23d8c81f197a036401b80730c4e1adc1ce883f09a60ef41db8ccb198e022492284171966052c94f818d051232d4660817b0f6120fe76e83b7198d20e6071901718de207c01b882c906b04f46594831a48a20c470d8cb29063038c20b8ccb033f05640cf482f905631ba416c0d700e520ae0718825900e01fa410c0d90afa0f3a40fc34d068a31bc7858cc2903b14d43ca481b850232fa409c1310529204613e8cbe8023017c3218e050d9200441b2480d810e3712403c15d197d20161c58bee9003062c66547ff84d20b5a115c2171c0a42d40d78cb7045632ea3fece9718dd1fee07e8fbc8ff3388466247f58002002474047f189a6062c1dc806909ea139c65c8ccd042e02043f88ef5019633240718c6f06ae1fac044839f0c71) (q (ReplayFast.packedGroup 6 0x3cac14686bd0d7e39f4318821b024201da146c26b198a207c0058ccb105631bc0088cb3039601740ee828b02c60a2479592450fd2331a145c28b03ba08a465c80111966072c0778233045a330465d817f04de3bc2145c131051507760058ccb03ba04c40b1828b844e32f20eec0111966002c665828b02fe0774660428b85163304005828c851709ac6628011196608a465c805d039603bc137828b05121ae4746862b0cde04fc16c832d192607d41558cb685b3072c1148ded19710aae7578c6e85170a2c043822d19750a2e1148cb9002232cc02e81cb0d7219bc1168e79197508a611880ad196a0414081802b105d05961da92a882c7007c0128007019a200406583af1991002e0158165197208a4117898902ca32e4114822f002232cc0c0826b198a105c0568cb5020a040c0e580ef00563c9c32886bf02c63ab40438089001632ec663833909a61e540f58537051616d20b1c02b02c508a60b28cb900560aac1148131197a088c0b1c16309a60792114ccc104d63314077801119660aac793864b02ca32e40c0841700ba072c7568849197608a414442ab82ca32e4134802b051f08c40f1416582ca32f40088cb3030209ac6628417039603bc0038227051e0a24756826905550a260158087011212ec65d416582620044659818104d6331420b81cb0056053c26a8ccd02ca021c0448cbb198e08b486e4165802232cc0e58181197e09ac662841701de3a44756813f04d23c120a7cf9524da0ce2056c0ad003e00940038227051e053c07480ca829f00446598179010a09ac662805d03960e741db83bd0762190c6638ccb19921afc1748417103e0cc2056ccbd002232cc0568cb902ca09bc6608269029e0a220b2c16519790aa620b828d999607761de86131bd505960a78131051a09ac662801f004a001c0ee414f826202b465c8011196605e41358cc5039603bc0168007019208cc1168cc1197609bc154814f051a05941d483a5074210cc6658cc719920de42b48ee4855709bc1678cc082c709ac6628011196603bc00f8025000e033440080cb19920ebc1d58ccb0e96331a056c02b015a058c09887631979058e05682ab0056058c14642c9891211da155c26b198a007c012800707423324118922e815b00ac056822f1022078a056c0ad09d23332146c26b198a0044659808502f203bc0e58ead082e332c3508e8c815b33041358cc5003e00940038231015a07761ce83a10fd502b6008826b04620a3c27784d3196605e40428cc500ba072c077802d0032007c012802b000e190432180ad0ce61afc71381dd1e4e332c1de80cb202e0d2c19982e9198e0a34302847f07f6470c0f1428d8592207465d4289800e0b3a135c3bb1e8d08769238ccc83eb07d4039421ba48607d600281d683bb00ac4c4416384d2079a0a7c6570cde06bc13781d6802300b410d881b197e053c00882311972058c1168cbb1cf209a4003813a82c700441188cb900be03f465a8233198208b465d82a9035e089c65e813102c6032404281cb01de00b4336866f1d42195435c81f502ca0e9429181dc843700441188cb9045a32ec0d78227197a04c41198cc1019203f465a810101fe072c26984ed198a10e432d81d883bb10cc1bc8cc682c7004405a80fd196a007c012817d02f6332c0cb8cc08023009400f80070436032c06680111982087465c805f01fa32d4042810101fe072c016828d03ba148c1b28cc7055609ac19b85b50a660b6465d8269035e39e4336866f1d421b1435c81f502c60a22135c007002209ac66042ab800e03fc0808011198207741b28cc709a613b41558cc486cb14c413585b483bb0a34012801f000e086c06580cd0022330410e8cb9020203fc07e81cb005a47b42ba84d309da1f742bd8cc5199a0aac6638a4106ea0dec1ec8f21199209a41d0834b079a3b9c0ee42ab804a007c003821b0196033410e8cb903960e944159017103e185c637428d804a007c003821b019603340088cc1043a32e402f80fd196a021408080ff039600b401586110c2616d4665817d04e2331c1d384370c82190c73e86c9051207e476f8cba8513148c2528a5284e314c4520426b8c220a3416c421b84360eec662421b84e2332410e8cb904d6086c65d81af073a017c07e8cb5010a072c0778c5118a60ef41db8ccb198e05f421b881f05d202b435c86431c0a196474f86c909ae1364721924506ca0d8415584130a4e3bb2138c0b7002233040128f0884d7001c40084cd1991086e0088cc1043632fc13f87de84370e7410e8cb900be03f465a80850396190c364839d00560eec1de83b7198a332c663843705d2086a008c21d1972017c07e8cb5010a072c077802b02f60a3c403865900220e741dd83bd076e190c6628ccb198e1b2421b8e4305d20aa414483648023201c32c828f01fa32d40bd821d1972021408080ff039600ac003826b09a613b46628439197607e413885230a6a332c66383a9086e004221cc17b039603bc01681af055220346518165074a19b42198cc71d420de429181f484e307e429985350b6a112c53b426b804a007c00380cb100e196414780fd196a05ec10e8cb9020203fc077802d00560cdc526826b198e28b40fc8e1f197610cc334426b805a293419f8cc5051e03f465a8085039605ec10e8cb900be03fc0808025003e001c06583370c86) (ReplayFast.packedGroup 6 0x405a054c00101da32cc66080a9197209bc3b940a9945600066608001015232e205fc48b02c901a64158c6f0006033405b8073107201a2054c0a9010a32d4005800702d102a60768cb302fe000c066882b18de016c3618627015a02a409a8cc2815b405c00140a981da32cc0bf882b18de016c00180cd0d86189c05b80b1015e002c65f82790506019465b8037107218f4034ccc506ae0872032c1b3108d00e60748002800309a40768cb3198205fc00180cd016e20ac637901701d232f401c8cc31e6233141a6812d000200247ae9242807300e409a83530c7a189c0048e8703ad004600180cd105631bc02d814f017e33241a68f2b00020302001c065198a004400183b90376332a001c065198a00440018cb302fe33040bc8cb5011a01a40c081971995000e0328cc500d2000c65c800b000e04f413480a90c4e3a1c73c8cbb011e3482054c0ad19920194662882b18de04d431c4011815a33240548065198a00440018cb9042e20ac63781310242330c01c83530c7a1fd404484d3066904860328cc505d60194662833b015201946628011000632e409883b3198e022419f84d3024208ac660413580720d4c41640ad8152019466280690022000c65c8217105631bc098805b000e0eb41358081019608b465d8087015a1ae4406862b09a63e1c15540ad80ca331403483ad000e09ac04080cb046602b2090c0a90022000c65c8217105631bc098805b0016001c7028ded000a09a41378e75026a32ca056ccc1075a001c0c18ccb1e86382c24690ce81530e740328cc500d2001c0548ccb07460e9c6648cc71d2a1c542ad8efa815302a40328cc5002204c43f8902e80cb019405480ac80eb09a40058007027e0484427406580ca33244158c6f002204c40018cb9042e02fc03a826a824704fc005800702460a2a05fc4d504d502b60328cc90022000c65c8217105631bc0988cbf015a134c13580750752332c03281a5199102b60328cc90022000c65c8217105631bc003826b076213541a7879d0c361d446638ccb091a02b465d8ca31d0e189c7c38cc307160f7a056c815155901961948011000632e410b882b18de04c40038147069a0e840568cbb011e08b40658065196602fc3b0812d80b61b0c35c863d1e56189c337800500ee04940eb40bf82fe04b466040ad800600441948147001602b46608233017e04b46598f55011a32d40be8731199504b6119800702f232d40468837019502fe0018cb9035e021c1d0882b18de0d3400882170262016c00580070d861ae479586270cde01dc0eb813f024a0a2a056c003197206bc04383a1105631bc1a68011042e04c402d800b000e02b436186b90c4e19bc03b81d7027e09bc14540ad905631bc1a68011000632e410b81310016001c0bf8cb3015a075c743862700ee04fc09b40ad82fe32cc13487e4800708c40018cc900ce09ac00380811d69000e0338011105631bc00380ad199a02041ab80cb03ea0eec66280bf077a0edc0f58ccb198e09a41b28845082e04b492280030d7e18c406041f5999a21ec269839d105631bc1ab80110262001c1db8cc71dba3a7c35f86d50c62208403b84810ed902b627480ad198a004400381e5017e4292008c0111979058e1c583e081830d34416401180223b4c6664011905631bc00580070102004426980c119720cdc8268163196e00dc0fa8cc5069e01cc1db83bd0c4e331c66586b7248a32fc20b8843106907d6111833881830044040800709aa33141138f12802300443cd8011018207d40038f6a83eb1774034806709f23424032815b052d030600881f50182001c16b8557048507d64158c6f00ce32e40348cc500ca058c65980071982087c0bf80751dc60e8409f8ea9199104d609f813483b706f40f24075869e185a008c081105631bc0038011044e3324065880107760edc6628cc71dba1af473e81db1f1600dc65b904d1972328c03a41db800e02040088cc9105631bc1db8cc70776331476e86bf0c621af473e8e9f01120ef4665839d06ae2004113856b03b632e4279882d105631bc0058003007200dc6618cb71cde06cc4238269050e222a0edc82b18de001c73281db0ffe33020e9c2eb05e6330c66383510f3d03961db822701c9051e6628cb903a6051c65b41d3842e0184400839d016e002c00383b7077a331c665808905d2207c0dd86410d861ae473e86271d3e0cc441a826903ea1ff20ddc18101da32ca0a3c2350192001c41887b0817f08d41db8cc7077a332c40f82e9011206a40308801073a002c0038c5118a6074c0d981bb196e32ec10a8201028e09ec32086b9017e15f433e8e9f20060cc41998529106a105420984170cce32cc153823a828f0324003814706cb06040c1862e86730eec074800721490cde00380e91dd10b6613e82ce855711e4661428d893e133a145c13719650a26151886084d73334114c0eb0b0e0ec477d41dd85d61f6a0e5c14b026d058e0b1815b197d058e4008cc9000e3aa2076c7e10016001c09b40ad89d61fe40f2401f8d8605e47de8cb4802303b43a6400b805a09ac66280ad196a040c082800b073a0ea41d283a11996331c664844306f214c42da860f09121d92005c01f004a001c0058ccb05160ef4065901705160a240058ccb02c607741148cb904d633140088cb300ba072c00f80251056489440f8c6f197a))) (q (q (ReplayFast.packedGroup 6 0x38c74b48078576201a40dc0930ec920561e492cc90230adc21e480d84660b52403c2dd1d8a3af2400d12912111ffe2298aa6887b11740b083eb087a49fa056c0ad045e19ca3fec4591d711fe6568845f03a6116456347f588b20ca23f8c2b724fd1fae94686fb23811fa62d881da8fcb3e0c72081688fc3117459747df9e1e42c493a839a8fb7133c14692548f9b0f542c747cb8c2a063c16c47c7831e3e0a3d8c49f09963fc484c47a38f961f323cfc5c50b7e29fa3cdd1970ba22a72033c4630786019a08ccc231861044e089811900611e562a3915c8b4f15242d3457581d615d2115c50304551dd622a91128edb0d2c3ba436986d24ada364c5af0d911d9622c81748ec70e943d140e5812203920e5c18703951d8606792828b2700cc2c947518be643c23a6c5c123591d2e03192368e6316ec85d47258b761c92393c25523ad1bae29e907c8d9f17d487246c987f24822360c50b21a51af65c28b9f08ce2e4a34fce211eb20e5a34cc0531cb104a60bc812882c70eac0b14675845a14d40ff46738b563412337cf891b5114de24984fd0a6d19a62fc8dfe8ccf479c7628fc288af115c84544fb892601d427d904703ad196e15b86408cb30f2483446578b82195627e854b0bc90d66947830306b1192e2ea90b721b208c61188d188a6f14dc719464383be0712320c24904e918e62dd8fc48c5f0c1429b90108c37114c0b091688c2f406c2f145a788b63f8a090c5bb024116262db8f388b03151c39545758762002a29bd047097914ce22e810d0c463ff2296cde51d8a479a20cc5c907d2106437590948a53124c27f84da8a4f394c6d344f387e644840dc44d9863a0c8c028839683930584617403d8356082401e81c889af14f42a589c289ab3de42244211812e117c6f98210899b16e42dd8b78897714e423fc22d0aed11e6912858e8877123c73d443980aa4b1a20dc5150995076e14a8297045e076a20ac161056e31fc7d6927e88273e1414a43df82c249fa1ecc4550b7617e46ff916720fd0ef62fc82490e4d0eee03485af24d10ece15d860a875f3ea45bf830317990e7624985cd0b4d0e161f9836d1906104202cc49f00d20a3484b81b5009e016219ac4e924c90cc61988335125d0d96049820319b90cf600d802b023d0ce605a8f68866f00ac0178bfb1f8e0c8a19ad04b06620c0448f433380aa3d12198cca120950ca62fc870085ef176430a42d99e46185216bc2b7058e2c6a169c3a720290aae0c4900903450aa605780b903450a9e395859d09790a2e296869905590a1e126920f22650a0e0268ff281ef03dc0b6427b809a027213cc2f7067d09be1fd83f91bf909ae5138a3c8487308c61c423b847613ec281891e84772484284896c845713fc4b8422788ae0f0c36091c0844700bc10ec22d03ed086e015801903a1085e2fc9146841714547f680571ea507d615b8fb883d715547a641d7861216220e9c317082106ee126829d022e099a0d7c5990b2a11747e241a58b8625220c1c45f0a8a1caa0a7c825052d051e1cd839705da0de2098c54522c1048622e8120824708dc91491710b0104860868fc481db02441da9030800f001c6748cd50402338a058cd331a22050464840ad8b5616cc14a40ab88be1792054c0c503c9019e228853f06be0e1421d406580ce0192053c54d0d9d029629d9148811307bc9494077856a45ca03ac3e90612116c201406d85a638b42c7406986da14e202cc09b016a038471a81f88073117422c8c00803f16c42d482928023151c24b820a801b0e8c0c186c2801708cc81a400988361f1c16082c71109001e0038d81040e357a003c20904063562002c56f0aee0edc29c4003871e3e42000c001000603a465e82191982085465d8217197202ac0768cb3105631bc0028cc5000e189c154884c800f000c0748cbd000a331400082191982085c65c88391095001600082191982085465d8217197220446f74001800602c400080a5202d00060028cb90002000c05a800705b232fa002c007000a32dc0d58003016a00040048f1d0c4d00260028cb7105631bc01b8003016e405c09a80c100d2330a002c003016220ac637800b001a405c0048627026a330c00286750cde39f435f8011010e022465d92a1198d00464158c6f000603b46599017026a330c066805b0d7230640918ccb1a3a33141a68f290181001600180ed196620ac637800d202e002431381351986015c00286d101d232f465f813f019a07640eb84d304d201d40928f0500223334662857d03a60cfa002c82b18de04d46618003016202bc00581a9000a00c406082eb19890026000882b18de03b46598003019a016c0058e87003e021c0428009197632d402c81d6801b00040768cb3000602d4003800d0072060478b8cca807300e465e80ed1966000c06680b7105631bc02d86c30d7239d46e486270cde001403b81d9065a28ba006c0ed1966000c066882b18de021c04280a7197632d402c800c80d33cc466240018006224400180cd105631bc02d80ed196633040bf80a90d7219bc3618627016e04846618001197209bc7718ded043602b4269806d01820cf46624001800220ac6378069006e32dc0d98003025b02d40f14069800203b46598cc102fe20ac637805b0006033405486c30c4e048466180b5202e34640348cb68243000c4158c6f026a) (ReplayFast.packedGroup 6 0x2adc55a8abf089e26942a587230e561cdc8778ab8841b245c10684cd0b4623a427c90bd053e249439192810c7243e448d88fd119e08dc22782b71bfd18e63918b951622275452a844f056e407a2d1c20d0482133455e85a3172a2e6c58689d10a861c8c22e871e8b471c8c1f5844f1972168c58b89db0a9618e452d82490fda2eec0b087f10d2e15845da8493194918e614f844f07d61c8c39686390e1204247ea81c722f23ffc30dcbbb0ac22ed22d1c543089e0fac391872d0e5e1c247268eab02c2186c7cb846106b63bac15a9069055e0efc2d18fb3097932e62278723175a2c444ea92810e3d2ea615b87fc957b2adc55a8abd153e150c22787230e3e2692449c0511dfd11461de84b7034d083648b8241099a11444498ba9172a2e6c5ce8b0d173211742a185070e461cb471186810c420bf44e8823703de376c1068ecb077e32ae049835b07292ea6058892708a2247c227872317522eec29e91e8975313345d4891e912713346558ab688a31334449845117362e7465bc45d195d11464498451196b150c5dbc54b13b5114605884cd112611445db844f19671c8c8f44caf8e4640da5d4c72317511146493844f08a12ede2b08bb6995b17142f24cab8e462ad455e8abf1753113c81b4893912615845d44893972a2eb45d7844f0e46409c2e092810bc9090648a8917048213346558893123532ae2ab8b9508b62ea42a88bab092e0d7c29f8723215532962e786f496f713f449048938a921c8c652467f88a2155c5bd44518e4644b43954241848224521ebc10d1125090648d824108a20f5c491424187ae23a4266824116f111461af84510cfd32961f5830908b64142120cbab172a0fac0b082408e1700ac38543d7899a0f5c5b28b6f16c2272c2a3844f066232aa1ebc5610e460f5c2668ca5122e1144649830919571c8c7f481a6994b324c2b084cd13aa2eb4588823b08a21c8c38f4ca3838632862b481f687af2e545ba8b9b172e0f5c22d8aac992715142a48bac809b0284846804d082131fe050908d009e0a3263cc36d1f5e112263ac51f1fe131be5c09191175d314e23685af0a621112628c5fb0b3a43bc27e90a2986f1e047814c31924a30be11b88b298231e5411b917a980331ec8b887949573155c55c47238bf223a22fec5fd090e1c8c6ed4bfb961e11b458d485390a604da5f7c5950b3e41525cfc3e90c711bf622c86fc8a0314045cf4bcd8b6610425e4c2b723f237625cfc5c10a76185a597c5f724692bee16087f68147028c03846238c462b8622e8e32896b12d4828457f8a7615fa56cc45306512ace2ed82a4955b16e48144aa988b2179254bca7717c529fe493897309fe25ea40cc76d195e20646e7406792d226044aa892712be019c49a44f78b6216b42d9917709ed29de29c822d1a45294e558850b15911db667f876d195520a618a8828947b128c0d984ca91070dfc3a24327a13a0c9c8d440e7811a3e32058c0b1234e33ec4b840b193063394493406385d602dc19d4049836601240588e07016a410c27484ef110601247038063015e09342ee889d1d5e26242da8ddf01ce02dc30e8dd30ac228f40a38f62947b012451e4a4d82c22c32441c063009206cc70380af016202d482184ef049a177444e84e9110628f626481d0888311041da91f08543175c1504a2f82c239a2516c5b90b76300a3cfc5c30f3d28ae6ef841093131774327496d82d6041a327c24d0c9d0a86150824d052925261f68b2c913b16d4448c3fb07f200c2424ca9916ba0adc580464d9306231c11b891089db127c11cc565097507ee2e090ef03f637d430b873b0472188406c857e83f7170480e41f18be617e458241ad9a1632220bfcd3103f60a4a09ec3b71d99023e0478d2c825b021474e412b8166031c1f14105982230da081c46508c62e4206acde9213d02968208fa5014902c60968e06807f1174879403b9a2200ec7c28d4b007e02c47ea403f80763e146a58d11007e03fc13380b19e0205c4678403f8076061c09e403b807e364401d8d331e023bfc30e8d6504ce3f5400c8c91016216b47be8d4b01aa366c0c481bf0556122c16c40d58256189c33b80d518ea35d46988d83035a08040f8403f807634cc6888ea304ce3f54127861d044202c46c1900d1b3619347618d7480773444678803b04ce09447be803e807700ec6c8806f81d23bda01dcff5007500fe0b88d4a807733c468881711a960614448806f1b06080c688803b01a218dc04c837b02e2352c7be8103030a05ac082802d003208540418d3300ba13b46d4889d02fe222c0c08db3088636bc01f8da3098a0c820bfc8911a2234cc07885b5109209a42ed8e8d02fe06046cd8db30916397244ec3a9074a36cc2218dae9093360c02e8f231b3605fc3e488490752183c6d944ed820604140168e211ef213b47ad406f8c5622740378c90913b06140718f10912304fc75980b09117021c10a86b8910b0f542c7839701be213243dd13708b23f2a427cea7207121361cb858d0725212e4258be70a9a2832425c54b0a9227a2422d189141a150461f48438a8a1cba41cc4ff09264a3a41bc5db08da185241ac3f307ea15841bc48318a3e3eaa417c1610fe120b62dc8543065105260a481a0905716e471147178d2a1bbc15785a50e2d1a4e15b86930fe1207e23084848df3454c37c8484903b)) (q (ReplayFast.packedGroup 6 0x12e63c08f9287cb1e047ce41978f02065a1ecc7811bf9032e3c080ca80631e0401843d78f02377a106c7811bc506962a4854316dd04862368fcc80eb245c48f8121034a01d426683d9041a117448e8ab50b4e23f2106c7810ba6157423690730c2a48c42ab83af24ce05cc1fc83fb07aa08340e58e390312163c7c985ef073619cc43e8322875f063c0b483fb0fc905ce23692672356112203ac07516f20694090855116fa14f45c084cd075e2ddc22c867e80eb069409080750aa20ebc22e88e9099a1c8c1eb8173171e2e9c5de83e90a7a4b3482883bf05fa0e4c1ad8ecb03de27720b9c45d0e462ad4395873702e50f5e0d2812100ea0ebc22e84cd0e462ebc5d08b890a660fa42e1889b0aa227545d58541259a41447e285e520420efc17e810909f229541cd858f1d4603ca1d7c78120e610b40cd81991f7501d609084cd00ea2de45b085491702117c33f4075824223a426683af07b201d20b9d0ef0ec901d60b9845d0e461cac36e873707ae43bc2ab807487b3154409043d78b462dc203acb6b00ea2e2a1d7c45d175e2da45c485c313aa153410b41738a9214f45b64121922e249447e83e502e642f427c812111d2133494083af116608dc1ec43af88ba1c8c38f89d282e704843cc83e482430ebc1f281a508da10941eb812111422e3422e810d1ffa1b7c37187110cca05cc0af844906b60db48d48bba82430f9425c90bd034a23a41d783d70ba611b430a82b5084a133439185430c36225c22e81210e5e3aac25b461b89f20fa42a1846d084a186c446845d021a3ff436f86e30e2219940b9815f08920d6c1b691a91629186e2e9846d0c2a0ad4212861b0e463f1480f810d10ed12e61f285d3034a11b430a82b5084a23a425c88a1171a11740868ffd0db20a7c346864114b512e61f281a511d20f5c266845d09711bae24a81ef0515186e608877e8973150c2e9846d0c2a0ad421287230972218439185430e561a4439188fd053e407c320898c89733ae458543d7884a1c8c5d68b8911364a0422a43af87ca23a40d284cd123e0f5c5bf8b6f075e324c22d84b9162e2e942d3c72322c912e65b785d308da185421282b5171a22841f480750dbe1b64384868d0c82296c964845b0dd6434430d43d787ae115e22e845f16c10f5e48b891f034a0f5c2368461099a1c8c2a1872b0dba1c0437d8457090a2d9a22bc0751a362e1a1ebc917099a069447483e5123e0f5c39185430e021bec25c8b0708ae2c3a25cc1a511d20f9448f84cd1dd60ad4391901f1396150c391872f1d563bac15a830920a20f9c2d29103055d0f5e77582b50a861c8c21283d716c22c245b9889510861a34380871b0c82293c14f90bd09f21e544e643d79dd60ad42a187230e5e3aac25b905106120f5c5b144b787ce1694853926687af1c8c39586dd07d201d41eb8fc488ab0fa409043e591d20694266891f0b4e0f945df854317021c8c58c84b7174e115438086fb103e150c3918b81174e115438086a70dea29742ed84b88deb1c8c3978eab04921fc46ec815f03da111c1dd8b8f07ce37ec5de44b796322e04236845d105a12dc35385bd0973185415a922913b90916236836d18a63f3422480690b56091430a44b788da2c642a187230e021cac39786a71d5612dc52e85db0c2a0ad416e44b78e4609243f88dd902be07b493383bb07ce2ef424a86f4896b170c1f48249096e12ce25a84b309721c9225bc5c307d217942f187350db60ef425b8e3287cb1be45bf81a5103611842368b8d0b8602c45d2845507c9206e37c881b0b862e3240dc0b10df22dfc26681a511d2247c2d3881b174a11543918bb70bc9206e4fc8b170e46206c52d85db0c2a0ad4606928b0ac22eec29e9262903727e46f087350d2a1fc46ec815f03da499c1dd83e7177612541de46f98df2247c28385430e46206c5bb8b73134b170c554481b9036170c4d28455170d269628385431965206e28385430e46428237cc1a5123e141c47486f91612206c2e18b72903711b42f1873f0d5e1f4c52785db0c2a0ad460647d3856e0b7237cc91f0e4611748ce463987ce11122d3c91f099a169c5bf8b611702117c65745a7923e1c8c2d3914f0c722dbc5df83af192619568288599228d18e626687230a8618e45b8880b174d18e6266914f195d169e39185a716de2efc4fc8c9320f5169e48f84cd196e150c266872316e2116c39586dd0b4701d45c743958b4e3c6a0d2c1a5122d09062498240834b0694474891b02c2247437c84631231090612485cf1e4a1fc20d2c8e9034a246c212922710c108368058eea834b083426681a516ea2de45c089cd0a96114c33f41a5841a09042d181a5223a13343918395172a2e744e88b930a964abc39a8638872b133432a83950a96274c0b086f908c6273a3b2c7230aae275c3e98bb28cab2e840b086f908c62e2231cd0ef15710e561f58723072a2e9c0b092cd187a1cbc30183bf05fa3934332843f19561d921cac3eb0e4630f439582fd0e6e43bc1ca83bf259a155c5d143958e46180c332872f1c9a058421f835b0aae0e5440d8ba2834b168c1068241099a154439189a5156a18e45ce89d1034a117432a8ab98aae2e5a55ac54b0a7a276231cc72302c218e24d2cb9513aa058439186390d2f15042a88baa8c73113c1f5872f20a2393417e843f06b62d622d1c20d099a) (ReplayFast.packedGroup 6 0x1b0448f4a2187e6320a4fcc3d70b692776059917493ab077c2ad49d3881a16d24e8c4090b6921de1f985b48d7b210c208455b87ae1bd21fcc15b02960a5a16ac21b07f9049e1fc83fb06ea3df422440778bba21dc2db8081049a049c03b89d1023603cc10d84f30aae228484286bd0ab6153c85f875705aa2094758806507ea013c8658be30e022f74285843493a3049c4e7c5e1085d0b5614e824d0bba0a4c14b819305a906362f08426824f0634230812710ed063603b842110ee156c27c818d139b39243e6418d900221dc2ab88a100ee153c7e1917305760ad439b824d139a063494e882507ee0fcc0b649cd8b6e323c4e68a529087047442140778bc210b443b829d0aae228412685dd029601dc14a447d88fa064422549cd97c62cbc47746bd91421af42858c0b12c5049e2ab8127114324a444fc50b12e9227626c8b5891371a642084899846a1f32259c45d0965225e2348e62912b27e460e44b387d212ca443c19b001521de2f080b0842315341084843822a00c2416c453145d095612a921a9037077c90847658eca0a1a3eac5f320c11e662f985f518811c5e07a82968de70b1c911846502c21c5c3ab42cf896a2ebc167807517822afc2dc8a5d0e460fb43cc8b9d0de62e023ccc45d0b724a6a390c45d08b22dda228c3eb08a112d603a80ab096a1c843ea8fc30e6a1ccc34a87990dd649fc8628a4c8fab01d449444b58e4201d405591730b6e01d43918ac117622e0c22e84b517211e668628a9e8e833f6458d472180ea297c5108667146d1af635e846508d22e1a379ca5d0d2e2c62375c2c71bce3aac37587208ddb049472346eb88c214bc93f46978a4e1a4c230852f82be323a23bc4650a4d0fb60b08453062d030e11b80c2862f1cbc755874085af32d49408bac848311742298b7481571b5c51b86d705ae2a7a049c1ef062d01d603a80ab0126174c120847707e60fb42798423053e093492d8fd50a26045409b81da88ef02ac23b891f0aa22ad42dc8723123a246c48c843f88c6497a120c0750156024c2e98241123e11dc1f682d908c2154421f4241923e02ac4748557048111de03a841f01250906120891a88e70adc375443f8b721c8c48e892308b214f483f43ed88e63bac0c78c8e8483058412043af88ee0b62120c5b90e4623f4467891912420fb4120431786be0fb40b090c1087d0b3e2a589dc8127249c04982cf0156210c18b432782c23e8218bc3170de50b3e04989d5174202ac34b84590e4645045c4409380ea10840498075112e170c44d889d10ee221c1678453139e226444f846d1f7e07bc3ea42cf912e170c10b8886812704fc217809308be114c03a813f01560b3c5d78b9d16e215441f9846d07aa2ef41b392671f7e0d6c19c80e71efe03a4208858f05fa13e419342cf8126114c03a8481015618144e782cf162a2c444db8a9f161a07bc5fd85571f7e2c4c1ad918b21dd0b3e04989cf08a6180403a80ab075e0b3c5c283f324ce155c7bf8b8b23361042167c4530c0204fc2e18de51da21cd411a87130aae0b3c1ea858f09f2206c17e839b16b20d6c8d48abb1732432423689cd14b10b3e22f82cf1562272c5b6846d03de461c7df43af8126114c03a80ab172a2adc864855107e629549338557030a176c3f24093912a228403a8abf0f322e3c4ee80ab012615441f9926708da20b42ab8a5d0bb60eba049c075157e1e645c789dd027e02ac5ce83ed139e2ef4416852f14ba2dc41ea855d028e024c4e684610dd9273e2a880aa875f0ebc30a49cd8bb618541668e569143225444e86f3914202aa297c6f30a5d22862dc87230e021cd46f290ef0aae2e2a44ec843015522563918baf1712170c8a380ab0d2e2752416c82d04922c5424a90669087154455a46e982c21ba23ccc15f02c2048c5ce431788b22472167c45308be2d92155c5d9094e16d20a7c11b01e5048e1f99266815701d40558123029e068415585db02960544079824d0c9e0a5c780818903661e44075839b062e0742155c075111a048c0a781a102a202ac15582a900ea0b3c2ec856b0f32099c30a818b09e611da3ccc5b30b620c3c0e98724859f4a2c48f8927123a32d422c8cb2848b16d47ed84090725053e03a80ab111a10842458339108e053c30a82f70bb615cc1228723123e2494493891b119e150c2299020829f01d409180ab08420ce42458847091e06243088791059e12e4057839707360bb4204831704a616d429882710ae63e140a7412380ea22340ad81a10916210c15a80b10f324a0409188fc834b02d470440ab80ea22340d280b10155224627484e125312236211887d883e0682055c723124e245448c85c30155211e05b80c70339210e5598614834b324c0d28b688f231e440d1447188e21852416c2b70fe2416c320481f856e42cc320481b8656446c5d94799962e30345df4123981a048c4ee47818f0228aa047c781011d039e3c080e68eff1e0444e47658f02224234cc7810d31044e3c081128aeb1e042ba44798f0211e2137c78104dd03b63c080ec866f1e0419b44a78f02129a392c78123b50a1e3c0828683d71e040f5471b8f023a52388c781108d1be63c0924880171e0400546f58f02470a33fc7811f8119ce3c0922e8ccb1e04749461b8f023eea2d3c78123f5168e3c091cc87a31e041e842538f02094a299c7812065))))) (q (q (q (ReplayFast.packedGroup 6 0x29ea099c4f9062a20a4268811502651d0604b8a5a8cab1414036806f12ee237446088f31002242a2c1c06d0d8101de5aa8541138101b627c807700da01bc2f082cf0b06254403687410caa1c8c0378a51228d2766160901e93970fdc1ec474180da01bc2ab88cf015645cc3a044358e4610d48a3496f92de272c29f89d892df15042a68b6c92a3117c48a489988be114c5ec47c788da1f1a3f1c9331bf223120e4c1c916051f1e3e3861480db01b44a847ab8f561f8c64f8351194d08f66468c91069e36a2036c07700de178404084f9047a449c8769217113244e40e68843084201b41528c8d091e00ea44dc45f08a6298a44cc081047a155c03b912706360bf427c849d112e43b403785b715fe07341eb879f113215644b7889b142e2f848a3489b80de16dc862860911362c8473f496fa27e11f4222489991b222b44f288d08f3326fc5a681ef155508f611e85570a1625bc2e287290e6a1e64533889917c6451c22f90c517d122662e284f91131299e34a8b53148726fc5a68089155525be285806f09f2290c54885bf12de226644c8ed093b7114c5eb496f80de142c4cb8a8b0a82299c22f9256847b142c45f823d12de258c2a085c50bea422203bc07713b6245a03bc07713b61954391806f119e17149314a5b821a00024edc07712a301bc286890f118a23844bf880111ed195632a8bbb0a82276a498c06f119d195629d854713b101de03b855700de24044a390c511a501de0378077224e0bf42ab879f0e521cd436d845d0caa22862cf84028cab195471988b90a822542304c8cb0c11024e1248092900307bc66840778bc202c42ab8076847b01bc46d40779142200403784b50a16431446d406f847a24c403785db00ee020427c9217049a07340e7884307ae16d42628780847b13e403b823d0ab601bc52d85e1010210bc54fc4710c360f6c7b5858e94b724c403b808114b62a7c12681cd039e0f5c33c855a953f296c498806f0bb601dc27c8557242e020425181cd238d274626289d094b701dc11e8a5a94bf0c442644813859a204a498c9310ab601bc2b0818d00de01dc11e824d0cf2020413785db1fb613e42b5824d0cf202042b684711fae0f4425c839694bb3d04529c56706e5275e8dc811e9387127485b82eb227524c6040807700de176c2ab89c3039a471c0e7824d156e00b4251893093ab239c0b08904938701dc037855714b624c62f0842c91372c8c45a853f1385044e1898112912f0c5426446d9964a15344e242418a82451a037c06f0ab6090403b849d0bba020427c9217099244ec0ef811284830904037855a848301dc27c849d09920bf42ee84cb039a093404081cf0efe1b6428682410e46245c459891b0a8e444236cc07709f2127426482fd0bba132c0e6824d0102073c3bf806f12ba26144a1845d07d6100c36c8de71136254c44b88f69257117c495489b91fa143448746fd89422ad20c9c5a90b6216bc0ed80f5026e03140c98a9e8d7b13e4268455b8ab6178467e455b8a1a14144bc44a3853a09541ec4287a3be232211ec49d20e1044e24e831b0ab501be27c806f012b4434724858e80df044c1ea8077077e13e403792170102025452f85f3047a0bf435e84c8847b16dc25189151bf222ca112cbb30a82275a099c4f9242e020426485af0b52226a04ac4f9242e02042ee912721da127402b89d480df01dc27c806f1aaa01dc27c81330942132417e806f1fe2044c143802d012a3f5c52f85f30b6e08942c783bf07a6128c2bc80c502d21bf2112c07709f204cc25084c905fa00bc0378ff102260a1c8e380951fae297c2f985b7044a08f414891ff1daa0efc7c284a30dfb112c52944a38b6e14144608df9126108f627c8077026601bc00e825f2429089603b8113050e13e411241338bc201dc089828700de020427c86fd0b6216a425191c7047a04cc2c783db1e120a4c14e842c826713e403b8113050e01bc37e823d026638c418f84c501e63d7c09b413389f201dc089828700de1bf425184d1039e097c099409588ae141404a423d8946471c24f85a90b620a6c11291f30b1d0896112823d23fe0f6c76a406f822613e403787cc850f020489390ed00ae297401682ef050d297689390ed00ae12742ee808109f244ec37e825303be1f34442877f0a9e156475183768d7b16bc25186bc826713e40998a5c94b70a7427c84cb0376296a54fc4a303ca007a52dc08109f22974097867e8dfb13247a484ca8227044c52d8a5f0b7e1ca437e873d0dfe2464558891c8dfb16fc2828a9f1576253c23386fc957b45bc7304abb8a0a2a7c1e1893094bb16c452e4a538be62454490892314a6246a55cc08109f21344265831b0cfd2ade04084f90cfe1c442644133810219fc09991c7101a007a52ec5a914b9044e08985e100ee020427c8431242e0c5441484c9156b128c421411380ee1784089842695673f244a74a5d852e297414a4ab188ce1212089c08109f2485c18a88290992128c0894a9f8a0a259252fd2071251297651e91ee94b7178403b912721da015c24e85dd010213e4213921713ab275489d4a59816e031c0d144718bb60b342384a55860215348284a538a7e0d7c8484a4f87aa439c442407780ee1b02526c02f003a074251bc45f178d28ae5158974820b04146104a2f991e0ed45104a2b89fa25f2360c6c116f6) (q (ReplayFast.packedGroup 6 0x4aec3e98ac6855b150429f90c9134d0766009811b00ee01b415681d90a8243244d741d98bea32b40ec85f50b6e200415b87fd14050ab62e285e30e6a17d42db853d092a446c65682fd1fc2104461283e70779029622d8bf280ef17141ca8077083a01b42f1873509ba137a03bc5c509ae0b1403685e30e6a1a5403b91270aae0bf42c180a5055a26f2052c6db15c101de2e2806d0bc61cd42fa8077137a15041f740778b8a01b42f187330dca1cec38785f5120211742f2806d0a8201dc05289b6858b100426b8b3100da17142f187350bea0b12200c53d09ae17d42e2806d0bc6446c39a890107de136c20085e489b71b6c22e8ffc84ef2ce413b44d7872a10762108012872b17d42e2806d0b6e178c39a873b0e661c3c3728395083a1f8455885e50a8213744dd89b70c46029417e912700ed1076009811b09ae10742fa806d0bc9135e2358fdd224510762a0841d0f720fc618a86fd061e272c208439580da17141ca87e10bea0fc21cac5c50026046c2fa806d072a0fc626b85e4872b11ac7f082fd22360fc2159c3110b450ab65528089167d08061f991e1191d004e00988df0026048c009890c824701b40fa88f48027004c03682b3055a0acc00985e1054a080403685e90e6a17d42db88ad0a824aec02f812311a20c541ea8a5f1c6e23548938f0f1c42233c46e832d0cdd080603686550bd21cfc35787350e261c142fa85b7115a017c46d92bb092a1d9c84e82e111a20bf410083d5230e0e4a159c01311990ab62f4873b0c4223843ca88ac82474a34469405f8a022362009c2ad002601b402f4013855a14ec009806d0b8a178c39a85f509b617142f187350e6e16dc2fa88b10b020e5422983150dfa0acc48240138026048c03689090ef617142f1873f0d5e31ec45f477b83ea2bc226fc5f509b74a34480401380da004c42f85c50bc61cfc35787d310b9004e03682ad0026017e2e285e30e7e1abc0fa8c7b115d010e81588ea802717142f187350e0a427486d80430e263e9c24a87330bea16dc3bd890311ce017c0094395a57623fa156c06d0246243c0fa88f6824701b415681230b8a178c39a85b7257617d40fa88af0a824a34656845311da23ac47786fd062a0ace1328fe0824701b42e285e3072a1cd434a885f1162150409184df1201048e4738249011207bc159891302be048c4ea43958b8a178c39a85f50b6e241c26d88b0865f0c4c2d142ad8b8a01b419785e30e6a1a541ca82ad03ea23c2156caab0f32290c12482ad05662d4c15a815f02c22d0c933846d0e9316ac30a4395865e01b42e285e30e6a16dc1ca857fa19223c21cac4d716921fd4555432f80da178415285c522360bf44e784b50e9201b42e2832f20ea378439a90c90e7e1abc3898705096a426c53f89a6865f14f42e285f500da178c39a87050e26427417e8501120e15fc1ca8b5906b63e6c946832e8e93297c1ea8b591e1e38843378345069232422bfc5c50bc61cd4382909d05fa17d429e871323d2114c4828fe1255a2882280c45923d10e56480839511fd137e086845d17de4a3226ec5410a76271220ec5410a7e26e2197caa303de26ea162c4d7251909b63a481fb86923252052c3e90b8a125c840832d09be09b420e405f8bc61cec387849709ba017c310857f0a020364052853b065e1ccc346907503f639dc1628640956326f459d84db8a824aba197c497065e136a37ecfd310461bf2548d05f0de23f4c37ec6fd0f4d29fe170820122f9074e2d981d28d831b0453f479b8b861e6a19bc027066d09c62d782708f8f16b43e34a8b831e05aa52fc3d5073512862508a5e945b16dc516430f87ea0c3a153c5b9054d2a0e2f98eb88c9717cc82940a788be029a0d7c591035d0e76288864a86cb16e41ce4235846a0d9219bc01b066d09c617d82708e0f15243834a7b9b4a36b41a28db494e736fc64e83491b7528be5108375018e3f445174a7180da1edc5e291e88f8f16cc3e39266864b3a9402a832493f317644fc4a6f8b6a3a94206831e94db1e8c2a587c893f3129c4fc4a6988a62b9a533c4531681252622985e48f9711742298a6e87e311645a4401384920ef41f880128cdb0fcc23687cb24cd186622989aa89fb1cec3108794893711644ca41d3849e210c0e985a287df4a34595427792922caa13ac46d2455087e57b84fd15e1076622c8ae880271a34092827504ee06ac10f81d90cda004c24d83ef0c3129962ec877e94c7114c5414a61805a0dd24edc45f13b5160e2c18b3694b7117422f8a5788a62f0a528c45d08be2f2a51bc45f125d285e03788e093cb0c2431147698b86171453c468989fa1d6a082cc0b02090b0e16186888eb71da43ad49cd8bf217d447a49c18b32451a4cdc45d146d16662cc85c50b8229cc5349115151123ce2e088f292ef29b459482b71599254622c845f14c924c622e845f17a124ae22e8b1c9247117422c8a708eb3117c22c892c8e430b043ac45838b0626ea32ac655132e14f44cd46558a82152c54545839546022459944d789ae443c5a6424188ba117c530422588ba24aa099c45d08b224ea036c06d0ab619544598133122a117c498892312de1c8c2db86030d3a23f43c288e8826701b427c8133149e157c4e6413380de01b432a8583026608942e087210e4622cc1208922844b1c843918a57044a4082479c5c30b8a) (ReplayFast.packedGroup 6 0xadc30f424192560904864845d08be2b0a090c46d024231e43a448898a8644644d890c9133922062e085c5151216542e085c5233a2a4a43cc8790a8e152c5a74879938a150c4df4655a27a45643e088790caa1e3c54a4879a32628ca3e0c88910f2220445488a5049207bc22f8c6120b90e160098589144644d4512871905fa0e1232ac2dd0d261a9c35481610d2a4a3434892930caa190434b8c0e841f295c10787c0877707b40af83ba8caf1d6c3e487190cad283e5f4854d141d2ac668f8c7c8fff2f9c6228b510ffe17cc78f4a6994d22fd45ef8b2713bf17cc3fe4809893e071440449d9a51a1a9a061c0c31886313c2dc89d881871f140f880c3188a2ac450e40c393b216e44ef8af3141a2d44061875e93b31f1412181f1209217cc5ab8c49152a2764508408980262d6c52489c701122aba559cc0513e22b4c53a878516692ac68c28b5e950b226426e84df1136189426d46238c0e09ac31187c493c724c44f1892a94e7103c2cc4a6994d62c9c1608bf48fff2d4454782c118891c662298719168e29a415b8a848e331c6416082c70ffd1c6638c8a3e9447493451148ab983e22ac0928a9c8487090c50c854314190d1e1a38a7289071c5419f802f090529fe53f87c495571c441334347868e325c1a78db6868f0d541a38c988c5f18bc0554aa18eb61f143d18a6d21a2452c8124a7fa3461cd438285b70eb61e8c5368a7f10720ca42c48acc9473312c8ab8c82939f004c50e8013189a2c145af87851539124624889ce93ab211c1a0462f8f461d6c4ea860714da289413584930c5d0cbe18d832e8a7f0bb429f4565894a159471785389447288c16382c11541288e51182bb14712a9657981ef14190ace18c82b29547296481e4a87a1ae0e6253fd12317c2116410749f393e62b2a532cd871ace081c67a49f3964e29ac4f4878517d91956602865515a5279e4f989e71b6e0d446de49f39b7e27cc6e0436b8956088e111836a94af2bb45a582b7150d289e05a80b70aed120e25591d284d7120c13582c7144e2a9241dc5f322b502ee05d8357107632a2521c161249528ee64e8dc1069a36fa505ca0b1486300a1b7c0130f8a0dba512c45d0c0d278622e845317fd12de22e84b693bf2bcc5a88c45236230ea303c607134f28ec15d82c114490dbe5798a8f187e09241b7498f8be617e462c8acd012e26d2379c54b0fae15244d3898f13c21bcc4ef421d843a14e2521c301060a2f9a505c303060a2f3a1b7caf320ba283208cc11908ea353c68a817119f10c3e18789ad24fa0dbc69749f5a32e4182344c7a30d121f124f9c3451b75279e1a583471b71278e160824093ab1d6c27f87a2939f16e487049ad805a26b24e5c371144126f62fb85f915c926ee2fb85f915b926de2fb85f915c526b61b8927c86d70dac29c49a98bf22bd249fc93f0a8e15142a189e2927f24fc505854d17c924fe2a4854b13cd090e2a3854b1885046661182430232118c60f41ad835a34aa486d059186d23d6263851c91db235438948e7914600ea46fd21707b1235620792328ef7015c3bd474d924e248448a874d124920f6459883d0a9a2452469c3930e2a1c4a191c02d0645228e45183c3079224ca451c967078a24b20c9c49d0325205e40b891c858b073426382c48dcb21cc37288e2907b2454493924d1251208e247871290330f84389481788ce24a2400c8011909203e02b83208c7b228c31e80cf19e1202614685a71e8120066b8834d1ae91fd62dd82108fcf043448b47d380aa275a308c6110bbd1eee02a83228f73259449f8ab312f91ece40b88090fce1eec3f7880e8f57131c3bd47a79b1e36341a48c868f3323cc2f2477b9f3e0c8a3b3c02d003a047a000c03500660002389c7ab10311bd6439895511c619bc0928d388cdf2554196897a847b08f437a45a18cde16848638c908deb32546da834d1b591b9609289548d0b2fe40928a7486b30f141ac465f8db6421a32ac1ef13e1168665883451915166602a8439005a047a25ec5bb0e5a1c2418284bd0b4241422c1cb590a7f211c1bc409b8f4e0c546ab90cb009e026c05b80e106f238da280d2bb14ad137e22f845313bd137622f84531589136e22f8453163d135e238846d09aa0edc1ba8173005a05a225bc4531659121e238856b0ada066c0654451a0da114c41e441d82c2309a100c3f304020bb422541afa00a129c37a405f835e1792009c01311be114402f801308ba234a02fc41d00da004c22886010bea017a228c01300da17d48f48541115910062cc85e482472f3413340138026048c20043f19046046c1f8440180262432153c5e30e6a1cdc38282a683b31b6c228407782c2393a009c1d9002601dc22e88b7100223b20ecc4010026171403b806d0bc61ccc6f385f5213e32b42a088b703b243244da41d98a8217142f187350d2a22bc15b87f103b205841f484b713e51006009807700da10048648ad0880317142f1873d0dfe1cd432f85f50bca4ac42a0840109ae12147d190c9181a3b4424383a30f660afc15e80d90d09135e2a089f5135a0fa40ec4401a19226a20ecc5c50b6e07621f7c49d14c90ab62d88251049e133c18883190061076666885250779004e00984210026046c0ec82ad0dfa208c1cac315039a0b160e78780855b01dc156807700da17d42e285e30e7e1abc39a85b70a02))) (q (q (ReplayFast.packedGroup 6 0x24d4493866f03de025c66f47418aa2004c42287b7087f257c4b4897312aa16e421f47058aa218460098093918e257c229809288d7257c4b4895508c611aa049c95f1302255447188f9012624d2033c01305fa019a2cec15b00f911ae4af894511c6204447c407792be251403b88f8883b26044a288e311f207bc2dd89ee843f24448978243137a21042dc888e83eb4a2c479889b08d6107410f85e5184a07d4531421f8c02087a235c87908d6179220ec8f30bc61cfc35787350d2a10742f28c2503ea31ec24d44dd927e13742f2441d9112150c20e85470fe2265a2b9c8f314b6075e2f185e50e6a17dc2ce85f913761c1456781d71589049e009849f104e0d6c2ad88f30bc61cd4377812712a625746ea8966824f23cc88e85e30e6a1cfc37786af114a17942a388bd117622e475f88ae802326044bd88c711f21934008407d90ae01f415282670ae610bc0938395843609d613a8f7d1381049e09383950859049e2a881268ae70a94133885700fa18442178741024215ca3a0d10513e628b449f928b0a320764636803f111e1d024f9d18f1fc11846308842e93970db484c46118ae60a94133885700fa09bc933900108da111424f8fcd06e216d421686111a2e3f8485884c71396244447c887311c60adc0d649cb8ab604f4308878b9b0a344c69a8d79192a1e2c6cf48ef89f23d4c03645018a0227a42a28a188dd3257c4aa88e30dd223e23ccc7990bee17e4477496d8a8e151445a407d80fa10ba37acf0d073512b68228a5c87af355c526407d80fa0a941338a4d1aae10b203ec42d00fa0a9413384ad07ae086c09c8013059e1b0428e833f0de90f5e1528267039a073c1ec83d7058a123c2c78f071ebe25b2256c013054a099c11f84ad251614643268d92895b07340e783d907ae3c1c4d5810680fb10b4152826700fa16bc2d4849f095a104410d8aaa80fb0a94133807d1396074402b89fd0821272e1528267039e0f641eb85b51e0e26ac90c407d854a099c00d81b5039a154429c85190e2a0b3c03e82a5091e08f2248c2670b6a071c24848a78a1212f2312cc43141a27c45a88af30c4a2a3a243d073090d21262b084d6905f151c38f481387a20e5a342c685114d1fb62ed88128e1315741bc4669937a1cb430187090d3a20ba259c021099d0f7e51682430e5a1c241ef8b5116ae36ac5ae43df945a090c39687091092180c34e83df0fda19a46248c1b15323ffc2e68249096519a66d58a9514220adc11b86688fdb2a3c1dd87ec90932be45798dab16010f7e5698a750776272a1b2c9bd1892306c5808c0718862a641ef83e906c920be1ef882f1be22d42417c82f13e50f7e580884915320f7c616482f9b5620ba4f0c0752516278451689bd0e5a1cac30187090dba1a745128b51167a404459a4a2593e63ffc417caf3151e20bc614426d9b5a36941368a7a944716c42d18319099d15ce42383390ae5283e38980749417320c1ba9157018e3f442234a03941631ba3edc7db099e023433f4a019f9e37624ffc46d1efe111c4fec5ab138927ce57c8c2b105e2a523f6cb51187e2bcc54787ed141927c65528c3e90ab03ac770417394b205ca420cbe715e62a3c61a8c29141a025c52148278a721fce2b48e2e8fdf28bc60b8a208f9f21543f987cf104e1fbc42049efa0321cba4f6ca770246159c857492b94a614e2447ceb9125621223a0c741111d0d96124869d06c9272e53a8c0513e21e1456941739c2248aa093c46d108e049c0b9844514c23df226dc9c714922c9c59e8aaf09b62d140498b5a938b122c9154741938e2c9c3a08b34938316ac93348398b7244f4301872d0d3a1c244f9928f1072125462349b78bf217d457e49b1938e29245ad8b27167a2d1404b812506be333a4d5c18502d52206580888116b924ae3018eb90d5e31ec4d982b7133d10564e389b3133e1054500488195321054616418f82d6063c0c886148a0315342a38bf087c316dc2f285e314a21174280873481830f842d04037806e0302010cea500410dce2d985ad14ee0bb43e38373250e031c16c461b88e2186a3ebc3b709a91f2e3eb8a0e844730dc11180308b03272c4214517986e145c2da802f1c29145e61b8031182e328429c44b7896e17a220ec41d0a8e24aa25bc517096e160427e8ad68b03117422989ec8a2f1cdc39585f70bf226dc55384fd1355090641b847108da0b2c7cc84d483b3004c2db8517048204843e5860110f2222444087290e6a1cfc39b86950d5e07644d88a8d0b02265a4d8ccd1056e1fc416d8205125705844fe41d98a86152c4f789ff03b226723e5c0130482048449592b50f96432425b492b9102451a120c93f04822702491d11d1136087a444c9230a86152c4d8421f843e220439491470e6a21e444490c91255087e10f85e923d21cd443c88891245226e2fb85f9137622949538ade8fc323cc28b85b70e521cd437787e1223a1c0443c88891136248c8648a811d7e29e23f0c695002616dc3f0870110f22224491892b07771fc41dd8dd8924726bc2a38af08fc32b443f090c91245145e2f085f9043e145c63648a58bf217dc4db89ab18f62a9a44dcc330a8e280a26ecbdd09ba448a2fec5f70bf226dc4d58ac5154e2b6c10f83c70bf9087e577821e9133136c26ec4df11321374452889a9257265c2a38a8c9153178428582ce914b) (ReplayFast.packedGroup 6 0x1d42b085510a3e208a21fc7f3083b16bc26783eb881210b21efc5db19450ebe1ee8a0e873724d404b88c686ef26042fa839a86bf2f9c614835f187d0dce2808935128a260c4af896906e616ec2fb8e8e86e7257c4aa846312d10da62b4856701950d9e4978963237e2532193ca2d137a238c47c8935128a257c4b9897b09260fac2e78249064d0d9655787fd15d50c9e184870284df25548a6894484b32a3c61481610d262d4210ec45f08a62f6a093cc3f15e630a45f3816106be14846a840118022155c09341d38a8e150c45f4127824e00442b081d283eb16bc13784ce83a7004c50989b7118e2514488845d0839049e09385570021063e47c895f0dca05846924127831e049c0e980110bb207d41f9923d0439089e836849d065e21da10ec23f142626dc463898312d2260447c864d124e0f240f78c5f259907d60c7812703a6284c0fa89b701260fc421f418f80221764093863f03a619b40c781d9847e231c4c088f90c9a257c0f781611a79074e093801282e7258c4d2894c824f158400840b9930225cc4c18935092a1c1c03a406792b223c44a6832712c5004600885b300ce02e409381d3002216b4093817283a70da490e81d31021049e00885ad138902e603380b90022093c2d8855106d60874945809106da074c5168127223a248c4de824304b22442093c011049e019c2d8821d06da0dac04881d306b602e42a88257059e076403b8973060a2512033c01106ca019c09382270aba204412885b324fa0e5469742278e0a049e1b28067002644944db80b92516189441c807480cf0d9405c80110b6609442a8806724fa0d6c048821f024e0d9c49f82270b2216544b489351016260a093c21f127e4a2c28c88f3044e43d40934227849e16047f082fd044d087e0ad82a480cf0d942a880b92516019c10f436580221f1c30880110f8e02e412785b10b5a16cc2a88ca1047e1464945837306ee244446383df075e13ec1b243df84ba4a5c003437787be02e400885510f8e0dda1efc373017200442a8893f2516146411f824f0f8e16b465085b30b620ebc12e9297000e137c3cc43af882227b41eb880e86e702e40088551127e4a2c3e382a5084228b42b98a5b122226f412cc3650e3e231a05cc01106e6096405c409b9fba026a05cc251049e16c42d685b30996133c18c83110b4e168c712851f011a02e483b844b075d0dce008825906e600441ef859c89b70bb488344158026105426d459d9022004c2d884cf065e41b43e7437386e60964008437380220dcc3e3861086e716c41b9828c89bb4acc197828c88d727ec04b8bd2886b079c19a8a3c84eb25b4462854d126500460088275084d1056009846a872b046c0d04011802209d408d842e84eb00444ff827486ef24fc945857284eb00440a8801104ca10b41ca8011086a147413a87cd110a47fc7ab855106ed09d61ca80110a3a1b0413a8109047e13740098911082a220427dc2371b251376008843506d60cfc1ca851d0d820b3c13a8a7304d910d63828011252e047408a8275072a08fc28c928b0c221374308928b0a320b3c79d84350e2a23b4701826c89bb34dc61b84ad800e1dc221ac2cf2516146429c8569205e07dc796826c872b00440a8839487bf3eac2a8851e8737251449a864d0fea231a1cac011072a099437e842c872b00441ca861108da10b4625811d04ca23543ed43958aa20044132883084eb098400841f590e644bc374896880fb26cc2fc88788073114c22e8938802316741338275002201f44138a2d038e146494581f50fc2090c01c866918da0f7a0fad28b0a3207d41b3c945130624d44bd897309f625520fad0f5127e23cc093cc6d0bc901f610d807d024e14743a083f31fc249f41c58094824f27cc382407d8436071c03e812707e649f41b6889a824f07d412189bd087d01f64f981c7127e01f44b991250b7219a203ed28b00cf23cc2fe84dc802309d400888270022167413381cf039a09d403e83f11aae154488380671fc23efc30789d080cf004c3e780670f01004613a859d04ce01f41b383f1024e071c0088911139611aa093c0131396049a1b3c275084e0d9c2ce827504ce071c7f089d105fa16f4113835b2132226a113c3950a0225a449a8227124d0e562db839507ba239c21a43958bf618044b6874d11461f8a1b3c59d04ce071c28f889b21321ec46ab84ac84eb1674133807d06ce086c5268395073609d41ea85510e12108444e439b80fa16741338367072a293410d839b08da15448838fb124f90e6e03e859d04ce0d9c3828395838e0e541cd812111350e6e0e3842103b2090c4f04395872a24fc94581c7084215cc4f043678b3a099c03e888f084222941ea90770f0a11b4137844706ce066c78080e70736131c88647858aa2004c4db8981122225ec4aa88e3118e23e44a284970b9a09243c285bb222e3c92452d1050e0a41cc236826f0aa2111400991fd0e2a19ba447c59d04ce071c447889b802600460088982911f01f42ce842104ce127c84c888f024231d2447c59d04ce42641ad807d0842223c28f8f5305fa0e3c03b851f0ab6344c6798171033205ac6a6488f8b3a099c84c849f00fa108463a4879933e26cc4e38ba9140921064b9895511f224d44a283e90bf24452413c5511023004c4e689811222231c01c8541083919be4c088c711f2)) (q (ReplayFast.packedGroup 6 0x1052035c06b1aae3e3c18d8031086a450a035c04f04ce05b400b806b00cf019c00b81bf054a177c0ae82cf0d82147413c8a7f068d019e0df908d00ce1f1408c4067a10a019c37987591f69020679691d080d7005c2ef806b002e177c6ab8f8f063600c420481c2809f099c04080ad009e184400b81bf054a177c05e84ab067e0b3c28e831d0c5e03060ab8346817b16d417c8538815b005c2ef804f0117009c3084081802e177c040808b0c7e013c69b809b8b6a0ff43858c1723a5022e00b928b127e013c52d80c30f3e075a040c0170bbe013c035c02723ee07f2027d1a504cd009e24f84b2802f005c2ab808a802f00442ed806b0116020400b8027090e109a013c11b09e6089c7f04017804e020400b808b002201ac2ed824d104a13bc27a85611fb6013c04d801701160044126806b010220942ed829d004e13bc27a85611fb6013c056856b03c21fb40b7812f0c9e19cc7808887028e049a027c049017a3ac40278057073210841d740bd93a21322013c01709d2022a00bc01704ca020200bc01100d60a742ed82550102022c12680bd004e05bc52683fd0182005c0dc40c180220934045806b053a176c12a8027010202f40b78a4d07fa44c42b08a090f6e071c1558711009e432c01c837700da030424881728183022c05e8561002201ac04081c7053a09342ed8255004e05bc52683fd0556013c898871121961d2c1bb806d00720a4c1658e2f0fda05ac2b5807500f21db4060416f893a05bc2644027817a0044040808b0bb605fc013801703a212744e184c882ff0044035829d049a02041eb808b017a176c12a913b0b5e12a43888410817b02040458011049a02f40bf8027002e02b433c81d082ff022c008824d00d60a742ed8293017a15ac4438426824f0dcc3788a7081831bc43db81d90b6e079205ec01100d60a7412680810116176c0938027002e02bc05e8f5103a2131c1f880790f66381c0604127802201ac04083d70bb6128c29040818116004403580f30376044411f8127058a077c698817f01021d920bfc01100d60a74126808b037603cc08d811102fe1482162c01100d60a74079824d0589049e008806b053a176c12687ed011603cc16481df02360b5408881bb0a2e05fc5048d311fa2049a16ac0ad089507960f283e085930044126806b053a022c07982c5828a442a0bfc5db093a12cc26785611ec6121c0bf90590c860fba045c08b058a06ce0d991c6858b0044035827d82a203ca0f2d0691129076e33f877e82df1314010408b80d600442ed824d07f10206040808a8173123c2c7406b885a02e42ab806b0022176c05c855f02de079420581bc82df004412685db00d604541308f74817302e42164127945a076403684b6817310bc008824d0bb601ac20585b5047e047408a80b9094a44c433c89f90c7e074405885210117022c25640b980d604540088471026e102c2ed824d04c2076a056c02500520ff204dca4d05a901ae21780ad00d610ac04d80b9085a29342b580110ada11c42d785db049a0fcc20485610b063abc03c80750a4244ec3898eb1002e0f4205cc06b0136086c52680ad0856004405c884907f902e603580110136176c21580ad0ad609342048eaf00f201d42ab85211045026e0568561013610ac03580ad0ad6155c2b0801109ae02e421683f508120fdc46f833b1d5e02bc40c87b281730044056856109ae155c2b5806b0bb6093475784c7085a01e416280af0f66097c06040ad885e10ac2d780110bb609340568877085902b603580ad0856086c52680b907fa102419f8eaf104601d205cc06b085602e421640ad885601ac00885db0b5e11c442981cd04be16bc1269299015a079205cc0110bb609341fb851d0a3e07342af81e5095d01ae21783df0856004405c8fd5068610b42b584710b5e158420e85db07ea0fcc204816f106a44ec3db8075067609f42ab8615047e282405882c90e260e4c0358f0f000e137c8f48127142a28644f4849506b10d0e05c842b085a10242ab90d4817310bc2158011083a02e421684710bb6102490f80750a3a1f7c469848907a20b2c30a40b98022176c2158fd5049a02e42ae8343085a107420480750a3a208c93a844d0b1d02e621680110856107449f823f251614642ed85af07be09341fa83f3081201d413c892b0f6e13ec787800709be47a405c44fb8a32208a257c25f1ee910ae215842c887f02cc8a2442b885e10ac00885db049a10448c6843f037a112e41291c6887f0bf42158075002209342ed85b507be10fc22584a50aae08fc05884fb117e22e446192b9118d112e00885db049a3a9421584710b6a0f7c360844b1c7e12bc3f28137004e3cb4933829b0a7e0b2c44988128897314c2258551047d112e17e8551089613ee4498006889722fc46288bb1182231c6288453155910fe008824d0fba1472215c42f002209342ed85b5093e10ac26b809b813610b2215c011049a176c2da842b098a1044216442b885a0044126842b0bb616d424f847102d610fc22580af0f21112e54f8010887f1edc1ef81d9085a01b411f84d101362a448468007205622d2215c011049a176c2da84c109863e3c21643df8022176c1268d310c7e0f7c21585af253110ae00883df087e0fcc215847108da14d426a443f80220f7c21f8ca1003600ac01783fd081206844238e0f0676) (ReplayFast.packedGroup 6 0x9c37e85e1002e244c46488e511f6251c22e85c50bf20adc2f2810f040a3342035d2b30025013e564854d135d00fe27c8fab00d9009e027807d004e00fc420402780fa01ac027802704a2091c00b8089224a10840404089802e1f14425919703e2020421080890b722a3c5798b510d2e0962044c6030eaa0d9434e8461184614bc15740818f8a06fc09c82a50dca34aa03ec04f00fa009c12785b10102005c2d8803f099e0bf40f8826e8103005c0f885ff227a140426791d305fa0d6c49a80a7118d01f601385b1065e133a035c04f00cf005c4c3404f804e013c01585b30b5a16c4033801700d608942f980170f3e16dc082906080d7251c4ba893713ca255a033c013002e06fc5368a9701361c5418e82cf0a3a1b044f383470ef2367a015c04f0056005c0098421059e019c04d879f00d617cc3ac83670a161622035c7cb17c2085c47d40678f3e1b04033806b0eb21622035ca6d0d821ce2033c7cb14562f8406085e4809f009c02780170b6216b42d98013051a3eac27c8a7706b60bf403382fd0c461ce2033c79f12620a1c033404f89ba004a015c42d002600ac013804f04b6093c1528017037e094409c81232162153c0f3851d01021b043c5404f802600ac00b879f004e093c0278581018622644ed404f854a005c0df85b10b5a16cc53b812305fa02c42908e211b3e13dc550402b804e004c26e842c804f005c013802b00320284027808b007e07c403e8111037e1f141338089015a28b44258ef90e56180c36e869d00d628b43e281bf14060b3c0938cf5017a153c532836f156640444fd40bd8442055410488c680d7005c3e281bf00d502b600b802700320284045804f007e07c40df87c5011200b401590ed21ee127c0fe80170bbe028413c866e811308fc326850118c637fc67389c7012e2c9a03ec07d01ea005c044884b1df20572044c017054a06fc07a87c51a5622ac00c80a1023203ec016802b011243b40fe910714721f0432a89b08117013c00b8013023a02b40278027023a02f40888267002e06fc045411d804e004c0278e31051902f6027842c811348cc146407d854a099a027c02700320284016802b002e04541fb826708220a942108321009e01f487685df04f216d424f81fd0cdd013e00b8013093e3eac2da84e50bbd009e00b8027009e02f408e811f022e129c044812e82ab0c745018d94825f1f140df831d140605546cb4089802e1f140df81f1007e43b4097823f0c9a140463186030d3a273c6ff8088823f005c09c811f00aa055c425815d945a06fc15287c50ffe365c695927906121a120abc01721da046208ec0bd009e009c2168117094e08940098017021204bc009811d0be6153c49f879f228d047649887cb0f3e0472097c28d1f561394537411d8b6e1ca439a86db0e0217e42cf840515a9030e49f812e817b013c94b8027002e046c09c80c3017a04744c388f9109607c40df82a50f8a33ac6958c6924f2025c22f899f0dd61cba08cc1bf054a08fc08c411d804e013c061811d094e28841f980130b0226b4412813d038902f608d801721da06fc152823f017a046632687c51b1502f605e80128187009c027811b027205b40618118828f114c4b0412f8f3e42148a341198236005c152818f00261e7c152854f037e421449f80b10a42179438c8d9e8187013c30880bd881e0a32027c027002e013c05e80c30231049e18e8a031acd0466516803f03e2212c3978eab0e021a9c3e281bf063a280c6b389f5153a2c145af8bc91439030e00980ad815a153c112879f018504163d1826b0c0e188c39883090be617e456640c3816217942c480c18bf223ea05ec017037e127487684cf047e0bf48468623131e02f401f864d0a02318c6ff8b35229a2cf205ec017093a133c84681bf05fa188c4c790d909f216dc3cf85e30e6a02f41128700817b43b413a40938a0e2612027c267054a009c00b804f08423f841f9908d24fa024c03e854f09b501f63e281bf047e19342808c6319ce29a404b807c8127099c1528027009e0fcc93e835b061e3f8417e801708421e7c394873301260b3c19080ad017a25445f086eb0ff102f60339257113d02b6009809b8a9e24fa049c2fd21da2ae413a875900cf1ca439a86cb0bca495c2fc89b522022b32027c017037e42140b6804f043a1f14033884b0136153c049409b847e19346318dff168a2d7c59e91af164d019e8768f8f047e19348468ce71a8a05c4683404f84ce0a9400b879f0026013c03389db0a9e2262033c79f210a10848a38a6d0f961bcc0828752809f004c00b879f210a43b486c8f8f15720cd418d880903da09d454285e4804f013c00b85df004e026c056832500ce005c3e281bf04c2280c6cb4067802e06fc2ef832500ce09841988d96815b005c2ef8027009e026c05691f703b6007402a81f5141502b600b85df009e127c537828c8137047443b8c370fdd01ae18e806a81170c74033806b802e177c13c82cf0a3a0302033c7a314da1f243ad86070d12019c1c2830912ed019e3d18a6d0eb609ac30389e30a6d013e10f8266804f013c01380170bbe019c035842d022e184461b809a80d7005c842928b127e00e4200832680cf009c08e80170bbe184461b840b0b69013e01380170bbe022c08e867f13a6133a013c16d002e099c0278067009e005c2ef806b004e)))) (q (q (q (ReplayFast.packedGroup 6 0x3d942c742ab9172240c11b89528013215c004428d86ae0d2c64c40098012068213cc5d305b10026004841f0549094e7158e7a8013002412982a50bde0a32129c42904f20a9400482530bde0a9c18e82ab07a610ea155c9d50e250a9e7b287cc851b11343bc858e8457233c47e87511251076e47e8921109e24a2004c25304f208ac0ed8f192162146c152826104aa00240d0401980320c8a004c245037e123c5588009147509e61298075119e23f449089290582213a0edc76f04a609540ed82a50bda10a428d825704f2208a13ec9c50851076e43087e703b508ee22e886483b71c8c16b891703b62462115c22b047625e212ac87d0549094e152827d04aa094c2f68261051a097c21485151f56123c137428d8a2a107c197831306360c5420489d10b6a3eac33f826f220e45bc09d8f6f1ef2041a143ce2b207909f615285ef0ce2094c2b7427181663e0a004c009021a181a137d2010b1d096649288fd180222ca12ac2a50bde097c268425383420a94122c5d31389089e6778c71069233b2112cc811a960d346a4422199de31c41a68cf0843f343c63983491a19085e1d8857683fb35c41d48d7683eb01bc39c41e5941207920f5c51b0be1079e28885f083cb258c49e89710b76205209bc8bf046e25c208ac927126a25144aa88c707d22952054c24d0bae04dc054824d022907865798c2906be27c40b08d40814316a4050413188b604c20edc45d173d029605286d8817b153405e4105893e041205dc0bb1ba107662dd882e83af458c7a941d19bba151c29d88c283930c4418c82528247177409141c388b225a20aec95302ba25fa0ded22711ed029e12680a70c9d04de126819b022b099c10d8f751cd6410c14a80c5026d03062f980c0815302a408a840b037a3dd20cdc33d015302a48f787171ee902a614a829301523cfa0c8ca8707b9063e2a1854b118905ce2328956828f0c140a3416f8bae16bc2d9929882d70c0c415415d87d238f20abc543114d051e19685cd1c661b7c3878528824f171c19684671c89023e710869f073101a67e6806924d227740c8808e8247442c07a8f7481cb187437a40a79cd60a5a00fd2bf09c6007a045c0c5018e15e2008c1270bc212c4009801101ca048c2838093142e243c0a3895d08a6022c2a580a6828f12c40498507142e055447b41238bc20044091814702d6055a0a3c5e10022048c07285b9210a05740b785c50bc61cd434a81730a86051c3804173960607243f8416f8246178400888e482bb1784008891282af178400880e50bc61cec31087350d2a049c009812302ae05cc48941579536292c3ca89a08247048c2df85e100220394258815705a222242c487190c3219ac8dd84530c3e2b8a0abc1231d7a1cd42df80e502ae05740b78a630c3e22b2091c0130bc2004409384b102460fcc39c89a70c460c1425a4173877623ea0b7c5e10022039415d818e82bb16e451f8a47143e150c56c415782ae039607284b111510396009854f02de1784008914b0bc61cd4072815d0bc200445339085223223220aec16f01ca05cc2f080112296178c06a815c82e71784008914b0bc61cf437f819b02e626820aec5e10022057445840e58962178428e816f0022049c00983d50f9a221425a81bf090642147af80e50cae28ea0b7c5e10022004c093854f2296070c0b780130bc2153c008914b0bc61ccc6f388b1213e23220e1c36d096217842a7851d110a152c0e1897d0be62aa44b241c386da0cac17e8e35212e0a6400d801923a616bc93e415d8a96244c0ae890682df004c093836d096217842a7851d110a00448a585e30e6a1b6c0cd8999131a26844ca849b02de2644733877508c218e20cdc5e10022152c472815d11b105561dd869d02a9063e8428a31146a28a42a185bf129105fe4e482d1134505ce4ca8fe7132505be00983f31f9a11843e4866a82d71714472415d88b216220abcebd0e6a17cc88c85890a862672097c3f3024720cc7e6404f87e64aaa015c02b004e048c497402b804e048c51b802b00de009c09185e1002e013c2c48c150b8604bc2f2402b8bc2048c0138157133611440154157804e17840918017025e009c091804f0ed2451a027c5e1002e15340918027137e1f2c091802713ee14b402741558ebe427a097c5f31351048e2f08017024624dc093812300de23fc40388ea8247117c093854900de048c18187232055049e093812f0a162452097c12711a2171447f85e30e7e1abc2f08011211e24da093c549024e142c22f85e10022233c49485f32041049e22f85490bc2162400888e5018232b2045c5f30582022a091c5b7054e165c2ca9064823f0edc138411d8846005a08cc425002d043e43b8244820b161c92840fb8bf20fb2061c5dd112102f622d87ea815b03242764093812625d2053c8bf0a0e2312021c45b0602010a044c08913d502962a385451371010e2db80430e6a178c2ca915080871b6c02140a18b5e1fa204dc0a51811022e2db85bf20c102262a685451435020622f838680fb06640cd81ea80db0db425d8a2707622132021c8a10e01009e013827d0bc210b437e806d007e178400b873900fa1624021845f11fd010e2f982bb008501f6779854d11d60aec47f406d8dfa00fc2f0801711f624dc14385f92055009e01f80271d7a1ccc6f385bf0c11009e01f85e100d6) (ReplayFast.packedGroup 6 0x2dc05a85331ad602cc25c8cd701c6321400285ad0b660d2c0758d75019a0e0c01b8d3b00c21e840b882091a02354c07c80530d3206e417184b118ed018605980b5016e12e466b80e3190a02bc2998d6b000a16c42d6813f10a6349c0a08d0100c2082412e8d5280c303ac6ba838301b500de05980b5016e12e466b80eb1aea0e0c05785331ad6038c64280370e8a18cc358848b087e05942198060806f00142d685b3016a00da030c8031ae500de1018d231ad100361a3830c800b038c06e8cd701d635d40308d71074200341a580b7016a02bc64285331ad60014039803701be018c6b740df81d635d41d084610696033462e82e501be1a843b040df806618a431886b30d460c341e6820d079500de6b58d53006e3b3c3ec4063898e01d46f5400581ba321466b834b025a0dec00680dd19ae03ac6ba837f1ae60e0c6b7926b015e02dc05a85331ad60d2c36a8005078e37ac2a88924800b0dec06e8cd701d635d4006837f1ae611040308d7107420d2c06680b510420f3c6bc857b17ee01743ee85b50c1e0012030c00d016e3d0c2788078801b03ac6ba80b7016602d46bb83a3001a038c25c80e9190a335c6b580611ae2018c1628073869603ac6ba80cd1af2164c2be901280c700340308d71016602d405b80eb1aea12e40398cd680c302cc05a80b71aee12e466b80631ae601840318d73016602d405b84b919ae03a46b580df0412080c6a986751ad1037e05980b5016e12e466b80e3190a036e1a58745025a18da031c0eb1aea03a46b580b3016a02dc25c8cd701c632141d1834b05d20dfc03188830c6e18cc74f86b1248a118c1b0406381d635d41bf834b016a08241018d531ad207fc2918363025a1b1a006cd77001a35c406e8cd701c6018c1af8d7280c7038c642803301d635d41d1834b1d1601860748d6b01c63214041806101d635d41d1834b019a02dc059837b070601746b78d6905da08541ba852300c619ec750867d0c5618ec60c876102fa349c09f883f1a75018e101821500c207cc80181a91aa61be409682af02fa060469d80fd1a4d01761bd8383027a0bb46b74037990a00dc6a9400d81d635d46bb83a3001a018c6b982f303ba335c06d80df190a35ac10a805d1ad21b5409e862b071e04d20eecd77001a07740718c8483bb018c6b980eb1aea0e8c0ee834b00ba1b54096c62b0b25018e0758d75074604b436986c500c607760748d6a80c703ac6ba82191ada07740318d6e83bb200c2198437151634ea09ac1351add04b61a580eb1aea03341e5837f06fa335c6b780df03ba35aa006c00d01ba335a02ec34b01d635d4410862d1af100360758d751aee0e8c1a580cd016e020c0068d2700ba060436186d1079601ce1c18358801b020c0758d751aee0e8c06680e3190a016c039812d001a34ec3fd8d6c83bb20840ee8d7880e700cc1a580cd0c4e01ca1afcc85006603ac6ba83a306960dfc74543519c4235ca1a5c0eb1aea02dc1a5835f1af20d441ac435f858a0d2a1accf311add0d2e07580e310010d1e25880748633051479f41c98a22175c3c4849d063207242da877f147a1b220f5c29f03d50d0e2ea842c820f211c19c80e71c2e041a19fc54510150cde2c281c70d790cd62f9911e835713e42db850f035625bc760433189d206ca197c44324a50b3e1678d9a86532184211891683cf17540f34231893a14442ea823122750c9e92083b2864b381c0dd807e8647097c0134311853e0c3a145c2c705150bee2ea91090a2609f62b880090be104de09b8908848f30c417041ab8bc63af42e08bb880030004038416782ce2fdc1db84c9215e3fc41db910d0b1e0244074847901ce323a0b3c0910756091c24f8f531f5606ac85782ed04fa0f6c15c8555191e1c6c0b383d884fb0eac73d4247a1d620145f541ab8122091c0d58f6f0aaa0f92123c3ab1ea642bc237916e83cb244447c82bb130d06ae2a8910705da0bec2648515002d00f60d5803d2549057600b855704fa057485e85610546216c437885f10ba21c4725885882bb005c2f7801704fa155c9398267048e0c8c03a84f90ac228244e68325084604cc0f2831102ba250a192c85b10de217c42e885908e621aa191c0170232216c164885e862316e42a1865902ae24ea13ec017062204fc2e9827c862304fc43e8016861f0a8c00443098abe15b428d42f9853e3f5216bc93f0a9e2f8a056cf41015a38ba098c3e902610b5671092911e320e4a164c2690bd617bc20f8dc7091e27147838847037e08ac16481ad1912366c6958767024a0cec48c82cf869a3662164c86110ce2174432823b10ea0b243ab909e85930b3c23488690b760fa42e886950db60ca416483bc859f16ec15b824907d217446d38755087a192c3ab88690d2a1b6c164d29322aa1494431815510dd0b16273902e855f0344445428f8d5e479c4744257873e0df43a742558d62200a007c6470d6e105c1d4800f0c8906260c4818b1dd508ae46591c88013097c12a8008841b116442840098ede095c00441bd92ba06f44a1405188d21062004c2a5001217bc10684290baa014415280090bde083411584290baa211c24780790e2508362ea84d113860cdc14740519d4a0cdc18e8f4500a21a7c10685b5094a0064423848f09163df452084d884570abc16b8075099a245c22e822a855f10a424782a50bde)) (q (ReplayFast.packedGroup 6 0x82c24f92b3099e0c6c03e842c808b3834038851509f2011400b883c80e7117c2a6872a808b01c428a854f093e154c1a092b30aa2161c03e842d00e6009c2678313081201142de872480e7131c12f85a080e33eac0b3909880c709441ec8a2280bb22141b68a4e80b731548828c5a809728ec1468dbd069e326a023d20b01b20b82022c9871222465447c40378bd23f0c04940358f1249cc1ce80571e5d009615d81f4800b125c002400d88da08cc30a40058a8207bc124828a800729146cf4001800a00d46ba8003000235dc0c58f14800700d46ba8003004a0cec17a8341001a35bc0478c85008e00141aa8d79091e0f8c20880908003000c012833b003a023c642803700021d8477f8cd6800300046b983a7008a000c012833b005a00346b782e70c4e1ac41b082d3086605b469d40458006009419d801d001a35bc0008d73000a0dec1c0809d19ad00d60008d73001a35bc17380471a02023c6428035006e035c1a9923900ba0df463b86270c52120425886b100b601d440181031aed00960068d6f011e321400180011ae600dc1d683b91aea35dc1a9923900ba2464313846304a9003603180038006011c00281cb0296009408080ff020d000e6b880051a4e000c0068417033e35da006c045000235cc6b8800d0c921b143b18433009635dc21b89ab1a75012e0c58005215900366b88d27008e340407880370c8a04a49518d771a7635b4002808d032d000e6938d71000235cc0238d01006e321401a8003001a01fc922400d990a012c6b84003800632140228d271ae2105c6bb800d009720041a782291af10036245818b008e340401a80011ae635c401b800d1aea035c03886270d6201cc3b1400d9ae200046b980371c26012c21983910ec6335c363862b0ec1000e0238d01190a00d40228d2701e200046b98d7105d20e9401b8d6f0e3a000c6bb818b091602646ba8e131ede10cc3b186c70d6a003204cc18b000235cc01b92390c4e1ac44018073886645b2025c00500e501160238d011a4e03c40008d731ae20e9401b800506f602646ba804b1ade0e0466b80450e3a000c0398d7680ff1aec35f8e270c62028c8fa404b9a4e02646ba837b1ae201fc0258cd680e712348e5404b80963c2c642404b800235cc01b848f07ba01cc025834f0b0e35e203fc07f01330dec0008d7306fe0df466b908d1add0246289842680ff3b6c6ba405b8d661b141be8803061a10cc258807508e9014e23e8474801f144c8414001801e335c00083ab071a10ea000cd7500fe00dc0008d6f011e321491c862b01ae016c00280531a4e052c7c28187027634ec042809102fa05ec6bb8d6d076a03b41658dea81230e8404880050d72084c1db80ca80a70e840298037000235bc0478c852472189c323862b01ae016c00286451aee122c0b280ed1a76084c04281790d71014e0238d0101de03c4029408f800a1a2a007c0471a02003c0b88d3a801f020c0238d01006e3e1469380f1017e35dc0c0800f0cca084c7108d7103fa105c74880cf01a232146b581591c01003e7c28d27017e35dc0238d0101e200046b780371aea003c03fce211ae1003e1a283a10007191420b86510d7e3d3a000c0471a0200dc0018cd71c4235c403f8d7501a605c469d8f0b190a200400086271f0a349c00780bf1aed000e002800280ff0eac1c5843a80e7001479b91cb247d018e175913880bb48e476b8256808f01cc03f80471ade103c175808f063d011e0318047091e35d2023c073000a011c642805d073e0d42039c00500c6011c6428481006e35c404c8d7510020e8406b805d1ade103c057837b07961b543158072815f01746b780d700c6120401b80051f220c7c66b82ed0ec235cc318837f02ed0266247806280bb018c240803700b901fe0028e7280bb48e431886a30e9e00141bd805c80e71d847398cd680c70e540a8842880bb0e0c13d8cd680973bbc3b04037827e00dc37b8d74806f04fc002819d006e04fc78781871a4e00dc64281411d6e340201bc0371ade018c0638f3100ba012c6938063031635dc1df8d711002105c48c404b806e35bc09f80050095018e09f80050339017609f80050d0d00de09f8005006e0d4c03f8c84806f00dc09f8f64806f00dc6428d6b19ae01741c186370d8e1d143ec82031aa635a40da8675045a07e46b9852310fd01760968c8480a7072c6934037827e001403f4033881e1f4a002c005016e02cc05a84b901d2335c6b58053006e18dc05980b5016e12e466b80e3190a00cc03980eb1aea03347bd8883013235bc6b9837b215d00de01b8d01016602d405b84b919ae038c6428005069618ac3b0814100c6349a01bc073006e35dc00280f71a7605f412e80b3016a02dc25c8cd70106038c642803301d235ac0758d75006e35dc1d1834b019a354c2c9863d041218a410a86351ad2220c04c805d1ae501ce01b80050b66111c138800480c703fc0e5406182a63cea01bc0050b6216b405980e3190a00dc6b78061027e214c693814109163404207842880c300dc6b780af016e02d42998d6b016612e466b80e3190a00142d685b3069603ac6ba87610c4e19dc030837b06fe35cc176832f22ae34ec29181711a0203e402a80310d3207046a990031ad1014e104805280c30d2c3b086290c6a001405a87a10fb2014e1018d531ad206dc0fb4037815e) (ReplayFast.packedGroup 6 0x46c4a189250046259c2dd810900b22384124890f056e17e422c803f13061e9412d8265118a02f482e893312fe017c486822312e2133c0f3843505fa071420381ed1401018e01f89830546018c211894280c7231402c88e10492243c15b85f90046259c22c89250f4a16ec05e905d126625fc1b5805f12e2018c13389cb213225741ad81611f2e1a6c93f405f8046259c49288c5017a24cc2dd8459060a063c92f9051187a11841f38fcd12b9016648789530046259c22c803f1306175c14f824d0f4a01644ae805f05ba1a9c35286ad0db6379c37f860b090a261423090bd1dd60b3447b85f900ea3f5419888c5052e135488c8f85023e305c4b8872707b101d6011896702123f446d08c8f1285017e01f89830bae0a7c12682b505260a5447b82bb130a42f47758331032a0c647ea40598046259c7f286fb0dde3afc47b403f8046259c2f08017130a254c233803f012a1ccc6f3890f1cc623da01fc5e1002e26144a988e10046259c390890e8047017c48788e1007e0164438807912ba005c4c288c50842250c01190b908d2254a01fc03f130a046402f88e1121e174c00482c90be100fe02f88e1121e01d4438803f11ed027622f809c815f113c7b040a38952206a04ec54d0711024e2a38fb680af015c3d5403f80f225740b0845300be238408c8985007e254a03cc421128623dc03c8425130501e62dd890f001a26142f9805f11c21784008801312e205540138933038e2314011821080bf01e40068985012621c4212805f1305024e4878079001a261402c88f712a6479c20f86a70cbe250a03cc079130a005c08c8871083e06f203cc95d08a6243c47b8161057639a44a940599306005c4c2807900b2250a03cc017130a260c03c8983002e024c6f289528127231401381cd039e26142f985b70f4a1cdc0398933062a09943c0407992e2004402fc06f121e201c47b40598b7e17cc086845d0bce3f0c4ae87350e7a1cfc36d86530d5e497417e805912e200441829119061601bc4878c0d05c20b0c0a1405988ba23bc02f81d100b209d203bd1e71caa196a03ac9530582423c35486910c8223da02dc6e30d5e423a005c05b123a23f4005892900f2246202dc077012601dc02d841f122d016e47e800b12522464843828f0dc5002e005805b027e068202dc05b051201da02dc00b123a01d402d80770f061c8c04c89250342054409f83290b760cfc48a82ad04cd002e03b800b1236109420f8861122e489c474409980ea145485e405b80b6026404e80770a2a22cc2a38924813b247c2a588b28133097c04c891700ee42f404e8077217a23f492c84250be21b5c1a181da813b246449488fd00ee24740d08afb0fee233c15a814b0541026647e8077062242f420f89291232247403cc32711d1016e03b805b00f2245c188892900ee107c48c891d14b246dc2e4881708b231ac41d407991fa1c8c03c84f901324a34353824680b723f403c84f9013224940e380770e4601d485e82631166016c4148c7b13b2245a04cc07724b6026449485d304f9026603b87230c0a027448c8425083e218422a891680f3071c03c892904b2026404ec91d08b224a447e80770e46246440b90e90a4e16e44678ff7123d026603b809905f6248204cc045123e23f47ff828f0e19024e212886080f3096403a80770ba6011428a85710341016e4598915012e1c8c03c823f00b6084203bc927002e24a447e866711d100d62888093224e01dc1898034812b01bc75e40938a2643b42508230812313f42f1403f858e39a2011c23711c2193400980910a9609d409b809311de00fc17e855b1bc2023c39a802312b9024e3268091040a08dc47085c50bc61cd434a8dd911ed024611b88e10c9a024411b864d012a24cc049845b24ad02560098011026e23bc01f82fd0ab6023c61e895c81230244049c017130902462e280d50bc5023e1b6856480ff08dc489407d891e0a1a03cc925185e23f203bc23121b1003600b800b801a15b4236856105ee15ac2ec9073083e10940c480cb0aea038c3e380790016135c0e4807500ee166414f85a080ef00342ec856b08da158420f90730ada062406582f70aea1f1c00584d7039201d403c80e3053e0be481185a0801b002c3e3846d001a11c42ed80771fa2323c130819a80ef20dc236847120e61f5c443400d802e002c2ed800d091e11b42389073083e1094817807718a60da409080e30f8e13542da83fb00fa0ae47f88a0e80fb17bc7ba904304cd01de005824120e6109420f85db008a186c3e384d701d203743e68a5f0bde3d1400c8f750036471a005c46d0016112422281850b560b62005c46d076e01dc00580b304f2005a005d07308da039c005874924cd01de2369231002d01c603f84c8808b01dc04784c700fa123c0488017011e02442878071008a108457f8093011e01dc40e84c704be0b142d04093924e115c0d54091891e145404a408f891e025203bc0770836145403fc5a900fe17c2046c1bf123209ac025407fa4b60c3a03bc07f21da009c4bd801700ee06640ac848f02b602344068c89205e0b3a046cbc116321e3c55f407f804e005c0f24077a1da005c038c045239e022c0ce4045808a0f54038807f11260e5c1b6835b0f9a131c18a851505fa009c03b407f808a127c267807d9e02297a038c5551c91011602281cf008a))) (q (q (ReplayFast.packedGroup 6 0x3416b8201220e00ac10e81e10b72079405b4007801a008400e801b049a42c4051802d01621774752802f0502484425292210b5e003411f918d1a6e00cc2c680071de500be21c878d04cd00b62ee8e6c804300b401f8021005a146c858801b05fa0074006802f004600c4019c27f0132012a018c1d31de6079401b873f0d5e00c41958c7b121500c609b897512123b24478402f804200b428d90b1003a01f411e402d804200b4006849f0add00b6010802d1fd642c4010802d003a0934006823d005e099c262803a805f0084016925b1eed00b628f84c70982175c01982f88043006c0108031005e145401640318042006c92d8a73005b011476c4021804201140d04021805a496c00d824d001a00c414280b900320c74218805d00ca008205cc01b00620a14016925b049a0034204842f0b6a019493b81ca80cb22142988a4e806300b492d90b1003a3f5411e918f07aa10ba016c02d005f00fc28e402d8036093426380450292099a00dc02d00620a7c00d802f0a3a147c022842e805f00b400680bf049a006c274929c80370194018829f005a0934006801b017202fc94e8d31005e224c05e402f805a00bc11f40bd801a001c46388b11de6303205cc031053e00b400d806521b202c4017cf650172068200dc031053e00b400d80bd0341006e016800d017e031c060840900624a24017801b00ca0934018829f005a0a6c2d484cb038a10bc190800d1eca211c3e6847e818f019401690b1003a00347b28893067206840fb848f000e3bcc02540c180620a7c016842c80cb097c018403b944e15bc10b83b102c608e2018c02d049a003406085dd22160a540ef92bf0062019406580c700764962018cea504ce015442189d70062127400c40cb83be17741268065085a031e089821a818300b412680c1052a0a442eb81b31eee099a060c02d001a02fe6e98e9a805b003405f8dd3010a0a7401685dd0bae0074060823d236a123c0d240bf805a17742eb80bf0183147428f88f5008a053c21340bf9b8e00b42ee829d0522007411e8151091e03cc0d29042817b01bc05e897a805b193c14e824d052e08bc00691b480530114213401da27200741268029005a0bd40d7902e817b140c3608045004502de4888a83130d02ce2f98316812b145404a40af89fe256a054d16b1175029e66e8235040e356a04cc0eb1e69021e46e897d129e259409286ed08ce169472840859d2e0c92041c0990eee0214043877d010616fc76340938a762f52041c77d0f5202140438093001a1f440418425014e1f0a041c0930ed61ea4042808301521f0c20f87bd0f7e117408683e9080a19840ba40a9812600343e88085010e029e7d1865d1d563f7c3da40938f52021404180931f4605d43c9845d083e1e1a049c6630d5a024c3b9908f013300343d740938f52021404180870bae02642bd8237012608fc34086ab05b60ad414f824d0826350a04cc099038e1ea42eb8085001a0a7c12682f90212008c7fb91090f2e03042dc854b10f61e4c20f84250335026601187a90106021c7fb910924b61e7427c87970a96124c34184be812b3fbc2f840759bb21d0c139405f801a25aa02cc911130e277c4b44057a32e1e6c60f403b898e408a00bc587042d003600b803b0232003414f8008801b00ec08c800d002e174c85e841f00ae093402c82f90ece066c0918e152509016601d8119002e42f402b824d00b2174c02f81eb066205bc3ee4057802e091401dc00b0132005c0d082a3217a174c2118059014e06240a5815115460aa401d83c9078a015c16c80750a22025202bc01703420a8c85e85d308460164309864f125a015c0ae82670566146a053c01703420a8c02c80a7205e056455185a0814f005c0d082a3217a01640ac8aa309ce168204cc059004501d6151814b02a2029c17c405f802e0a7c0f390bd049a174c0e684c3238e4a6202cc0170622371c00b90bd0a2a174c03a8059138a017a02cc0590129017e02f811d0341017e2a88017217a145403a82fd00be13e4099893d1056250203ac075077e005c04c85a1002e003c817405f802e003c817805e812b0934199902305f1017e00b90bd0a2a025403a83bf0132157418483ff00be0064871801703123df425c822502e2088202fc3ff002e174c02f4095802e01d41df85a1013101d600b90bd0b0e01d400b800f013200ec81780610b4101d600b90bd0a2a174c01d840f00bf096c199405186b611a4057402580ea025417d8025047601444358873002e004443a806f00be162204ac86d0016009411d886500a221ac0a3886680eb0684028886b0046009411d886500ea21d42f98157001501e6284800a80eb008c012823b00a221ac2a188650016014443585b9001a21a42fb87470dc24044433402580a221ac03a85e1002e21d442f8011004a217203ac87d10e50146028887303420114011800b0a1a219c2e188590122217a028c05100f221b2028c1a10016014443a800d10d217dc02280230a06107c432844f10b2076442f40518342107c03a886310ca014403cc31103cd0146433800b03421814022886d065a15bc24f806d00a221a203ac1a1008a008c2f9886710fa2194098800a80c70cb4005405f8a96216202cc42305f600fe14f80a88047243c02c88e1004621c447b881f12a5008e47b803f13060a8c03181170222) (ReplayFast.packedGroup 6 0x24d201ac01113f500c60088954805b0044463402b80222442014c01111c5009e0088944804300444c0401f87e600da00ec04f006d006e2228036802710343dd4011800e00740088027002601ac00d801f098e00842a784830b0e073c0e687810016098c08d8f3b0b41008600e801b0026008c0108029131600340bf4029801a012c2f187350e6e16dc2a389130be6060c01688ff025e00da010c01d00460034010879f0121008600e800d115a232416888ae803f007400d80110026127c0108897001a1e7c2f187370b6e008c00f8029122622c447f85f300e500a6011879f0bc61ccc3468de70e6a1a5429180350122162c03a88ae803f233404888ac803b004c008800b09f2143401080228037007400d8011004e004c2f08029003e147a014c49f001a3fc4056401f831a123c008802709ce131c023800b103a168200ec01b0062004c006854f00561cfc357805b00620044009854f008a006c01381cf093e01ac00f85b30b5a168c53b8371003a00da00dc0290022011c018800d0f3e178c39a86db0dde010c2f1873f0d5e181c16d91730035010e2f08013004e08fc24f800d00160154047803700a2069a018c0470022009c009800d0bc2012c2f187350db61bbc0218029047e240424f800d001601540478031006e014617e84c909ce03943d39099003601441554055893e01b428f81d7006d00a600885e10051010e006804b0016004448085e30e6a1b2c021804500aa017447f40438016029402188fe80bb3af439b85f30b6e01cc458405b802201143ac925700b6153484788ac80b7423c46840478646004201ac0230122232200ec1330016003400885f723d2452c2f1873f0d5e1cf437f87350db6009c0e3805b034e41bc18382ff1192017c4be87ad11ca042c7ec920b008e0af415f83c11da20074102824b093207540d8401f80220034005803500ba007c287804500561cf437f89370a9a4714503405d801a002c02d8043126d016e006894680ab2ca448089c916960c041e1809c806b004401381cf002600347a980211ec608fc00f801b0b7a319c30b8a9b01364082008c0110069012e2df85c5149500d601a88da809316e42a58a8280770c0c0054009800e002201cc3c5001500de01b895f111a24e402482a3111a002c00689610be600ec01c81570046003c05784bd0a9622ea01dc03b12b101264468007001600ec006896112b2241449c803911ae0094182810d17fa423a01fc1bf18c500ee01d8007001a258401188d7120a02a472f403b806e00544af4037800e00344b08905218a235a01ac2690022242413480110afd00ce02d90868027001c00940218a9e0082018c90108ba09dc201402d8bee493a002c04512f600344c388e30582231c016895f037e23e4002898102aa47741cd8c7f157a33da016c00d130e11dc4b44021801a00b4489802d0042001c006800b0062242a016c021000e00b4006800b218a2374018c50504561ce2016c007001a0084472822b1fb1008600a800d0042261c00a8045000e070c47189690582427c3af875d0d5e1bfc87e82de8043244400ac0450a2a00840068007006a0054137808b1edd0086003802d001a00d40109200805f003411540218a2a00840b38030804300b428a855521fe00d481780211ebe00348cf802f0096002a017c5151ea60bf4016849f0aaa43fc0198423006a40bc0108f5f001a467c02285710b5601a401780aa806714540388035005a145400692011f56479428a804502ce0c5421440318a2a47947d5402f811a012c09980ab0c0e1d6c10780bb024e118c4b0402d805a14542c78045005e10a418a8252805f1454038402d801a145415880350b1e011421182a3012a0734082808b239e068a015c0072345008603d8f8109a1007e044854d0a8e2fca00ec0831d09006e4c2807f1191001e005801b04be007c247801b053e0a74010801f000e0074126871321aa011428e85dd0a9e00ac270810f085900ae38984f9005624d44b9898108be05aa010c01b053a1dba00fc01b053e0a74217401b800e007400f85a1003600b4010821f1e66089c0b888551a92351c1a48c80805b001c00e801f091e1682010c2650035007e006808500363abc0248dd3029a0a4200dcfd500c23f54003801d0b42006c00f8021034200b41ea8521016209b2016c021000e00742d08fd5050600ac1cd82268043007c00d8021001e00fa010c24d0bae17c400f801b1faa146c2748122803f006c0038fd50326133a00dc0071faa051400f801b2186133c89380a0803f001c00e85a103760a647ea8145001a175c15884250c9e374c2c381908037001c00e85a10036161c290401b800e00742d081bb0532089c7ea8145001a006c03786c1016226242a7863f1ba63d2c05388c6803736940fd8dac800f001c0a5801a800f001c010801b003e093433c829f07d5007e24e85dd049a19e47528101003e099c42b83d8803f10343e940078042177400d824d001a001c016802f1faa015407a8333081a16d400f81ae805f008400384e1049a00842ee8ea5000e0a7c29085b50b0e00bc20484d8805f001c14f8521004217742a78559049a16d4752837907e610b2016c25f049a030a003c0210bba007412680a3000e3a940174007804200b400d8281003a001c2a792110b5e0bc42ee918d085a10bc69b82a71f0a)) (q (ReplayFast.packedGroup 6 0x322400b85d5000234640f190a903ce093c13380130be2365c27580828003005c805801d00060054000800b1b2e0014007801d1b8e3224008800d003e3d641ee812b1b320e2c7b780b91b3a367c004851100361dea005c005002e003c805801d1b8e3224008800b017a36646cd83ad207900060028001001e00746e38c89002200846cb800b017a36646cd83ad1ee60f8c0708018804300140078011003e3dcc1ee83910031007e00e8dc71912366c05d80bf1b3e0b146cc4019803a33ac6c5803d1ac1005e805801d1b8e322400c80171b310066805801d1b8e32240018011001602fc002800d0f72021c0444003802a007426981e91b8e402c6448003002f3c6494880211b2d000e00e8dc71912134c0068d99000602fc00b8d9a802b402c0088ffb000a108c00f80c9018a02d400e8011001a371c6448027002a0f8c6cd80bd017e365c7988d98802b001400e8dc71912005417d83411b32002c05f8d971b360c7400c838b02d200da010c0bd1b35007e06480c5003a004400680b7201600246ce4011803a00142128007001a06fc0128011000e09947838eaf03590046002841f00210076003802e8023001c006822b0022371c003800d037e00741338251027206b4012401d8022001c19c8025067a00340df8f651d6e07dc66988b9119222c445b803311590046212800480130034004817312950026231846900bd0016016800502b601da002c0050086003400480a5000e06fc6348011008a153402c400580120044022800507e210ba008c00d000a0024003808f047e00441f882a5014a02aa008c02d0086028c0088067013608fc047800d013a001c03e804b05820cd46318c551ce2027a008c01d0136004411f808f013a002401c801f066e084200fc0cf18a9007611f808f001a00740044011847e023c0068009000a0c54008801d8be6031c0664011803a0024002831501360bf404780110045007611f808f001a001c052803e8023003404e8007002201c402e833500f5004604e80390146424a004c009003e003404880a50042007c00680110b7202b42a4805c8013001400e800d000e02940df8029006200246cc8e210036011c028806c8053003400f8005000e06fc052801d00520fd479e8d9908420022014c007000a01342108025001249ec6758d2b005202a200fc00d000e00ac00f8055002200ec2a58034807701a40358527009d00d600680570056007c02a85f7013a007400885b90e02016c373835c803f00442dc800d0056030c0068005014a00ac00e8041003e397436082d50a3a36fa015c00d002216e40188009006a01b4016802b0a96018201ac08f0162148494a40318842001200ec05300ce0074010c0210be6023404e80110b72001439686cd0062240c03885c9219a025c3aa84610076006c1ad8080806302740248010804317cc04680110b7201ac78f8072803b02740088053006200d400e8021004601e4367401d806a026400885b900ce00142f9801d1206407c042401d8b92433400e8754806b026400680110b7200d2018c053013a003400885b9006202540318035806a01a42e487d480c7014c0188095002200342dc805900da018401540318a9e029c031803080a700340524051905a00c200fc563003e02bc0298041815e006a014c1250195009e0628e5a800b01040118027013a001401485bb001a0194003808b014201ba014c00d0b760144291809d000a024494686030d1e1d5c34e80070122022c80f806d008e00a481c85cb00e90146006805100ca009c2dd8005013a01fc94d80b280a3009c01085bb00da02740498757213e030400380508183027400285f50c061a740498757057614ac3ea860d06b6166c230920d02be058401b40a18b961f52020c00d00da00b40208045145a0284015800500c3003404880450022027488c872f0eae3aac003809d0116011c01491a100c1010602080268167001c03740a1801a01b42f980270086116c0504061849202cc90180fb02be03040104005800a00442a5802c800b0184003800500421504016406180c2008a002c54f000901862bd800d00c2023c2a3806b000e397c02740cf9a063192066c5f518ae31fc01040838016366202dc05b0105032e027809700f50186034854700c1016e02d912b1205031e02e809700d1030e010853d014a0162044c42300490156044805508c6016a002c0150009006e00f801a818302bc01b400b8692002a05fc34d001502f61a9800a81770d5c00540b9869e002a05bc43308f500de2248036815f0db401b401385de004a04ec0af013a108403bc00d000e00940368047006200ac03b8028815f11740134005800a00aa056c00d00aa1ff403240ab837e362a008c01112e5019e0088066800b004400240578022015a02cc01100b102a6008846a814f00444bd40a580220792051c011073502860088114813b00440e1409b8022140204cc011048502560088844812300440f8408f80221932046c0111095022e00887c48113004460940858022306a041c01114f901fe0088aae80fb00445ae407b802229aa039c01113d101c60088b2680df0044524406d8022261a035c011138d01a60088a1c80cb00445af40618022313a02ec01117e9016e0088c1e80ab004461c4051802228ca027c011133d012e0088a98808f004447c40438022) (ReplayFast.packedGroup 0 0x141888007000a005400e8dc72016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27305 : (runProg 6 (evenMask 217) (s27305,get4 s27305 0) p27305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h28 h64 h80 h84 h90 h94 h100 h107 h108 h119
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have good : Claims4 f s27305 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4448 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1077,(R Z5290 u86 86),Z1077,Z1077⟩,⟨Z2154,Z5772,Z2154,Z2154⟩,(R u62 Z3191 62)⟩,⟨⟨Z194,Z4811,Z194,Z194⟩,⟨Z1375,Z5482,Z1375,Z1375⟩,⟨Z2454,(R Z6769 u28 28),Z2454,Z2454⟩,Z3531⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5117 u20 20) u84 84) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1723,(R Z5584 u93 93),Z1723,Z1723⟩,⟨Z2671,(R Z7097 u28 28),Z2671,Z2671⟩,Z3763⟩,⟨⟨(R u7 Z723 7),(R (R Z5188 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1931,(R Z5670 u100 100),Z1931,Z1931⟩,⟨(R (R Z2900 u55 55) u64 64),Z7641,(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩,(R (R (R Z4142 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4532,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1158 71),(R (R Z5419 u93 93) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2281 108),Z5817,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3335⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4846 u100 100),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1430,(R (R Z5510 u93 93) u96 96),Z1430,Z1430⟩,⟨(R u121 Z2541 121),Z6858,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3611⟩,⟨⟨Z499,(R (R (R Z5133 u20 20) u84 84) u100 100),Z499,Z499⟩,⟨(R Z1761 u100 100),(R Z5601 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2718 u84 84) u100 100),Z7164,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3830⟩,⟨⟨(R (R u80 (R Z807 u78 78) 80) u96 96),(R Z5221 u86 86),(R (R u80 (R Z807 u78 78) 80) u96 96),(R (R u80 (R Z807 u78 78) 80) u96 96)⟩,⟨(R u7 Z1984 7),(R Z5687 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),(R Z7741 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4176 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5436 u96 96),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2332,Z5859,Z2332,Z2332⟩,Z3388⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5068 u20 20) u84 84) u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1560,(R (R Z5531 u93 93) u100 100),Z1560,Z1560⟩,⟨Z2589,Z6892,Z2589,Z2589⟩,Z3658⟩,⟨⟨Z548,(R (R Z5153 u20 20) u84 84),Z548,Z548⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5625 u96 96),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u62 Z2781 62),Z7337,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3866⟩,⟨⟨(R u65 Z854 65),(R (R Z5242 u86 86) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2035,(R Z5707 u100 100),Z2035,Z2035⟩,⟨(R u57 Z3020 57),Z7789,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4224 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4756 u20 20) u84 84) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5454,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2401,Z6457,Z2401,Z2401⟩,Z3454⟩,⟨⟨(R u71 Z364 71),(R (R Z5099 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5562 u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u119 Z2640 119),Z6976,(R u119 Z2640 119),(R u119 Z2640 119)⟩,Z3713⟩,⟨⟨(R u14 Z609 14),(R (R Z5171 u20 20) u84 84),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1893,(R Z5653 u100 100),Z1893,Z1893⟩,⟨(R u119 Z2862 119),(R Z7522 u28 28),(R u119 Z2862 119),(R u119 Z2862 119)⟩,(R (R Z3903 u20 20) u84 84)⟩,⟨⟨Z961,(R Z5261 u86 86),Z961,Z961⟩,⟨(R Z2079 u100 100),Z5737,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3071,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4472 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,(R Z5299 u86 86),Z1088,Z1088⟩,⟨(R u108 Z2164 108),Z5787,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4824 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1384,Z5494,Z1384,Z1384⟩,⟨(R u108 Z2485 108),(R Z6839 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3547⟩,⟨⟨Z440,(R (R (R Z5121 u20 20) u84 84) u96 96),Z440,Z440⟩,⟨Z1729,(R (R Z5588 u96 96) u100 100),Z1729,Z1729⟩,⟨Z2678,Z7120,Z2678,Z2678⟩,Z3780⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5208 u86 86) u93 93),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1950,(R (R Z5674 u100 100) u107 107),Z1950,Z1950⟩,⟨(R u119 Z2911 119),Z7654,(R u119 Z2911 119),(R u119 Z2911 119)⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4554 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1167 71),(R Z5423 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R (R Z2290 u100 100) u107 107) 108),Z5826,(R u108 (R (R Z2290 u100 100) u107 107) 108),(R u108 (R (R Z2290 u100 100) u107 107) 108)⟩,Z3352⟩,⟨⟨(R u7 Z315 7),Z4899,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1461,(R (R Z5514 u93 93) u96 96),Z1461,Z1461⟩,⟨(R u121 Z2548 121),Z6866,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3616⟩,⟨⟨Z515,(R (R (R Z5137 u20 20) u84 84) u100 100),Z515,Z515⟩,⟨Z1765,(R Z5607 u96 96),Z1765,Z1765⟩,⟨Z2738,Z7227,Z2738,Z2738⟩,Z3837⟩,⟨⟨Z811,(R (R Z5225 u86 86) u93 93),Z811,Z811⟩,⟨(R u7 Z1995 7),(R Z5693 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),(R Z7749 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4664,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 Z1248 57),(R Z5441 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5866,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3424⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5072 u20 20) u84 84) u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1579,(R Z5536 u93 93),Z1579,Z1579⟩,⟨(R (R Z2607 u118 118) u122 122),Z6896,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3670⟩,⟨⟨(R u80 Z578 80),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1822,(R Z5632 u96 96),Z1822,Z1822⟩,⟨(R u62 Z2789 62),(R Z7355 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3875⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5246 u86 86) u96 96),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2047,Z5712,Z2047,Z2047⟩,⟨(R u57 Z3030 57),Z7809,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4236 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4760 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1341,Z5459,Z1341,Z1341⟩,⟨Z2413,(R Z6533 u28 28),Z2413,Z2413⟩,Z3489⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u1 Z1672 1),(R Z5566 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u119 Z2646 119),Z6990,(R u119 Z2646 119),(R u119 Z2646 119)⟩,Z3719⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5176 u20 20) u84 84),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1902,(R Z5657 u100 100),Z1902,Z1902⟩,⟨(R u119 Z2866 119),(R Z7568 u28 28),(R u119 Z2866 119),(R u119 Z2866 119)⟩,(R (R Z3978 u20 20) u84 84)⟩,⟨⟨(R Z968 u84 84),(R Z5266 u86 86),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2086 57),Z5742,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4486 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1102 u30 30),(R Z5305 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5796 u107 107),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u119 Z3255 119)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4837 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1388,Z5498,Z1388,Z1388⟩,⟨Z2507,(R Z6843 u28 28),Z2507,Z2507⟩,Z3575⟩,⟨⟨(R u90 Z469 90),(R (R (R Z5125 u20 20) u84 84) u96 96),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1744,(R (R Z5592 u96 96) u100 100),Z1744,Z1744⟩,⟨Z2694,(R Z7132 u28 28),Z2694,Z2694⟩,Z3801⟩,⟨⟨(R u71 Z746 71),(R Z5212 u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1963,(R (R Z5679 u100 100) u107 107),Z1963,Z1963⟩,⟨(R u57 Z2933 57),(R Z7692 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4580,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5428 u93 93),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z5837,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3359⟩,⟨⟨(R u71 Z319 71),(R (R (R (R Z5060 u20 20) u84 84) u86 86) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1471 u30 30),(R (R Z5521 u93 93) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2560,Z6881,Z2560,Z2560⟩,Z3620⟩,⟨⟨Z525,(R (R Z5143 u20 20) u84 84),Z525,Z525⟩,⟨Z1787,(R Z5611 u96 96),Z1787,Z1787⟩,⟨(R u119 Z2757 119),(R Z7251 u28 28),(R u119 Z2757 119),(R u119 Z2757 119)⟩,Z3854⟩,⟨⟨Z833,(R (R Z5232 u86 86) u93 93),Z833,Z833⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z5697 u100 100),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u121 Z2962 121),(R Z7757 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4188 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4706,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5445 u100 100) u107 107),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 Z2356 62),Z6029,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3430⟩,⟨⟨(R u7 Z337 7),(R (R Z5091 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5544 u93 93),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R (R Z2612 u118 118) u122 122),Z6920,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3689⟩,⟨⟨(R u108 (R u80 Z585 80) 108),(R (R (R Z5161 u20 20) u84 84) u107 107),(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,⟨Z1830,(R Z5641 u96 96),Z1830,Z1830⟩,⟨(R u119 Z2853 119),Z7386,(R u119 Z2853 119),(R u119 Z2853 119)⟩,Z3879⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5250 u86 86) u100 100),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2058,Z5716,Z2058,Z2058⟩,⟨(R u57 Z3034 57),Z7830,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4251 u86 86)⟩⟩,⟨⟨⟨Z163,(R (R Z4765 u20 20) u84 84),Z163,Z163⟩,⟨Z1359,Z5466,Z1359,Z1359⟩,⟨Z2437,(R Z6721 u28 28),Z2437,Z2437⟩,Z3503⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1695 65),(R Z5574 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u119 Z2656 119),(R Z6996 u28 28),(R u119 Z2656 119),(R u119 Z2656 119)⟩,Z3737⟩,⟨⟨(R u14 Z657 14),(R (R Z5180 u20 20) u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1914,(R Z5661 u100 100),Z1914,Z1914⟩,⟨(R u119 Z2873 119),(R Z7590 u28 28),(R u119 Z2873 119),(R u119 Z2873 119)⟩,(R (R (R Z4124 u20 20) u84 84) u86 86)⟩,⟨⟨Z1044,(R Z5275 u86 86),Z1044,Z1044⟩,⟨(R u57 Z2099 57),Z5750,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R Z3119 u122 122) u128 128),(R Z4412 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4510 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1137 7),(R Z5310 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2210 u44 44),(R Z5811 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3319⟩,⟨⟨Z270,(R Z4841 u100 100),Z270,Z270⟩,⟨Z1392,Z5506,Z1392,Z1392⟩,⟨(R u57 Z2522 57),Z6849,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3594⟩,⟨⟨Z481,(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),Z481,Z481⟩,⟨Z1757,(R (R Z5596 u96 96) u100 100),Z1757,Z1757⟩,⟨(R Z2714 u84 84),Z7147,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3823⟩,⟨⟨(R u80 Z791 80),(R Z5217 u86 86),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5683 u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2940 57),(R Z7734 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4614 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1203 u20 20),(R Z5432 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2313,Z5852,Z2313,Z2313⟩,Z3382⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z5064 u20 20) u84 84) u86 86) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1555,(R (R Z5527 u93 93) u100 100),Z1555,Z1555⟩,⟨Z2572,Z6888,Z2572,Z2572⟩,Z3645⟩,⟨⟨(R Z543 u107 107),(R (R Z5149 u20 20) u84 84),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1791,(R (R Z5617 u96 96) u107 107),Z1791,Z1791⟩,⟨(R (R Z2770 u118 118) u125 125),Z7276,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3861⟩,⟨⟨(R u65 Z847 65),(R (R Z5236 u86 86) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2021 71),(R Z5701 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7771,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4204 u86 86) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4751 u20 20) u84 84) u86 86),Z88,Z88⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5450 u100 100),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6067,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3446⟩,⟨⟨(R u7 Z344 7),(R (R Z5095 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1605 u93 93),(R (R Z5558 u93 93) u107 107),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2633,Z6971,Z2633,Z2633⟩,Z3707⟩,⟨⟨(R u108 (R u80 Z590 80) 108),(R (R Z5166 u20 20) u84 84),(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,⟨(R Z1844 u44 44),(R Z5646 u96 96),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u119 Z2857 119),Z7510,(R u119 Z2857 119),(R u119 Z2857 119)⟩,Z3883⟩,⟨⟨(R Z940 u20 20),(R (R Z5254 u86 86) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2072,Z5729,Z2072,Z2072⟩,(R u121 Z3055 121),Z4330⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4782 u86 86),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1369,(R Z5475 u107 107),Z1369,Z1369⟩,⟨(R Z2450 u107 107),Z6743,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3519⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1703 65),(R Z5579 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2666,Z7006,Z2666,Z2666⟩,Z3758⟩,⟨⟨(R u7 Z716 7),(R (R Z5184 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1923,(R Z5666 u100 100),Z1923,Z1923⟩,⟨(R u119 Z2877 119),(R Z7595 u28 28),(R u119 Z2877 119),(R u119 Z2877 119)⟩,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩,⟨⟨(R Z1072 u86 86),(R (R Z5282 u86 86) u107 107),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2126 121),(R Z5759 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4428 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4450 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1079,(R Z5292 u86 86),Z1079,Z1079⟩,⟨(R Z2157 u44 44),Z5777,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4812,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1376,Z5485,Z1376,Z1376⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6796 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3534⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5118 u20 20) u84 84) u96 96) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1724,(R Z5585 u93 93),Z1724,Z1724⟩,⟨Z2672,Z7099,Z2672,Z2672⟩,Z3775⟩,⟨⟨(R u7 Z725 7),(R (R Z5190 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1937,(R Z5671 u100 100),Z1937,Z1937⟩,⟨(R (R Z2903 u55 55) u64 64),(R Z7647 u28 28),(R (R Z2903 u55 55) u64 64),(R (R Z2903 u55 55) u64 64)⟩,(R (R (R Z4144 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4540,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1161 71),(R Z5420 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2284 108),Z5821,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3337⟩,⟨⟨(R u7 Z304 7),(R Z4848 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u90 Z1436 90),(R (R Z5511 u93 93) u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u121 Z2542 121),Z6860,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3613⟩,⟨⟨Z500,(R (R (R Z5134 u20 20) u84 84) u100 100),Z500,Z500⟩,⟨(R Z1762 u100 100),(R Z5604 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2719,Z7165,Z2719,Z2719⟩,Z3831⟩,⟨⟨(R (R u80 (R Z808 u78 78) 80) u96 96),(R (R (R Z5222 u86 86) u93 93) u96 96),(R (R u80 (R Z808 u78 78) 80) u96 96),(R (R u80 (R Z808 u78 78) 80) u96 96)⟩,⟨(R u7 Z1986 7),(R Z5688 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),(R Z7743 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4652,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5437 u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2336,Z5860,Z2336,Z2336⟩,Z3390⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5069 u20 20) u84 84) u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1562,(R Z5532 u93 93),Z1562,Z1562⟩,⟨Z2590,Z6893,Z2590,Z2590⟩,Z3661⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z5154 u20 20) u84 84),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R Z1817 u107 107),(R Z5626 u96 96),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2783 62),(R Z7343 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3868⟩,⟨⟨(R u65 Z856 65),(R (R Z5243 u86 86) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2041,Z5709,Z2041,Z2041⟩,⟨(R u57 Z3021 57),Z7798,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4227 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4757 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u90 Z1328 90),Z5456,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2402,Z6497,Z2402,Z2402⟩,Z3456⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5100 u20 20) u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1659,(R Z5563 u93 93),Z1659,Z1659⟩,⟨Z2643,Z6980,Z2643,Z2643⟩,Z3715⟩,⟨⟨Z615,(R (R Z5172 u20 20) u84 84),Z615,Z615⟩,⟨Z1894,(R (R Z5654 u100 100) u107 107),Z1894,Z1894⟩,⟨(R u119 Z2863 119),(R Z7524 u28 28),(R u119 Z2863 119),(R u119 Z2863 119)⟩,Z3915⟩,⟨⟨(R Z964 u84 84),(R Z5262 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2081 u100 100),Z5739,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R Z3092 u44 44) u64 64),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4476 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1098 u30 30),(R Z5300 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u108 Z2166 108),(R Z5790 u107 107),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4825 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1385,Z5495,Z1385,Z1385⟩,⟨(R u108 (R u80 Z2487 80) 108),(R Z6840 u28 28),(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,Z3550⟩,⟨⟨(R u14 Z447 14),(R (R (R Z5122 u20 20) u84 84) u96 96),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1732,(R (R (R Z5589 u96 96) u100 100) u107 107),Z1732,Z1732⟩,⟨Z2680,(R Z7128 u28 28),Z2680,Z2680⟩,Z3782⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5209 u86 86) u96 96),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1951,(R (R Z5675 u100 100) u107 107),Z1951,Z1951⟩,⟨(R u119 Z2914 119),(R Z7688 u28 28),(R u119 Z2914 119),(R u119 Z2914 119)⟩,(R (R (R Z4156 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1169 71),(R Z5424 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R Z2291 u107 107) 108),Z5830,(R u108 (R Z2291 u107 107) 108),(R u108 (R Z2291 u107 107) 108)⟩,Z3353⟩,⟨⟨(R u7 Z316 7),Z4903,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1464,(R (R Z5515 u93 93) u96 96),Z1464,Z1464⟩,⟨(R u121 Z2550 121),Z6867,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3617⟩,⟨⟨Z518,(R (R Z5138 u20 20) u84 84),Z518,Z518⟩,⟨Z1771,(R (R Z5608 u96 96) u107 107),Z1771,Z1771⟩,⟨(R Z2740 u55 55),(R Z7248 u28 28),(R Z2740 u55 55),(R Z2740 u55 55)⟩,Z3839⟩,⟨⟨(R u1 Z814 1),(R (R Z5227 u86 86) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2007 71),(R Z5694 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),(R Z7751 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4680,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 Z1250 57),(R Z5442 u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5869,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3425⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1597,(R Z5540 u93 93),Z1597,Z1597⟩,⟨(R (R Z2608 u118 118) u122 122),Z6898,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3672⟩,⟨⟨(R u108 (R u80 Z579 80) 108),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,⟨Z1824,(R Z5637 u96 96),Z1824,Z1824⟩,⟨(R u62 Z2790 62),(R Z7357 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3876⟩,⟨⟨(R Z887 u20 20),(R (R Z5247 u86 86) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2052,Z5713,Z2052,Z2052⟩,⟨(R u57 Z3031 57),Z7810,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4240 u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z4762 u20 20) u84 84),Z141,Z141⟩,⟨Z1352,Z5462,Z1352,Z1352⟩,⟨Z2429,(R Z6557 u28 28),Z2429,Z2429⟩,Z3498⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u65 Z1689 65),(R Z5570 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,(R Z6992 u28 28),Z2649,Z2649⟩,Z3722⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5177 u20 20) u84 84),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1903,(R Z5658 u100 100),Z1903,Z1903⟩,⟨(R u119 Z2868 119),(R Z7578 u28 28),(R u119 Z2868 119),(R u119 Z2868 119)⟩,(R Z3983 u86 86)⟩,⟨⟨Z969,(R Z5267 u86 86),Z969,Z969⟩,⟨(R u57 Z2089 57),Z5747,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u108 Z3105 108),(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4488 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,(R Z5307 u86 86),Z1129,Z1129⟩,⟨Z2200,(R Z5800 u107 107),Z2200,Z2200⟩,(R u119 Z3257 119)⟩,⟨⟨Z247,(R Z4838 u100 100),Z247,Z247⟩,⟨Z1389,Z5500,Z1389,Z1389⟩,⟨(R u57 Z2509 57),(R Z6845 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3589⟩,⟨⟨Z470,(R (R (R Z5126 u20 20) u84 84) u96 96),Z470,Z470⟩,⟨Z1746,(R (R Z5593 u96 96) u100 100),Z1746,Z1746⟩,⟨Z2697,(R Z7135 u28 28),Z2697,Z2697⟩,Z3803⟩,⟨⟨(R u71 Z748 71),(R Z5214 u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5680 u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2935 57),(R Z7695 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4163 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4590 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5429 u93 93),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2295,Z5840,Z2295,Z2295⟩,Z3372⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z5061 u20 20) u84 84) u86 86) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1472 u30 30),(R (R Z5522 u93 93) u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2561,Z6884,Z2561,Z2561⟩,Z3633⟩,⟨⟨Z531,(R (R Z5145 u20 20) u84 84),Z531,Z531⟩,⟨Z1788,(R Z5613 u96 96),Z1788,Z1788⟩,⟨(R u119 Z2758 119),(R Z7252 u28 28),(R u119 Z2758 119),(R u119 Z2758 119)⟩,Z3858⟩,⟨⟨(R u65 Z840 65),(R (R Z5233 u86 86) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2016 71),(R Z5698 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),(R Z7760 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4197 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4712,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1276 121),(R Z5446 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6031,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3437⟩,⟨⟨(R u7 Z338 7),(R (R Z5092 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5549 u93 93),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2613,Z6950,Z2613,Z2613⟩,Z3690⟩,⟨⟨(R u108 Z587 108),(R (R (R Z5162 u20 20) u84 84) u107 107),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1831,(R Z5642 u96 96),Z1831,Z1831⟩,⟨(R u119 Z2854 119),(R Z7491 u28 28),(R u119 Z2854 119),(R u119 Z2854 119)⟩,Z3880⟩,⟨⟨Z917,(R (R Z5251 u86 86) u100 100),Z917,Z917⟩,⟨Z2064,(R Z5723 u107 107),Z2064,Z2064⟩,⟨(R u121 Z3045 121),Z7846,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4252 u86 86)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4766 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1363 u28 28),Z5468,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2443,(R Z6738 u28 28),Z2443,Z2443⟩,Z3505⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1698 65),(R Z5575 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u119 Z2657 119),(R Z6999 u28 28),(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z3738⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R (R Z5181 u20 20) u84 84),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1919,(R (R Z5663 u100 100) u107 107),Z1919,Z1919⟩,⟨(R u119 Z2874 119),(R Z7591 u28 28),(R u119 Z2874 119),(R u119 Z2874 119)⟩,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨Z1046,(R (R Z5277 u86 86) u107 107),Z1046,Z1046⟩,⟨(R u121 Z2115 121),Z5751,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4516,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1141 7),(R Z5311 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2212 u44 44),(R Z5814 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3322⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4843 u100 100),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1393,Z5507,Z1393,Z1393⟩,⟨(R u57 Z2524 57),Z6851,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3595⟩,⟨⟨(R u90 Z482 90),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1758,(R (R Z5597 u96 96) u100 100),Z1758,Z1758⟩,⟨(R (R Z2715 u84 84) u100 100),Z7153,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3827⟩,⟨⟨(R u80 Z802 80),(R Z5218 u86 86),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5684 u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2941 57),(R Z7736 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4618 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1205 u20 20),(R Z5433 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2316,Z5855,Z2316,Z2316⟩,Z3384⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5065 u20 20) u84 84) u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1557,(R (R Z5528 u93 93) u100 100),Z1557,Z1557⟩,⟨Z2576,Z6889,Z2576,Z2576⟩,Z3647⟩,⟨⟨(R Z544 u107 107),(R (R Z5150 u20 20) u84 84),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5618 u96 96) u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u62 Z2774 62),(R Z7322 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3862⟩,⟨⟨(R u65 Z849 65),(R (R Z5237 u86 86) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z5702 u100 100),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7774,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4208 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4753 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5451 u100 100),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u62 Z2365 62),Z6357,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3447⟩,⟨⟨(R u71 Z361 71),(R (R Z5096 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5559 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u55 55),(R Z6972 u28 28),(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3708⟩,⟨⟨(R u108 (R u80 Z591 80) 108),(R (R Z5167 u20 20) u84 84),(R u108 (R u80 Z591 80) 108),(R u108 (R u80 Z591 80) 108)⟩,⟨Z1871,(R Z5648 u96 96),Z1871,Z1871⟩,⟨(R u119 Z2858 119),(R Z7512 u28 28),(R u119 Z2858 119),(R u119 Z2858 119)⟩,Z3884⟩,⟨⟨(R Z941 u20 20),(R (R Z5255 u86 86) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2076,Z5730,Z2076,Z2076⟩,(R u121 Z3057 121),(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4799 u93 93),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1370,(R Z5476 u107 107),Z1370,Z1370⟩,⟨Z2451,Z6745,Z2451,Z2451⟩,Z3521⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5114 u20 20) u84 84) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1704 65),(R Z5580 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2667,(R Z7043 u28 28),Z2667,Z2667⟩,Z3759⟩,⟨⟨(R u7 Z719 7),(R (R Z5185 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1924,(R Z5667 u100 100),Z1924,Z1924⟩,⟨Z2878,(R Z7633 u28 28),Z2878,Z2878⟩,(R (R (R Z4137 u20 20) u84 84) u96 96)⟩,⟨⟨(R (R Z1073 u86 86) u93 93),(R (R Z5283 u86 86) u107 107),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2128 121),Z5761,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 Z3181 62),(R Z4432 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4460 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1080,(R Z5296 u86 86),Z1080,Z1080⟩,⟨(R Z2159 u44 44),Z5784,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3211⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4813 u93 93) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1377,Z5487,Z1377,Z1377⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R Z6808 u28 28),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,Z3545⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5119 u20 20) u84 84) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1726,(R Z5586 u93 93),Z1726,Z1726⟩,⟨Z2674,(R Z7118 u28 28),Z2674,Z2674⟩,Z3776⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5191 u20 20) u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1945,(R (R Z5672 u100 100) u107 107),Z1945,Z1945⟩,⟨(R Z2904 u64 64),(R Z7650 u28 28),(R Z2904 u64 64),(R Z2904 u64 64)⟩,(R (R Z4150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4544,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1163 71),(R Z5421 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2287 108),Z5822,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3341⟩,⟨⟨(R u7 Z306 7),Z4857,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R (R Z5512 u93 93) u96 96) u107 107),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u121 Z2544 121),Z6861,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3614⟩,⟨⟨Z503,(R (R (R Z5135 u20 20) u84 84) u100 100),Z503,Z503⟩,⟨Z1763,(R Z5605 u96 96),Z1763,Z1763⟩,⟨Z2726,(R Z7178 u28 28),Z2726,Z2726⟩,Z3833⟩,⟨⟨(R (R u80 Z809 80) u96 96),(R (R (R Z5223 u86 86) u93 93) u100 100),(R (R u80 Z809 80) u96 96),(R (R u80 Z809 80) u96 96)⟩,⟨(R u7 Z1990 7),(R Z5690 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),(R Z7746 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4180 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4656,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5438 u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5862,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3412⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5070 u20 20) u84 84) u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1565,(R Z5534 u93 93),Z1565,Z1565⟩,⟨Z2596,Z6894,Z2596,Z2596⟩,Z3663⟩,⟨⟨(R u108 Z576 108),(R (R Z5155 u20 20) u84 84),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1819,(R Z5630 u96 96),Z1819,Z1819⟩,⟨(R u62 Z2786 62),Z7344,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3873⟩,⟨⟨Z859,(R (R Z5244 u86 86) u96 96),Z859,Z859⟩,⟨Z2042,Z5710,Z2042,Z2042⟩,⟨(R u57 Z3022 57),Z7800,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4228 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4758 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5457,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2404,Z6513,Z2404,Z2404⟩,Z3458⟩,⟨⟨(R u71 Z366 71),(R (R Z5101 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u1 Z1663 1),(R Z5564 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u119 Z2644 119),(R Z6982 u28 28),(R u119 Z2644 119),(R u119 Z2644 119)⟩,Z3716⟩,⟨⟨Z625,(R (R Z5173 u20 20) u84 84),Z625,Z625⟩,⟨Z1897,(R Z5655 u100 100),Z1897,Z1897⟩,⟨(R u119 Z2864 119),(R Z7526 u28 28),(R u119 Z2864 119),(R u119 Z2864 119)⟩,Z3931⟩,⟨⟨(R Z966 u84 84),(R Z5264 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2082 u100 100),Z5740,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R Z3093 u28 28) u64 64),Z4360⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4478 u100 100) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1100 u30 30),(R Z5301 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2171,(R Z5793 u107 107),Z2171,Z2171⟩,(R (R Z3235 u55 55) u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4826 u96 96) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1386,Z5496,Z1386,Z1386⟩,⟨(R u80 Z2489 80),(R Z6841 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3572⟩,⟨⟨(R u14 Z453 14),(R (R (R Z5123 u20 20) u84 84) u96 96),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1735,(R (R Z5590 u96 96) u100 100),Z1735,Z1735⟩,⟨Z2683,(R Z7129 u28 28),Z2683,Z2683⟩,Z3783⟩,⟨⟨(R u71 Z742 71),(R (R Z5210 u86 86) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1954,(R (R Z5677 u100 100) u107 107),Z1954,Z1954⟩,⟨Z2923,(R Z7689 u28 28),Z2923,Z2923⟩,(R (R Z4158 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5425 u93 93),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u108 (R (R Z2292 u100 100) u107 107) 108),Z5835,(R u108 (R (R Z2292 u100 100) u107 107) 108),(R u108 (R (R Z2292 u100 100) u107 107) 108)⟩,Z3355⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5058 u20 20) u84 84) u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1469 u30 30),(R (R Z5516 u93 93) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2551 121),Z6875,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3618⟩,⟨⟨Z519,(R (R Z5141 u20 20) u84 84),Z519,Z519⟩,⟨Z1773,(R Z5609 u96 96),Z1773,Z1773⟩,⟨(R Z2741 u55 55),(R Z7249 u28 28),(R Z2741 u55 55),(R Z2741 u55 55)⟩,Z3840⟩,⟨⟨(R u1 Z817 1),(R (R Z5228 u86 86) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2010 71),(R Z5695 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2957 121),(R Z7752 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4185 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4684,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5443 u100 100),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u62 Z2351 62),Z5871,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3427⟩,⟨⟨Z334,(R (R (R Z5089 u20 20) u84 84) u96 96),Z334,Z334⟩,⟨Z1598,(R Z5541 u93 93),Z1598,Z1598⟩,⟨(R Z2610 u122 122),Z6899,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3675⟩,⟨⟨(R u108 Z581 108),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1825,(R Z5639 u96 96),Z1825,Z1825⟩,⟨(R u62 Z2792 62),(R Z7360 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3877⟩,⟨⟨(R u90 Z899 90),(R (R Z5248 u86 86) u100 100),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2053,Z5714,Z2053,Z2053⟩,⟨(R u57 Z3032 57),Z7824,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4244 u86 86)⟩⟩,⟨⟨⟨Z156,(R (R Z4763 u20 20) u84 84),Z156,Z156⟩,⟨Z1355,Z5463,Z1355,Z1355⟩,⟨Z2430,(R Z6563 u28 28),Z2430,Z2430⟩,Z3500⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1692 65),(R Z5571 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u119 Z2651 119),(R Z6993 u28 28),(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3733⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5178 u20 20) u84 84),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1905,(R Z5659 u100 100),Z1905,Z1905⟩,⟨(R u119 Z2869 119),(R Z7588 u28 28),(R u119 Z2869 119),(R u119 Z2869 119)⟩,(R Z4002 u100 100)⟩,⟨⟨Z1023,(R Z5269 u86 86),Z1023,Z1023⟩,⟨(R u57 Z2095 57),Z5748,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u108 Z3107 108),(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4494 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1132 7),(R Z5308 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2206,(R Z5806 u107 107),Z2206,Z2206⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z263,(R Z4839 u100 100),Z263,Z263⟩,⟨Z1390,Z5501,Z1390,Z1390⟩,⟨(R u57 Z2512 57),(R Z6846 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3591⟩,⟨⟨(R u90 Z476 90),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1755,(R (R Z5594 u96 96) u100 100),Z1755,Z1755⟩,⟨Z2703,Z7142,Z2703,Z2703⟩,Z3805⟩,⟨⟨(R u71 Z749 71),(R Z5215 u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1973 u118 118),(R Z5681 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2938 57),Z7697,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4594 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1182,(R Z5430 u93 93),Z1182,Z1182⟩,⟨Z2304,Z5841,Z2304,Z2304⟩,Z3373⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5062 u20 20) u84 84) u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1553,(R (R Z5524 u93 93) u100 100),Z1553,Z1553⟩,⟨Z2563,Z6885,Z2563,Z2563⟩,Z3635⟩,⟨⟨Z540,(R (R Z5146 u20 20) u84 84),Z540,Z540⟩,⟨Z1789,(R Z5615 u96 96),Z1789,Z1789⟩,⟨(R u119 Z2761 119),(R Z7255 u28 28),(R u119 Z2761 119),(R u119 Z2761 119)⟩,Z3859⟩,⟨⟨(R u65 Z843 65),(R (R Z5234 u86 86) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2018 71),(R Z5699 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7761 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4199 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1277 121),(R Z5448 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2360 62),Z6057,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3443⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5550 u93 93),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2623,Z6957,Z2623,Z2623⟩,Z3691⟩,⟨⟨(R u108 Z588 108),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1834,(R Z5643 u96 96),Z1834,Z1834⟩,⟨(R u119 Z2855 119),(R Z7502 u28 28),(R u119 Z2855 119),(R u119 Z2855 119)⟩,Z3881⟩,⟨⟨Z932,(R (R Z5252 u86 86) u100 100),Z932,Z932⟩,⟨Z2070,Z5725,Z2070,Z2070⟩,(R u121 Z3046 121),(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4767 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1364 u28 28),Z5471,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2448 u107 107),Z6740,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3506⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5111 u20 20) u84 84) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1700 65),(R Z5576 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u119 Z2658 119),Z7001,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3739⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R (R Z5182 u20 20) u84 84),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1920,(R Z5664 u100 100),Z1920,Z1920⟩,⟨(R u119 Z2875 119),(R Z7592 u28 28),(R u119 Z2875 119),(R u119 Z2875 119)⟩,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨Z1049,(R (R Z5278 u86 86) u107 107),Z1049,Z1049⟩,⟨(R u121 Z2117 121),Z5752,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4420 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1143 7),(R Z5312 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2213 u44 44),(R Z5815 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3326⟩,⟨⟨(R Z295 u78 78),(R Z4844 u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u90 Z1423 90),Z5508,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u121 Z2535 121),Z6854,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3596⟩,⟨⟨(R u90 Z486 90),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1759 u100 100),(R Z5598 u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7155,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3828⟩,⟨⟨(R (R u80 (R Z805 u78 78) 80) u96 96),(R Z5219 u86 86),(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R u80 (R Z805 u78 78) 80) u96 96)⟩,⟨Z1977,(R Z5685 u100 100),Z1977,Z1977⟩,⟨(R u57 Z2942 57),(R Z7738 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4628,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R Z5434 u96 96) u107 107),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2318,Z5857,Z2318,Z2318⟩,Z3385⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5066 u20 20) u84 84) u86 86),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1558,(R (R Z5529 u93 93) u100 100),Z1558,Z1558⟩,⟨Z2581,Z6890,Z2581,Z2581⟩,Z3649⟩,⟨⟨(R Z545 u107 107),(R (R Z5151 u20 20) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1814 u100 100),(R (R Z5623 u96 96) u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 Z2777 62),Z7332,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3863⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5238 u86 86) u96 96) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z5703 u100 100),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨Z3018,Z7777,Z3018,Z3018⟩,(R Z4215 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4754 u20 20) u84 84) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u90 Z1322 90),(R Z5452 u100 100),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6411 u28 28),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3451⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5097 u20 20) u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5560 u93 93),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u55 55),Z6973,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3710⟩,⟨⟨(R u108 Z592 108),(R (R Z5169 u20 20) u84 84),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1874,(R Z5650 u96 96),Z1874,Z1874⟩,⟨(R u119 Z2859 119),Z7513,(R u119 Z2859 119),(R u119 Z2859 119)⟩,Z3885⟩,⟨⟨(R Z942 u20 20),(R (R Z5256 u86 86) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z2077 u100 100),Z5732,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 Z3059 121),Z4340⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4800 u96 96),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1372,(R Z5479 u107 107),Z1372,Z1372⟩,⟨(R Z2452 u107 107),Z6746,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3524⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z5115 u20 20) u84 84) u96 96) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1712,(R Z5582 u93 93),Z1712,Z1712⟩,⟨Z2668,Z7045,Z2668,Z2668⟩,Z3760⟩,⟨⟨(R u7 Z720 7),(R (R Z5186 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1925,(R Z5668 u100 100),Z1925,Z1925⟩,⟨Z2897,Z7634,Z2897,Z2897⟩,(R (R (R Z4139 u20 20) u84 84) u96 96)⟩,⟨⟨(R (R Z1074 u86 86) u93 93),(R Z5286 u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z2131 u107 107),Z5765,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u62 Z3182 62),(R Z4440 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4468 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1082,(R Z5297 u86 86),Z1082,Z1082⟩,⟨(R Z2162 u44 44),Z5786,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R (R Z3232 u55 55) u64 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4814 u93 93) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1381,Z5493,Z1381,Z1381⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),(R Z6829 u28 28),(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,Z3546⟩,⟨⟨Z436,(R (R (R Z5120 u20 20) u84 84) u96 96),Z436,Z436⟩,⟨Z1727,(R (R Z5587 u96 96) u100 100),Z1727,Z1727⟩,⟨Z2677,Z7119,Z2677,Z2677⟩,Z3778⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5192 u20 20) u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1949,(R (R Z5673 u100 100) u107 107),Z1949,Z1949⟩,⟨(R u119 Z2910 119),Z7652,(R u119 Z2910 119),(R u119 Z2910 119)⟩,(R (R Z4151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4548,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R Z5422 u93 93) u107 107),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),Z5825,(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,Z3351⟩,⟨⟨(R u7 Z308 7),Z4866,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1458,(R (R Z5513 u93 93) u96 96),Z1458,Z1458⟩,⟨(R u121 Z2547 121),Z6864,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3615⟩,⟨⟨Z514,(R (R (R Z5136 u20 20) u84 84) u100 100),Z514,Z514⟩,⟨(R Z1764 u100 100),(R Z5606 u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2729,(R Z7217 u28 28),Z2729,Z2729⟩,Z3835⟩,⟨⟨(R (R u80 (R Z810 u78 78) 80) u96 96),(R (R Z5224 u86 86) u93 93),(R (R u80 (R Z810 u78 78) 80) u96 96),(R (R u80 (R Z810 u78 78) 80) u96 96)⟩,⟨(R u7 Z1992 7),(R Z5691 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2948 57),(R Z7748 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4660,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1235,(R Z5440 u96 96),Z1235,Z1235⟩,⟨(R (R Z2344 u110 110) u125 125),Z5864,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3422⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5071 u20 20) u84 84) u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1566,(R Z5535 u93 93),Z1566,Z1566⟩,⟨Z2602,Z6895,Z2602,Z2602⟩,Z3665⟩,⟨⟨(R u80 Z577 80),(R (R Z5156 u20 20) u84 84),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1821,(R Z5631 u96 96),Z1821,Z1821⟩,⟨(R u62 Z2787 62),(R Z7354 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3874⟩,⟨⟨Z864,(R (R Z5245 u86 86) u96 96),Z864,Z864⟩,⟨Z2044,Z5711,Z2044,Z2044⟩,⟨(R u57 Z3029 57),Z7801,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4232 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4759 u20 20) u84 84) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5458,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2407,Z6527,Z2407,Z2407⟩,Z3479⟩,⟨⟨(R u71 Z367 71),(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u1 Z1666 1),(R Z5565 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u119 Z2645 119),Z6983,(R u119 Z2645 119),(R u119 Z2645 119)⟩,Z3718⟩,⟨⟨Z638,(R (R Z5175 u20 20) u84 84),Z638,Z638⟩,⟨Z1899,(R Z5656 u100 100),Z1899,Z1899⟩,⟨(R u119 Z2865 119),Z7531,(R u119 Z2865 119),(R u119 Z2865 119)⟩,(R Z3939 u107 107)⟩,⟨⟨(R Z967 u84 84),(R Z5265 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,Z5741,Z2083,Z2083⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z4376 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4484 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1101 u30 30),(R Z5302 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u108 Z2177 108),(R Z5794 u107 107),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u119 Z3254 119)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4836 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1387,Z5497,Z1387,Z1387⟩,⟨(R u108 (R u80 Z2498 80) 108),(R Z6842 u28 28),(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,Z3574⟩,⟨⟨(R Z464 u26 26),(R (R (R Z5124 u20 20) u84 84) u96 96),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1743,(R (R Z5591 u96 96) u100 100),Z1743,Z1743⟩,⟨Z2693,(R Z7130 u28 28),Z2693,Z2693⟩,Z3789⟩,⟨⟨(R u71 Z745 71),(R Z5211 u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1957,(R (R Z5678 u100 100) u107 107),Z1957,Z1957⟩,⟨(R (R Z2930 u118 118) u128 128),(R Z7690 u28 28),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,(R (R Z4160 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4572,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1172 71),(R Z5426 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R (R Z2293 u100 100) u107 107) 108),Z5836,(R u108 (R (R Z2293 u100 100) u107 107) 108),(R u108 (R (R Z2293 u100 100) u107 107) 108)⟩,Z3357⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1470 u30 30),(R (R Z5519 u93 93) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2556,Z6876,Z2556,Z2556⟩,Z3619⟩,⟨⟨Z522,(R (R Z5142 u20 20) u84 84),Z522,Z522⟩,⟨Z1782,(R Z5610 u96 96),Z1782,Z1782⟩,⟨Z2744,(R Z7250 u28 28),Z2744,Z2744⟩,Z3841⟩,⟨⟨(R u1 Z823 1),(R (R Z5229 u86 86) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2012 71),(R Z5696 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),(R Z7754 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4187 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4692,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5444 u100 100),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u62 Z2354 62),Z5872,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3428⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5543 u93 93),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6911,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3677⟩,⟨⟨(R u108 Z582 108),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1828,(R Z5640 u96 96),Z1828,Z1828⟩,⟨(R u119 Z2852 119),Z7367,(R u119 Z2852 119),(R u119 Z2852 119)⟩,Z3878⟩,⟨⟨(R u90 Z910 90),(R (R (R Z5249 u86 86) u100 100) u107 107),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2055,Z5715,Z2055,Z2055⟩,⟨(R u57 Z3033 57),Z7825,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4248 u86 86)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4764 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1358,Z5465,Z1358,Z1358⟩,⟨Z2431,Z6713,Z2431,Z2431⟩,Z3501⟩,⟨⟨Z387,(R (R (R Z5107 u20 20) u84 84) u93 93),Z387,Z387⟩,⟨(R u65 Z1694 65),(R Z5572 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u119 Z2652 119),(R Z6994 u28 28),(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3735⟩,⟨⟨(R Z651 u93 93),(R (R Z5179 u20 20) u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1908,(R Z5660 u100 100),Z1908,Z1908⟩,⟨(R u119 Z2872 119),(R Z7589 u28 28),(R u119 Z2872 119),(R u119 Z2872 119)⟩,(R Z4014 u107 107)⟩,⟨⟨Z1032,(R Z5274 u86 86),Z1032,Z1032⟩,⟨(R u57 Z2097 57),Z5749,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u108 Z3117 108),(R Z4408 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4500 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1135 7),(R Z5309 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,(R Z5808 u107 107),Z2207,Z2207⟩,Z3318⟩,⟨⟨(R u14 Z267 14),(R (R Z4840 u100 100) u107 107),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1391,Z5502,Z1391,Z1391⟩,⟨(R u57 Z2518 57),Z6848,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3593⟩,⟨⟨(R u90 Z480 90),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1756,(R (R Z5595 u96 96) u100 100),Z1756,Z1756⟩,⟨(R Z2713 u100 100),Z7145,(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3806⟩,⟨⟨(R u71 Z751 71),(R Z5216 u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5682 u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2939 57),(R Z7733 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4167 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4610 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1197,(R (R Z5431 u96 96) u100 100),Z1197,Z1197⟩,⟨Z2310,Z5842,Z2310,Z2310⟩,Z3375⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5063 u20 20) u84 84) u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1554,(R (R Z5526 u93 93) u100 100),Z1554,Z1554⟩,⟨Z2566,Z6887,Z2566,Z2566⟩,Z3642⟩,⟨⟨(R Z541 u107 107),(R (R Z5147 u20 20) u84 84),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1790,(R Z5616 u96 96),Z1790,Z1790⟩,⟨Z2764,Z7267,Z2764,Z2764⟩,Z3860⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5235 u86 86) u96 96) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z5700 u100 100),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7769,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4200 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4728,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5449 u100 100),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u62 Z2362 62),Z6059,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3445⟩,⟨⟨(R u7 Z341 7),(R (R Z5094 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1604 u96 96),(R (R Z5556 u93 93) u107 107),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2629,(R Z6961 u28 28),Z2629,Z2629⟩,Z3696⟩,⟨⟨(R u80 Z589 80),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1837,(R Z5645 u96 96),Z1837,Z1837⟩,⟨(R u119 Z2856 119),Z7503,(R u119 Z2856 119),(R u119 Z2856 119)⟩,Z3882⟩,⟨⟨(R Z938 u20 20),(R (R Z5253 u86 86) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2071,Z5726,Z2071,Z2071⟩,(R u121 Z3048 121),Z4328⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4772 u86 86) u100 100),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1365 u28 28),Z5472,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2449 u107 107),Z6741,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3517⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5112 u20 20) u84 84) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1701 65),(R Z5578 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2663,Z7004,Z2663,Z2663⟩,Z3756⟩,⟨⟨Z705,(R (R Z5183 u20 20) u84 84),Z705,Z705⟩,⟨Z1921,(R Z5665 u100 100),Z1921,Z1921⟩,⟨(R u119 Z2876 119),(R Z7594 u28 28),(R u119 Z2876 119),(R u119 Z2876 119)⟩,(R (R (R Z4135 u20 20) u84 84) u93 93)⟩,⟨⟨(R (R Z1070 u86 86) u93 93),(R (R Z5279 u86 86) u107 107),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2119 121),(R Z5758 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4422 u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4528,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1146 7),(R (R Z5418 u93 93) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2280 108),(R Z5816 u107 107),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3333⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4845 u100 100),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u90 Z1424 90),(R (R (R Z5509 u93 93) u96 96) u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u121 Z2538 121),Z6856,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3610⟩,⟨⟨(R Z488 u78 78),(R (R (R Z5132 u20 20) u84 84) u100 100),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1760 u100 100),(R Z5600 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7156,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3829⟩,⟨⟨(R u80 (R Z806 u78 78) 80),(R Z5220 u86 86),(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨(R u7 Z1981 7),(R Z5686 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2943 57),(R Z7739 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4636,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5435 u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2320,Z5858,Z2320,Z2320⟩,Z3386⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5067 u20 20) u84 84) u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1559,(R (R Z5530 u93 93) u100 100),Z1559,Z1559⟩,⟨Z2582,(R Z6891 u28 28),Z2582,Z2582⟩,Z3651⟩,⟨⟨Z546,(R (R Z5152 u20 20) u84 84),Z546,Z546⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5624 u96 96) u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u62 Z2780 62),Z7334,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3864⟩,⟨⟨(R u65 Z853 65),(R (R Z5241 u86 86) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2030,(R Z5705 u100 100),Z2030,Z2030⟩,⟨(R u57 Z3019 57),Z7780,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4219 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4755 u20 20) u84 84) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5453 u100 100),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6449,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3452⟩,⟨⟨(R u71 Z363 71),(R (R Z5098 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5561 u93 93),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2637,Z6975,Z2637,Z2637⟩,Z3712⟩,⟨⟨Z599,(R (R Z5170 u20 20) u84 84),Z599,Z599⟩,⟨Z1879,(R Z5652 u96 96),Z1879,Z1879⟩,⟨(R u119 Z2860 119),Z7520,(R u119 Z2860 119),(R u119 Z2860 119)⟩,Z3886⟩,⟨⟨Z958,(R Z5260 u86 86),Z958,Z958⟩,⟨(R Z2078 u100 100),Z5736,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R Z3069 u107 107),Z4342⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4801 u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1373,(R Z5480 u107 107),Z1373,Z1373⟩,⟨(R Z2453 u107 107),(R Z6754 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3527⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5116 u20 20) u84 84) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1714,(R Z5583 u93 93),Z1714,Z1714⟩,⟨Z2669,(R Z7085 u28 28),Z2669,Z2669⟩,Z3762⟩,⟨⟨(R u7 Z722 7),(R (R Z5187 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1928,(R Z5669 u100 100),Z1928,Z1928⟩,⟨(R (R Z2899 u55 55) u64 64),Z7637,(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩,(R (R (R Z4140 u20 20) u84 84) u96 96)⟩,⟨⟨(R Z1075 u93 93),(R Z5289 u86 86),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2136,Z5766,Z2136,Z2136⟩,(R u62 Z3188 62),(R Z4444 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27305 ok27305)
