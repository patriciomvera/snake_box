import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s37784 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260681) (lf 1044936279760633894) (lf 90117)) (node (lf 14966841503) (lf 1035933474257109003) (lf 14966841503) (lf 14966841503)) (node (lf 69823216672815) (lf 954862082686812212) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025195679) (lf 828750301493461000) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1155211) (lf 3178821) (lf 999917876880851032) (lf 1155211)) (node (lf 10847144907794593103878) (lf 1117015861950873696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768159698950) (lf 981884780365398070) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 8560289124092278980616) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1204243) (lf 3457393) (lf 1204243) (lf 1204243)) (node (lf 1062946280693907596) (lf 1144000075715411996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989319) (lf 9371999937318829768768) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574827) (lf 7674521155976508391444) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 828750302433935496) (lf 1035922479140667403) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1387137825643986964) (lf 954857684640301100) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 9150593986731289870426) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 828753601236353050) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1204359) (lf 3227925) (lf 882806693443436586) (lf 1204359)) (node (lf 10805813393) (lf 126452897726540) (lf 10805813393) (lf 10805813393)) (node (lf 17114325151) (lf 9371900851529957670964) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457315920) (lf 7305658325498614562824) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 774704907479523466) (lf 3391821) (lf 7969903274725300846660) (lf 774704907479523466)) (node (lf 15637815463) (lf 1144050653250650123) (lf 15637815463) (lf 15637815463)) (node (lf 5973352517) (lf 8634112154473037873206) (lf 5973352517) (lf 5973352517)) (node (lf 8781695141208057757862) (lf 7305631306099873546252) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 46732801122323) (lf 3187075) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819243183) (lf 8855419025868775440412) (lf 12819243183) (lf 12819243183)) (node (lf 7583965263) (lf 1080990361923141708) (lf 7583965263) (lf 7583965263)) (node (lf 132507192058063) (lf 972878684514615316) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14698143899) (lf 981883680853491723) (lf 14698143899) (lf 14698143899)) (node (lf 101717107957927) (lf 9371900847131911159852) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967257) (lf 9150666047623862812768) (lf 8120967257) (lf 8120967257)) (node (lf 16712130791) (lf 7674584212968361459744) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630618117) (lf 3211553) (lf 7305766433879904206896) (lf 4630618117)) (node (lf 2886000675) (lf 1117009264881107028) (lf 2886000675) (lf 2886000675)) (node (lf 106115624272032) (lf 8855446060660679245876) (lf 106115624272032) (lf 106115624272032)) (node (lf 1013431976714698912) (lf 891813890416492552) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1695889) (lf 3391835) (lf 7969930299621600002122) (lf 1695889)) (node (lf 1044936280432230536) (lf 810733699934355484) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 58829040083011) (lf 1116998268757835840) (lf 58829040083011) (lf 58829040083011)) (node (lf 1974505) (lf 8560054939110678544396) (lf 1974505) (lf 1974505))) (node (node (lf 14295670933) (lf 126452897726475) (lf 14295670933) (lf 14295670933)) (node (lf 106114751783085) (lf 6715425585324827770924) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 8855446078252865290324) (lf 5839167571) (lf 5839167571)) (node (lf 9372022478413690945710) (lf 8191327227616722354196) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88521223397517) (lf 864791188308672519) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526455) (lf 9150593961442522431532) (lf 12953526455) (lf 12953526455)) (node (lf 121510733373595) (lf 7305541231908302716936) (lf 121510733373595) (lf 121510733373595)) (node (lf 1121531562716496056) (lf 7305793446681575456800) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 188423) (lf 3391789) (lf 936856486981271620) (lf 188423)) (node (lf 11611185315) (lf 139646433148939) (lf 11611185315) (lf 11611185315)) (node (lf 14161633475) (lf 8043645207327418089526) (lf 14161633475) (lf 14161633475)) (node (lf 15638225093) (lf 8560172030501967134728) (lf 15638225093) (lf 15638225093))) (node (node (lf 2214731785) (lf 3424615) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131685) (lf 9150404801462079504412) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 1144019866924793920) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962027) (lf 7674737324360576057356) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10134659209) (lf 1080949679992307723) (lf 10134659209) (lf 10134659209)) (node (lf 1466419) (lf 8043600165833586163756) (lf 1466419) (lf 1466419)) (node (lf 1531272257522401300) (lf 1080987063388209238) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 132507057660081) (lf 1044936278686892054) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6375612447) (lf 1053942377691824182) (lf 6375612447) (lf 6375612447)) (node (lf 12819259547) (lf 8043600170231632674868) (lf 12819259547) (lf 12819259547)) (node (lf 1008927827197329564) (lf 7231799291609604079624) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 140203706269886) (lf 7674728330355460833316) (lf 140203706269886) (lf 140203706269886))))) (node (node (node (node (lf 286727) (lf 3244301) (lf 7674737338654227218470) (lf 286727)) (node (lf 53328528777233) (lf 1080969471201902603) (lf 53328528777233) (lf 53328528777233)) (node (lf 12953575607) (lf 1035926877187440692) (lf 12953575607) (lf 12953575607)) (node (lf 140202699612319) (lf 7674566185375712411656) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1155085) (lf 3260743) (lf 1071978769453793374) (lf 1155085)) (node (lf 15503515811) (lf 1053968763756265483) (lf 15503515811) (lf 15503515811)) (node (lf 126457663250566) (lf 1080963973643943990) (lf 126457663250566) (lf 126457663250566)) (node (lf 108203214782563847118798918) (lf 7674512144379207122956) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812127763) (lf 3391859) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 9150539909450900865052) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 1008922871206674508) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574799) (lf 7674566191972782178324) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 972878685320429704) (lf 1080958477897957420) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 99517749035156) (lf 1035922479140929580) (lf 99517749035156) (lf 99517749035156)) (node (lf 103367511432038939215151126) (lf 9371981937213971415130) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 7453277323980437848090) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335435) (lf 3211543) (lf 7674737340853250474026) (lf 1335435)) (node (lf 123705863938193) (lf 131948912148491) (lf 123705863938193) (lf 123705863938193)) (node (lf 1581121) (lf 1053941275965440052) (lf 1581121) (lf 1581121)) (node (lf 123710025212121) (lf 8191102041038283653128) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 385041) (lf 3244369) (lf 8191327254005001420868) (lf 385041)) (node (lf 15637815461) (lf 774704902915325980) (lf 15637815461) (lf 15637815461)) (node (lf 5973254153) (lf 8855491097756464660534) (lf 5973254153) (lf 5973254153)) (node (lf 1908841) (lf 7969732107153134878732) (lf 1908841) (lf 1908841))) (node (node (lf 10182981046450943836164) (lf 3383707) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16040452267) (lf 8634085118581622439964) (lf 16040452267) (lf 16040452267)) (node (lf 7584096337) (lf 1117024657037197388) (lf 7584096337) (lf 7584096337)) (node (lf 140203773485287) (lf 7674728321559367811092) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 18143888236565) (lf 1035926879402246196) (lf 18143888236565) (lf 18143888236565)) (node (lf 100617327796375) (lf 1053936877918928940) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 9150639029324633423974) (lf 16711950553) (lf 16711950553)) (node (lf 16577781943) (lf 7674593220167616217120) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 7969885249331675054128) (lf 9463472261)) (node (lf 11476967587) (lf 123154362794070) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 8855473082258443518004) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 1044936277747367944) (lf 7181492323) (lf 7181492323))) (node (node (lf 1302663) (lf 3211615) (lf 8191327260602071187536) (lf 1302663)) (node (lf 10994466657705893576714) (lf 8264952078723155656732) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 99740291179273090748661770) (lf 8265096213702441074752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076801099) (lf 7674638245168773726220) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 117110136283269) (lf 810733698323546123) (lf 117110136283269) (lf 117110136283269)) (node (lf 132504104607919) (lf 810742496698466348) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839151171) (lf 9150621005030519259220) (lf 5839151171) (lf 5839151171)) (node (lf 62129856716849) (lf 7305649325995941199894) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 121506572230797) (lf 100060658843659) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711622839) (lf 9150620983040286703660) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 5903624711100845686792) (lf 120410684874907) (lf 120410684874907)) (node (lf 2089087) (lf 7674737335355692335136) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1237127) (lf 3244337) (lf 1071964475802632260) (lf 1237127)) (node (lf 12148121765) (lf 1080983764853276683) (lf 12148121765) (lf 12148121765)) (node (lf 5167947843) (lf 8855301946572114755638) (lf 5167947843) (lf 5167947843)) (node (lf 15906709669) (lf 8191246156226359771144) (lf 15906709669) (lf 15906709669))) (node (node (lf 5436088337) (lf 3441003) (lf 5436088337) (lf 5436088337)) (node (lf 26941055082509) (lf 8043645193033766928412) (lf 26941055082509) (lf 26941055082509)) (node (lf 12248998395249496195084) (lf 8855419045659984740416) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1071986469458690218) (lf 8781541968785162420236) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14563942551) (lf 1144000075715018763) (lf 14563942551) (lf 14563942551)) (node (lf 12282405043) (lf 9150404810258172526636) (lf 12282405043) (lf 12282405043)) (node (lf 121510599237781) (lf 1080990361923141718) (lf 121510599237781) (lf 121510599237781)) (node (lf 1085498367919390896) (lf 7674737329858134196246) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 4228112407) (lf 1144014369366392843) (lf 4228112407) (lf 4228112407)) (node (lf 12752142490) (lf 9150404814656219037748) (lf 12752142490) (lf 12752142490)) (node (lf 69825498701915) (lf 8191029983444245594120) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227907) (lf 7969930278730879074340) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286739) (lf 3162383) (lf 7969930279830390702118) (lf 286739)) (node (lf 10625756967207516225552) (lf 1144019866924613643) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691372719) (lf 1144013269854945332) (lf 106115691372719) (lf 106115691372719)) (node (lf 9371954918371161129118) (lf 7231862342004387381256) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 81000833945388945089052676) (lf 3457353) (lf 7969930293024530235454) (lf 81000833945388945089052676)) (node (lf 127005875364007) (lf 1117019160754192486) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047012421) (lf 8634058111277509328950) (lf 7047012421) (lf 7047012421)) (node (lf 128108608643271) (lf 6272586616372495335436) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 1035913683047989276) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 126450683002956) (lf 14966972619) (lf 14966972619)) (node (lf 110620845065368920025317422) (lf 7231871355800711905300) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 85232590831888008332066826) (lf 1144008871808172043) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 30239992635415) (lf 1144008871808434220) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 9150666044325327929434) (lf 5973401685) (lf 5973401685)) (node (lf 8121147447) (lf 1044936278955327514) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597603) (lf 3326231) (lf 8560289142783976652842) (lf 1597603)) (node (lf 15101075617) (lf 139646433067019) (lf 15101075617) (lf 15101075617)) (node (lf 4362477601) (lf 8265123228703135580212) (lf 4362477601) (lf 4362477601)) (node (lf 123710025179297) (lf 7305676339897124077576) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 385031) (lf 3424597) (lf 8560199086184591867974) (lf 385031)) (node (lf 12416589961) (lf 8264916049926136627228) (lf 12416589961) (lf 12416589961)) (node (lf 7047094281) (lf 9372026953419035902006) (lf 7047094281) (lf 7047094281)) (node (lf 8121098345) (lf 7453232280287582666764) (lf 8121098345) (lf 8121098345))) (node (node (lf 99516339626131) (lf 3506559) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 8855473069064303984668) (lf 1450033) (lf 1450033)) (node (lf 132506252353681) (lf 1080980466318360660) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203773485231) (lf 7674737328758622568468) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1946378261) (lf 1053941278180196404) (lf 1946378261) (lf 1946378261)) (node (lf 9076653869361651925158) (lf 8265123224305089069100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033349713947) (lf 9372063008604333998182) (lf 50033349713947) (lf 50033349713947)) (node (lf 206716307161192) (lf 7305703374689027883040) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 8560226095687728234544) (lf 10000375941)) (node (lf 15235080355) (lf 126450683002891) (lf 15235080355) (lf 15235080355)) (node (lf 97322144410151951708749891) (lf 9150639001836842729524) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1925347) (lf 7674701293364533772296) (lf 1925347) (lf 1925347))) (node (node (lf 1695903) (lf 3375457) (lf 8781650092559614853200) (lf 1695903)) (node (lf 129204361732267) (lf 9150395794262824747036) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314800843) (lf 9150539929242110165056) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545429098538) (lf 936849886958714892) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10256632915856606773254) (lf 954848888546885643) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106114751766673) (lf 8633886968994110799916) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 9372062998708729348180) (lf 14698569923) (lf 14698569923)) (node (lf 1657386792661942320) (lf 7674593214670058078230) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 990879889489084564) (lf 981884780365135879) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 136902151184565) (lf 9371999926323713490988) (lf 136902151184565) (lf 136902151184565)) (node (lf 990912328639266970) (lf 7231790284410349322248) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1720444884563509310) (lf 7969930276531855818784) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1188959098322862084) (lf 3359031) (lf 1044943977549987910) (lf 1188959098322862084)) (node (lf 1351813) (lf 1144034160575987723) (lf 1351813) (lf 1351813)) (node (lf 14295802051) (lf 1080963973643862070) (lf 14295802051) (lf 14295802051)) (node (lf 129757943185572) (lf 8560199052099731406856) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 11879456909) (lf 3211631) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292621) (lf 8855301932278463594524) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 8634085138372831739968) (lf 1695823) (lf 1695823)) (node (lf 16175177963) (lf 8560199054298754662412) (lf 16175177963) (lf 16175177963))) (node (node (lf 10805747849) (lf 864785690750451719) (lf 10805747849) (lf 10805747849)) (node (lf 1499315) (lf 864785692227010604) (lf 1499315) (lf 1499315)) (node (lf 990910679573217428) (lf 1117021358502264918) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 974931) (lf 7969930271034297679894) (lf 974931) (lf 974931))) (node (node (lf 10805829783) (lf 954868679756480523) (lf 10805829783) (lf 10805829783)) (node (lf 532533) (lf 864790090273521716) (lf 532533) (lf 532533)) (node (lf 53332690001951) (lf 7231817306008113594376) (lf 53332690001951) (lf 53332690001951)) (node (lf 3350935) (lf 7674638259462424887334) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3293455) (lf 8781695105466144456742) (lf 1138821)) (node (lf 123705863954589) (lf 119852807847947) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819292335) (lf 8486457135990288580660) (lf 12819292335) (lf 12819292335)) (node (lf 53332690018385) (lf 6494001586253917896712) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 95118293049477) (lf 3244363) (lf 7674737355146901635140) (lf 95118293049477)) (node (lf 11208532105) (lf 1117021358502264843) (lf 11208532105) (lf 11208532105)) (node (lf 5436399625) (lf 8634085132875273601078) (lf 5436399625) (lf 5436399625)) (node (lf 135805726941383) (lf 7453178237092054122508) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 12013756563) (lf 3449251) (lf 12013756563) (lf 12013756563)) (node (lf 7449468967) (lf 1144000075715493916) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 1080983764853276748) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735787) (lf 7305703368091958116372) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10537361555) (lf 98961147199499) (lf 10537361555) (lf 10537361555)) (node (lf 11437512784544503578662) (lf 8486457131592242069548) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901719) (lf 9371981940512506298464) (lf 8120901719) (lf 8120901719)) (node (lf 7986798679) (lf 7674755346455666966554) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 2483101701) (lf 3277083) (lf 936849889374634032) (lf 2483101701)) (node (lf 2617548835) (lf 981901273039798283) (lf 2617548835) (lf 2617548835)) (node (lf 106115691323553) (lf 9150566944242804670516) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709890896033) (lf 7305703361494888349704) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1187979) (lf 3408215) (lf 8191327255104513048646) (lf 1187979)) (node (lf 828759099600830600) (lf 9150359765465805717532) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12101532535098593296392) (lf 1008911876090331200) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 136905372803303) (lf 828755799320117260) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12147990677) (lf 105562176487435) (lf 12147990677) (lf 12147990677)) (node (lf 11215908654132681342992) (lf 9371999917527620468764) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1080987069898670224) (lf 8486484175180238897236) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9372026984762366017710) (lf 7969930269934786052116) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2214830093) (lf 1116991672695062580) (lf 2214830093) (lf 2214830093)) (node (lf 9076653868811560468630) (lf 9371927868729675431980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558295504352788506) (lf 9372063014101892137072) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 136904835801273) (lf 936849888300892192) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 13221666949) (lf 3195179) (lf 972881985465417790) (lf 13221666949)) (node (lf 1351717) (lf 131948912230411) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 9372062981116543303732) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 7453367386077380771848) (lf 15504007363) (lf 15504007363))) (node (node (lf 1140957193) (lf 3490145) (lf 1140957193) (lf 1140957193)) (node (lf 15772016811) (lf 819740899860201500) (lf 15772016811) (lf 15772016811)) (node (lf 1053962173398212746) (lf 1035933474257289280) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 131407546245323) (lf 7453340366678639755276) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 12282159251) (lf 1008892087498440732) (lf 12282159251) (lf 12282159251)) (node (lf 16174817457) (lf 7084369473998944649260) (lf 16174817457) (lf 16174817457)) (node (lf 46734814781461) (lf 1117012562409111638) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192074449) (lf 891813891356016662) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302559) (lf 1035927976698888203) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 7084369478396991160372) (lf 16711688377) (lf 16711688377)) (node (lf 14832853149) (lf 8191020976244990836744) (lf 14832853149) (lf 14832853149)) (node (lf 140203773386943) (lf 7674638258362913259556) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 106507) (lf 3309887) (lf 972891881070067792) (lf 106507)) (node (lf 12148056197) (lf 1053965465221333003) (lf 12148056197) (lf 12148056197)) (node (lf 5839052867) (lf 8634031089679745056822) (lf 5839052867) (lf 5839052867)) (node (lf 1892455) (lf 8781587002582412951560) (lf 1892455) (lf 1892455))) (node (node (lf 14026940553) (lf 3342703) (lf 14026940553) (lf 14026940553)) (node (lf 130304007577741) (lf 981870486714155036) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 8855473088855513284672) (lf 7449747535) (lf 7449747535)) (node (lf 16175177901) (lf 8781587004781436207116) (lf 16175177901) (lf 16175177901))) (node (node (lf 14564139157) (lf 94563771711499) (lf 14564139157) (lf 14564139157)) (node (lf 1466515) (lf 8633941012189639344172) (lf 1466515) (lf 1466515)) (node (lf 52232775721031) (lf 1144050653250650198) (lf 52232775721031) (lf 52232775721031)) (node (lf 1666396739890462770) (lf 828750302701420570) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12819095707) (lf 981890277923356683) (lf 12819095707) (lf 12819095707)) (node (lf 434205) (lf 8633941016587685855284) (lf 434205) (lf 434205)) (node (lf 105784551419033653416149022) (lf 8559982879317617229832) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3383707) (lf 909828290939273254) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 1071957877524906022) (lf 155653)) (node (lf 8191210140627843104918) (lf 1035933476740448320) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216672799) (lf 98961818484788) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202833862863) (lf 7231844327605877866504) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1269899) (lf 3293509) (lf 1044953873154637912) (lf 1269899)) (node (lf 10847144912193109417990) (lf 1117015860944044043) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 113263053914246) (lf 1008906378532274230) (lf 113263053914246) (lf 113263053914246)) (node (lf 61029808365639) (lf 8781695088973470040072) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (node (lf 1062944631225090188) (lf 954848888681562140) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731143) (lf 9150666030031676768320) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929871) (lf 828747003763834900) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 972865490509791368) (lf 1035922481624170540) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 101167217918116) (lf 94563771973676) (lf 101167217918116) (lf 101167217918116)) (node (lf 65427317907479) (lf 9371954915616207143002) (lf 65427317907479) (lf 65427317907479)) (node (lf 1859763) (lf 7453250302382673575962) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1335431) (lf 3277077) (lf 891813892698193962) (lf 1335431)) (node (lf 12953329821) (lf 126450682920971) (lf 12953329821) (lf 12953329821)) (node (lf 140200551833775) (lf 981883680853770292) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401457315872) (lf 7453232278088559411208) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 774704907278172292) (lf 3440973) (lf 7969930296323065118788) (lf 774704907278172292)) (node (lf 15637733513) (lf 6641602571436743295004) (lf 15637733513) (lf 15637733513)) (node (lf 7047094341) (lf 8855473083357955145782) (lf 7047094341) (lf 7047094341)) (node (lf 9076843046387410583718) (lf 7453205258689818394636) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 9150566931048665137180) (lf 16040468655) (lf 16040468655)) (node (lf 6510223437) (lf 1117019159478976588) (lf 6510223437) (lf 6510223437)) (node (lf 132507192058031) (lf 1044936278552674324) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14698111123) (lf 1008905281637974068) (lf 14698111123) (lf 14698111123)) (node (lf 135802505339063) (lf 981879282807259180) (lf 135802505339063) (lf 135802505339063)) (node (lf 136904298930389) (lf 9372026976508780085344) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712130743) (lf 828753601639006240) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2483200005) (lf 3244321) (lf 7674728336952530599984) (lf 2483200005)) (node (lf 3422871587) (lf 1117009263874179083) (lf 3422871587) (lf 3422871587)) (node (lf 106115624206496) (lf 9150593965840568942644) (lf 106115624206496) (lf 106115624206496)) (node (lf 1013431976446263456) (lf 936849886690279432) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1302667) (lf 3440987) (lf 8191291228506517274698) (lf 1302667)) (node (lf 1044936280432214152) (lf 7822230220953321111580) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 58829979623499) (lf 1144019866924712000) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040041) (lf 828759097855049740) (lf 2040041) (lf 2040041))) (node (node (lf 99516339626117) (lf 136348502523915) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030849709) (lf 7084360466799689891884) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107603027) (lf 9150593983432754987092) (lf 6107603027) (lf 6107603027)) (node (lf 1974385) (lf 8560262109091584475156) (lf 1974385) (lf 1974385))) (node (node (lf 121506840682651) (lf 864791188308672523) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526455) (lf 9371954890327439704108) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066955) (lf 7674476113383164837896) (lf 122610245066955) (lf 122610245066955)) (node (lf 136904768684216) (lf 7674728328156437577760) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 319495) (lf 3506477) (lf 972885284000301124) (lf 319495)) (node (lf 1351843) (lf 1008926169741606923) (lf 1351843) (lf 1351843)) (node (lf 15235375299) (lf 8265006136212335362102) (lf 15235375299) (lf 15235375299)) (node (lf 15906660549) (lf 7453376393276635529224) (lf 15906660549) (lf 15906660549))) (node (node (lf 3288473609) (lf 3457383) (lf 3288473609) (lf 3288473609)) (node (lf 3288703019) (lf 864776895462899740) (lf 3288703019) (lf 3288703019)) (node (lf 42336231399437) (lf 8265123235300205346880) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411765419) (lf 7969885229540465754124) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14563860629) (lf 1116978478555529244) (lf 14563860629) (lf 14563860629)) (node (lf 3691421747) (lf 8264961094718503436332) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 1117015860944044118) (lf 119311307530437) (lf 119311307530437)) (node (lf 132506789224625) (lf 7305793441184017317910) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080595991) (lf 1080963973643681803) (lf 2080595991) (lf 2080595991)) (node (lf 12819194011) (lf 8264961099116549947444) (lf 12819194011) (lf 12819194011)) (node (lf 1826911) (lf 7305586267904576503816) (lf 1826911) (lf 1826911)) (node (lf 1148553160883421374) (lf 7674737337554715590692) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 155659) (lf 3260685) (lf 7969885243834116915238) (lf 155659)) (node (lf 10625612834976808796176) (lf 1116998269764829248) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953575599) (lf 1053941275965358132) (lf 12953575599) (lf 12953575599)) (node (lf 1144037465621479630) (lf 7969714090555602108424) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 42333143965709) (lf 3293511) (lf 1071984267011932264) (lf 42333143965709)) (node (lf 12282355879) (lf 1080990361923141643) (lf 12282355879) (lf 12282355879)) (node (lf 1035941177349128326) (lf 1116992771199778870) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108203214782563847118798886) (lf 7305586270103599759372) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10134659219) (lf 3424627) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 9371900838335818137628) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 1117009263874179148) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574767) (lf 7305649324896429572116) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 972878685320413320) (lf 1116987274648551468) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 101167217803412) (lf 1053936877918847020) (lf 101167217803412) (lf 101167217803412)) (node (lf 103367511405016791359471638) (lf 8855491117547673960538) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523817079) (lf 882806692369694746) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597579) (lf 3227927) (lf 8560199070791429079082) (lf 1597579)) (node (lf 123708011454621) (lf 136347495530507) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592305) (lf 1080962874132316212) (lf 4362592305) (lf 4362592305)) (node (lf 123710025212113) (lf 8560036922513145774088) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 253963) (lf 3342673) (lf 8560262135479863541828) (lf 253963)) (node (lf 12416491657) (lf 7822194192156302082076) (lf 12416491657) (lf 12416491657)) (node (lf 7046995977) (lf 9150639002936354357302) (lf 7046995977) (lf 7046995977)) (node (lf 66528037642343) (lf 6272640659568023879692) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10537312403) (lf 3408255) (lf 10537312403) (lf 10537312403)) (node (lf 12819226791) (lf 8855446047466539712540) (lf 12819226791) (lf 12819226791)) (node (lf 6510223377) (lf 1144050653250650188) (lf 6510223377) (lf 6510223377)) (node (lf 131407411994831) (lf 7969876226739257507860) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 18143888236557) (lf 1035926877187244043) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015642742935) (lf 1080958476085805100) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354476007636) (lf 9371999958209550696550) (lf 136354476007636) (lf 136354476007636)) (node (lf 1144050661371723958) (lf 7305676353091263610912) (lf 1144050661371723958) (lf 1144050661371723958)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 8191246178216592326704) (lf 10000343173)) (node (lf 12013838499) (lf 123151745466379) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 9150620987438333214772) (lf 5033730115) (lf 5033730115)) (node (lf 7181459523) (lf 1071957875511640072) (lf 7181459523) (lf 7181459523))) (node (node (lf 1433735) (lf 3277151) (lf 8560262142076933308496) (lf 1433735)) (node (lf 90068884478223274941366282) (lf 8486313007608072929308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 8486457142587358347328) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 7969786150348663422988) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7822230220957683957892) (lf 810733704162213916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953460909) (lf 8043591158634331406380) (lf 12953460909) (lf 12953460909)) (node (lf 14698586323) (lf 9150639019429028773972) (lf 14698586323) (lf 14698586323)) (node (lf 62129454063665) (lf 7674584207470803320854) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88521223348365) (lf 954863185621057590) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622839) (lf 9371981911925203976236) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253867210) (lf 6124985639985762959368) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 69826438225983) (lf 7969885240535582031904) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1368199) (lf 3260721) (lf 936857586492899398) (lf 1368199)) (node (lf 11611185285) (lf 1117012562409111563) (lf 11611185285) (lf 11611185285)) (node (lf 5704818755) (lf 9150449851752004452406) (lf 5704818755) (lf 5704818755)) (node (lf 15637979301) (lf 8560181037701221892104) (lf 15637979301) (lf 15637979301))) (node (node (lf 5436219409) (lf 3457387) (lf 5436219409) (lf 5436219409)) (node (lf 3288702989) (lf 8265006121918684200988) (lf 3288702989) (lf 3288702989)) (node (lf 1495239061920104460) (lf 9150566950839874437184) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1071986469458493610) (lf 7674755338759085572108) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12416376969) (lf 810742494416699399) (lf 12416376969) (lf 12416376969)) (node (lf 1482931) (lf 9371765739143089799212) (lf 1482931) (lf 1482931)) (node (lf 119311307415701) (lf 1117019159478976598) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367650955440) (lf 7969885235038023893014) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 6375596055) (lf 105558217064455) (lf 6375596055) (lf 6375596055)) (node (lf 12752076954) (lf 9371765743541136310324) (lf 12752076954) (lf 12752076954)) (node (lf 53332690034719) (lf 8559964864919107715080) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260675) (lf 8560226089090658467876) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548899) (lf 3211535) (lf 8560226090190170095654) (lf 548899)) (node (lf 10625756967207516209168) (lf 9060401228) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 140200686117047) (lf 954862082821095476) (lf 140200686117047) (lf 140200686117047)) (node (lf 1144037465621381278) (lf 7305649318299359805448) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 81000834017446539126980612) (lf 3490121) (lf 8191291221909447508030) (lf 81000834017446539126980612)) (node (lf 8486322024707295297670) (lf 1144040758250029158) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4765294601) (lf 8855419040162426601526) (lf 4765294601) (lf 4765294601)) (node (lf 135805726957799) (lf 828747003226963980) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 10403111059) (lf 3375481) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 1053928081825906716) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 131948912230476) (lf 16040714443) (lf 16040714443)) (node (lf 110621361578709332567638062) (lf 7305658332095684329492) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10404368998033204142090) (lf 819754091852234763) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 34638307581975) (lf 954857684774584364) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 9372026973210245202010) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800679) (lf 1071957876719599642) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 7158066364012550996100) (lf 3162395) (lf 8781650071668893925418) (lf 7158066364012550996100)) (node (lf 123708011454609) (lf 139647305891916) (lf 123708011454609) (lf 123708011454609)) (node (lf 1441187619047604256) (lf 8486484157588052852788) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025113761) (lf 7674611221371986198536) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 385055) (lf 3473749) (lf 7969930297422576746566) (lf 385055)) (node (lf 15637881009) (lf 8486276978811053899804) (lf 15637881009) (lf 15637881009)) (node (lf 7047159817) (lf 954868679756578880) (lf 7047159817) (lf 7047159817)) (node (lf 16175145191) (lf 7674593209172499939340) (lf 16175145191) (lf 16175145191))) (node (node (lf 117108525670547) (lf 85771235328007) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446959) (lf 9150620974244193681436) (lf 62126769446959) (lf 62126769446959)) (node (lf 131956429430990) (lf 1117009263874195540) (lf 131956429430990) (lf 131956429430990)) (node (lf 140203773452495) (lf 7969885233938512265236) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1946378253) (lf 1080962875676033076) (lf 1946378253) (lf 1946378253)) (node (lf 9076653869361651925142) (lf 8634058105779951190060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275530) (lf 9150666053121420951658) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 206716307161176) (lf 7674638256163890004000) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 11074117765) (lf 3227943) (lf 891817192172601406) (lf 11074117765)) (node (lf 12013887651) (lf 126453166162006) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 9371999930721760002100) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 7969849198544423469064) (lf 1859779) (lf 1859779))) (node (node (lf 1695919) (lf 3408225) (lf 1695919) (lf 1695919)) (node (lf 11611234467) (lf 9371756723147742019612) (lf 11611234467) (lf 11611234467)) (node (lf 129207314768067) (lf 9371900858127027437632) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545428901930) (lf 972878683977744396) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10256777031044682629126) (lf 85770967367708) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132504104607917) (lf 8855247897879028072492) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569875) (lf 1008926169741606998) (lf 14698569875) (lf 14698569875)) (node (lf 1657386792259289136) (lf 7305703369191469744150) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 990879889489084556) (lf 1008906381149601846) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1515701) (lf 9150666019036560490540) (lf 1515701) (lf 1515701)) (node (lf 999919527894007962) (lf 7305577260705321746440) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140204310388959) (lf 8560226086891635212320) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1122437) (lf 3408183) (lf 1071965575314260038) (lf 1122437)) (node (lf 99517413499013) (lf 1144034161448697946) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295801989) (lf 1116992771199696950) (lf 14295801989) (lf 14295801989)) (node (lf 127558517031076) (lf 7969930263337716285448) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 14026940557) (lf 3244399) (lf 14026940557) (lf 14026940557)) (node (lf 95119232770189) (lf 9150449837458353291292) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 8855446067257749012544) (lf 5436465227) (lf 5436465227)) (node (lf 1941739) (lf 8781559983183671934988) (lf 1941739) (lf 1941739))) (node (node (lf 12416458901) (lf 864785690750451723) (lf 12416458901) (lf 12416458901)) (node (lf 12282388643) (lf 8043645201829859950636) (lf 12282388643) (lf 12282388643)) (node (lf 972894631594852500) (lf 1144042956669141078) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 974899) (lf 8560226081394077073430) (lf 974899) (lf 974899))) (node (node (lf 12819112095) (lf 105558888153095) (lf 12819112095) (lf 12819112095)) (node (lf 532525) (lf 8043645206227906461748) (lf 532525) (lf 532525)) (node (lf 69825498701903) (lf 7305604282303086018568) (lf 69825498701903) (lf 69825498701903)) (node (lf 3482023) (lf 855785095410728998) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 7305703380186586021930) (lf 1204357)) (node (lf 12953329823) (lf 119856096297036) (lf 12953329823) (lf 12953329823)) (node (lf 12819292319) (lf 8634031088580233429044) (lf 12819292319) (lf 12819292319)) (node (lf 53332690018337) (lf 828753600028393480) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 6346382602072256233604) (lf 3260747) (lf 7969885260326791331908) (lf 6346382602072256233604)) (node (lf 15637733541) (lf 1117021359777448042) (lf 15637733541) (lf 15637733541)) (node (lf 7047159879) (lf 8855446061760190873654) (lf 7047159879) (lf 7047159879)) (node (lf 131407143297191) (lf 7674539165976971395084) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161240211) (lf 3473785) (lf 14161240211) (lf 14161240211)) (node (lf 7449600047) (lf 8265123215508996046876) (lf 7449600047) (lf 7449600047)) (node (lf 8781650092566125297862) (lf 1117012562409111628) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090831) (lf 7674638249566820237332) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 120407060603027) (lf 954862082686615563) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437512784544503578646) (lf 8634031084182186917932) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288981) (lf 8855491120846208843872) (lf 6510288981) (lf 6510288981)) (node (lf 7986798647) (lf 8191291202118238208026) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4630585349) (lf 3293467) (lf 972878686393663536) (lf 4630585349)) (node (lf 2885984291) (lf 1008922873824018516) (lf 2885984291) (lf 2885984291)) (node (lf 106115288670369) (lf 9371927873127721943092) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709622460577) (lf 7674638242969750470664) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1187975) (lf 3424599) (lf 8560262136579375169606) (lf 1187975)) (node (lf 1044936280432230564) (lf 9371720694350722990108) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12101532535098593280008) (lf 1035933474257207360) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 16175145191) (lf 7305676342096147333132) (lf 16175145191) (lf 16175145191))) (node (node (lf 14295474325) (lf 9060319243) (lf 14295474325) (lf 14295474325)) (node (lf 11216124826914795126800) (lf 9150666010240467468316) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080987069898670224) (lf 8855419056655101018196) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8855513644349823500462) (lf 8191291198819703324692) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1946329101) (lf 1116991671687872523) (lf 1946329101) (lf 1946329101)) (node (lf 12416639157) (lf 8486511174787770613804) (lf 12416639157) (lf 12416639157)) (node (lf 12765570287405265141786) (lf 6124949611188743929864) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 136905708339416) (lf 972878685319921696) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 13221798021) (lf 3244331) (lf 999903583229689918) (lf 13221798021)) (node (lf 29140078338083) (lf 136348502523990) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624729795) (lf 864791189114060854) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 7674728314962298044424) (lf 15504007331) (lf 15504007331))) (node (node (lf 2214731789) (lf 3514795) (lf 2214731789) (lf 2214731789)) (node (lf 15771984035) (lf 8043600157037493141532) (lf 15771984035) (lf 15771984035)) (node (lf 1053962173196812426) (lf 1053947873035206720) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131407546245291) (lf 7674701295563557027852) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 12282224791) (lf 1008892084880637963) (lf 12282224791) (lf 12282224791)) (node (lf 16174686353) (lf 819749695282135084) (lf 16174686353) (lf 16174686353)) (node (lf 48933972254741) (lf 1144034160575987798) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192074417) (lf 909828289865531414) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214846491) (lf 1053942375476805639) (lf 2214846491) (lf 2214846491)) (node (lf 16711688377) (lf 819754093328646196) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 8559955857719852957704) (lf 15101305045) (lf 15101305045)) (node (lf 140204243271902) (lf 7969786163542802956324) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 221195) (lf 3350935) (lf 999913478834339920) (lf 221195)) (node (lf 1368103) (lf 1080987063388209159) (lf 1368103) (lf 1368103)) (node (lf 6912794691) (lf 8855392018564662329398) (lf 6912794691) (lf 6912794691)) (node (lf 57731273482279) (lf 8191327221019652587528) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 11879587985) (lf 3375473) (lf 11879587985) (lf 11879587985)) (node (lf 130303739076749) (lf 1008892084881031196) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 9150620994035402981440) (lf 5302214727) (lf 5302214727)) (node (lf 1941677) (lf 8781695091172493295628) (lf 1941677) (lf 1941677))) (node (node (lf 14563942537) (lf 981879282806915079) (lf 14563942537) (lf 14563942537)) (node (lf 1482805) (lf 8855301941074556616748) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 8486511200076538052698) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 7305631313796454940698) (lf 2023651) (lf 2023651))) (node (node (lf 14966579355) (lf 1008911878707740736) (lf 14966579355) (lf 14966579355)) (node (lf 368669) (lf 8855301945472603127860) (lf 368669) (lf 368669)) (node (lf 105785658228184424395685918) (lf 6051252706886319079432) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178761) (lf 936849888703545382) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 286725) (lf 3178765) (lf 7674728331454972461094) (lf 286725)) (node (lf 1318945) (lf 1053947873035026439) (lf 1318945) (lf 1318945)) (node (lf 11732417495893667069982) (lf 981883680853688372) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 140202833862815) (lf 7305631303900850290696) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1400971) (lf 3211591) (lf 1071975470918910040) (lf 1400971)) (node (lf 88859811120685952352403462) (lf 1144037459110920203) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035941177349128326) (lf 1035927976699150390) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 65428391780423) (lf 828743704692031500) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1812111379) (lf 3506545) (lf 1812111379) (lf 1812111379)) (node (lf 1062946280693858444) (lf 8486457122796149047324) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449862223) (lf 9372026958916594040896) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929839) (lf 828750302298767380) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 972878685320429716) (lf 1053936877918584843) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 101167217918100) (lf 981879282807177260) (lf 101167217918100) (lf 101167217918100)) (node (lf 65426780905495) (lf 8855473103149164445786) (lf 65426780905495) (lf 65426780905495)) (node (lf 1728691) (lf 7674611231267590848538) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597575) (lf 3293461) (lf 936849888971980842) (lf 1597575)) (node (lf 15100813469) (lf 128649974611979) (lf 15100813469) (lf 15100813469)) (node (lf 140200551833759) (lf 1008905279020646452) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457250336) (lf 7674593206973476683784) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 139275) (lf 3457357) (lf 8191291225207982391364) (lf 139275)) (node (lf 12416589989) (lf 6715389547731715719196) (lf 12416589989) (lf 12416589989)) (node (lf 5436383241) (lf 9150620988537844842550) (lf 5436383241) (lf 5436383241)) (node (lf 9076870068535266164902) (lf 7674566187574735667212) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801122309) (lf 3416479) (lf 46732801122309) (lf 46732801122309)) (node (lf 11745452199) (lf 9371927859933582409756) (lf 11745452199) (lf 11745452199)) (node (lf 7583965261) (lf 1117021358502264908) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735759) (lf 7674701299961603538964) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 8043492070650799079562) (lf 1008905279020367883) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015642841255) (lf 1008900880974135340) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 9372063005305799114848) (lf 15101272277) (lf 15101272277)) (node (lf 17114783975) (lf 7231871362397781671968) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630683653) (lf 3277089) (lf 8191237171017337569328) (lf 4630683653)) (node (lf 6644097059) (lf 1144030862041055243) (lf 6644097059) (lf 6644097059)) (node (lf 106115221553312) (lf 9371954894725486215220) (lf 106115221553312) (lf 106115221553312)) (node (lf 1013430876934635680) (lf 972878683709308936) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1433739) (lf 3473755) (lf 8560226109981379395658) (lf 1433739)) (node (lf 1400875) (lf 810733700605444124) (lf 1400875) (lf 1400875)) (node (lf 58829174300739) (lf 954868679890862144) (lf 58829174300739) (lf 58829174300739)) (node (lf 16712081641) (lf 7305703363693911605260) (lf 16712081641) (lf 16712081641))) (node (node (lf 117108525670533) (lf 774704900767711239) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953460911) (lf 810742496027377708) (lf 12953460911) (lf 12953460911)) (node (lf 5704933395) (lf 9371954912317672259668) (lf 5704933395) (lf 5704933395)) (node (lf 62129856913489) (lf 8560289130689348747284) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86322065875085) (lf 864791193341919286) (lf 86322065875085) (lf 86322065875085)) (node (lf 136902151184567) (lf 8634112148975479734316) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066907) (lf 7969624018563054534664) (lf 122610245066907) (lf 122610245066907)) (node (lf 1941725) (lf 8191237162221244547104) (lf 1941725) (lf 1941725)))) (node (node (node (lf 581639) (lf 3178801) (lf 999906881764573252) (lf 581639)) (node (lf 11611185315) (lf 1035947767908483083) (lf 11611185315) (lf 11611185315)) (node (lf 8338874188302428700867) (lf 8486367065097252634678) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15235326117) (lf 7674737322161552801800) (lf 15235326117) (lf 15235326117))) (node (node (lf 5435957257) (lf 3359083) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131661) (lf 7822284264148849655836) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 8486484164185122619456) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207851638955) (lf 8191246158425383026700) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10805764233) (lf 1116978477548142603) (lf 10805764233) (lf 10805764233)) (node (lf 3557187619) (lf 8633895976193365557292) (lf 3557187619) (lf 3557187619)) (node (lf 117112149942421) (lf 1144037459110920278) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367919587536) (lf 7674728322658879438870) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 4228112411) (lf 1116992771199516683) (lf 4228112411) (lf 4228112411)) (node (lf 12013887643) (lf 8633895980591412068404) (lf 12013887643) (lf 12013887643)) (node (lf 53332690034775) (lf 7674521149379438624776) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162371) (lf 7969885242734605287460) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286731) (lf 3293453) (lf 8191246172719034187814) (lf 286731)) (node (lf 10625756950164884652048) (lf 1116998268757737483) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12953575583) (lf 1080962874132234292) (lf 12953575583) (lf 12953575583)) (node (lf 1008928926708908190) (lf 8191075019440519381000) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 42334217805837) (lf 3342663) (lf 7674737351848366751806) (lf 42334217805837)) (node (lf 15503581351) (lf 1117019160485757030) (lf 15503581351) (lf 15503581351)) (node (lf 5436399685) (lf 1144014369366655030) (lf 5436399685) (lf 5436399685)) (node (lf 108203214755541699262988326) (lf 7674521151578461880332) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10403094675) (lf 3473779) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 981870486714236956) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 119852807929932) (lf 16040730831) (lf 16040730831)) (node (lf 69826438324327) (lf 7674584206371291693076) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1269787) (lf 1116987273641295883) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 1080958476085723180) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 9150639022727563657306) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 891813891624452122) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335443) (lf 3277079) (lf 8191291210914331230250) (lf 1335443)) (node (lf 12953329809) (lf 136348770959436) (lf 12953329809) (lf 12953329809)) (node (lf 4362592289) (lf 1116991671688151092) (lf 4362592289) (lf 4362592289)) (node (lf 123710025212065) (lf 8781397851398063046664) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 385035) (lf 3375445) (lf 8560289157077627813956) (lf 385035)) (node (lf 15637880997) (lf 774704903586414620) (lf 15637880997) (lf 15637880997)) (node (lf 7047159889) (lf 9371999931821271629878) (lf 7047159889) (lf 7047159889)) (node (lf 7584161895) (lf 828753600296828940) (lf 7584161895) (lf 7584161895))) (node (node (lf 12147925139) (lf 3441023) (lf 12147925139) (lf 12147925139)) (node (lf 16040452263) (lf 9150593952646429409308) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298487312) (lf 981901273039814740) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 131407411994799) (lf 8191237155624174780436) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214830107) (lf 1053941277911760948) (lf 2214830107) (lf 2214830107)) (node (lf 135801968320663) (lf 1116987273641639980) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 9150666050922397696102) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 828759099197227040) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 8560181059691454447664) (lf 11074084997)) (node (lf 11476983971) (lf 123154631229526) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 9371981916323250487348) (lf 5033746499) (lf 5033746499)) (node (lf 7181459491) (lf 7231979435594699227144) (lf 7181459491) (lf 7181459491))) (node (node (lf 1695879) (lf 3318163) (lf 8781623070961850581072) (lf 1695879)) (node (lf 10994736874783047434250) (lf 8633886960198017777692) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410416439491) (lf 8634031095177303195712) (lf 120410416439491) (lf 120410416439491)) (node (lf 58830516477995) (lf 891813890684928012) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1237015) (lf 864776894657298443) (lf 1237015) (lf 1237015)) (node (lf 11879686289) (lf 8264952087519248678956) (lf 11879686289) (lf 11879686289)) (node (lf 14295916739) (lf 9150666041026793046100) (lf 14295916739) (lf 14295916739)) (node (lf 1657386792662138960) (lf 828753600967917590) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 121506840682637) (lf 100064618528822) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526453) (lf 8855491092258906521644) (lf 12953526453) (lf 12953526453)) (node (lf 999920078253867162) (lf 828743704423596040) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1720444884563640414) (lf 8191246169420499304480) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1630343) (lf 3309873) (lf 972886383511928902) (lf 1630343)) (node (lf 1417381) (lf 1117012563684425818) (lf 1417381) (lf 1417381)) (node (lf 5704884293) (lf 981884780365316150) (lf 5704884293) (lf 5704884293)) (node (lf 15906414757) (lf 8781541966586139164680) (lf 15906414757) (lf 15906414757))) (node (node (lf 9731940489) (lf 3506539) (lf 9731940489) (lf 9731940489)) (node (lf 11068262641749675245580) (lf 8486367050803601473564) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1495237412451287052) (lf 9371927879724791709760) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1062978719843958954) (lf 7969903243938975268876) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14563860617) (lf 810742494416699403) (lf 14563860617) (lf 14563860617)) (node (lf 12148170915) (lf 864785691555921964) (lf 12148170915) (lf 12148170915)) (node (lf 121510330671253) (lf 1144040757645852758) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085497268139327664) (lf 8191246163922941165590) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 6375858207) (lf 105558217064459) (lf 6375858207) (lf 6375858207)) (node (lf 11946770586) (lf 864790089602433076) (lf 11946770586) (lf 11946770586)) (node (lf 53332690001999) (lf 6125012661583527231496) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293443) (lf 828755801064947750) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 8781587019075087368230) (lf 77978150488493595035746308)) (node (lf 10805829789) (lf 5771984907) (lf 10805829789) (lf 10805829789)) (node (lf 140200686117039) (lf 8043735278220454035508) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144036915530023070) (lf 7674584199774221926408) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 81000834017453136196747268) (lf 3162443) (lf 8560226103384309628990) (lf 81000834017453136196747268)) (node (lf 11879637157) (lf 1144040757645852683) (lf 11879637157) (lf 11879637157)) (node (lf 5973352519) (lf 9150566945342316298294) (lf 5973352519) (lf 5973352519)) (node (lf 131407277777095) (lf 7231817308207136849932) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12013723795) (lf 3408249) (lf 12013723795) (lf 12013723795)) (node (lf 7449468971) (lf 1080949679992782876) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 136347495612492) (lf 14966972615) (lf 14966972615)) (node (lf 110621361578709332299202606) (lf 7674593213570546450452) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10671595675) (lf 819754097556504628) (lf 10671595675) (lf 10671595675)) (node (lf 65424633159703) (lf 8043735273822407524396) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 9372063002007264231514) (lf 6510288983) (lf 6510288983)) (node (lf 8523800663) (lf 7674701303260138422298) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 872488965) (lf 3195163) (lf 882806693846089776) (lf 872488965)) (node (lf 8265006124671624773776) (lf 116557292945492) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691389105) (lf 8634058110177997701172) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709890961617) (lf 828759097586614280) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 647215) (lf 3490133) (lf 8191291226307494019142) (lf 647215)) (node (lf 15637815433) (lf 8633850931400998748188) (lf 15637815433) (lf 15637815433)) (node (lf 12101532535098593296452) (lf 105558888251456) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16712016103) (lf 8560036924712169029644) (lf 16712016103) (lf 16712016103))) (node (node (lf 117110136283283) (lf 98965106622475) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446957) (lf 9371981903129110954012) (lf 62126769446957) (lf 62126769446957)) (node (lf 123159329751184) (lf 1144030862041071700) (lf 123159329751184) (lf 123159329751184)) (node (lf 140203773452463) (lf 8191246162823429537812) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888187405) (lf 1080962874132037643) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076626847213796245654) (lf 8855419034664868462636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275482) (lf 9372026982006338224234) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 206716307046488) (lf 882806692772347936) (lf 206716307046488) (lf 206716307046488)))) (node (node (node (lf 13221601413) (lf 3309863) (lf 909831590682116158) (lf 13221601413)) (node (lf 15235113123) (lf 128649974693899) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 9150666023434607001652) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 8560145008904202862600) (lf 1859747) (lf 1859747))) (node (node (lf 7600842271574581133446) (lf 3440993) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129204227498147) (lf 7084369465202851627036) (lf 129204227498147) (lf 129204227498147)) (node (lf 981897982089117834) (lf 981890277923536960) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1630361895557480490) (lf 1044936278015803404) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 84023517546408279781031942) (lf 85767678558219) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030833297) (lf 9150395803058917769260) (lf 132503030833297) (lf 132503030833297)) (node (lf 981901281160872082) (lf 1053962166686400598) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 132507192107241) (lf 7674638250666331865110) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 990878240020267148) (lf 1008906378532012043) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16711622837) (lf 9372026947921477763116) (lf 16711622837) (lf 16711622837)) (node (lf 15101305051) (lf 7674512142180183867400) (lf 15101305051) (lf 15101305051)) (node (lf 140204310388927) (lf 828753601907441700) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1187977) (lf 3522871) (lf 936859785516154954) (lf 1187977)) (node (lf 12148121765) (lf 1035951068658057312) (lf 12148121765) (lf 12148121765)) (node (lf 116561454579844) (lf 1144014369366573110) (lf 116561454579844) (lf 116561454579844)) (node (lf 129757540286628) (lf 8191291192222633558024) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 10805715081) (lf 3285391) (lf 10805715081) (lf 10805715081)) (node (lf 130303739125901) (lf 9371810766343270563868) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465223) (lf 9150593972437638709312) (lf 5436465223) (lf 5436465223)) (node (lf 15906726061) (lf 8191291194421656813580) (lf 15906726061) (lf 15906726061))) (node (node (lf 14563942549) (lf 94563100622859) (lf 14563942549) (lf 14563942549)) (node (lf 12282388627) (lf 8265006130714777223212) (lf 12282388627) (lf 12282388627)) (node (lf 990909030104334484) (lf 1117024657037197398) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 811091) (lf 8781587010278994346006) (lf 811091) (lf 811091))) (node (node (lf 14966595743) (lf 105562176667712) (lf 14966595743) (lf 14966595743)) (node (lf 532509) (lf 8265006135112823734324) (lf 532509) (lf 532509)) (node (lf 69825498701855) (lf 7674539163777948139528) (lf 69825498701855) (lf 69825498701855)) (node (lf 3514795) (lf 882806693175001126) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 7969786166841337839658) (lf 1335429)) (node (lf 15100813471) (lf 123154362794060) (lf 15100813471) (lf 15100813471)) (node (lf 17114325175) (lf 8855392017465150701620) (lf 17114325175) (lf 17114325175)) (node (lf 53332689952801) (lf 7010510420318724866056) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 702640716170477700) (lf 3293515) (lf 8191246189211708604484) (lf 702640716170477700)) (node (lf 12416589991) (lf 1117024657037197323) (lf 12416589991) (lf 12416589991)) (node (lf 5973270537) (lf 9150593966940080570422) (lf 5973270537) (lf 5973270537)) (node (lf 9076870068535266394310) (lf 8559982881516640485388) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702699) (lf 8486484144393913319452) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 1117015860944044108) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 891813891221798932) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14698127515) (lf 954862086377865268) (lf 14698127515) (lf 14698127515)) (node (lf 11437512780695877238806) (lf 8855392013067104190508) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769429) (lf 9150639026026098540640) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986667575) (lf 8560226083593100328986) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 1044936280431722544) (lf 1409392645)) (node (lf 3422855203) (lf 1035944471588290644) (lf 3422855203) (lf 3422855203)) (node (lf 869299194036617376) (lf 8486511179185817124916) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1013431976714764496) (lf 7969786148149640167432) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1302673) (lf 3490135) (lf 8560289158177139441734) (lf 1302673)) (node (lf 1044931881714614408) (lf 6715425576528734748700) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1663051) (lf 1053947873035124800) (lf 1663051) (lf 1663051)) (node (lf 16712016103) (lf 7453250294686092181516) (lf 16712016103) (lf 16712016103))) (node (node (lf 12147925125) (lf 9060401163) (lf 12147925125) (lf 12147925125)) (node (lf 11216124835161333678096) (lf 9372026939125384740892) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 131956429430928) (lf 9150566961834990714964) (lf 131956429430928) (lf 131956429430928)) (node (lf 9372026984762365821102) (lf 8560226080294565445652) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10477894764999764770828) (lf 1116991672963498036) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12416639157) (lf 8634085127377715462188) (lf 12416639157) (lf 12416639157)) (node (lf 122610379350219) (lf 828739306377019400) (lf 122610379350219) (lf 122610379350219)) (node (lf 136905708339384) (lf 1044936279357980704) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 1105927) (lf 3309867) (lf 1044939579503476798) (lf 1105927)) (node (lf 10773132750418740527108) (lf 136347495612427) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161600707) (lf 7822284278442500816950) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 7969876220142187741192) (lf 15772442819) (lf 15772442819))) (node (node (lf 3288473613) (lf 3359079) (lf 3288473613) (lf 3288473613)) (node (lf 8633859947400709554314) (lf 8264961085922410414108) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478159274122) (lf 1080969471202082880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130307900137643) (lf 7969876222341210996748) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 819742003734659206) (lf 1035913685262712860) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 132504104607889) (lf 7822239236948668891180) (lf 132504104607889) (lf 132504104607889)) (node (lf 1531272257522516036) (lf 1035951066443415638) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 132507191877809) (lf 936849887629803542) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214846487) (lf 1053942377423388726) (lf 2214846487) (lf 2214846487)) (node (lf 2039993) (lf 7822239241346715402292) (lf 2039993) (lf 2039993)) (node (lf 15101304989) (lf 5903633718300100444168) (lf 15101304989) (lf 15101304989)) (node (lf 140204243271870) (lf 936849888569327652) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 352267) (lf 3440961) (lf 1044949475108126800) (lf 352267)) (node (lf 30239724199971) (lf 1080987064931844192) (lf 30239724199971) (lf 30239724199971)) (node (lf 5839118407) (lf 9150539923744552026166) (lf 5839118407) (lf 5839118407)) (node (lf 61029942616135) (lf 8560262102494514708488) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14027071633) (lf 3408241) (lf 14027071633) (lf 14027071633)) (node (lf 792728653582860428) (lf 1080949679992700956) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 8855491103254022799424) (lf 6375989323) (lf 6375989323)) (node (lf 1957999) (lf 7231799298206673846292) (lf 1957999) (lf 1957999))) (node (node (lf 14564139169) (lf 981879282806915083) (lf 14564139169) (lf 14564139169)) (node (lf 3557187605) (lf 9150449846254446313516) (lf 3557187605) (lf 3557187605)) (node (lf 48934106488855) (lf 8634085152666482901082) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 7453205266386399789082) (lf 2023635) (lf 2023635))) (node (node (lf 12819095703) (lf 1008911876090232843) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 9150449850652492824628) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 6125039683181291503624) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211529) (lf 972878685722574886) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155655) (lf 3195149) (lf 8191237165519779430438) (lf 155655)) (node (lf 53328528793629) (lf 1053947873035026443) (lf 53328528793629) (lf 53328528793629)) (node (lf 11732696719620923834398) (lf 1008905279020564532) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 140202699612367) (lf 7453205256490795139080) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1663115) (lf 3227975) (lf 1044957171689521246) (lf 1663115)) (node (lf 12282290339) (lf 1144037459983581280) (lf 12282290339) (lf 12282290339)) (node (lf 126457193447558) (lf 1053942375477067830) (lf 126457193447558) (lf 126457193447558)) (node (lf 61029808136231) (lf 7231790286609372577804) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3422724115) (lf 3359091) (lf 3422724115) (lf 3422724115)) (node (lf 1433647) (lf 8855392004271011168284) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 9372062987713613070400) (lf 14027448523) (lf 14027448523)) (node (lf 69826572574823) (lf 7305631310497920057364) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 972878684649324680) (lf 1080958476085461003) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 828761849185206420) (lf 1008900880974053420) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103367511432038939215151174) (lf 9150621008329054142554) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135255098540210) (lf 8191120065332397817882) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 1204363) (lf 3162391) (lf 1044936280029069354) (lf 1204363)) (node (lf 106113677893777) (lf 131950455947340) (lf 106113677893777) (lf 106113677893777)) (node (lf 9371810785588483047582) (lf 1035926877187522612) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1585320401054597152) (lf 7969741112153366380552) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 253969) (lf 3490125) (lf 8560226106682844512324) (lf 253969)) (node (lf 11879620745) (lf 7084324429206577840156) (lf 11879620745) (lf 11879620745)) (node (lf 7047159877) (lf 9371981917422762115126) (lf 7047159877) (lf 7047159877)) (node (lf 9076870067985174806694) (lf 7674584201973245181964) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10182836931262867980292) (lf 3359103) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819226795) (lf 8486511165991677591580) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 1144042956669141068) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735727) (lf 7305793440084505690132) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1286173) (lf 1008905281906409524) (lf 1286173) (lf 1286173)) (node (lf 105015642841239) (lf 1035922479141011500) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 8855491124144743727206) (lf 16711885013) (lf 16711885013)) (node (lf 17114783927) (lf 7305658338692754096160) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630814725) (lf 3326241) (lf 7674737344151785357360) (lf 4630814725)) (node (lf 11208532131) (lf 119852807929867) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 8634112153373526245428) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 999900281473581064) (lf 1859683) (lf 1859683))) (node (node (lf 1695883) (lf 3490139) (lf 8560289160376162697290) (lf 1695883)) (node (lf 58826892337187) (lf 8043591149838238384156) (lf 58826892337187) (lf 58826892337187)) (node (lf 99739700883462732043010058) (lf 8043735284817523802176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925227) (lf 7453277316283856453644) (lf 1925227) (lf 1925227))) (node (node (lf 117110136348821) (lf 774704907143184412) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686383) (lf 7822230229749414133804) (lf 16174686383) (lf 16174686383)) (node (lf 6107619411) (lf 8855473099850629562452) (lf 6107619411) (lf 6107619411)) (node (lf 62129856913457) (lf 7305631311597431685142) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 121506572230805) (lf 100060658843655) (lf 121506572230805) (lf 121506572230805)) (node (lf 1515703) (lf 8855473077860397006892) (lf 1515703) (lf 1515703)) (node (lf 122610245001371) (lf 5534689829625983565832) (lf 122610245001371) (lf 122610245001371)) (node (lf 1933532) (lf 8560172043696106668064) (lf 1933532) (lf 1933532)))) (node (node (node (lf 1122439) (lf 3211569) (lf 1044942878038360132) (lf 1122439)) (node (lf 12148056227) (lf 1053962166686400523) (lf 12148056227) (lf 12148056227)) (node (lf 1613893) (lf 8633941017687197483062) (lf 1613893) (lf 1613893)) (node (lf 15906709701) (lf 7969885227341442498568) (lf 15906709701) (lf 15906709701))) (node (node (lf 3288604689) (lf 3391851) (lf 3288604689) (lf 3288604689)) (node (lf 24741897609229) (lf 864776896133988380) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920104516) (lf 8634058116775067467840) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1071986469458690250) (lf 8560181039900245147660) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 12416458903) (lf 1116978478823964700) (lf 12416458903) (lf 12416458903)) (node (lf 3691405347) (lf 8855256905078282829868) (lf 3691405347) (lf 3691405347)) (node (lf 121510599237829) (lf 1053968763756265558) (lf 121510599237829) (lf 121510599237829)) (node (lf 1085498367919587504) (lf 7969876227838769135638) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6375596059) (lf 1144014369366392839) (lf 6375596059) (lf 6375596059)) (node (lf 12752142506) (lf 8855256909476329340980) (lf 12752142506) (lf 12752142506)) (node (lf 53332690034767) (lf 7969669054559328321544) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195139) (lf 8191246171619522560036) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548875) (lf 3326221) (lf 8560181054193896308774) (lf 548875)) (node (lf 10625756967207516225564) (lf 1116998270033264704) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114341567) (lf 1116991671688069172) (lf 17114341567) (lf 17114341567)) (node (lf 1144037465621479582) (lf 8560009900915381501960) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 80999653353768227677749252) (lf 3408201) (lf 8560181067388035842110) (lf 80999653353768227677749252)) (node (lf 15503646887) (lf 1117019159478976523) (lf 15503646887) (lf 15503646887)) (node (lf 5973270597) (lf 8265123229802647207990) (lf 5973270597) (lf 5973270597)) (node (lf 131407277777123) (lf 6125012663782550487052) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 12013707411) (lf 3506547) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 1008892084881113116) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 123151745466444) (lf 13893198023) (lf 13893198023)) (node (lf 61030076833839) (lf 828753600833699860) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10404098780955983101962) (lf 1116987274916986924) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 34638307680279) (lf 1116987273641558060) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287348821) (lf 9371999951612480929882) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 972878684917268506) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597587) (lf 3293463) (lf 8560226092389193351210) (lf 1597587)) (node (lf 15100813457) (lf 139647037456460) (lf 15100813457) (lf 15100813457)) (node (lf 35738356162593) (lf 1144013269855027252) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025179345) (lf 7231889363602151653384) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 647179) (lf 3391829) (lf 7969903275824812474438) (lf 647179)) (node (lf 15637717129) (lf 8043555121041219354652) (lf 15637717129) (lf 15637717129)) (node (lf 5973352457) (lf 9150666024534118629430) (lf 5973352457) (lf 5973352457)) (node (lf 8121032807) (lf 7305658327697637818380) (lf 8121032807) (lf 8121032807))) (node (node (lf 14295408787) (lf 3473791) (lf 14295408787) (lf 14295408787)) (node (lf 16040583343) (lf 9371954881531346681884) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353743) (lf 1008922871206690900) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485263) (lf 8560172037099036901396) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 15944730714125) (lf 1053941275965161483) (lf 15944730714125) (lf 15944730714125)) (node (lf 7010591510958326464662) (lf 1144008871808516140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 9372026979807314968678) (lf 52232909840411) (lf 52232909840411)) (node (lf 1693419988264484952) (lf 7231916398394055458848) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 13221568645) (lf 3162407) (lf 7969930285327948841008) (lf 13221568645)) (node (lf 12013854883) (lf 126452897726550) (lf 12013854883) (lf 12013854883)) (node (lf 6644392003) (lf 8855491096656953032756) (lf 6644392003) (lf 6644392003)) (node (lf 1892579) (lf 7305766411889671651336) (lf 1892579) (lf 1892579))) (node (node (lf 1433759) (lf 3342687) (lf 8560289163674697580624) (lf 1433759)) (node (lf 11745468587) (lf 8855247889082935050268) (lf 11745468587) (lf 11745468587)) (node (lf 129206509461699) (lf 8855392024062220468288) (lf 129206509461699) (lf 129206509461699)) (node (lf 1630363545429098570) (lf 909828289194442764) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 47832447049751) (lf 85767007469579) (lf 47832447049751) (lf 47832447049751)) (node (lf 16174686381) (lf 8486313016404165951532) (lf 16174686381) (lf 16174686381)) (node (lf 14295916691) (lf 9372026969911710318676) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662138928) (lf 7305658333195195957270) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 720662262378037388) (lf 100061329932299) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953526453) (lf 9150638997438796218412) (lf 12953526453) (lf 12953526453)) (node (lf 999920078253801626) (lf 7010429355525432049672) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1720444884563640382) (lf 8560181050895361425440) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1122313) (lf 3391797) (lf 999907981276201030) (lf 1122313)) (node (lf 1482917) (lf 1144034161180262490) (lf 1482917) (lf 1482917)) (node (lf 11953868503918561476612) (lf 1053942375476985910) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 129757943185604) (lf 7674755336560062316552) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 10805715085) (lf 3162479) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292645) (lf 8633941003393546321948) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495239061920055308) (lf 8486511185782886891584) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1071985919098699946) (lf 8191264172823892541452) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14564139159) (lf 810742500255236140) (lf 14564139159) (lf 14564139159)) (node (lf 12148170899) (lf 7822284272944942678060) (lf 12148170899) (lf 12148170899)) (node (lf 990910679573217476) (lf 1080992560946430038) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 974947) (lf 8560181045397803286550) (lf 974947) (lf 974947))) (node (node (lf 10805829787) (lf 954868679756480519) (lf 10805829787) (lf 10805829787)) (node (lf 104465551409306) (lf 7822284277342989189172) (lf 104465551409306) (lf 104465551409306)) (node (lf 69825498701911) (lf 828747002958528520) (lf 69825498701911) (lf 69825498701911)) (node (lf 3318163) (lf 828759099599880230) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3260687) (lf 8560289140584953397286) (lf 1106053)) (node (lf 106113677910173) (lf 119855827861580) (lf 106113677910173) (lf 106113677910173)) (node (lf 140200686117023) (lf 8265096207105371308084) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843297) (lf 6272640657369000624136) (lf 1843297) (lf 1843297))) (node (node (lf 95118293082253) (lf 3195211) (lf 8781587032269226901566) (lf 95118293082253)) (node (lf 12416508069) (lf 1117021358502264839) (lf 12416508069) (lf 12416508069)) (node (lf 7047094343) (lf 8486511180285328752694) (lf 7047094343) (lf 7047094343)) (node (lf 135805324288199) (lf 7305604284502109274124) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14161207443) (lf 3424633) (lf 14161207443) (lf 14161207443)) (node (lf 4228243495) (lf 1116978477548617756) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 1008926169741606988) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090855) (lf 7231916391796985692180) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 120407194837147) (lf 864790088797028363) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579116744491030) (lf 8265096202707324796972) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526963769431) (lf 9150621011627589025888) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800631) (lf 7674737332057157451802) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1409359877) (lf 3244315) (lf 891813893100847152) (lf 1409359877)) (node (lf 1335331) (lf 116554004594699) (lf 1335331) (lf 1335331)) (node (lf 106115691389089) (lf 8855419039062914973748) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709890961569) (lf 7231916385199915925512) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 81605370723245044590002182) (lf 3359063) (lf 8560226107782356140102) (lf 81605370723245044590002182)) (node (lf 15637880969) (lf 8855211860285916020764) (lf 15637880969) (lf 15637880969)) (node (lf 12101532535097922191368) (lf 981890277923455040) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 1908967) (lf 8781397853597086302220) (lf 1908967) (lf 1908967))) (node (node (lf 10537312389) (lf 100064618266635) (lf 10537312389) (lf 10537312389)) (node (lf 62125695672337) (lf 9150638988642703196188) (lf 62125695672337) (lf 62125695672337)) (node (lf 131955422773392) (lf 8265123246295321624660) (lf 131955422773392) (lf 131955422773392)) (node (lf 9372026984762366017742) (lf 8560181044298291658772) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2214830101) (lf 1080962875944468532) (lf 2214830101) (lf 2214830101)) (node (lf 9076653869361651826838) (lf 9150566939844758159404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224209946) (lf 9372063010803357253738) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 136905775325369) (lf 891813892027105312) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 936853188446388286) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 131950455947350) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 9372026952319524274228) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 7305793433487435923464) (lf 15772475619) (lf 15772475619))) (node (node (lf 1187857) (lf 3473761) (lf 1187857) (lf 1187857)) (node (lf 15772000427) (lf 7822239228152575868956) (lf 15772000427) (lf 15772000427)) (node (lf 1053955576127045770) (lf 1008911876090413120) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13355938164155175485482) (lf 7305766414088694906892) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10671546515) (lf 981870486713761799) (lf 10671546515) (lf 10671546515)) (node (lf 12953460881) (lf 9371756731943835041836) (lf 12953460881) (lf 12953460881)) (node (lf 1744981) (lf 1080983764853276758) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 882806692101259286) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 990879889489035404) (lf 1035927978913873974) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1581241) (lf 9372062976718496792620) (lf 1581241) (lf 1581241)) (node (lf 14832853205) (lf 7969660047360073564168) (lf 14832853205) (lf 14832853205)) (node (lf 140204310257855) (lf 7969759141945038684196) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1138699) (lf 3277119) (lf 1044946176573243466) (lf 1138699)) (node (lf 11611185285) (lf 1035951066443415563) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 8265096208204882935862) (lf 1630279) (lf 1630279)) (node (lf 129757942939812) (lf 8560226073697495678984) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 11879456905) (lf 3309935) (lf 11879456905) (lf 11879456905)) (node (lf 97318390243469) (lf 85767678951452) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 9371954901322555981888) (lf 6376005711) (lf 6376005711)) (node (lf 1974509) (lf 8560226075896518934540) (lf 1974509) (lf 1974509))) (node (node (lf 14563844233) (lf 954857684640038923) (lf 14563844233) (lf 14563844233)) (node (lf 1466531) (lf 8486367059599694495788) (lf 1466531) (lf 1466531)) (node (lf 990910679573102740) (lf 1144046255204073558) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 679987) (lf 6272613645666841002010) (lf 679987) (lf 679987))) (node (node (lf 10671579287) (lf 105558888153099) (lf 10671579287) (lf 10671579287)) (node (lf 434221) (lf 8486367063997741006900) (lf 434221) (lf 434221)) (node (lf 69825364451415) (lf 7969687068957837836296) (lf 69825364451415) (lf 69825364451415)) (node (lf 3547567) (lf 891813892429758502) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 8560081977201117233194) (lf 1597573)) (node (lf 123708011454623) (lf 123151745384459) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325167) (lf 9150539922645040398388) (lf 17114325167) (lf 17114325167)) (node (lf 53332287299617) (lf 7231871349203642138632) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 774698310208405636) (lf 3375437) (lf 8560181070686570725444) (lf 774698310208405636)) (node (lf 11879637129) (lf 1144046255204073483) (lf 11879637129) (lf 11879637129)) (node (lf 7047012361) (lf 9371954895824997842998) (lf 7047012361) (lf 7047012361)) (node (lf 9076870068535266394278) (lf 828750301761896460) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1220629) (lf 3539321) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 8634058096983858167836) (lf 11879702695) (lf 11879702695)) (node (lf 6510223439) (lf 1144037459110920268) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735783) (lf 936849887495585812) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671579283) (lf 98961818288139) (lf 10671579283) (lf 10671579283)) (node (lf 11437512784544503480342) (lf 9150539918246993887276) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120901717) (lf 9371999954911015813216) (lf 8120901717) (lf 8120901717)) (node (lf 17114800375) (lf 7305649331493499338784) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 2483134469) (lf 3178785) (lf 1071957878195994672) (lf 2483134469)) (node (lf 6644080675) (lf 1035944469373550603) (lf 6644080675) (lf 6644080675)) (node (lf 106115624272048) (lf 8634085131775761973300) (lf 106115624272048) (lf 106115624272048)) (node (lf 1013431976714764448) (lf 882806691161735176) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1433745) (lf 3359067) (lf 8781695123058330501190) (lf 1433745)) (node (lf 1044936279761125512) (lf 7084360458003596869660) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 58829174317131) (lf 1080969471202000960) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712081641) (lf 7969759128750899150860) (lf 16712081641) (lf 16712081641))) (node (node (lf 14295408773) (lf 123154362793995) (lf 14295408773) (lf 14295408773)) (node (lf 11879702701) (lf 9372062967922403770396) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 8634085149367948017748) (lf 1728595) (lf 1728595)) (node (lf 9372026984762097385646) (lf 8781587009179482718228) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 88521223397525) (lf 1144013269854748683) (lf 88521223397525) (lf 88521223397525)) (node (lf 136901614297269) (lf 8855446056262632734764) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610379350171) (lf 7231754255613330292744) (lf 122610379350171) (lf 122610379350171)) (node (lf 136905708208312) (lf 7305766425083811184672) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 73735) (lf 3375405) (lf 891820490707484740) (lf 73735)) (node (lf 1315075282931302404) (lf 139647037456470) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 15235342531) (lf 864791189785149494) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 8191237149027105013768) (lf 15772442787) (lf 15772442787))) (node (node (lf 5435957261) (lf 3408231) (lf 5435957261) (lf 5435957261)) (node (lf 1417261) (lf 8633895967397272535068) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 1116998268757917760) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962059) (lf 7453376395475658784780) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10805764245) (lf 1035913683047514123) (lf 10805764245) (lf 10805764245)) (node (lf 8855301943827497320592) (lf 819749695953223724) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1531272257522515988) (lf 1053965465221333078) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 132507057856721) (lf 972878684648833046) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 4228128799) (lf 1053942375476805643) (lf 4228128799) (lf 4228128799)) (node (lf 12819259563) (lf 819754093999734836) (lf 12819259563) (lf 12819259563)) (node (lf 14832803997) (lf 828744803935240200) (lf 14832803997) (lf 14832803997)) (node (lf 140204243140798) (lf 972878685588357156) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 614411) (lf 3457347) (lf 1071971072872398928) (lf 614411)) (node (lf 10846928735012479320070) (lf 1080987063388209163) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6912925767) (lf 9371900852629469298742) (lf 6912925767) (lf 6912925767)) (node (lf 61029942616103) (lf 8781623031379431981064) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14027202705) (lf 3441009) (lf 14027202705) (lf 14027202705)) (node (lf 1062946280693907620) (lf 1116978477548535836) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731147) (lf 9150639008433912496192) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929895) (lf 7305586274501646270484) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14564139145) (lf 1008900880973791243) (lf 14564139145) (lf 14564139145)) (node (lf 3557072917) (lf 9371810775139363586092) (lf 3557072917) (lf 3557072917)) (node (lf 47834326425623) (lf 8855446081551400173658) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023603) (lf 7453223280784909303834) (lf 2023603) (lf 2023603))) (node (node (lf 14966579351) (lf 1035933476472012864) (lf 14966579351) (lf 14966579351)) (node (lf 69823350956087) (lf 9371810779537410097204) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862875) (lf 6493974564656153624584) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227913) (lf 999900283486847014) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p37784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1848cf51618bbe458290bc1db242d45260429148864b021419250ff80da43fa881c0f92205445607e911489ab021c26a40a38102028a04fc081013d135e04384d689b7021c26d429380d60a4a16ec08505b90576034815c8137020404d40a18102028208dc0830235069604181a4890f01b4243448980da12228aac7a122a9448622d9120a1bf01ac86f5219865e471290bc07b020a06a40c752158cba00ca8dec0e32379484e077809d81020272433c30d01ce10bc19c485990ce216288dc6332235484631d853a891701b4245520f8dea0c02906c7190fc121e64668878a4171df43ef4f5b9ff20e4c7ad51d78bde2e8a8c3c805106724844194285a30e0a128c2c30b01ba461417291d690ab01e406e82e9007e023a3f6c0150fda2152904c10302a1481e0f880d4902f0ca43a0428180c60a0205bc817016d481607f850901a9480e07f850b01a948068d98092a3ff0d1406a51fd868e0352411c8f5104547ee217820aa3f303cc0eb51f7878e0ec28fac68911bf242446f4d559b1e35f42f78d5485070a0c05b51f3910a225e4918896a3e3021418e80d489b3021c26c435586aa03528d1c0b72346054a26ec08709b905560f2807b02a9097612e83f1067147be2858614a32b0e4c8ca415582120e4c0aa51ed806a024a42dc7ff10b5206e40d80b6a3d7017c0a94811902202da8f4d1870501242649289090ef1475e04791d710a946ae02f803900e14686070830b2329240602f8900867b10bc19e519580be4684466885504fe00440029194a343017c401882f23550a0e8d0828290ef23d443b51e7905620da8cdc015016e466c3f3485d919a21728f2c0d30a75223643d888ca36746cc05b4813902602da8f1c3230ec947863ff8808a3bf151c2f285b4859301f416451dd9056210a8edc8ab10f6203a8ecc85d23af233440651d58f1617a43fb51bb810203c417b91ba90fb245c43e47f18fe222aa3f6c8cd0fd91fd63fa88b4a3a714f431151d18f161ec28e7c92b1183249446049179232245a40cc819016d473645e88db126122be49288aea3970f0421f51c98456110a8e3c7950bde1f42493c929124e45e240fc81f12461ff28e2c50d01a9470e28c8610a35f03b48d748579242215a429c91110a5470642187ff92221ffa8dec0632379055603080b7234605528dfc85910ce0cea8dec03700e1201e4918806a303460419d51bb80a6026a8dcc92310b146868d08852a36f08ac22251ad80c646b28dac1db035602dc04891b39022248440251b181ba0ba419d51af8102012404d47f1816e1fc440d4815902a02da443c911110d46b61208280a35701c40018150a353023c19c880710cf248c43351a7810e469628380d490db21b405b482b922220aa8d1c82b2343244440a486d902e20b40a847ef8fde21b2413c921104d4646030803901c2240603880b712021fea41cc8f51071213e8c8884ea33f078c0a8519d9242213a41ac9231069466e4918812913720e447a889aa33320fc106519781ce082c05b8901107d46560a880712327209c8c8c9210ff5463e420918d9246207a8c5c7ef10a9462649588e7924a239a8c3c855016e1fbc40c5185848209fa8c1c339230302dc4328901924220423f9c7f3120145fe3c587cf21e743cc3d7513184de44c287bc78b21ed21d638f87dc8fef168429486b1228509463fb8874849f093c1288786a2fb22d43d987f58fea24723fcc7f9124d45ee3c686af0f5d45e63c587d090df249443747f98ff2244c3d951778f3211fc2c3517586d20e128b9c0d30c2545c636287bca2df1e2c3d9516d9162157a8b5c7970fa145a609c916890e324a4438516986d6459e1ea8384a2cb18848b1c8af124a234a8b0c221027607428afc3d322bb0dac0a08384a2b70f643df490b92161de2458c919116145663cf87dca2af22b445fc929117d455635c87baa2a708cc06a5151845619128a7c77911862464485514d8b0e22b445bc929116d452e1f483eb06ee0b721a4c35d069203528a4c25506520b72192c32505b9451e3e6874d228b249c49488faa2871ebc8a0c6210a7b245c48c88d48a6714cc060853ca27f164489ec5410ab944ee00d802f08e9092e125824907d944e61f483ed226f0214124832705b944d620783e8a21b116c8865133810e143c22d84dca2630f341c1512fa25e39cc24b8e66a25f44a473b849b1cc944b605e80c10c1944ae28a81ff0c1944a625684951cd5120e0368482905b23d44164485890a449e34886970f0d44961b58382a247031c0668032a24301b42878482a23f1d943b68323223b146406a511b8a1644660fa860c8f831e843e0511789e614b288ac6332227142c29d511181f60d7a887c3230e7d4436043850f09a9442e31c87c6a21318ac3e3510784de19da880c08708aa4402882c5090c1f01b422984848c17183c068860aa207142429d51018a0e135287fc509090543f613c8267006543ee26186d2a1f3130c2dc50f78f6243d63e790f3922643c64948926a1df1df41e590ed8b521efa08dc11b034943ae8758d410b263582875c5970b3a34c2874c7910f65439e66783f3173943961fa83fb16f5438e57883f3156d43862a6854f0065437e1268325052543762f290db8a8e16ca86cc5990b42335a641c5990b42320a86bccdf0b2a33d286ac5250a523472869c47f0969) (ReplayFast.packedGroup 6 0x1bf496b8a890da64b6647688a725b14b5e0fc832f1eb629dc4a0807700fe01e403e872f01aa1f1c36d8ebd01e64a8c32052bba5ae28fc7ad8a770bfe4aec971c6f30f8d4aee03f807d15124aec37e85130da61cec474832f122e1f7c3c4879f14a22a3c2c987b2a5771f843e386fb25762602970c26f07054b7e27587450da54b5e54592d70f121e7c54786b10f62245445092db14454b760a089aaa5b701fc03c92d98a4a13aa96bcf5b14ee17fc2a585cb0fbe1f6c19785130e764b5636c87c6a5a701ec03f85b90a8e2942963c07b00fe17542ed92c6a5a30f5c22252c794ca222c51f52b385ae1ba27add2b30f8e3d6c47688a700fe01e49648a229eb74b1c54492b31eb601fc03e86d30daa1bf432387dd081e28041f983f107ea26044d5895f04ea0dac2ef83890cea050c94052cf82f20742966c6510ce14b1e96392b30f8d4b2e16b83e6a58f01ec03f8079258e257c2ef85d9147e2994511888b118a2294964c52309d54b1e96383f514014b1e7ad840f0fba1c6454592c72586257a963c07b00fe177c2ec8a3f14ca288c44592bf258b229446252c387f60fe44c089ab05ae0dac1f352c186a61da2959d2b30dee2a2a95ec24905b94ace7ad92b325794afe03f807925614af603f807d0df61bcc4c08a890da61bf43ee92bb87e6103c50052b98dea26041f983f7140226ac1b5840f0fba1b6c1f352b380fe01e447688a725654ade48b88e8a56b0d2c21f4f5b9eb629443cf8a8f0b2e1e2403f80790f66245445086f715164ace51192b18a4e13aa3ebc7d707d13d6e528879f151e165c3d389d900fe3d6c50090e9122a230486e8a650f8e17641fa895e9eb729443cf8a8f0b2e1e9c3c4877f00f6103c7ad8a65255f477c956d2a711853d6e4ec8a5100fe44d41f387c70b8206740d081a321be175c4af815d147e15047ad87b3122a22bc2af8123079e26aa955c4670cdd4aa61028440a54f245c3d9518b881e1f72445c5430b71221e031888b110e462c952c815001a0a02951c08101de035246fc8df0d154936105924d011d4a8602a809ca4c703f4931529f836a023a94ec6570dcd4a6e2ee81d6a533012404e52978a1a1cea94ac0830c0617fc06a802103494a4e2e2811aa523023c926820ca51f07a41c98150a48f1bcc92351bf85c208ec8df528d8c6a1f1a945c75d0a75485632f9214a513142c309528780a20272942c5df0f8d4a0e190835e88bf117c22e8786a0ab073404e4f5b9eb64152940d1ed08e949fe0e687c6a4fb0be404f527b8e4a1f6a93cc37f024d213e11c91ab109e09fa93bc77b0f7949d627b8810a4e7114c87f527180d207f406a526f8e5e1f6a936c6510cdd49ae38c86eaa40f01a490352698ec21f1a933c0d9006a01c2932c0d30a69498e3198234a4c304240c7525f906a2104105525d881a035292dc3210402480a92cc2012239495e39f873d0cae1bb292ac71b01a9494e085815ca4a31fcc43f521983fa01a490c524f841a0244926c807108148f628c923ca4971454245445188a221fa88ec32f2239492628a8488a48f1944376524590422022921c6570d4547068e0820ca483114c91fc515090548f63ec9228a403039c0da803d240148ee27280909dbf3b7c3408ef0a4030b94900523982a620b400a5235a46648d291bc5090a6948d60778536a4671d7c3e342cd86120b348de523188a6120a917c66d0f8d48b62298474859b0b343fd51dd8c3615ec10691dd02a548ae0a98827103946664089198a4530cbc39f52278ab604a2912c15323ce0642166c2410599488e17d87c68c1f145c30742cd90ae0b32910c509091546fe18491bf0595487e3ec832f084d487645e8778a25344a440252138ffe01c2904c0f3013d481642d8070a403023c8ec82caa327464c03851ed88b2115c3c351eb80a60bec04f51e985be026a8cfc0712326467a8dac5510ba146a646c8620a343177c0e9519181ba00fc17490e2a30b03f429a512f88da1572894c833031d0ede02881cb24250ebe1d7877f076d439616f809ea1c701e48d450d780f24612494c0792401249603191e88507018c141492381b646d2242c06d090924860ee9190867b0c3419e4155862e055248cc6a9225d244686c90d6921f0774904490d80da4812485c1dd23d5241e0ee91a0920701e48f648f9895e44a2038c05f00e1063e03d818e84ff018c13f409380f2024a04ac07901290b2e03e82ca832301ec0c8408f80f2023a264c07f099112060328480832701ec0c9415380c2054a0a8c06102a1131e03f84c6812301e404848f78a4e139a166c07d0599132e03f84ca91eb439487148ef9232242a470c91911c122ee48c88ba914324944504861924a218241ec92510791fa648887e890972444425482192222082408c92110211f9649087e491b7248447748959242225246cc8db11b1231e46d88c6917b236c45e48b591b622d2453c8db114d224e46d889288a3240c22848eb920623aa471c90311c5229648188a49123240c44847eb92521faa472c92911c9237649488dc90f721ec47c48cf90f6233a455c87b1155233646688f6909b233442648cb91ea232a422c8f510891f9e49187e69093248c4244779921e1de243fc90d0ef11fae483877888a321fc22840158fd600523f4c7e900291f9e3f380148fcb1f9400a521b83ca0c4c202519f8212)) (q (ReplayFast.packedGroup 6 0xbe4078809ea65f10241b883e69eb73d6c222531da1e21f32985c5a90f854aa61fe92a8a5b708c42ed93309eb7496c3224a9584622942547c5410b1e157a53bc54114ed2a2e2c785ef238e188c544c8d9126129de2c791c70abe22c44964a658b52177431f4a518696111251fc3d90f85280609c8384935704e44c0c3d30709257e1e7838489d3176c3e343d18e021f3a0dec4e912be06f454783f507f60fe4500898113560f4498546dd84ea0e0a274c4e90dba29940de8a8f147e16a453b4a3f9eb62a542c681bd151e01ec03f85e925ca230c46088b11176234c31085a7147e29442a1913f0f2a12342c346dd8bb21b743e34a23864e109a36ed32b15163d6c54a807f00fa1b7437a8a8914464c0c47688a725b546d62a5856e8dbb4c742ec81bd151e250403b898107e60fdc50089ab07a204c40a1819d06d644941f6824922721b748da8032a6571764969531d8bb21f1c98e86fb13014c2637887c6a1df146439f49d988b6122a274cf5b152a01ec03f8079265629dc4ec84e9147e175c51190ef14c927664ec932d1301276698489d8a65706f4547894100ee4cac997898107f60fcc1fb895f140226ac11583d12663191431f844524b61102997d32b265b1bec3e3532b8bb613a451f53298dee1db2993c055264b115423a52fd8f764b363bd8670a58f1afc96652c38f0619d24ecc9d9147e01fc03c8a2308da4bf427644e989d229dc96388c3144622c423692c289d301fc03c8a230a4611b427492fd914622c4961d13f14a127667ad8a9500f601fc03c932114ca27642ed8a2314ee43be29192e5118a229427549d9a64229947ad8a950ae24b0c52888c711821e542fb893111a64c943e889d914ee18842918a2293b31df40de8a8f0f7e06f45478f5b152a43bc1ed92fd13b14c967ad8a950f2a1df40de8a8f0b2a29dc87787bf13b20f6c50083ff0fa14c8e2f48622a643175c2a58570a6330dac1f645bb8bee16ea987c541115e1572982c54b0ae906f6987891511ce06f47ad8a9500fe01f437b86f3260a2a2a0ded30f122a23040de8a77258e1f1a98bc275071106f69878915118222840de9317147e4c642368a22a63f0dac1c4531d87e60fdc1fd8a011356257c1b5819d070a074421b83e8a6334c64511531b833a075298cd30f122a228403f807909d94c5e7ad8a9500f601fc03c92c325ca29942eb857508ce288c29184e8a62b0d643b352f7a5ee4c0a989c26f07154c3e7ad8a950f164c3c3d953118f0219c4337805b08ae11d2987c59914a106f69848981037a257c1fc83f5135628041e7930b84ea44920ded30b037a29dc986c5dd0f8d4c2e37d898126130fec1fb895f027226aa983c2d707d94c1654493038e021b4a97fc6510dcd4bf61ff8a00a2db08ac22041bd837a01fc03c916d122a22842758a22a5f3176441e516d9eb62a548b68a3f0b3a45ba97bc8e5113d4bb645785ef25bb234c310516d82764b744af483d833a17320dec1bd0b2e29420ded16d147e047c7ad8a950f16250403b807b00fe4bdc3d789151226247443788c121e2236496181bd0b6e1f4431192dd14ca0ff4102895f0bae04cc0a38145135606740e985d107d60fa41b0878306ee0e0401983f704b211544c082f50ce906f68b68a3f11824b0c41e811f1eb62a5403d80790bc617a430e8a65037a175c97685cca5ef3d6c54a92f70d5214747ad8a950f161ecc48990f10f9a1bf43a28a8b0dee1d9296ec3f925b94b962f485b6a58701ec03f853f0a964b928b6c11f1eb62a543c5859d22da234c46a88af11ce245c2af85610f5e1dd435492fea2db047c2ce916d14ca3d6c54a878b00fe01f497c861d25fa257c981855f0ac21dd425187af122a244c47390f10fa20ff436a92c315114c0e7ad8a950f1645f28b6c07b00fe222c2a1916d11854c0637a87c6a5ff4bfc51152fd8bb21874102859d1eb62a543c5819d03a6014497e87b2a5ff119c03f807d0a4e2a2c36a86f724da2a2297ec11f1eb62a543c5894100ee01fc03e8915122622bc47390f10abe1f4429f877507fa17441f4810f06ee00cc26986d515114be62ce92f90c454bee1ac8444a5f33d6c54a92f78bde294297ac9150f654bce32a865300654b5e2a585caa5771df42e552b98baa1f1a7add2f30f8e4bcc95c92bb118a23ac45288c3122e3d6c53b807f00f201f437986fb1512288c4c086d509d60fec1f9876f0a3a257c500822b23164b5c32252f3a5724aec46288a51eb629dc03f80790f8a17744af8a2309da119c1fa83fb07f228044c089ab231609d43bd8674a5734aec46288eb1eb629dc37e835515124ae42ee895f07ea280420792c2a5734aec46288eb0dfa0d5454487c725721b6c3bf87d507cd0d5603f807d0da50d0e1a18354a5a71bdc3e352bb80f601fc969853f25764b962dc8a64a5774aec7ad8a7725ca4b4c3be87db0e321c94963894100ee01fc03c807d0aa24bcc26b85cea5e71df43ed87250e4e1f7c2e481f901aa14c41f1864125463af2978c5310c814bbe39380d4845308a410c80d4a5a74aec7ad8a7725ca4b1c3e392d30df229944c085cd07f64bb60ce895ea5d7051c1c452e9827615c2973c6b10f614b9603d807f0bc617fc5328a510a8e16ea96bc79f0b1a1ecc54752bb95163d6c53b92c700fe01e403e92d314ca17fc51192bb0b9e172c3be87df0fb6) (q (ReplayFast.packedGroup 6 0x5e40be8ddb285e040c0ee941b128239543ec8e830d0e28824a0c05d07260c5c436943d08fe2502a0dc7a52835512e22684c6a89301ac0338e2700ba39fc5498319273d511e2eb87c6a88b199ca21c5670f8d510633387c6a48b02449228128a87f1bc426b543d927a468aa1dc3190616392c3ad8e3492bb1b0c4ae5439a19a3902a1bc371076950d603680671c82125c724543380da019c6ed84971ba5507e1e4941ea86301b403480671bd6125c6f1542f80da019c70784971c0925761ee895ca85b1e7c3de542b840a0602a14c6f70cdd509e2a09176a84b0d4c222516780da459c24c84a51e4d459e03680671ba612346e84a578d8a295a866c499094a417a848c7a3078a1ef24ffc06d00ce424485e84b11cd125764ae80670f7a27fca1390918932125c740501780da019c73d84992171391e036806b00ce12542578e209bd3166c2c88a4892bb0f744ae4a9380da019c73f86871ccd293e064806d00d23dc485983930d0e424490f90cc93ff033406489fe947b01b403480671cf637a42be8e6892bb25740338a3d1c8e257451e8a4e94bf01b406680bb0a76432424e90b4949f01b4840849d20dd28f606680c90f7e27fe3cf861293af02ec29a49cb8176033429a49a98e0e43424aec95d0f72503c06680c90c26033405d907b0d7e14ea4aec3dd0b4e1634a0f93b312ba272c4eb495da81e4ecca0f80c9019a184c2c680cb284e2574213905b13521e6c23f8a4e935327fc1ff8a9292bb0324a0780cd0c26509c2d3858d0f7a1dfc3c487a1284a293c23f8a75147a18844698441115e088c0ba8a8f12ba459c09189a8949f0324066861300d6297c5248a4f0c42234487887cd0d0e19f480b542587fa50a423f8a5f284a2922a14ca93284a29d2a13c06d20dd50963c494238fa250868d48930a83f1e8c3de541d8bb206740e8541b80da01ac38f86a4903f04a440f8070a833103c22154178bb21f1aa0ac06b00d210741b883b8a81f0f74a0749cd8df619da4e5c9d3139a50244e5541380da01aca08c64f0d45503e3cf86c30f795036835940b8926418290ec799243a45daa04c54122ee188445b88d0a75f033405d93ae8dcb1b8c372869c924b0c2c49254078f021e1412b540586e20fa2a01c0df03ce06bc2d7923b230e4fd2a00c23927ff0c641404573803e0094015803121c215ca9fec51709154fee06080bf0fb21d029fcc45509a94fde07d8439046a18c40c353f5820a06bc0c853f38f4e1f728ecc30f01ba205242ec4c90e22233444e483b85ca20ec0c780030022476241dc83b1072217440582c9000a023a9f8c07d00f638cc1f18df4a3b30c248ec53ef88c61e1a9f6c5c722194fae18f82f1049a0b72912c1e3021206a4912539da73a1c42644c78f0f221e2464493eb1aae17fc20e87dea7d71e3c3c88c89083a1e3c3b887890f221e346b48c890fba1bf439483711ade0f9c1f482c5031a344c87c90fb27d323ac46253e7878211029f2c06900ce08c40c153e38e3e4f863d287daa7bf1e343d753dd8bba19029edc3bd22e94f663d384130fbd4f5e0f99346a7ab17a49ea87750ee21b3c8c487cca7ab17a499893c8a7a71e2c3d753d187b21ef29e7c7c503a60744028809ea79b19c4337805b26494f2e1b7813507114f262f485b2a78f1bfc32486cea78b01540515069a0d2392c2499072a787386c7fa93c189263fda9dfcfed1ff21b2c80153bd8102021437d827506054eee2d387bea77302040418223039d21d63d28874a76f14943a653b5810e020c2ec85cea7671e843de53b1889a466a9d7c7590a754eb606380c3010e020c3be879f0c26174a9d5c23108894ea687887cea74f178c37e87e0923f1bc448f53a58ef222d42ae4f0589864372781c6ed0dde1bc439f4e859e0a3c0c0d58e84a73717549cd53a38dfa1f7217ec26d05f949ae040808506a649aa9ccc08101064e629d0c4ff273f1c549cec8cd10314e6e04380830bfe173a9ccc5dd0456074a9cbc78307114e5626185b2a727150c2af5391810e020c2eb938f8a9617429c6c7c503a54e2e49888d90c491a3e3478786a4d71be4180491f810e021493542518f220e6c3d98251123d4e261538444a70f22d49c2c91d21d14e0e2f485b4a703088c220537f8102020c2ee937d844a074a9bdc8ef12594de602a809ea6ef094c12a8786a3e713ec226848123e6132a9bac06304721f929b9c07f09fa20429b8c31703da20529b7c61b0c3e39d29b6c05126d703c4178809ea6d31b1c16e53678f261f3a9b2c1f301a94d8e07d936183ea03529afd063094a41e29aec51709114d6e3b185090a6d4d6676a803d1e45249e4938912a6a34d44675535799da0fcc5dc5355a68e035404183eca6a733341f98b9aa6a30fcc5db52b7a56e1b428e7c74f0ee71fcc48d439fa39e16d21cbc3970ee60e7a8dfc6cb237d4d3e01a84e101214d362d784c6a3b30b9404791d9059149860f19260a697484c40451e1a3c2023a9a4c6330a69489e0229226a68f021419380d4a68b038c03853438fce1ff28d1c06123454d0608181af23cf078c0c791e702a5216e42d82c8a67f0b9499ec24105914cee02d80328cb3196499cc7a90f0d2166184833910b20b2299bc30904760b84165533583ee044c0ae49d98a1e2762999c6d107fa0b141f35331918e24c446288eb0e021b3c3b787cc85f3) (ReplayFast.packedGroup 6 0x28864d186a512ba2a0406680bb00d6019c51d859f1e4a389c5108e5d091a12447398e7d152614ea510c6a512ba2a0451d859f00ce3c9473d89a300da119c786891914413c3603580671c4e033405d853b1e1a2a4e9d786b3152629d2786c06b00ce389c73e8f0d0d0229d2792c6a512ba2a0451d859f1346124c24f8a3b14433cd43da49a38d4a257454080cd017601b403389a312b228ec2cf8a211cce426c25284ab21663c9485d4f4594fa149450e4dcf82f239024d1c6a512ba2a046e7828492b31a94142813b028225641fc89a29b9f033405d806d00ce009400b8535143a11d42b58fe51e8a373c7324fe5819a02ec29a8025002e11d42b58a1d00da019c7338dcf9b9e3c027a2c06d00ce373c47c4e4780da01ac8058e4720113cfe7f284af1fc53c0678084af096242ea780d0b3096642da6e7c06d0d8229f42928f0121650a16352806d00ce0a146e98dcf1e6212c479b8f3f1e83287429286c114f93cfe142806d1b9e3c6c7984f35922a22bc2b04f1b80da019c6e984af1e66372c8b34dcf80da0a1479a86a5019a02ec6e789cb0c563762780c5991491373e033806d1ba63cd406680c901763cdc2598f330c5e2574540853b0d5e3c2453a4285819a02ec1428499093e12746e78f431e7a3d14744c62f0a69373e14284991b9e272c79d849d09323c7c79c8f0107ae0acc7448f1a9b9f0a14249849d0932373c79f8f291e7218a4a204f3f80d2019c317863303053cb606680bb1bb348cc29b4dcf9e823cb46e5c025002e169423a4243848a090c3f54dc98fd6244a6e3cdd7092a3752142c0671bb201a46e38dcd0d4a0a146e4817d1bae12542be8dd50c662922142c0671bb201a41028183050a18a43178dd522ce5104a1947138fea1eba142c58d00d2019c6e381dd00d6372c6ec86a5019a0324036805d12ba24fc52486130c1a2a042d5847f0afe161423e854b0bae29d42ba87a513963754a19849701d21ebc48a86610f0e1a9c1b087d91212373c122831707260a12352c0cd0176019c30b88230d4a1c4c29a8dd48e27185c38949b98922396a4c5c2ad1c29258e32786708e27033405d86a50a6a1c4a449c89312391c4e411895d00ce258c3898e7292c7019c411894182f2390a352c9410d4a05e44b1492380f6248a4b1c98b0d52208c4b1849d244a26e2546c3172329297e159904e9373258c24e898b1282208c06680bb00d626e452f853b20220ab47f4803904720acc82780e3061601c442783d7078e1fec527919d050126e64b1898b12ba1aec546847f14b5258e352895d1e7e16842cd8a41028204ec4dc83f912c53cfe4c58823019a02ec03690b31e4b1b0429d4f158d7614ea4c5c6a51282208c06680bb00da262c78a84b302f214d48594f1580da272c85b498b893a25043528179093e033405d88230a6a432a352c823019a02ec4c586a5093e14d479e4f0d819a0324784d41b0c251a9641180cd017601b478446a18d4a1dec350498b9046033405d806d13163c2629a8f30931725044118493093a272c4c58f289e030ab47864e8980d63c5418580e3047201a478080c902fa3c240ee8907235646541c687fb1e4a467490f82810d0e3cfa4c5c06b1e2a25743358f0d007208e44c582df04be21243fe82b3268a3c6a4c5c6a90176005c04f8e8913160ba41598f1a9317262c912d1410f69250641180cd0176250429a8f1e928325040ba8823019a02ec912895d0e254fde9fb84b3093a41c29fbd06d093e420a4a0c06900ce25040c452258a6a41e24a0c95d0b5615ac4a0500da01a12ac2499070a01b417c24f9066928301b441189cb2819240e91992690581208e4ae806d00ce25044118e41095e433483689031e3a289e2b585aa9207208c036894100ce3904257906d20de01a47ac806b1fee148c295852912ba032408f80370206289c3fd87fd1006209c403918d0fde4a3c82989031d9a40340c093f7034e412e09485570b554036036806b1fee02ec00b903706163f36872833a9207019c0368e41006e047c06480690122240c0d381b5035e3edc7c683e327ee408c1729036944f019c0368e41006e01c2411c94100da01a4411944f1ed9208e4ae85290a46250428f944d144e16ac41191670ace4892772c0bb002e0272411c95d0a5214ac29189410a3e289c2d5855702fa02ec0368017006e040ca278fcd248a3b944118fe7834e0272411c06b00da403401b8129104620048d591bd1fce0a948255245836a4912a27c51f12ba14a42918941144e16ac06680c90c1a175c9124f7ba89e3dec0d78ea0a89f06d40d48e96944f12c4257806d144d513628f84af02f214a4291894100da12c4513d0bb0d82289a912c7c70dee289a741c78b0f99147e4ae851f0e2716842ca8a5a8a3f14a4291894100ce01b4734893b00d638840348de30a3e14ac06680c900ba0094733817902fa374c702810303ba3a0c30686130b5a1f24912886d1026206c1c88393112e21ec72787d91cda1c4c38a86c70c9248742a484c709ae398a912c06b00da019c7108319062e39b43ec8e4e9d07019c03680691bc60774081806b1c42033406491a306320c4418b8e6d1c62393c3ec86110b5a0f8c9128df2928314a44a08523144d28864ae85aa9283126424b851f0a4614ac03386c113fe3924033849700d612647159431092a39f406680c90c26)))) (q (q (ReplayFast.packedGroup 6 0x18ec4e54efd927a28841ea806d20be05e47934e878c9e19ba705c2b3208524f614283d51442124c24c8e0b1d0e05e449e4e8780d23bf42c08e86927b382c24c849314420a1406680bb00da01ac034940d1eae3fd429b893d0ec640d2743c501019a02ec035806900ba3ca477e8f11139614dc0f586350ec6419478b8e8700f23d0a77fc6352465382e24f849314420f54036900d02f23cba510c3d5019a02ec0128017144211d42b58e0b1dfe126424f8f3d0b4a14d277fc067004a005c23a856b0ace50cca308dd49c17005c012866707aa510c23a4ddb80d6019c71280e91bf91fc63f8852c944328841ea828500da376c7058f311dfe18740be8f069dff01b40338dd309623cdc78984f700d23bfc0be8f071e3619ac49f89211e153c660e0809c9e2701ac0368f1306160acc78c4e0b9e6a0f523fac7f50f6937a638383ff26cd376e1ea8dcd9396371e31a9460944f224c25a4a21944251841ea806d00ce28ec2b58dcd1e3a126478f4a2187aa186601280170ace11d21eac0cd0176009400b861914420f545138dc708ea176c29a4dc780da019c52fca5f1c8212a482f4a5f893a123c71f4a2787aa186403680671e4239148368a270926418a1eac619004a008400b8dc70bba176c23a83d514be0f4c0a54dd78f1e1eca520c7f50ab90f5601080171bae052c1ea8a41146a167c52d4dd780da019c6eb8dd309523c9a6ebc49d091e37426e3c9cb1441297e03680671bae3ccc2498f2a9443186414285e300da009400b94511b8e376c0b98a5f215237a485984a51442426a6f4c06d00d237a425484af21323da42b6857b1469297e2f18ddb02e6019c52f8de9093a12542bc848f146a15b472d4a5f928201ac0348e0b093240447b8893d14bd376e0b986428c330a142f18ddb28c251446e392250c32516431e81731c15516630c85e300ce12542bc863d149205cca2c461980da019c2f180691cca399c6f186190af618f45245225a8a2178c0368069244a51942578f690af60f740b98a5b0c861684524546580da3c0472385e300d242cc8248f6b09ee0c2c1568f3f0c7a05cc7e5861d127e2482912c06b00d2127424c90111ee2413c49ec50100ba07ac2c0893d1e87038c185881123461fec00180709e73126c2538e5694af033405d853b14921d0c2d08a5714b5376e0368067244a3ce46e98dcd1bae126c1598dda9e73489479c849f093a3d0c1598f209e7301b478e8f3309660acc79b4dc780da371c79c8f33095e3cc279cc49d09323ce26e3c06d00ce371c6e954598c363822912c0cd017601a4033922528a249a429d945d22160622a28c06d28a2516424e9463893241e2a2cd06d28af12bc835494180da019c35289191282125473b5225a44a0a12a29d453213612cc84f5453895212ac85d536f8926127c24e90aaa44b178c0b9863f1396268a352c49d0d49382e03480671c1639cc6f3861d0b022922854c5e300da01a40338e051cce4dbc6f1857b1491268e198806d00ce0acc4d188f92152515c73250a98936127473b49a392821a94a2b494180da019c48c8e7c8d4b126424f90ca850b0a1435289411346489424c8493093a514c51390a90c56428aa29c9a3244a2504a30849d093e124c24c90cb2882428a912c2851282268c03692251e02516425484af28a64262a2cc06d1e0242cc2529453213548964d186a5050a25049129458a8c351743e3545f951a403aa2ec0cd01761bdc29b545b8176033429b4a418b3216445205459819a02ec03690b9095212cc257909d217a42d45138dd8a8af01b478082b3208e12bc82449a392820a14036806713462464a2b8e671cca39ac25094531cad515e03680671232515c7398e7d091a514c72e545780da019c48c8495091e39dca298e5aa8ab249c8e85453944e5102a28c06d00ce390472284951c85268e3528285128248944d1544f81760334a26c6c10a6d46061749180a68b39ac2478e60a44b02ec06685370c564b4a832c0172412411637c87c69fcb1e7c3dd4e1780d6019c18583091c2d3d1639487dc934701b40338e7b1cd2123c72f89a3144f009400b8a218ada11d24d1c06700da39a473d849b1d0212547968e7492831a94142806d00ce009400b8a21128218bc31a8e691e5a3a0424889a31cbd250614286a51442289c0338941091a05e42d28a3b1c7d396627a806700ba3d14717807d0622204440286f3019a02ec0338025002e1bec334809f09ae38446df8e5905ce13840494f458196008c37d86f305b93cd62b58a3a9283288403389410509373e0ce9404944f019c510806d1b9e0a12510c6a5050a28845134f25819a02ec3afc75f0a6d288624984ab094a119c06680bb00da288431786351bb242f2510c06d1441289e352828500da289c31781790b4a28ec866906095273f0424c8fc2944f01b4513817920dd289e24c849f144e18d42d28a929e2b0acc8224a93819a02ec51d8dd9215928ee012801708e9289e0bc907a934715ac23a4959a0c218bc83246a58d4a268c4ac8a3b14e925664ac895d050a289c14289a312b23c9454980cd0176019c79a8e3f091a3c547214f3592b205e41424f25952625740338a2702f23c3672484911c7d2a4e4ae806d0d6e05e4513900c944305e4a06495992b22882330c4670d5201b4035891b1122198425d86a70e3e3d1251dc47f1491) (q (ReplayFast.packedGroup 6 0x6d403680bb00d6005c166809d1d5d0b360ee80130206069c12284a50962378c0da80e1006e01b402e8ee51d9a3b9c1598ec51c6246f448391950ff61ff41ca83911dae209c1f1890b1d7601f41668e1110221524262864b08a138c6036830b062e0c4482083e32035378e0d3806d0176005c04e8f7a92430c44490494383ba3c6a2c1c58303ba01a403681e11eda004c033811f139618bc0c14583819a02ec2c18534912700dc9094583848a004c07080371126160a49fc6351e55224e90988428b07185c12280e1041a03240d3802100da004c2c18f7b034a1754a304583834e3b92122c06d00ce004c0348e411bc6040c12285831cce224c70281dd02a620ac421893f1286399431a8e3101b63cba718c6350c2e019c03680691bc6077410681b51e5d250e30b806700da01a46f181dd0206054c41588430176005c0748943041924fe033806d00d2378c0098e41048a224c70281dd0206054c4158843139639940748e21041a069c0da893f1b81388630e8822927f03a4033806d00d2378c0ee810302a620bc3f7882d00d6388405d805d002e026c16f8e4b1c6238dc17885290a4238e449f830b016d392e033806d00d2378c0ee810302a620a48dc806b1c420c4499e4e378176005c04d82df00d601b40338e2105e238e418580e7067528d60da8a349c2702ec00b82f30135384603e82410fcd380e01e8a3581b60242449c06d00ce160c0be8e668b07019c0368025002e160c2ab855b08ea395a2c1c06700da01a42c6811f019200842c188931b8228d46f981a50382060a51ac06700da047c2c188931b8202ec00b809d00ce01b40348de30206078c0a98829231a224c6e0858d023e069c09480431c26060c05d91eb24fd224e033806d00d2378c08188931be6078c9158dde912700f4033806d00d2378c081806b1c42032401081a5034e04a440e8821104e202494781531c9e029c1f1808f1e5a38c22c1c58d264228d2122c06700da160c4498e65048a399c47c84a11ba6395a6efc03d035e04a26eac821106d374ea208dbf804a005c2ed8474848b1634033806d112639942c18e410026033406480bb004a008400b85a50b5205f412286290baa177473481a508ea135404e8df31cae398c6e0804528050916009806700da160c70288930176005c32085e31b7e28ec3548e57048a250e0d381b5013a3702122c013008a019c03688931cca03a40348de303ba160c30b810300d6388402e820d108620844158129121e15042358391072a161c45c88bd1212247412287b512861fa26dfc025002e11d44eb4a21836a493a449c5830c2e019c03680691bc6004c08f80cd004a005c4498e0503ba36fc51086350b4a516c23a90651cae3704022945d036a036c337820d0ca2210426b88071cc6138c0484dbf819a02ec6df85369ba300f406d92449b7f004c2c1811f1dfe2886449893d80ce01a40c1489380ce01b40348de30c6618ec734857b1ccd221e3c085748b07272c033806d1c820f74033806d1cca39040348de30db6399c0be8e05112618742c18a81110e119c7a089d6910f01ac03680671c4201a46f18e410196032444384b714fa1aa43578a75078e0f5ca0d842713a60e4c727489380da019c0348de30db6399c009811f019a0324734895d1046184c30685ab1502152c2eb878f0aea119c4438a7d096e1aa4357941b14e9221e35884b78f5e224c25b46db8af60a162ca859912ba2a02009c0cd01760a1429a86da801f1a0418580e7110e1204007801312491b6e49e8a2100da019c36d8e411c7e123472146db944224f436d4dbd80da019c7018e09091a38124ebc06d00ce275c72b8e65094639aa4ebc9b91cc2123473b46db9e2237522fdc48d1c490f566e1848d1b7d0ede71b848d1c750a1649e8a2107aa0a14065806d00d2019c02e80230c2e275c6de8ddf1e4a17ec72b8e051bc6374c31d87c703d639941db84f70946370473580790082037c27282b31c720c2c3f889290e920b7c1728e6d1c621b6c16e45fb9e4a01a403385fb1ba2378470181eb0c761f1c4dc8e5b076e39846df80df1cb200fc3348e108eab0acc6ff45fb80ce17ec31d84911c1e3c9479445fb8922112424685011e4a185c06680cb00ce01746ea8f1d1c1239dc0f585810f8e0edc6e182b31c76392c44688cf090217ec33c86870f9239e43aa873e9c9701e418580dd1035377e6de893d14420f5403680671c8238fc700848d0c76390a6dec9d70c2e24f451083d5050a01b403381e11e4e390471f85011e1a12342248e430c6a377c7258f2b1b79392e06680bb00ce017403c80db103650ec29b4ddf80ce01b472080691bbe160428080cd0196223446784810bf619e434387c91dfa392a794c5e31e513cbe7958dc09e5b0b941738e39054a384a795c0cd0176419429b4f299e5a1902793c2850bc608141ea8a21127a3c943e3945d0c813c9631a81791ba93c7603480671bc212346f249b9892e26e26eac06722ce375278bc7730e993bf63ac873e93af24f451083d500da01ac0338e211c3e12342488e251c5618d4796493d87aa3c5c49e928d019a275c49ecefd094a24f41ea806d20d605e47984f1ba38201c278bcefd0956129449e8f171e2201b47988f251e6d3c5e77e84a51442033405d806d281a1d7c8064f138ff601c2788c17907a93c2e17480929e0f) (ReplayFast.packedGroup 6 0x38f221dc07900f637140e08df6886f01ac0338e2700ba10ec21b8e3d1ca60c2c075839303d221b41e189368043041c00980cd0176008429a4311a31a0fc409340218206032405d80670042005c30b86331cf607ac2808581048a20c411288cf12a617e42d681a51bee06bc04e8dc48047019c011831128a2390c083848d1c7e1144a1a46db807a01e408181dd146a036c404880510561fa4408827d02a114eea2e80cd017614d4234cdbf0f8d008e08380cd017601b424c849f0046038423493f720fa1b6c7de44698046038407180d9020e126423490391d86224c7d64469819a02ec23487630a6d11a603681070932503401180d91da2004c0348f5d020601ac7fd803705523f74128c2390176005c04f84c505be2094426825e8047004c01b8071020e127c24c80cd017601b401193f720fa1b6c128402380460c44a288451804a005c219d44508e90c4612880cd01761b6c0338013023e01a40c342518026047c0348067030109160f5858102a5008e3fd8827020e1264249849d002601a483190611eae040c011863b12b23ed42c0890a8047041c249806b1fea126483088030fde1fec46d919d019a032c05d806d00ce008c29d93af0e861d8c83490350a061a1c187833b235a1c4416f93692041041e06680bb00da09140838251062210cc866845088670c44122806d04a2041c06680bb086641c425884518db641aa219c311002601b41288245020e00dc783906b01ca3c4c1288245002601a40368f590206041c1888f0720d60394219863120de07ac27b84510c6e1d7c81b843908d21f1a3afc06d00d63fdc02e830b103d10ce122825100da004c08380691eb20c44783906b01ca040c0358ff700ba10cc83781eb09ee11443af9037061646f43fd881f902201f403d902307c63e323afc251048a004c034806d1eb2040c01b810706223c1c83580e5086641bc0f584f708a2032405d8439046a069c3af8557103d1d7e36185aa88a301a40368f5900d63fdc02e83af20a60c5c1c9893710d910ce128806d020e01a47ac83111e0e41ac354858d00d63fdc2f1895d10462a04228843307fa0e4c1d789d2886701b481b820520a610e44fd843310fa1ed2228c25100d6019c198866b05710c46009806904a2019c08f818684a3041c1228013019a02ec03683110ebe094482484af0966411ca26904c84a31d7c12881070026091401b8907020624ec22888931c8e46f4325c7fd231a131605d8025002e027423a81a70989114603680cd01763c04228864a9277241c071811f019a02ec036806b00ba24fc7808de31c4212cc80790b1061646f43fd9349127642f2710c0e3019a02ec036806b00ba402c857830b237a1fec9a4893b2171378e0128017134744044a1d32108e924fe01b806d289e391c8de87fd10920ab479f893f1dc212bc771493f84720ba412f493b83d64dca483c0e3006e01b40348f6b095e12cc7b480711ede200c3f788931d1601a4036806b1e9e0c2c06680bb0a6e1d0c335833b05d23d22449c0cd0176005c82a923490b70ba4047475f82fa041a128c107048a01b412894531e0e160a128c107048a01b43af817d04a11d7e06680bb0ebe442c4e546db8c7614d2325d10b0a690c46188843b08d1160e2c184a5095642da2c1d0990962427a234c0cb01761bdc37d835e88a301b4a2e8f00862301b408f80cd0176009400b82b302fa3c04a29853508ea18e42b88781059b0a94338425184a212bc254909884a3426c25290b2820f0914009806d020e3edc1288fb1059a0c4403680cd017612cc2588fcb1f9224fc29a431185663f3a166c06d00d23d1c081806b1f4e00dc02e8025002e3a8403c80d9059a0c444048091054a3e7c8d582390ffa1f9c8c6846902523f041cac55708e90c460368ea101b2224a166c06d1d4203640348f4700d63e9c01b8f7b059a3efc0f48a8c859b01b41f18fab059a0b9c1528f9e859b01ac0368fa704820c4406c920505910946009806d00d2041c7a3810300d63e9c7db8245237a0c2c3fd8857104e4a3c7df8251059a3a847bd83e3267e3eaa166c013048a041c0368fb704a2069c0358fa7237a200c3f7830b01c602ec00b809b05be0fd419c425180da01a47a3810300d63e9c8de87fb0ffa463401b81290aae28ec7e084ab08da11ac7e782ad1f3e24ec9ba41078026091401b806d00d601a42c182cd08a20e5405981dd03be3d647a78f691ea6129425784b10a9246f47b18f6b1ede1fec3fe87b9233a463451d855702520044083827f04a216945404395848a004c070803700da01ac034864b20d640247b49047020646f43fd87fd1e36209c8c68617121604a436d8557072a42ca325c2450026038401b85491e3513162ab812888a30b3412280e1002600dc036806908a2152426289431eb113162288549048a12c4166801301c200dc4a184c48a93185c71044c580da01a41598f6e88a30b342c18245002601b4835806900da3da40ee810301c200dc4d180711e361ff430b918d0252155c1cac3dd0b550b362c182450026038405d806d00d601a400b81a7036a06a416690091ed23b847cb81dd01360b7c1ca91bb05e23f8c81491ab04720c4442d439580d201b47b4806b2012411c71891bd232a1fec846885707c64cf481442cd802606d40d3806d017601a400b82cd013a3a2a166c1a70026))) (q (ReplayFast.packedGroup 6 0x16942d3812908fa207441387e504fa243a05ac03d00f2040c0ee80db016a28d223ccdcd00ce370c30c80bb002e4cb404f445186220944010802302fa004c0818107023e033405d806b00ce009400b8dcd08ea135426b85570ace169423c8e251c1207742aa8e3b08a20c2c0738dc3013a07442e38e750a021604a1e4555804a033426b86510de6008c166c2b3059911e60838479143a284c2c0882288f301b403585230a4a292453e847f14ea1acc38b86a088a300f42d681031c1207740da8129103a209c4198245032239d42e38df4816b2024403882b08a2054c05a84790db510de01e806700d637f4185805d12520ba421b44c58b8e0692224c1dd04a2004c081810700d6019c02e803d036a036c7018a21100e15242288e25061638ea188c021019a02ec1888dc70a6910de1568dfa87ab185c29a43b783ba039c8d14311820e094421b806706220edc1858021004605f46de80e703ba004c081805d098a396c22480450aaa17ec23d8451041638443f381a7036a38cc11c83d51c2638522fdc06700fa01ec49c8e331bea0f8c2214555886e0c2c0738067085e39449f880671cb6011422481dd086e275c081805d08a21f9c11c898a88a320a42288812898b041c128843700ce0c441db830b0042008c0be8dbd01ce077400981030176005c24685490aaa10bc72684c5041a069c0da809d07a9155618580e703ba019c02e8211108611ec415807d00f64a3c7178df107c63932262c1dd0206019c02e847b00fa01ec71783e31be111f60818811103a412a23dc843107e20ac408845188fa054a188c25100460c4415989d68877036c926443780d6019c2fd8e1e86230acca2d8761054a19da128c021004605f408380130926127c12883110a763f1c21b82b31f5d10de035853b1f4a040c06680bb237a1fec41382451d123f12188c251020e127c24980130042008c02e831108a2272c01b81030c5e038429d9193048a3c54856431184a2041c2498013006e0084081806b139618bc18882450a76401a188c0e1232509460838013006e0084011817d062210ec070843704a201c424c849300d61314802425181c2124c24c803700ba114423d825100e2382c262c0370206192a128c49f0932124c01b8103214e09447f5447b80ba114424c849f055a0a94828445183ba038408191bd06161fec3ff8827233a242c23f847d254910de24c849f086e11441568ef688a3038401b8450886f038424f8499006e040c035805d098a11ec80984371fd513160708499019a03240358eb31d4e46ac3fd8827233a0914485928f1dea11fc76d861328021f6477c447b8f72038401b8103036a01c43fe918d2095114603881b503ba038401b87fd1002201c422808f07e6082a21bc079086d10ee2498499093e00dc081806d00d601745498fa91fa610ec752807901b20ab47d08437847210dc8d58479268510ee21d82ad1f4110ee0358fa9006e094221bc23900f203648d587fb104e46749ba815308f602cc14043a38a862902188c5a50c2e124c24c849f02fa0c441d184370566429a21bc499093e02ec03580170566404c7e98437034e06d477b932701360a9486282f11fd601fc27d8921205d10de0ee80e1006e3c6a1d1c037017601ac00b8fb320a2410c7f880e103ba19ac7ec91ab04723c6c3fe81a7036a212476491e904bd0c462d2849f0932124c1888a3b214d0c462d2817d055a038c01b80710ff64674413810300d628ec24c8493200a3f0c7f0830b121608e423f828082a315543c340218026040c0118107023e01ac010849d09320544188894120224f94159904f01c646f418587fb104e46741568fe9109e08e41c68281048a293c86443118026047c03480670306054431c946082a3041c01183a3062216040a84311820e0e8c010849d0026126401b81030046047c06480bb00d601a4033895d0306272c4a0901107ae282c11a81a70566413c8de83110ff90e8e06680bb0a6a041c0108499093a250424f83a308fe16042c287af123a236431086b714e90e8e0098021020e127c24c849d023e01a40338a490f6a060c48e8205029f2364313402180260084083857d0046047c0a783a327ca08944fa83f512a50e8e52485a102a30f7452d414f823e24f2010c013023e01a403381830046041c009806700422504739848d09ea3974228843b0ebe05440f4814f1ca50546081806700ba0544436882900f200048c684c51b89053e011814f074650540338107004239cc2468e5d0026047c06680c903d6405c51d93210c29053e21d8067020e0084739848d1cba053c6df80230026040c27a84370196032405d8937084e089441287c90c7a4a5471e921f1bee078c40f443b80ce041c0108e73091a39740a78dbf0046004c08184f5086e01ac71380cb019202ec1c683931ca6109c3e4863d243e10ec94a8df700f620940f1881f1c792096083802100460acc4a0481f80ce39fc0758749289110ee112814f8046041c010894108a2004c08180671ce613d421b80cd019202ec02e8235034e10ec3af814f016e468c41c8581147a498488c819d1bed053e0338023004239cc40f81eb029e147c524481f8046041c010894100ce39cc009810309ea10dc3af80c9017608d421d845100ba21b40f5851f078e274a228c06b00ce389c18584508ebf019c07584518566) (q (ReplayFast.packedGroup 6 0xca439e4dbb8026035242ec4ff10b920ee186883a9527036c9484a8183c2477253ec0dd21c529d603190d688a3039c22840b581b602d2533c07923b12996031937094b707ec94a4a57861248022c5c78f0b1514ee28e853a80cf0204033406b8dea01aa52ac1051bbd293e01f8f0a9373127c4dc4a49a6de514a520c70127a928f61128a649477037c91d4a3581fe4d6a510c10923cd287601e929e8b77151c2dd433d81ce0cf249ec5d91279219e2eb8866886707ec21944c583f61312509c03d1469282e1ed93ba93ff0ffc8b549fb8402487a4fac1f524c5275e37b92c693a70f3498949cb81e649f24d7c0ef20a9243e030890e934b1bcc97f498b83f64a4a370c6e1229124864908953013d256626c84d70a9611542ba483d89b2135c230883c92a7007400f894185ba034c26b493f8f8a1f6c3f0877d07c6173249ec19d0b9d24ee3e28939833a17343c283ec924302fc06082dd0062135a369c6d312420a3249bc51501a924d628c892986520352490c3f70df61bdc4c349198a4e1882369c28d07ee1b4c449490b87e20fdc4b9490780fe295486e8a6691f31dfc1f348db846218fa449c6fb0de62612426c7af122e228a369c84d0da60fdc37d807f00f201f44c892d926051b4e1f8884d07ee01fc03e86fb12e6103c44988f9123a23b446d93a30da523e62f1807b00fe229c46392bf0b6e25fc2ff897c91b71e243d2879f037a2634467c6ab0f61224e03f807d0fc21f7c37e87890f4a1e7c36981bd131a23a435589170f6121f611593dc90cf067423c48638fba217e3bf913490b70d2c8e4484d8df62132427c3f7130d21361fb897490730dc41d8481f87ba1f0a146c99900fe01e437b89b50a4a13ac44f88e5117e0a3437d896d066a265c03d807d0de626bc9e386d5037a1dd435b90f9103e2682412c78f0f5d207e37b89b5051a01fc03c807d0da64f1c98186fd0e9206f44df84eb27c21e9445285e30bfe4f4446b89a5133e26ec2cb86208ebf0f64a16428d851a1bdc4da428d926a01dc03f807900fa1bcc4d788250ebe06f440f86d326061b5437e89bf0c8e1e949f086fb0d6e1a7c34e87dd051a093428a820101aa407c0788ec0903f1d7c0de88250de626bc03d807f11da239c46388fd0e9e1bf438089bf27c2178c2db89a10bfe269440f89988ebf209437989af00fe1bfc3af93c6904b1bcc4d7807900fa1aa437d896d1332209417683f304b2265c41c86ad037920e64cc807f00f201f4327867308ce13b444f88e50da64c0c37e87b9137d209603f807900fa217c43188e5114e4b7a411c7a127a1207e29392bf0ea6229c48247e58ade1df43dd47b98f4a462a3b0c41327e51d7e47388fd0e9d1d5632886f30ce11ce6929818a8e6f03cc05046db85c2219a352c51306521b8c39d46618a3208043ec86108cb7015c0a5458b8b2615042c5464b87f20fec5aa46198bb615c22fdc7990f1e1e546d8455581fe03ec32145498f52121a29dc4990b05147e28f89188a57147c73b88f91cf9147e3528f00886f00d421b406780ce03b488e447d84720c5c13f447b81da4a6223cc54b0b9911a63c391ed0cb600ca224c78b21e61f32192c69527f909361268324886f03648f08070886714442e38610850b17748224247848e0a4a083c73701a61ce2035c2d705fd008e6e487b080431a1c9ff4013802600840838069004612742498f67093214ec7b8402380d2019c6f38495091e126c6f28de11bd651742348a570af20a12009c06900ce008401181070892004c035817d1bb901ae03480cd0176009400b8499093e14d421b84331ee5004e22480210046041c009847901c2127c24c803700d2033405d806b002e14d421b8f511ee619ac1598f4b1eaa08e48d587fd100e2124228825f21ca3a3223cc067004201a422489cb1bca15247a0943088a306d442d44499b8e01a40338021020e10dc2248de52862199c010810708d210da224c107004210dc0348499093e374c7b9443780d23c7424984991ec90c462468e7484fb150c2ae42518ff21f32064c1b7041902d601e8a2080bb214413f40218026041c010802302fa0944228831104fa032402e80df00f213d428e8067056628ec2d2847d089237fc05a81eb086d02d6009810700460084128831108a209f42d2851f0aa9017624b806b00ce0174a178e2b1ce2138405a40c9820e004c011802104a20c44228827d092e13d428e817d00d6019c23c8ddb1bfa388c6dd8e2b0a9201fc06482b31c310326033806b02fa37f40ee81030192054c8d1882b061a385c4218e1d041a06a41f18dec8193019c035817d1bfa033406485811c5211ec186830f1c3a38b43ec8dcb0c2511ee0ee81030176017400b847b1fce083223cc3110042372c083801300460084128831108a209f427a817d0206019c23c8e07285e01fc2aa88230a5607ac2c091a306161d522aac0210622008c0be82510026041c228827d285e1ee403384970b1a03340648a49150211fc2c085850f5e29d470686130f4a198223ec5230a4a292453e86b308fe29d223cc013020e008c01082510622114413e80cd01921524524847f0b0229d423c852514fa1acc78489fe88f3004c083802300420944188845104fa152450e427d82fa040c035806700ba009400b847900f200f46e68e6f1c4a382427d844d03ba06d406d84750aae) (ReplayFast.packedGroup 6 0x24ac47790c50f9d472e28384d896fb0fc45be51c1844a4f728dec3f7156124fe55d83f715a51b5e32485431182239c484888b127e1b5a8d6c9312339447688e8bf4a33b1c343c987cca32b4a9c45184e6a3270d8c48492f4a2ff0fdc5d84fe9851e3fa28b5c3f71785459e86e8baea2af0fdc5dc4b7d87ee2df28a7c3f716e545261f98b54a23b0fcc5a650f397e60fcc5a550e597fe438e1f883f716fd2ffe5ab83f317fd435e71384d8a18b0ff41b083e6a17b034c01882dc927f0b1449f49539f7e254c26e50b181de026a857c5130ec924fe0c6836107d924ee5a383fb1585095637b8254907b1f1449d883d0a2624fa854c3f317f941a620788f8a0cb0d643b543c586e24cbc20487a3078a09341d8505f87e62fb282ac5ef0f9941461fd8acaa09f1aa4824504d8342108490585cca0970d8c3cd87eaa0930d6c3b6504786b210fa821d1e30ed94106360876c9cb3236445e88b50f2a15042f78e58a06b0d6c06a502f87e62fe280dc24d1071401e19483e69f830d6c8fe43c98f461b141e487bc9f4b0a3c8fb4e4b8f3e1f6a71ec6a90ecd09567e082551c7a392c7d2941720692a9e1fb8aa69c97505c7d28aa395460fcc55f4e3d9f8209541fc8fa50999095612a89391f8238f472590111585392e71e8fc11c953fc602980a29c970fe48034e3d84aa24e47e08e3d205e3fc47e08255127238f48178f6d1f7e135c28385132036407c7258ab987ee2ae2725c5130a0e1f1c3b285c10d520fac1fe83f71576392c559503587ee0fc4553502f9eda021c25e8ad3159a3efc26b80d30a0e144c80d8acb0e1a2484475892f26ce0ff48a590298b821f1a811c77f27a124e62ec89389c7b3f0471e83f91fcd408623093eea03f1afc3b2501b8d663eb43508fe1852a1daa71ec3f904aa3f047df84d71c7a144c28387650d7e192a71ec3fb1f7e135c289850716ae1f1c2ea85c10eca2d341f586a90d6616741fe8e3d169d254e283851312831b043b249218c921c3436744cd87ea3f82129c94112a624841268087107a06740e980d301a2133489185cd03aa452c129877d02be05cc11183b5084d405e1fb8b9aa0230fdc555500f87e240361fb8b6ea00f0fec5a342559f82250412a5005959a3fc61fb8ab49fd31ea441c4fe787f62d427f1c3f716f13f861fd8b42928300b4017894084ab254c7df84d7224609541248fd988ea19d27e7c05301393f2e2a08ae69f8f007c04e4fc5869e3d9a7e1c3f115913f061a78e2709ae118c36093cc96130fe45844fbf88c611547d9c6c10cdd3ebe1f88aec9f5b193c35986709f572b041fa8bec9c4f141c7134fa98aa6068c2e64fa78812472a7d2c40f0f8e1f7c2e0885e9f4317bc6144f9f8a0e135a7bdc41d0f4e1f7a7b8c34f0ed919661b886589e033c046294f6d88b6143c26b4f6b8f0a0fa27b3c26d05fd377622a8ddc9ecb1dfc1f648f991f21f7a7b1c3ed07ce07e40d24f5792920fd44cb4f5587e225327a9c08721c215bc2b88455026600ca7a8c6a90f5d3d3e3d793d30f1e1e446464ef78bee16ca772cef71dc93d2e06884268a7b188c29e87ae9e931c042fb84489e8f1e2c9534f4387820eba7a0c5290c4d3cfe46092dc9e7b0fc46744f3787fa0e6279ac3630701033601280cc9e670fc46764f3187e233aa797c34f06093cb662a8ec518853cae3cb83ff0f9d3ca610a80d49e4f17dc61240cd819a1372792c41d1e49008e324878d00453c963d387e29e3b1e9432786a69bdb19243c98dec9e37118c22a866e9e2b095412486709d1b30547468c1a961b17bc5864f138f1616749568e6c9e232b2c1fa8bf69e1b1aac7508df19be224b2785c6ab27bd3c2635887ae9df3193c77c4f0783ee044c0d24f0187fe2f9277fc649229d1dde3bb855e9dfb119c33a4ef98d6e1a726e3c40f1b8d3bde1fc83f115e53b9656883f517f939fe73f8dfc9dc7063476dc40928093b5e1fc8b369d9316cc2fb8c2a9d1b3a346104ec59872290462c4ec3922e1ed273dc9150f6937de73d8df69d170ff40c683e89d0f1ad43278e8a9b9b1ad47434dbf9b7e3732759c8e711fa1d32753c34b1bb53a9635a88229d431e4c38387cc9d1b30745208c169d171e8434e4e7f87f20fc45784e7b87f20fc457a4e798bd217bc6964e718b024d02737c7010e1a3122736c543279139662ae8587091a1882729c59b0b223092295c79f24f5147e28f852a9c9b150c726888a9c9f4f24726d1570ab9392e38690f69c8f1c342244e3d8e1a45fa71dc41d280938e6157876c9c6f0fe456a4e33a1e227fa718c3f5159138be9af8e449c5b22fc4684e29855a10fa713c5130ed1388e8be85609c4316742b047398e72062270fc35106093876313853d0f6937b66f686d69c33249c3d94e1788fe1a2236bc6490e1a1b5a70ac2490ce9384e9e987af0f1e30ba708c8b5123a4f4a706c34b0609382e35b86709c0f22d43c7891d0f5d380e45a891d22f537fe380917e9bfb2b3c1fa8bfa9bf74c0c38088eb125e1f3a6fbcad307ea2ffa6fac2770ce937c648b91d09bdb23bc4744de78e0e4d9a6f1c1ef01a937861fc83f115d5377e36086709bbb09b433a4ddb84da0c126e9cdd307f20fc45724dd395860fd45f74dcd959a0fd45fc4dcb8d8219da6e4c3290ecd371e3f087df0f4a1a926e2c79f0fbd370e086814a9b7f0fc41fc8aee9b7b))))) (q (q (q (ReplayFast.packedGroup 6 0x51ae09d85df03aa4d0c8b0801d013d51a65be94690f220fc44a9c3f71fc6254c5b984c316d951a61f8946798c2316c62f8c6918ce4dde2948f25898611a20b7c371083a1e9c71d83e7032a3c9416e816f26ed3c9620e837107ce034c194860d1e49519618e82dca8c307ec7a95441819a177ca20854b2722219c0ce86070ba2135c01893430efe4f94a2ec40f22960faca2dc3290fb951062ef9441267951661b8841d0f4e4d241dc5441a8820334a29840f27c9514e3c2877d07d207eca28c60d289f14643ee416f8f0a1df42ef841d07ce09341dc883902de4eeaa20c5df28824cf2a21c3711e4a10743d386e187ce1b843c35441819a1df4a1e93e4a31f04a48c7820ca87b103c3ef40cd8bbe0334a00c54b2722219c0ce85d10a223d4c30953f78e021e5ca2653758e02149ca204fb38dee3eca8abc45509ad41a63808e82819b182c0664b8386ee19543c347e587ee2f02066c0cd27ee455c3f283f70b2a2eba3f2c3f717a22e4426185230fc9285e2ef93748fcb2ebc234c5e51e7e4372066c7e527ee03348349443086614cc5c184690a460fc41fb8b73176e2ed41e2870116c22e8c3cb85ef289d11a623984711a36346450b8a1b0e0214a468685ef0b2a434486481070ac6193c3d0940108d12e0e2f483f7287a290438084c30a522e0c3ca944f8b2a5136a1087cca88741a49fb843327be17a4a2154459e2e4f4a9b3c7f717194cce324870d26664d9a3f2d06927ee177ca2283f107ee2ecc5b98bb7078a4b4c5b08ba3176a1e5c5c285ef0e021f342938931228e236435486210b1a1f92a24c2a90ce9511683493f7019a17a421983f107ee510ca1e87011482130c5c78b6d078a2e0c5ad87950a8e0d8c3e6892b121219245c487a11415510e1fb8fe3179a2f3c5c585271d4a041c5e287070a664342834c0cd27ee10cc83483f717662ed45c287010a4e2e8c2f785972883508474150698f1617a483487f707ee50f65c684c3171a17a4299943b8a46430aa1ac2270885478609d91e0a8671ea4147864f0d6e1a7aa18c3f7176950be2618920a7ef4fdc8b54fa58f523e929fbd3f722fd50563be85630f75503620483c310714fde8ec843307ee2efc5c384c327ed1dbe38084c321f61dbc36782c507fa1dd41f5818d21f1500e8e791d0a8030de43c353ff8e0e1aac3a651678d461a7c85ec517090510ce2ef92d2819b021c0668511086618447a9c0cf0402452a066c37b01993a1e29486b11e2e4742341c64f0d6a3a1a066c5df10ce033434184db0062007c2d38f528d070fdc9ff8867019a177c25e868317ae2ee4a0090bd16d61e4426d8031003e3d4c2c687b3122a23048b3540187e22dfa341c3f727fe219c06685df0d060954a008bb7176a1e2c38084db170a00c400f85271ea616343d9891b0fe61ac43a6540190ce03342ef84bd14822f4c3c584db0062007c7a9858d0f66245446090dd17554ffe433868304aa12f41fb8bb1177e2f0c9fbcba527df151c2fb93310b6542f699784d9217a136a9f2c3f707e22dd2743ce870d46144c196873c9def151c77b53758b4e4eea3b7c7010d9e1dbc3e751eb8d7a4eca3e0c6bd0f81431608f820503a142d6162901786e210741f34683a3d609549f286829353118c33746838d06094e2ec825312711a0e12a89a9097a44cc8ec937509b2136c06985070a2600c416e8fe3265e4fbc862901723d2149c1fb8bb3179e2d942a185e91cda3a1c1b18797216a43444618bc50d0623ba9bac9a923b212f41fb8b9b17663c4c5e849a9a6ea26a2234c03306ee11a25d4d32f0812406a4d4c255175226a29f8c45509b526a68ec84d90a0e144c9f293df27de0fdc7f18b8b179e2f4475285270bd226a45e253ef87ee2f329f2cdc71fc54f7e1fb8bb2a3ab161c45d88c2a0d30fdc8ea4dc79b8e41a29eac78b0f2232b25d4d1d9097a3f8c26c84db01a600c4230845505ba4cbc9ea87c50ade16341fb8bb316ca1e443d98915118243745d453d58f8e177c8f551d5979a47545e850a584c6438273ad0a5216a124c73a4fe387e23f8a9ddc13b0aed4e8e8f593a2a75f1bf43b353a39fce2b329bac86723d54dc61fb8ba2a6df0fec5a4514987fe471a5fed14917f94da664a8ceb07fe36529adc5f70bd2358a828d051169d2b4e1fd8ad2a69309341f3534387da0fa419382dca67f177c99ec13b0ae9254e3d9891507ee23045ba8b7321ba2dc212ac25512a54c4e2918620a5ff0fdc5bb52df895a129c24d9098a5b31e0c1f352c78c962b4212ac2552583175c96952a587ee2aca94fc3f715514a6632a82630ce14a5637b864f0d6619ba949c5e9118624b49728e8b9d1645e27dfc6f71f7d4a461fb8ba0a03f1bdc80f527d86e21e8c3c34e159c2a0b72912cc151842305c9128c18a4c7035416e840d07cd493e1fb8b9ea49b151c5c9524587ee2e5291dc3f716b948ae37c92c0a44b17a4490521f884e0f9a905d14127a548161b883eea3130de41f3502f87e62d1a490c9212312467212ac25512a52a9e8178b50954715046ac49538dee254a266c4cd07e20fe455344cd899a2a8a900c3f7174947f61fc8ab2a3d70fdc1fc8ab4a3d30fdc5c551e787e22dca8f1cbf707e62d3a8f0c22303ad41963549064a3bb0fe41fd8b569c2b195470a51d987ee2ef2862c3f717a11b5e2a186490e1a1e4c49086d711d2) (ReplayFast.packedGroup 6 0x45043d949119796005c50b94411c7606340ca94871ef650342f194711dc643cc2a1891111a6188429489b2a8e3300460a8c1b28e2305aa20c0171796285c1b894411dc65244a4490f2a923525c4619491031a3b6c5ff8aa720be130c7365497916209f4a44846d20bd52567099139268619d400e87c528e552469c1888b1822130c6294ee3980e30c461f84c308da3934771911ca883005c6008c21182a306c60b84c30bd2148c7469225288251fa5e5cbcb16fa52261e192aca8e707440ea80ef013d51060c686b30dee51ea5e5d44128e6005c76d940d031a4cbc1b88bcb29114ab6204938097970fdc5e586f72922525495686b117a92f2e1fb8e15017e034c18e83290a6a1da4a4886a926224ce4a4a92ad0d5e2f2a956c59d255952563588bb4a92316743da8915123623043f9949117a22e445dc94938a8643e2a48d38317662ed45c2948f8a4e5236380874c9c2b385416e948b803a00c423a52ad8f164ab2a44cedb031a005c31283f7170e2ec4a448bbca8e75104a39940da65e09343d3940ca8e7005ca208edb031a43241fb8b9b172a2e845c085e90986148c2d0947ea88351cc71d818d28820fdc1f893e51fc62db45b9859d2913130c2368e4ca90f10747bd93f30e4a1832a3dce13227219c299cc64f267151cea2090e307ee0fc49f28fe316da2dcca2cc4c31e254ab695693838a864e0aa21c46d1a3d406e32a86532035510600b900ea56f4adc3d8542f96fa2ff29ddccd107e2307a8b0d00f205f40bc5f750c987ee2e5a860c5a11a893d4e2cd8c9c9e930d8c3c883989c271e0c32a9342994f16846644b838f1a313250bca171886166c60f4a178b42167c60b4a0b8b3e31da341c0c31ea51896341859b0b421892433d47707cd1a0e433859f0d05219e69785991a852136041802926851a0e2c88d628c4b165469941678f161e443c68ca6819719541318674802f059c8b485df02ce005c06587c70cce169c7f240cb802e177c0b392d30a66219c065860b17061a0c93185290bbe04ec2d391610ae2063429f877d141624444698625040a075c9bc80ed28e6062c1e5933482cf005c2ef816706d6051c917838882cf005c2ef88671c264b4c23884db0196119c4268a170bbe04eca2c905f28f614a40b38c5118723c9461641678bbe04eca2c947b0a5214cc0b394830d624eea0b3c5df027651640b394430ac643248609441098643ca426cc31184a301c61f8c4318823d24261878f0b32149442684e690cf177c2a58867033a1744796c51122ad384e065801708e2136c2198f2d0a66182c5c19263142e50bc294862111aa245c3588e12a90b314c2f48c34a2c3177c09d916126f2075250bc5a10b2a30b200bca17002d51863cf840f287a456428c860d01865182a3dcc2b181a30dc62784c30a4611a2a38c4c30a4651faa29c4d9130314442898e4a802f005c1b581471301005e2ef9471002d05be3d7891d11b2188429389b2802f177c0b7801726794eee3d78915154e2304a3590f321ba130c82fd05f16894dde0c6947a82df177c2c693ba802f177c00b92d30196514c0b79377223951e632486ff0da14ddea3c8c51187231546079377185951e6a4189b328f21fdaa41c7910f1e2f7aa29c77d081e514ca1e548187e62d02a3fc6211c5a16daa3cd46b0bca43caa35cb4907e62fc2a20cc352803179461440178bbe500400b51338a22184a852c6b10d5a312a00bca17002d1a0e93190a5285e1e848998682a85f303461b8c4f27df130ca1d52639d8a30ec2f28c2ea14b30ac6068c37189e315c62485e5285d3b162f785e9184539ee2928f16802f04ec00b4b83986230946038c3f188a310426193ee93672d4c1f98bfa817711041528442802f177c2ba854d0f0a1e04a3a84330c1614cc3e380bb0446075c00b867300a60be4968401789b61adc08384870a360f5c220844508160be4078801d002e498a05dc5df086615d43c0878528d61f1c0c6854f0a9a14fc2bb858d28ea032c73d8673170602ec4d98c5518a230e460784c31d8926ce29f8911122a384c358827113664292a0ac6b1189d2e0e0668b8318863d263588c409cf719a41c48e7b1e5b314461c8c0f09863cb273dc6a9122239ea5c1cc31184a30fc6228c431e92310205dc27922ba43f40be80bb013e075a488c8c112220fcc5fc8bed21f22fca488cb51168a43e45a540cd802643f2065c5df019a5104065854b10ce067430391570ba1032ea20847308e2177c06692d312221e7c3e386670cc63f94a0a87870ad62e0c1bc947528f2448c80d91190196392aa3ec3e907d60214a3b547b8bc651b24a9c083010a0faa065c0cb28261cea488c3f10bbe0334a20813b28b224449f28b7d28b24b4c4a9841d0f4e059c3ef544382ce510aa2cc40f0446075c22180f126f1406ea3b803303324d0a0b3c3711c76059c0ca81d70c1a03049bc4167883a1e9ca2c83e702ce406aa3cd47503ae07449bc8199017600caa3bc37706f200caa3ac08301020752a39c22103ae03b40c154418bbe5104a38c54b267951be3d994678f221e3c62f5441942e510499f545d87d60fa4042877f28b95106a3380cd02de51042ef92d328a6103c1f88b7d21b2254aa36c85f287951a62078440a8cf177ca34933c92a7519c3c88952a8d3177c06692d30efa50f40b794410276285c2bb858d28d1)) (q (ReplayFast.packedGroup 6 0x1f945fe8be9078a06745c443c586f61f945fe8be90ebe208c00b837b078a0fdc5b08bb317362f44811c5e91dff11b4291859b1733459413e4b619046005c1bd87e517fa2fa41e283f716c22e845ca85e9098629044908b9d17762e625b0d48707ee42445b08bb90f2e0d8c5d1859b08da150472c85ef274a4d9c49894709cdb0f6497d4823802e0dec3f28bfd17d20f143af882323d12d6e2f78ea09047208c5ad818d1713408c7094b5ba1220fdc5c08b5b17222e149c185430f2e0d8c77f8b8897771bdc3d092951f5a2eec3de490591b224125fec16f17fa39b42ec819d17d250b43538fe49cdb05bc5fe83c5002e1b0c7368fe4a28351cc854c05503a939b62c683f707e2403c7f18b7322822db25fec16f002e2fa473685d9033a094c341817314461dfc5fe93850f7a05f43dd4173833a05bc2ec825306e21e8c9a1947b003a4e14a3981730f7939b61e2816f002e0fdc1f890e3201e3f8c5b985e916da130c7368a411242230c5bd8b771162455494a858d08ce09f2771c3dd0f79384e70993432272007401884750ce538563808f2a9777016c327847508a60a5c3514a2387da288c1f447bf918e46b236bc16f0796067400b825302de0dc43d18e150cce4e143df817529290f160b783c50f3e4f9436193d08d4f05f496743c5a2d605bc35393e517fe0f1400b8be923b20fdc5c38b97177e2d8c1b187970dae2ec42ec82530bc64dd44968bbb0c92248447784bd1dc51b5e26186d71777208c5dd4ee38a7e174246ec8dd11f52ffe37b86bf204651ea5fece1326ed2fa6361816e8d4f05bc00b819d27ca0f148ec90c907ee2e1c5e18bb116c6130c1b186d71d4a2eea0b7c43b033a1f940b78b550d4e4e9c85446a78876067400b932b0fca05bc62a8c43181e149c6288c5904a6178c3538edb17d24dd449888d9142e1882353c7e517fa05be00b843b033a4cac3f28e130bb23b8c3538e3b274e520c817859d17fe178c4d9905f0a4e05bc31086a928d6234c2a088af0abe157408f846728e60754029867297ff06742ec85cd0b9e1e1441e8e148d4f3b8c00b843b033a4cac3f285d904a6178c5ff8edb2716167435393d50ff230445f585270f222f2a3fcc78b0ff241a29eacedb18164f54a4b46a7833a384c2ec8c570f161fe46279179233a3a0c1fe86a718914e2e2f18c21290a30725ffc5e30f8e4e141028bff154e417c4d98527271641a29c2c683279e431606086129dc7005c3f28a170876067486293a71dc624b448b87e51db643a45f150c58fca4472771c43b26561f946208c3f04a64e1462247e5802e10ec995819d218a3b6c9d382530bc63b8c3f283f7173e2f3c5c78bd717a62da4293937512622364310858f17594dd638087970f991a9e1f583e90dfa09343c2877f0d4e3db42e84ee3802e10ec0ce90c5274e094c2f18edb265651741fb94910b3a526477193750f221ecc489891d21e2236483486210a4e2e429bacb5b26ea2daa771cb67171a1e447715499a7aa2f345c594978a4e2f2aa48c5e317422e74a42c78b0fed517621d819d218a4e9c12985e326560fdc5e18bbd177e5106834892d122e1ac48e853a7881e5172862d0c516f94a9e28884d69c2b0fb41f483271c29431621d819d0bb2005c96993e5201e16741f883f716da2dec5b885270f1e1ecc953891511aa22bc31390c5151d4e1e236913e84a706742ec82530b9d4e162f19068a6ef4f3498885d09e174ffc3b98f0a9e270924a324ded8c9e19ca36bc5430dae0b146f6439b86c60e6a723c6f71f59244637b8676887710ec00b8a1712223c4c7238c0f183e30e462891418a865102723c43b002e24447898a172282391c6028be108da43a448a88af227e308a723ce470a8611b49b3827d098622d49c28be4a5bb150c236852326ce09f426188af290a4b72723c54318162f6c3c8905f1c8e304420787b312361fcc9bb8c0d0a521ac43fb93a70e994dde2078c0b0dee4b4c43a8c090d5e008c1b083e907ce070c70a831d088546562d993770b71391e3c885e90fee30349c3827d08ce4a5460486af1c8d450621d801712223c4c50b8c01182a148c60d84c308d2304a79fc5e91e7e4f22789ca17180e2f8c6218c17228230c221dc9110875393e1eb93808877069c7278f13232a0fdc21d8bb7179e2e3ca43c543098650362cd936788da148ca06443b87e20fdc2ce9367170a2d843c8846d0a461ecc48a891d114222bc46c84ef1c421884313803d03c210ea9b3c59d07e20fdc2a193672282150c5b2944188da148c261940d8aba139c45288b2a6cf2d6c5b68b8b06c61e4420787b3122a24243248b890f4a21d4a1e85e326cd46561fb8bc1170e2d8c5d8859f228311b43c8940c9e27005c86483f717362e545c08b9f0986168429184691725393e00b81a7228251041fb8f13176e2f3c5c78bd70a86130c2cd846d1c9d3c4e1f883f70b3a3c4c5b08b8517721e4423685230f66245448e88a1115e23642778e210c42189c01e85f508753c4e2ce83f71e26521c5b58bd10f2211b429184c32329521e2ce878b0bd23b8a789c5430b3a0fdc5ad8b9117160d8c3c88f130bd24a9c3d9892d122a1f343648908a8e31b243e65441802e45041fb8bc1170e2f0c5d8878b0b3e11b4a06d17d04f94916236827ca283432492283f717422e045cf878b0bd21684771c5231797) (q (ReplayFast.packedGroup 6 0x148c60654af84da0c0a6f8cdf11d0552b642b883e9bbb1bd4a0b82d70ca21bd437686e90a26377426a525d88164972a55c6f5261952a62a884d6a94f166461554a58b3230a2a51c599198952862cf85991a59527e3418614a93b1e2c3c78d76a93706742e8443785d210da3f8c7490fe152661128644a92f18f43228603045152562298486a923130c68a548382ce1eba3abc7570f8d51ee1fb8be6a70708ac9c150a18642109a5bdd0a116f551c62a1854119a9473e38091cf27a51d5e20784430eae1f728c3d18724c151be2ff92f89c2f1bfc70b51dba3b614b2967d2cf173d1a0e0ca8682a8c3030430a545d884206541f4545b883e1c9c3ee524d8a8649329fbc5430a8e34ca9f4c41f28b60f9a9f3d3e921f14f961ff839ea7ab088c9a453a9833a0fa29c7c5f717493a2e2fb8e8aa717166461253858b3235922c4d1cd0b114e0e20493e6a6ef1e2c74587b2a6cf150c745c915122623048788e8b0b694d5e20783d708814cae37e87da9c331e2c70c5047861a03ac8c14ba987822ea27a3c3c1208d24b68e38f4712592ede9958bb69e633cc461c4bbd8b2e2ef2640c78f0f2232029a9c08909d94d4620483c30f52475a9a4c3d725f54cae1fb8c3896fb2df45aa52ed8e3e4f8c3b3925b0ec94b7644a8804a59f0fdc60f52af87ee305a8c9c79123251d7e1b5875ea5272454a37525f87e62e923bcc79d06c61de2912d43501a947a696284e6a3b34ea447d48cb816e232c2fc51d786e24d2441c51ad974a0fdc612517fa2fe30c21cfc7950a8e17dc1cf87d09def130c77b519d8bee343a8b5cdc51d1a183288ed3e52239459690b81db01d2497a477c3630f3a23ba8a7c18d03a144be36293d0a24b50c461b4ec5a0360fdc76250f587ee2f1a850c3f113652dee5bd8bfa9aaf17a42f78d56a05f364c8ef8d76a03717a48eb500d9cde1bfc6264edd87e22dee1fb8b7a9d1b456428c8dc49ca714443064e13a7d21b3a680c5df033a4e3a553cfe3154d339e3548cc387ba50b25ffd14f17e52ff68068bee97d32db41fb8bec907b179431143c586520b72129c46d214642842708edc82e71494273416f8a824e9200bc25302de0f1400b8be902e606749d3902e84a72fa40b7817304a605bc5f483c5033a4e9c88e425397d205bc1e281730b3620f20b9c19d0bb2094c3418bfd02e6288c3c286d7a26617420b9c6d702e52ff612985d90f8e067434186130182088c9e7483d8bb24b4c0ce93a70f8e20f42f18bff07e62d145a98bfd16912ffe5f68bfb17e22ff629385410c42234c457912e97d305bc0ce8be8907b17640ce883d0b9d2fa61b5913902720e225e8d0f50f652ef63c792ae8747034429a416f802e0e8c1e287bf02de2ef4a30911c977b5184553902f21e6521c82f4bbb81a60ca45b04b8984de0f4c8924b618c1a1f82500c7a50fb924860688538909b0fcc5e147bf86d626aa3b7c36b22611d7e1e78a008877144426c43a38ebe10ec1b59131074515163809402897f18842948d288747005c25f8bd1097e15145de83a3177515165e183f319ed0e8e25f875f0a8a2ffc354846d0ede167c1d193d28edf2f041f98cf48a8b005c3af843b06d612fc709818d17fe130c23686251c9913060c69492897f005c3af843b06d61efc25f8cc316c24d4c26084c317f913062f486a91482248426085a127a6245c94944c19a921acc6a644bf8f7e1aa43af843b06d612fc67385430982349c5c4940d0b5e3bfa260c59b0bd2340448a93d31dfe349225fc7bf0d521d7c21d83c5109a4d5c1b5876f0b36069c23685230fca4d449e989151236244c45088af11ce224487884e709de15742b09333096a130425f8545007a1204093918d110921363df875f08762134a438be8909b1aa41b585e90b363bfc680891527a62132680c543115e23042ae855f2706119c08f818d292921365c783f319811efe00b875f08760dac709818d0f7e330c5b0884d26a5330e5d083f319a521365fe85e90986148c312947e8f7f005c3af843b06d6384c0c68cc30dee1efc2cd8ce70a86213445688bf2706394a426c36b104621342ae84670cde004c80d47bf9a024d5c680876f0f7e340600b875f08760dac7098cc3031a34042a185e92706230c46388c1122e22c449888d3233a166c5c4855d0c42119c251929527a6348a673cce707e62eca729cb891a4d330e1b58e13031a330c9ab836b1c260634661876f06d6384c0c68cc30f7f11b429187e50f7d330e6618d0197122fa2661c5430bd24e0c46188c1122e22c4469859b17121574310852909464f4c694475f8d861d7a5ffcb8707e632e25fecb8107e632ca3b7ccb707e62e123afc76f0ebe0f148b4905e97d32e441f98cc297a32e5c1f98cc8977b2ec41f98ce2977733c41f98bbc8edf1d7c00b83c522d21dba5c4c46d1dfe166c2f48e4d098634041f98bd096c3331c1f98b949047050c13c83888fcb166c976913e8f7f33541f98ba28edf447487987e5205d1d7e1e2801722d21d7c6228c07182e30c42368e53187e130c13e8e4d116622b40c688eb21e222fc5ff876f18811d7e848875f18222f6c6028c01181617a42cd87bf181a14a49fb47bf8bd2302c6008bff1776063460487bf27051d7e3af87e51836130c7468bbb24491f962cd92dc8ebf30ec60a846d0a46166c6118ec522ca44fa1e2c01706f6) (ReplayFast.packedGroup 6 0x110c0f7950caa870d2c13682ff2a822cb48e886a90ce2193c3578b26aa833a941ec86c32122437c15d553f8786088c21e553d81d613dc8c154e58e0253942218331280554ee1a984429d673acc367553980b63afaa9bc593261e45ba034c06928fa044c01955358d0e19fc83851a585b20b3c00b404783de020c07e91a4802b112c0238014aa6707ac2bd94deaa6304140ed8190aa5f044c262552d81f254ae31794c4aa53194437455278e321d9aa92c7190dd111e62eb8478911f22bc44755238cae4aca7b5c19d1ed51f5e3bf877d033a1f5c97c55218bb20674353551f897a1b9a974c5df25d1547637184d6aa37124c85353678bd24d9a3b9c7730f6154667fb95158b023ffaa89c7191349543e37c83530ecd4c3e9878914910f1bec4438674aa134acc16b92d8a5671bd495947ed877a0e1223ec2390fda11f2228c03d08a1526e2ec949a80cf08040334a4f81ba293a50ec0db1439066e2ec819aa6b71bec9ad51b58bae46d29d0c07f274121b6030886ca5eb0774a6f4f21a61a005a1a8c35106820352655c5d51e413286207844306a24e9a4eec79f0fb60cbc6e24739916e45da320d51918ce19041f883d317c91906a84946921da32ac32092f50e7214bc4ee950f21061aec6438ca1091211fc836550f8b32321a4f0d3e30e3e21d4359925b0ecd27764f089dd0d521abc65086f715bf4bb443a473998ce1ce42ee8ade8e7343b465592f50c82542431f86050c061ce4a83c0f90a6d4bd6320858d0c5e169463c8c870f1e543c48a88af19234e1c6374641aa12321ca8a95070c8219142ff85a50b52324463c8cab0a8e1e3ca8992f4aa0f541ca8cc3d72a1251a2876c79f21d9545e02c8474aa2b321ca84858d0c8a176c2c88c789fa306a426f8fd0aa2722bc2ae846d18dd54463028640aa1f1ebc8bd86b119424f8c654550d81fa4712a85c7dd06524fa41f5811903492b7e1fa8ade9bbf1bdc6ef46198b4a1862a84c23118ce54243e383f30df62d92977c72525dd542611895078bba541656f83f518cd540e20b87dd0fbe1104840c43f1f1f0c8c9b14417882e105406a4f5f8b4a236a790c5ff0c8134fe2cf85a11a7d249e49393d29c3f025c70f4e71a0da3d7c7698f8f1e4239c48405501817e030439e4fd9819e034439e40258dee1b04012826f0ce21e0c1c481471fb153fe37b930ca9fb020c04385d0a9b3292472e94d91cf953ee1d982970771535e0ac83b49f5b0ac428f40258dee1b04012826d069e3eb4338865129ad53e63d4828f22cd53de076809ea9eb194c238866e9077037441d54f38cee19c43298474941f0fc450754f1839e4cd40c043738caa098c143837304ad53be3c1877b0765280e3578a02a9cf05f40bd82bea9af4c34a7350c1906a1ff2811c0c30c2534be115929a8d471ea435140258dee4a140124c77a8ee535a012c6f70d824c3400b86510ce209c433793cd0dda0094a68936b0ed9009637b930d002e194436093cd0dda2694194871b0dfa19bc338827129921f1c2ec930d002e1bb4a77847508a600940158467044231dc69785ab0c4a182c841820301aa01d48604d2fa1be34bc10a901d80ea0b02697c5d906b647c40ca81cf023e1894872942f22de094448a88af0ac234ba63bc5d9261a53bc1e382a50eda147423390e518ee3d4e50b83f119e9282e5058f5298ef50bc8b78bd1122a244c48e88af21e2236480e8f2b18ee10b4313501da0460fdc80e54ef86b208541139348a9db177c09d9474a9af177c87094d700654d6e32a82650ce139e69ad8e791b013b2e32a8ecaa96700cc0cc947c8bf717eca5954e1982e09f461854b788da32d2a51c59f294540765b7827d16e53f6e238854d0ae93f66a5b86530ce13f5e041808507d93b2e37b8fd89d7f021ca704ea984020fa2170c2e1203a3b2c1738fda85c33aa417082e91d7d3aa675482e51fad52de33886770f06208c23a419b833652daa75c6130b9d53a618e83230dd10e8e05e83a2a9cf0854a668766a9cb0ff487b54e380b619ba51dc041147538f637e8e3ca9233564a488d70a9c311540194fd9803a00c47ec54df8206054a647c353060931de63b827d191d537623084d4941716845055461817a5182a6dc32f0e8153662488e66a7ef17642a9819b27ee52e695385d0a7ef1764a5c85cd09ae066c8914aa3a7ee2a8c69e4197832e1732a09c77f282651daa6bcd510266066408e816903a1532638b89a4842b1db4a6487668407065420d821502b6080aa6ac497096239021c1c6710f060e0a098c6710f06194c32a8389026200caa69c27d17610dbe1b6836f0065531e1b994c6a9a3015490454cf9782166c5cf54cd817e03043a054cb97862ee42f28baea993143429a54c786ea00caa62c50b0a692f463c58bd084a31e2c12854c38a46189a73cc5ef1ab134be73c8d2ea9834f2c1c4836d00654306836849f1c8935462ef90e1006604cc2b8438b9aa2167c860413982720e2a869c78507613d4e7a98c7c99eb329c668859b19e9329e2cf8ca69aa335442cd8da4a0b308943214fbb8a4a434a69bd059207610bc7dd4d2f9a5e17dc69b54bf8f561e1aa5ec66103fe0ebaa5dc5d9032e1742794c10f02221e1a110c2211e5152e62ec85caa0472fd45f98bed20462fbaa5bc5530b9952d65f985f717e152ce3c68d6c97071ec48e88b82a963)))) (q (q (ReplayFast.packedGroup 6 0x64c378876d056241c20c9c6f10eda064c44dc2a70ea9180625190b28327004c37887650e36410c3b682fd26c6257428f89bd1cca38142518e5703261f1a265c6f10eda004c300835b223d064e36385670c52260c73184f30c1616b42ec85bf1be61d540ed805b237611d46e084470356132c44d8192937b004c37887650e36410c3b682fd26c625742588fc901c21f1c314896f201226f4308866103b207fc8468a8d1ed126f607085ad0bb216fc7cb875503b646ec77080350356064c9098836930716f4aae496f852a1d524aec6f11fca247c38c92b71c961d942f1862f12b90bf697d896f0d520bf434ec64f0e3e1e94507869c85fb26f4357896f05fa4b8450183f313054bee4b786f70d524bec13783d307054bee4b789bd0f5a009497082fd0999280e50189bc857b391c14982bca5c325bc06386a906b24ca4ace91852691252e0a3894a93130a3c160496fa9d652bc4c4931907ee4bea4a5c5df28e90ef61de836925c1251e4a583f9128d252e4b7894aab9f149c31342fd869e0bf2ae6c5410b26157a4b7c3fb12dd572e1378e46a343020404191a0928f0fdc4a354eb8d6226f297dc9bd0d6226da753c6fb1d4d384e2618e130b65495e06380c3010e020ca754f65869e1d9a507c0c70056120a4ded3191eca26f45078f65137a572c062c3d712a6031c062808701020214041939904464bec9c684450696103c00b92570dd5572e1fc89669ecb1aa47b28cc32b93031406180850106571421383eaa7a319242a3904a8b071aa424f85829ecb02140418f6527a1571e946876ca76313ec9d854af8df6020404294ae85fb020404282fca75b021c041877d275a17542e85205810a020c20e9204ab8b0dc47eb4f03818e031404380851e05570e0d5820ca047031c81155c18c5e444a98cc08501064c62adfc7a11dc556f6134813891df151c26188ef11d21b3aaddc033034651f2adcc651005e0b5c1bc92b3248e0fb428981a309a956de0428087248d37d637d84731be956d616b806b060603c404e55b387ca1e1aad8d41d19a956be9158016a44b0d4491255ad81e656ae2838536ab5308ac31f55a785ae4cba344c689165d56964038a12ab47185c29c50c9a192305aad0c1e929bd567e61283f119ad567611893489a6b167c69a42b783060adc0c255918a625642acdc3f1189556661f88c6aab2f1c9c3b35595868e0a2c16055939f1e1d92ac8c22f0c894ade3788719256d55e635f86f7256f407cabc8766a2b3192437f86ab256d42060fa81ef28d93a362078e8d1b8a42048ac558f87ca262c3705081a10251a2aa8c6ff2aa24f1aac6c4610b861372ac5c41325695626207843eab0f0b4c1f6558581c646aa49bc9370d41560e3948760ab0309b4abfc6fb0ce1278638f86b30dee27843b24f8f8a323e3aabec6f712813aa60fd8ea89c2f1ab470b557b80be038c18480b6a32310bc1869190aaf3392c92d9158aae317a474151438f1e17948a145898a821e548e385ef0b1e16228c7c10303ba463aa7bc5d50bba06929cac04929ed453602992089ef344f42a0914c9d27151c9ca44c58e021b4208cc6f505ae0fac1f387830232131437648518a32559a424d5711ef23a4a12ec85110a62124434825caaef043408885ccaaeb177c2ba5573810a0ca4a865571836a3a4aab7c1b503523a3aab6d0530d023fca869c77d21a555ae083873b0a321f7aab4c5090911490e3608754882f105c3ef4e9f8c7a03f431f473d8e7a490c39f4e939d3e06a47494f79835e3de23b9c7730ea5559e197873c90d72114435555b8a16556aab2c3590a6d023e01a808eaac704240a9556182120642aafc841106a485aaaec51127f1556e934955981fe14da8abc50722ad554e02d84710065552e03e807b1d21552641a8840aa8f193c35a8670aa53141427c8620a6f71bdcaac52cd8de654a2705c64f1c150e76030806307391c262ea85ff0b9917ce38485f30f9946f62e685d10a22115492e947c9c230fe45a24b29865a091a558c3d3156124b62cb892c964f15042c98e110abd2ac637b826f2532441c338838708b20164096803291f71e042e685d108c64a9a464d37b0fa117e62fc8191106a2322470c7011d064dd464e468995d646f49668689165a23841a58ab107b21b0c3de877f2262551a470c3d9088a1b0c3e1817b05851a26aa58b27237a2bac37b8b2b0e0e1bec3798ab116521924aa48689066210fc1fe8de71256239c17186d08d13192435587070f261d3c8e788ff11f6238487886891d4215e4587554ba37a1bdcaa58aeaaaa3137c3a6554b87ae2cac7528b2d15f61adc29986b10a4a41f2aa4c3cd2a8d4b3637d95489c4f389c38d86e6a08f13dc0f69046944f289c3d751bd95d64b341ec86c30f7a1dfc3bd9131237a19c2966caeb0f925544aa98aeb259a552c48d87f30e9a555e2928afaa37b2b2413691bcaa971bf4aac8b2b2a96555aaacc3590d821d9aaabc7010e0e2ca459386511c15555626985caaaa32cb43e495512aa72cacaa5954eaaa31aa43558b270c9e19c4aa5c26d2a91550eaa38ab0a59b550caa88b2b2aa64b34596954b12c62c9a966c3d9259a1ef2aa9c6a923a21b0c59655518f92550caa7c3591c8e1b043b687670ce214343288741065a55361eb82baaa971aac8e85543aa865526558826f2a8f0fdc564554587d6) (q (ReplayFast.packedGroup 6 0x30440458b90801315a40d980090bae29bc53983f907f630ec0458bb88367176c543801307f62f0c04583f91889053e3e283592081022e13a83848013159c3e2858d0a46053c35480090c8e19ba004c523029e1abc358808b09d6227c45288e511ae1b3c36a862707f654a418a807d040e0824004408b811a022c03c81b90366189ca3f88d30bd6179c47386cf0daa0c54004c71511e221ec8dc881b00120b220a7c46909d6228c3b887af123a06e40a748a3837206cc3138e2d21f111a6451889f114a245c45f88d70f5e189c0d6877121f10e2659c8b010bb62cbc29185d7164a130c2c6846916310e163e2838525860e2292ac5290a463462908ce791b492b7e35c8adea40f4bcc33952018dea0b5c18151e98a4e1d32231c46309b5432613c931e93af1afc37889d700b649b20a1c14321913cbe37c826b1e5d471638c87dca3771534a7c51ad868e565a8cfc7172a45464637c83530ed945fe38e9254a2674e5c3395129881245b287ec7710abd43ee3c5878f1ab54326139931ea12b176c322508f810e14449b050498bca35da745cd7f1aae364a729c1fb1ca5399e1a9843e9aa731942528e669a8b1be429b4ab189864cc42db49ab898647a4749495f92de564406a48ff988e1aac62747eb8a2a184a273c6c115610e1623884730ada5302144c6fb0ce909a63be877f09ce0a2413488ff12be1e943f5877f07ee30c41f981471a8a0e124afc9ab1d1523fe134877d0efe1e943f5828909ce23fc5d889ab1aa523fe134877d0efe0a2427389ab22de257c273877d0efe0a243d287eb135645bc48990f111fe177c6be9049208a35fa824c77d0efe3f5c00987890ef60f441fe83e705a637d4a598471267d3a2e2fb854726ed354e8b7877f12bf151c74542698efe0a246a98c2525d6257c1348ba492bf051c1c283cd12bd354e3be877f0f4a1fac6a9828909ce1e2484789151226239c82483fd07ce480416285df05ae41146af8d610e0243ec687508f93561eca824c2890bbe139c87887890f9e1bf41fb8ba52a4641146af83d11ac126ae2c692e885131e943bf877d0fd641243bf82890b2640244d590c88513139c8b78913116e43c435b904900261e24804908f0a8e17dc74191790b0e1bf41fe84770d420a243bd877f002e0fa43aa86f30dce06641388ebf0cdd423e00b875504de45fa846d33507d141268248cd72012497a824c77f226240248d64d45879a338a4afc3f319ad23fea9182d70dfa0f9c1fe8bd0909b027c0e744e78efa1dfc3d284e70fd74be4a4d8ea92265139e27387a51aca1df48248915115e423c99e87a5209224544578d650b323514a21913c89cf1e946c18d650a8e1e2482489130f52327c4268c4506c61fac84688ff1146257c6d184671a3e1ac4292874d09ce1bf425e86c9134a367a4afc7a50f420092426c7a51aca16648248915115e42544af8cf70efe0e24134884c92bf1dfc4af50959b06047c0a393931a89423e2ef8d1f270e3512846c91720931e946b287a9193e1df4874858d0b264ba46a246138402184a821c6f505ae1bb281ac27302920e22809c7830ef60ec2804c6fb04da382a7f5c32f26c93f4e0da919088fb040c1c9847c8ebb0c8c3ae835e9f9b03a493a4fc9820e1cfc28986ec919b233438a4fad8ca219d27cec0fd0eb214349084f9788a60c927b9c1e126e53a1607f8e849edf14442e384d493f710a44fd45bd8b7a1f1a7b4c7db1dc31dec3734e8586464712731c7c50ed939562ed85749ca307f40ae4e2b81f6481a712c4f308961322707c1df061a2042704c50d0fb218bc3094e0588be43fa6fcc45b21fd09fe8f6933a8023004413f46a58652144c37186a509ae136401885c1208a0b726f9c5112b1937ae0ad83b29bcb1d6429b469381d61d247e642f785ee5342347c6930d1d37061ad876d01f20b0a632cc651cba12648514c65891a124c739484990923a12507c2470585065e2ec81968d371a6c9ae49bd8a8e384a4b7c60324f5226e02c814a82af055c08e463987da07e41f341938c72461201cc95d00721bc488481928e3703cca6244cb8c22495c06a41938a160e8c3094155a1fa0e1a01cc6f10eda226c37887650e2e49240c9803902aa125c24f876d137a132c3db8e4289971bc43b287172492064c26582010072055424f84971ca21db4821896f1c4a1a041c980130e3656dc9b18e090f7a507c21683db18c9132e37887650eda56dc38d9043002640d201cc4cb0de21d9438b9249032600e424f84971bc900e626586f10eca1c5c9248193007212646f544cb8de21d94adb871b2086004c4ae81ff099603520aac0130de21d943b687172492064cadb80390932055472a835b24b1055637887650e2e49240c9803909321db40aa83931c560a7472441558de21d9438b9249032600e424c8e4900261bc43b2871b20861db438b9249032656dc9b180390932383c0ee80e909ea0d6c14e911f1c5607ec6fc831700f6055423f82828073004c37887650e36410c3b695b726c639dc7e980e120fa283c88f925903fe07ec84a8f731f3a37041528feb0072467a6e0c76d07260a748094a8d821244a2507c6f12091132ea3084cb0c25280e24c848d1cc126f67d687c28327004c37887650e36410c3b695b7206a064c85b89bd1cd60394378876d03b207fc1008f6f211e41c414e945e937b) (ReplayFast.packedGroup 6 0x24c45ad91eb188d14ae06a8c3f0b2a46a210cd50f23221bf428e944c81ab30a406a8c510432314c1ee90ec843324dc06a8c5104321af42d487ba84331f2406a8c510a56086447f8c4e926f0354628852b0432313c3cf87a118a623fe0838c4724921c1c356847f0d8642fa14ec5dd1eb645b20d8c5a525d1035610c852b0bc626b44d8829d18a617fc3028603185230d43c78547126e23fc3d88915118216d40c680d51b7e0d4420783eb08860b3c8a940d58a56178c14e8c530bfe30d461485470f1e086449b88ff0f62245446085b5031a06c460d85db0f8e180c30289ad13624df404b82f501aa107c1f54937853a314c29585ff186a30a42a3878f0432178c55393a7031a16d44618917282a1ec20d8c52b053a314c2ff8c351852151c3c785e30b261ecc48a88af11824e4c2da81b1159a177449b87c70456381a14ec219282a0a725a8c5dd22a124de2a193930b6a1a0e08f914e853b0864627852b0bc637c43838c4728aa0ff437e89ad136238f414e8acd07f62d44159c3d725690a76115916d08860a741a5834506ae0acc34189369c7b0864627852b0bc637c43838c4728aa0ff43e48bf91e021ea4147837123ed23fe80488fe9c0f1bec55347cf8f9e45143a84e038d5a2b7e7528c4692bf1774ad449418e0e1e4c8ba452b8a56302a40fc5a9103d14ae4af89411836169456f852a92832b7c4af89410a5714ac31f4adf92be08c438f863f1282306a4afc5dd159a257c5fc823107ae11141a58fe6947b167c922495f8bba0fd456649418b1a086462785a918a230a43588e07270d236e78b8f088b4714347f5452b844a36fa10cc9ad1362168c10c894111b631442958dc51c963f943ac8643045e3faa46dc8db128316342d1821927c6311c60585a90b4a31446148c1b1c064e1a10cc94118a2009410c48db91b6168c31f8225043125062d185a9128208c41ed86430f861d8c22249418b4628f46df4219843236fa46dc5a30bb6175460d8c0b186a167c236827d116a24748bd8c4727c645bc629421992be236c2ed85dd1836167c10c48db9282168c2c688da928325044af8219959a0fec10c8b509283257c4a08c5292bf1bdc3e385a318164f8c62386af0f1a176c2ea8c1b186a167c236871304f925063e488258f5a0092391c263240d1c7e2ed8f5e84331be410c84e9183508661a786f90432314c38f93d3122a22bc605846d227a30a238fc9ad13621aa43b687670a6214bc35780d50e46311a10cc71f1836176c2d182190e73169431f42198432087c6df471f8e7211b460545a38b46314460586b9183611b438f86050e711c7e60586b9183611b42d18c510e3e30d42ff873998a654dc614471f93621c7c29789ad104a0d0c60586b9183611b439c85a318a21bdc2f1827d115a22d4878891d1282314c7418e3d27a5250635c8c1b0e3e302c236873904fa22d448e89b10a5e26b441283430a62168c62886f725de30a43b3878f1ea120964d889ad18161ae460d846d0e72168c62885e316a22094614878f1ef211fc4f08c46904b0fec0128acc8e73168ca528c508e3f1bdc4a085a318a2178c37e8fad12be163456f8fad12be16342d18c510dee178c4d689b10bfe181438f92ef186a30a46238547209e209439c89129f5b1bf42d18c510dee178c4d689b10bb617742ea86290c5a306c5668c0b186a150c61485931f5a1814977904f104a245445788c1227a573486d8fd10b693eb662885e315bf0944629495f985226c44d686f70c8a3eb435481f50dfa168c62885e30d72306c2c9844918a61f4c393895e8d731bdc27445a38dee178c4d689b118524bec31785a318364cc435c8adf0eca314c37e931d115a44fc2339294a63b1e5498e533198524bec2d18c1b0a8216342f18c4722ee22e4457938718154bee35f881e904b20946144d539aa642ca970cb5107f6005c56652c38df60d2c7b352b79b4a437c1f3528b8246158293ad2751b5a1c346d952758e021c1c6d44db99b6236e437f8db6a4bf1434945425d84720ba406e803f04b91a2e324870d0d15105e92f80d50c12105a92fc60724dd495e2ec819d28e5205e37c826d1c8e1d5440b8fc4a3b31b04ac051b98dda1b9c194873ea2eb47643a64fadab261db27b1c63b23093c9616d82569c5b1afc6d54db58d8642426d5c6f70ce13696195829299db130c9f386ce97874e540c04b93881e21ee43d943c945f08b45174b398de63eb2543c59b0b2a2e4a539d0130d3d29be2cb8dd694670fdc60e4a2f86ae1112472c2010fb223940e98519033a1852478c1dd041923962ec85dd0cc1228e3d286030e661f6a43dc441087e3e3c3ee481b87f60fd45ba477188be120a38ac6bf0dee3c522f5c7a50fbd179e28384d48ad313f49a6446983a601440e841d580ae014c0ea43bf80fe4ec20aac3d30bb605042b887850a9a153c0aa438985ae56e46ee8f62870b205ca6d83e685934bcc13a8288836704340d24009801206cc2d38d78836700240d985a71a5508261df9174840f117c24341b3836600242eb85db0b1a06e42d385231e4a36520dcc5a71b4906ce00485a71b6d002600485d71b1e349c2ed8d9f0ace16346b985230f1e17948a187f70d5e36d494a8daa80130e2400481b30986175c2b481b8801300241c441b987f230ec1fa89d319d9002600481b38ad228cc51783f907f6))) (q (ReplayFast.packedGroup 6 0x121c33c848309e2163423b81b9153235c454b8d9d1b6e151c2f287950b0e22e445e88bb118224c446a91df238e3d449918621063607940748529273906e689084830a2a387487f858d08ee26ac0dc912121fe120c28a89ab0a8e121c85e858d08ee17943f187f90b0e22ec46a8c81097d1f8e3c28795001215d423387e31a5526ae70e89ab1ac531b61f880d48d9b151c2f285871172230448490dd0d921b3481949279902344a29ec927085a14f252acd730f1617a43fb8c811add26aea488d791a2a39e4a1d41b9a42206e468e87950ff3151c8ea8e928fc7179429189aa8ed73eb43f1806d0906031c89085151c3a034c24390bd21fe169c2d2858d1aaa29546c089a51c3a35f43b587f91afd1dae6be8c6d0d6611243c1877f0d3e1dac86386cb20620b749f58f2f28ed31b63c1877f0d52413c34f4a55a242120c28a8e1d00da16342d285a721fe42f4063813f0fc6121c6aa8a552992362c06880d31c3a53242d2858d06e20de4636922b002e06947d083fd20ca249a636d16f1226247487888d9262634346369149196d362e70e80d31b1a35643ca8d8b1a36148ca1190c30d9640b416e837124564da26c5d0d10a46346a52ad1210906145470e80c1217a43fc52a8d8b1b1a3644294870121a1362e89084830a2a387406980c7217a43fc03690fb1b15289e3588529144d362e70e878324aa430c8688d8b0d9640b477ac2dd1bea51da6c5c7f71b15295670e87830f0a155c37386f50dde1f1492a85751e760f7c1f2937921263e6c77a81e514a935566ad8d951b061e3c64087f71b2532063c1877f1c8e1acc7f0869e8fc701b424180c7027e448428a8e1d090e42f487f85a70b4a16343c1877f08ee3f143f18fe71902355435486b10d3e3a2c827c76b052a391a6aacfe721f635543c2904f1d164a5435984732825413e7e8904d8b1a3c24513891b08ce1fcc2ba874d0e020022640c7830f0a1b9ca6487c51d1615d41b884671fa23204820c6b1144d3f9e73c8d949fa314a42928d169f8b01b424180c7027e42f489087831f8a0f7c3774fc587fa01b489084870906145470e85a70b4a16343c187851f5a35547e284730aea1f140048e79252a19bc74586a91bfd3f1606394769f5b120c28a8487217a4f8209fc12f027e00ca7d0c95322950c660ed83188b4703f42d1468b8f261a2a72cc5911cb100262ef80089ebf1b147b24e09840238227adc6f720813d463ca90548d3b1acc34e4a03892e280a78cc07d2af5389e37b954e98cb1bc47134c53805a319243acc5310e92eee0678bba9077079441d4f1789f6512a712c4df1c493c0607f925e8e3718ac38d475d81fe1d7277fc3d32b7921463ec88509da70f04ac54e53835254c271ec6f12a4917ee3d685fa9c3b175c96b4e078de649b2701c0792a95375e07992a09aa7107ca854c8f8b4a4b6a632c01b27ed314ea0d92ec977710545dd45fb8f1617ea628c6092099313e37d8fc4988f14247b149298dce1bb428b8928941f283c1604c3f81de4a8252ad3f51baa295261ac0ef1e311a4e2e38e528633036cae1425d83c6558a008c82b10a60044947408f85ca023a010c0210d263b4a010c23900420c6424c8e45092e420c12e82b520751a4e11c8021091a418c02a885310d20c6424c8c351c8a40ec0768692986b126424b8e45056a420a614c26d29a1306e06e9180981707e49a34bf986521b8c95e4be583da1f2c9cf4adf95be319424e8495091e396a56fcadf17ca12a42508e6497cb42642578e5695bf354c84d49b1a87241aa103c77b0f06081a06ac0d51836313a295c4311c39086637e943281ab1d0c2958c51282a30a42958c5101aa30fc10c8bf90b2e1e3c3d7891b123a1fcc46c8c0b0a4e189c21887528a57086406a92e11b7e26c42958be4936326c46238c1b189e1ab406a8c3f0a52314c3c987071f42451a295c9b1188e306c62786ad0a56035461f8adf186a302c77f846d0bc609f472588b30dfa1fcc8f44c1b843236fc06a92e1187e1be4a0b8c0b250a30d460d94011dfd2f9660d8b5b8df64a1256fc0d5043236fc9708acd8bb24cb24d8c0d520124b8247fc5ef2845236e37c928491af1b14661452b91fe30a210cc0d5187e30a410c85970a56314210cc219189e235c62988db18a2035461f8c290bde1e543fb48db91ae314c6148219189e035461f85ef1816149c31088d121e22d6c56f452b9852235c62980d5187e17bc10c852b189d235e60588d711b631443cf85e32879235e10c8c4f11b6314470180d5187e086462785271362188446b87f311b631443cf91e90dfa462a4d8c8db18a21e7c2c6915a8b8b1e143be943d0b8a44d243dc3c110f5236e46d8c290f1e035461f85970432313c605852713621ebc48e88d90c42178c20787e093630864a0a48db98521e3c06a8c3f0b2e086462786fd282a14a446d49ad8f3e44ba49bd1d31bad086606a92e10432399ca9d8c290df230fc4d689b1159a178c2f78c5328da1f8447c81ef25de55cc077893723212b3606a92e10432399ca9d8205185223fc61f862311aa245c6eb8acc843330a447f80d525c230fc1fe8409081e2f94629879d0bde471c10c89310d522364493862318a208141ed9424959b0f6c6284937855a323a41ec7a112c60a5ca0841ada3be06b441e48ff81aa165461f452b81aa30fc29483db0a56) (q (ReplayFast.packedGroup 6 0x262e1ab91fe8dc3262c0d283790dc14f1620783d722d94ec611893568bd717fc2f5531d8bba4c729cfc0f10141430600b84cc8027004c8604935802624d26f1c0131bc54e760099502a133004c84c5085802642125c9c01317254156009905484c3004c130413f802604fa494c01312513a360098e8c8b47004c2d14c0b8026302a14ec0130539105e00984169f83004c7e0415580260552045c0130115481e00992068593004c16444e78026139a847c013211d45fe009917ea34f004c8d3427f802609fa9cbc0132a713a160098e849fd7004c7f55225802648929bec0132b754bce00992f28997004c26551ff802647fa4f0c01313c14dde0099578a6e7004caa948678026219a1a8c01306a14da6009950ca37b004c8de40478026011a977c01325dd3e3e0098f8ea6cb004caa25363802652ca110c013044104c6009813098ef004c63b4ebf80263afa92ec01324b935460098d5086df004c1b753618026531a9aac01328ed4d36009947ca68f004c9eb51f1802647c299ec013268d4cee0099354991f004c647434380260d0a951c013254508a60098228a4b3004c92c525b8026496a901c01324050d260098348a23f004c88f4033802600ca870c01321c14cc60ce8e3a8dbb0dac1e986dca657485495949378bca24da98ec013292d4c262ff87092952173a71ec7190bfe4a2c36f920d0efa38f41f18708a60b0da43b8487b8026104c43d4f5f8df23d7a7b4c0130de21c643b2921d123e3da4373925b0ef64712976c34f24394bae00987a727e6496c3ed526f8efa53742e1926e9e8b1e947a252d985ae4b6482152e181464f140298b389ed73daca4d52db8f0a526a96bc013210a555401946df8baa17fc3c0877b0b961b7c94552158026485294ec0130bfe4e6c82a928aa51f1ca4a91528b8bfe1f6a0a1c143127149b634986e6a4c7107c39887dca4bf025c7d05255a30a1da290ec6f12a4d17aea1e877d081e17ac3f088f928da175435285caa41f1c649bd51d387ae10f2482c90523d1471e2ff863e8e47004c3914db9833236e249cc01312724be416990849e131ca49f04e7b9e121ac473d4e178c92385a1c1c2750df60e0a8d4c23108811a9e0c686a6a317442c2225181844611128bdc5e312bd45e648c91e90bc64caa8a1c597228545d60a392eb0f0a55d2109c14725d61e142b8420f8dea1ba2053c213014e083a8aec5d52611456e2eb9304a2b316b426a51538dfe03528a8c36b2751453e28e8772a297176c31e50a98dfe1d32735c0592151046e2a5811a97872adc1fc8b529727103c4a98b92945f181c23c4a0387ae28ba29dc53b1cee546c85b43cf879e457229dc53b140639aa381d3351785148638185210e99451e3bd8672a28b177c2bb512f9baa063a58dcb1b161e17dc5974de38106378a41dc1ab10753c9e9318f27186143f63129082a1f73b540da8fbca18713e428284ff218518062488600a1db42ac85d848d2195436e2d58184a18f528c66f859119a13ec60758fb09d3301e403f8e988b87170c28894dc9f6303a47d84d2b8e0234aa036c78f00d943068708574a17f151c66350998f0e42162a98551006540ee84287492075424e2f18918a0cb044432d4e138c921bfc70950558fbe18fc2d1863ca09f1b0ca0f504d915e43f2819c78d22b140c68218513256540b6266826d1fc301ac9008b3901e24a827d5d2b3152e410a3b5cfab07e21daa7efc5310ed13f1672990c11b350b5637a865f05aa1ba27d6c62f0a653e8616b920e9f37144ca8e411d8346154c08e4935810a24d279dc57b04b9248605e89209e4f3c9c6224ef5881e0f9a75dc2551c39372ea678a878b3e2a1a6dcc12b039d36de84595352001367e1fc8aac9b3700dc07080709b1701f41848814804342147ef907920da00847fe4a87950e2e5a6bec7c5293135de93a8db89ae701f403c8eba9adf0b5c9664d658b2244fc44784b49abf09b41444d558c924e92693c5950a8e179490e47d18f2617a43e84d1381ba468a687c729253932363549580990344043734a978a26135252ac26d069e2444513cf5b1bae0c124d5c02f003e052a130c26104d600ca435c0e7067221ac1084927a276226a45ecccb0e1a333245cc65110bb1b0cac047e3862e0c4c7f6476b87f22b8a366d0df05260cb496644bf84da372a227c6c104da24421bbc62722c64a2a1b0c1151ca100261bb80088373151c2fb85868013448485e89a5001101b63c8878b191900263b585a50b4e01b424180c7027e3eb40dc80090f1e1634227851501a642f43c1836108ee12fc77a86cc897f1dac2d285a700da120c063813f1f5a06e4004878f0b1a113c24390bd21fe0d8423b87e30f0a11dc6408d1f097e368a3f1c5470f1e17dc2c388b9117a230448489311d061b2486d40098b1a113c24390bd21fe1e1423b80091aca1e2c6408d0f1ac212fe35885252099002624180c70f0a01b425f87910f16323400494c708e615d225fc4830a2a121c85e90ff224216343c28477097e17a4004857508ce289c6408d76897f1fdc9f78926889f121c85e90ff089e29546af444f890e19e485e90ff06c211dc3c78547089e367c2fb8587117a24747848c811b35113e2a3878f0bca161c45c88bd11762304484891d1262235486e844f0f5e188425f93131a4d12fe8bc8f5106361d14291885c8373) (ReplayFast.packedGroup 6 0x1e9c0b58371250105ae39a83a904a619641d28271083a0f1c3d382fd0d521f7c98e83b50bfe492421d828b02d6404c869846526c1196682a87a705fa1aa41c3896f084b44446dd43a584a6370439a83a488474ff492587da876b1e9c98e87dd05160c8c16043a98e6a094c3d685ab07520ed4136865922510ed639a82530f5a16ac1d483a58f4e0e941da83c705fa1aa4a0a82bf00e64bca1dac7a70516107498e43ab82b21074a7743a5878e1e9c17e86a92b0219cc43d83a5057e0aec03a835f0646108c3ee43a58f4e0a2c98e83ab074a47b434f43a9878e1e9c17e86a90dee44cc6e0827107524bcc0ac941529de0a5414c93290b4606221d4cdc10dee44cc39286a925320f1c3d382fd285240741da827f075237ac21294bd0fbd0ed61ba83b4a03b370413886f722661c943549299078e1e9c17e9099075250ac6f5c72505fa1aa49778fc120390ea614a829907524ca48c281889b831bdc8998725070e0f1c3d382fd0d5236ac6e087831b7610946f5473584a650cc39a900925564af480b52ab84a61aa43d391fd851e46ec6f651cda59a491c39784d4a377193ca08845322cd44ce17e86a90eca4bac3b351119f8214c4994469f878e11d4a8b804f03020afc161828b22211966357949c870f108c39393f284a71a7c12983870d520ef432c91298d6252ba6a7c26f226535061fb91fc8d3f1ac434f4d3786f60fdc5e1469f8d5e0e1c34f825307f22cc41fb83f1178e33e437d826d1db60664a2f4a95a39a2f1a2bac2fd0d5219cc33b87810ca619543e2813f0ae91a7e12986a90cb3193c8dd865929f10a46a528b4f23c60fec1e091291595094e35886a904a61d54137838705222a54a5742538d620e1c14894b305220e1c35487a9051e50cca088517260a094c3588c1c84a750cc1c395010d521ea414794110a2e0bf47ec8dbb0646559c358838728661aa43d4828f2822145c32794f908a614dc804801f013e4c1489082910f5a303434f859f0b56094a148c6b1052134c61fb8b9c85231aa414886512b020e1c54a83f70d5e2f1a54ac6a91c0e19443d4828f2822114ca7c429186f60e1c14883f707e20fe454a947d1a62333c5838409069654fa54ac3870d5e2f1c67c83c7152934c61c3829106f61aa4a3e86fb04da19dc23386af28e636ba682c6472555262684285ca85230e1c17e86a90f520a3ca1994112a023f6428b8dbb2ace0c8c148869fa8661aa43d4828f2822145c32782fd078e505415d83af13123d1c0b6816508a619bc29b9438852350cc19186a90dfa0e1c87582911a82353c9fb8d3085230a3c1e383af131205b40b282911a6e3374679869f1a0952ce1de94af8d5e3122a54c371266552965a783fb002e2b2aa4ec3f707f2005c5594b53a8fa2d4c00b949987f62b3aa4bcc0d01aa130c61b547d87ee005c5e1547786e209fa7a3c27104c600ca3f6c2fd0d52382c94c827100650da61b481410fd91dde8708f4687031ecc48a88af10de1ddc1c0547584624eac220863f24b61912899c2fd0d5219cc89986530caa04d2a39d5371ad1479605f91e487430e841d481869e8f04fc30c43878f5a009437b86a914aa0e1a5b9c02509990e1e37b87ad004a0e1c26682fd0d520f041ac937b1e8e4314994421d843a06021ddcb7307f62ba21dac159076a0a647948186870f1aa494c82fd07760da413791070ce20e1c32981352a2d4ebe37b86a91f9f0d64501821497a34a9c12a43019f9e0c0221ac3fd086a4ebc5e8545f85fa1aa433b867108e64bcaa28d42505fa1aa4733d50f2322168c733544d86b24ca2a25c0c101a208d282ac7a7084a4152766d5690e6e3b32a15c4250c121f7a545c3f123c529de28587648b1329dc2c48a8b023e0534a155443a10a174aa1dc3f1184d2dde1fd8b76a5e310247a350c58b46111284ac15f075d18ae2d2823121290ee605e90c48763152c3c3416b876205ac1dc41498f8a18ac3b24135829204d274fc4532179398e6dd94f725e115562aa85311cc63a7aa1cc7c50c892f2e3c585e9179550d63e28766a84708046dd51cd87f62cc2644cc8929393a0e1fc8b308d474f6428c87608d3f15042f785970f521a7c3c19013076a0ff40a685888d3f1e2c3d486a30d3e11dc37e8587239a3a0aa0dc3f1185504d609a8032a53b0f0c118841094e7175494e441188121102148c411052210f43d48321064629caa0ac37529ad504e28c9224a80304cc0194fe988120f047f453f78bde165c12853f587ee285a81dd03b20f146061eb9180a7df0f5c14e53eb87ae4eaa8a8c3d7191d050e0ce836b22a2050c1008a228e2f1c5c98a51d38462474a8bdc4d30dcd0a761159399053a257a396d17b28a91cae395872d1b7549b61b881fb07d1483620787a727b24fac3b051c58e321bc48e2920d0efe1dec93683e8a7d7563c99749378b2e24da0aac5a502a94f9e38c8764a7c71e7c1ec8b92a7c3103c159531daad61f7219fc33f069a36ea8fcc19506a144661138217223224d40ce83eaa0ab18143ef4d01a8ea36ec11491f9263928be09d85df044a16940eb864529a245124acc5df033a3404517930112b1392e3cf90551c9546ee3c091baa7af0f647464c65881e254c221943518ca085c3eb92ef0fb931962078953088650d410b92ef27ae2d843f0877b0a163194ad753d7881e5144a1e51ff92a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x130c87c86a720e9093e32785df02763f6c2a58c5322b60ec423980090066093c78e46c98bbe04d496981478f221ebc48e88d912361fcc48a88a1034e051c4f68cb513d632fc290c5210a521fdc3a687530c4e17c46e041478bbe04ec3c894c30a4608140eb808909de13ac23384c3267e051c8ad8bf30a7e33a48c986c91cf5370638291969b73370462e4ad987ea2b625ecc3f51f85221e8708785110e0b4c13d8f3707cd2b561f88c16828b051409992f2954b2a9456a4abd957a38dc5ec4b599b722d645ec4ded8e02473c6ff9069208e1d325c3c529170d37ae29284ee90b314a4854424184822162648cc9118f10e462a08791072104c69de86fb0ce21e0c0984dc187ea2b5a6dcc3f129010c7e18f82928d1b0fd41f98aaa87231924011847f0d1a0e442c548239996306c6674131904604c242cc2e310b1369e3608910954b0fd41f98aa4957b0fc41fa8abc9b0b19248254d7d87f22b9a443d0e105a6501a065c6fb04da177c14488870196194c0a294009aa72fc45fb8c1b17f5353e9e582c905121e0c81a4d478b4a4fba0abc37902ad252e20d926c92734ed449c41b98f2a06e2047c0d9011d1a7e3bf869e828f252c0a3419f9296067a4f0c5d926351a7634e89e098a700bc62943a780f63a621b0c3a706c111f6031847c857b1b0415e4d41a9fa46f2546c95326c90efe03283be83cb07945464d37819e354a2fcc1e70bf120f635a883c9a6b039c7074d2183c23f32644c95326f9321637a95b4802b01fc00a406992a601a2045d3bd01150b269de82c890cf254c4334c1b8f32385a5acc3f716b12f968339071091a41f2575c6b71bd92b5656a83fb16b1206e40d8aea978f2dc41fd8ae695cb2dbc1fd8ae496f30fcc1fa8aa895df2f1c5bc83fb15dd2f1e1f983f515692f0e198914e975718e490f469f8f0a1a7c38447338e664e722b2c78723da1594a8b4b7f80f2306a5bbc5991a692bd6210841f26752a5685f8cc49517088c6dc4a03881e4c72311ca8b25fe478a13cc5d9283a4c6c10280990c46178c49c4213844653c4501809e828f051c8ba957504f2084a4dcc1891372394252ac7a514e51fe62f287f894672f8c2ce8bdc945f0d2c9f54a279882167460e49d39e220fe47d749b98316042c0c449b387f22c624b7d41b19b923d62d78fc48dc3026479742738342510a09ec273027a4c7a2bac78d0ae915c62b886e090f721ec55983f315d921ee1fa8b76823b0de408e47ed86b20cae16182c1048e0cac21f473584021102390cc9f0b3a31fa2b8c3f50ae11b8657a83fb16fd15c61f98aba87a714145f243a9a86a10fc862876c87070fe4808413987ee2a9209ac3a90d5204d41e98382826b04d42b886b10d5e0ea45e386e104de0fcc09c8cf88dc31ac42b886af026a2a5232cc3a326d115d63c78791190915c62b883a90dee09bc9e5945e8ae31aa41d4826f0dee441ca79805921910ea61d481350ae244a421986a90cb21abc82845718d5e1ac41d4813502d61aa42b88ca31b4e1e442ba8d210e421b8437d826d29ea19dca2f846718a6361426187b307e2245467c88a126a63a9a390c5991ad11b8635886af026a43d22bac1350d5e1ac4741857187521b8446d8570860b1bec182430186020bfa1d4c575026a1aa435886af075231246a386fb04da56042cf86770c8e119c0b58ca306c61e446a393a50a8235a225fc6f9069e12fc1368a26875315d437c86a90dc20d3c136830587520c12381d4cd04291b862ba86a90cb31be452a45758d5e04d42ba91290dee3c8456586af07f62d3a2bac6af0d6204d487a85718ae253fc35781351a8115c609a86af06db5274a52421384ce43820cfc5df028e3f6c10985710a9e03320a7c3d70cb104d6804836d029e15d4358819f026a23d234fc5ff0d3d15d63548575036253d42a787ec826b053c1b68a2f02691ae6a3d8b668aeb169409d8575228904d60cf814f026a0dd234fc3e10fbd198e3d2840f274e17aca1e87dd079b07ec370436da012067c1e6814f026a067c3588b52826b0bf46a789d3226211c41b681348cb3177c09d822303ae1c0c0e8419fa012067a2c1c5831372395c2518e64884b5354721849f20d50eae17e86a90849067e0cf86b9029d067e723826f05fa27843d693af16e5055e0cf8156829f40241d5814f0d6219643b790e68cb30eac0a786b114662e721d5c3ab04de1964354814f07561ac42cf8ded08ce4c7c08f8561191245f232cc659029e0f36358801711e904e61e681388cb31dbc1d54575844a35f4a68929a876b178c28e905887570eac0a786b11dba053c1d586b113650eae1d5814f0d62064c9e280168757053c35883b518ae303423683aa876b0fdc1da846d17190ef613e8c36876b0fdc5ea953717550eaea9b8c2a86eb1ac40c9cbc31a6e52620a7d0092b96053c3d682fd13c22dca0a7c6f70f8e4dec0a7872103264d22129c22b002d05e60ba8179088105ae1de816b04a61e9c17e83ab04da09c413190e106ea11c499f887b09990dd613887a71e8e4d841ba43ab82d6094c3d382fd0aea11cc23893610756198c3c390e1050e10748fb43ab82d6094c1e386a90ce20eaca2f437582b20ed20b5c2530f4e0bf4354816b0ca21bcc3aa8e07253251dc1ba8787022e0ed620e94fa82d70ef40b543a9813253ca1d2c0c106bd05ae12983a504e2) (ReplayFast.packedGroup 6 0x11b4096c47f1ac9022e2a5819f08aa1742011c08b00465414066c08b004631bc0668641195a04d464381b118f2164c9e98915115e4e1a066c023011631bc011808b025a32a464c8c67190e149c09a878f0b2e0332096c08b0046321c3c781351932165c3d78915115e324446d801681971c041c89068811709e404580cb004604d45528db9025a2b643c785b2825b519c096815518bd09e63df808b8116008c55e82c916b1032e04580230362032a096cc5d0b26317a045c08b00461eb450581350f6a09e4011812d18c60fd43df8adc825b245445782790116008c1b78aa5025a36e21b7c7bf04f3022c011827906de28cc2ce83f118b909e6011836f04f22af21b7cc6307e22f8a13cc13500461ed448e88d9122a230445790c10116069c290852b07e226545ed8bdd04f20dbc5f0452b8f6a247446c89c518b6317413c948718c11486860811f0a420fc45ee9393159a2f82290cc5d27262b34630408b8046022c065caa501962af2045c023026a069c2ef813b002e320c969808b0f6a148448d891d1382270c6318c5b18be31a43f988d90a5514861f8852117be2f8c5ed8be712b2149c8a18be08a4301b41f88bdf17c62fac2cb85ef0a79008e290802315de1efc2908023154d148636e85208bdb17548e345b38b26055638981548a43008c6df8eff0a42008c63645718a4e47a4ae789190ea654a418781e1232d14860118cdb0a420b2467845218046148467e8a07140a069c3c881350b2e1ebc48d891d0fe6236465e852bab9e149c48c91e903c21d4c2f6830f232d148637c802319b64c343c88023026a33c42cb87af122a22bc46d8ccd227a119c22744e797e60fe457443bb858a0cc47b343b5999e32fc51e8ce887230ed43a6436f8a864e4c13e9493098616cc022810503ce44bc09341ad996609f465b40cb8282022a011c36f019606b401181350d1a1e443d88915115e0fcc1fa8b79270e2ab2065c7bf0195055613a815522790dbe36e80ca835b457c065c1ad0196008c12b836f04cf167c133436f83620fd42cc8ac484af16849c540cb81961e4401181350f6224544578257035a0dbc3b583f5270e2b121b7c3f51585095e0658791026a1ec448a88af035a095ca359161270e417a12bc257059317749964257a1820b240658023026a06b4804879107221ec448a88af04ae4e1c1b74257984a300c12b8c2a8723305c600825718390b2686084bf01960b24860436f8f221ec448988b71236238c6008c0307223022164c26d04df1bdc36086e129e5032e06581b10bb6051e99684cc819706b4011826f0f2204d4065814684af149c06640cb8276177c7ed90c10df653b4065847318ee4d5432a826505a64d6c17f82a104ad09be37b81ad004604d421983f50f221ec448a88c115922b1456094471e0a2b1a133c599182506b61f88022828f37f45ec8529019b14ac3b940239712008c0a384cc8047051c011813520121e443d8891b11c6354c6be83f915e2306c5764023804603341334155ab9a119c08f81ad0511033613780cd1b4e006401584748047099c011931902a9099e0a384bf099904f6a388a94819b139c13787831bbd008e86c8023028e1e4409a87af122a246c489891d115e230447188b7019a0dbc5e3813515ca206cae6931906d639641c8811f0ae221ec98f90c90f4a193c1339139213206348ef83ba825b09d409e931f023e04b4710846705910dbe36e8022835b1e0c98b40cd8282022c4608bc70116206c98c836b263e44e40c691df0776175c0d18fdb0199022e04593bd04ea353c98b8fdb08e60dba011c147026a008c3c890d90f5e246c47181ad157e354c1fd9009168506b63c890d90f5e244c4388363073a43643d7891d11b2246c3f983f91bc22b9c4a6852115e1008e09a90d9035a1e443d78913116e246c4718915115e008c5f88bef227e0e44233929517ed008e3c883630dee1ebc48a83f90046374c57386b30be106b609a879121b21ebc3538bf517e22afc48e88d9122a23040d692c117e51a9e09a879121b21ebc48e88d921b20fe46f08ae715c604d429193132286178c75d8ae88047374c4e983f91f96008a2f8c8af0a8244f46828908828f051c3c881350f6224540d886a7294617c43df85dd044a07440eb92d30362528c457937f0d925074a38855d08da2fa2364c08911421bec04c826d0d92337465a846d1bd51b26457913d1dfa066497945f18f221ec448a88af023e57342f846a783621e443d8891b11c6177466292d310461efc127d00922c106c69bf85dd044a06c409d85a503ae07448a2933508e6060c8709395056e4d6a0a3c147194e1e4409a87af122a22bc1278cc919ae4e1c65c424f8f7e1e440a38ca7026a1ebc48a88af12361fcc48e88d9049e1a9c08f90c10d9232d4a619487040a56c2364c7910f5e244c45b891b11c6245445793870722402465d46a7951e17c6a5b8e22849f331465989ef13e2069c29194c32626450c2f885ed198e17649698ccf23d237043a94147a1b2051a0cfc54b297211e20a3c5df02761e4409a94ed0f5e244c438824f25d245140cf92d308e64304870814704ca2fd41b18886849f177c3c886c919ae4b4c65c824f19e639ec3808cf6849f04d43d7891b11c6177c9698cf3183633bc134813b1fb6245446094ed197214cc2928e7b0dfa093c67184db0a8e)) (q (ReplayFast.packedGroup 6 0x1a24802948f127d2ab648990f112361fcc8ee83fb07f225b44b58aac8cc72e240c9866317122d5a331cdb90f6a059c5c48db9123624743f988d90cc61e948bc8a7daa8628161fd83f91699198e48d87f302ce07c45c48db90cc628141fb949d276e1bfc55a4a0581aa2b2442c8aca8cc707c46428b891b7210a41fd83f90cc61e345a7466392361fcc48a88e71a3e28120b3cb89032607c46428429171236e433181671c162bac2338f4f00da245448d8913114222443f990f10da62d5c73d852509de41043a984bb05d600d4032830f14fa0fe48ee8aad9bda03520b3c663190a07c42148b891b72520c48d87f311c62454473816716ae2ab45024663990a07c433181f1190a2e246dc85750f5e245448d88e711c61fcc6848b57155b347c6be83f7155a2acc60d8ab49afb0354aa88aca9a3f0fec1fc80d52aa22d3a684c575085228145abcafb253e2b0257dc3fb1c2128163d7891b0fe6224448a88a11cf6149425d875309de00d418782eb14fa0fe406a90a9169d1eae29487aa90470fe458047ab8a4a347a15bc3f916ad07c659c87550d6e490c6428b890f5a208c3d582b715f6522c493913b0b560f5c0f882b5009e4a0450283df087d2f763a68fd10a524edc13e8d0895f71bcc32895b708e211cc9aa8bdc856f1d5441192430de62ce46428b8915f64ae42c686b70de6194455f8d7d01a2249c89d815d04620ada57dc6f32572490c379865110462ce46be87550d6e1eb43d5913b02a22afc06989c307be03440ae87852b6632143e38b89124e32449708afb088218dc3168e7095f70f5c6424823990a1eb457d882327621892411cc8515f62ce423887550de6208c4d2944717b3103c5ec482387ae163410d8e0f104535f637984e895f7321457d8d7d0bd6385c379865116721d5435b8c910f5a16ac921853329161b3464283d70041385e642821b1bc135f67008afa8437086c6be4e0f856a103c21e4d7d845a35f2700c6f3288d2bee64286f316722bec89d87c70bc23784840862d034a51b26f0c40f0de61944a3482cd08852bee59c86f3190a13a423887550d6e15d49218b891b721ebc48d87f3081e2f644d286fd15f6064c67b874c95f715d41fc819307f639ec5a24af995f22bdc86e8afa95fb148c57e426787e2099a435c30d085e21aa65ec055013a316c65e4c8580462ce46f08c8500aa48026fec6f32571371e0fd8dba83e3062c0c381f102b92f763c383b117ba2afc16d80d3138523de47b91e9097a371a6f0cb890999371e37e89a48ed30284a6687689b83167c13e4db98d521d5409a4adf8e261d6456f4da388da3de26bed5b71ac935e6286850b0fc135b63498dc699d7330467f84c319d53596398872f1b75358637f84c31d651da69cf87370ed1355e2ea85ff195605f431e4d538d52381c09a4905920a573a096c529025905460a886749a9f4a0c3f04d2b85320eba682cd3308fe352267ed10d0b2d1196232803299ef14a4aab4cf1a39a115492345e78bce1d92304c609032d133e267872f0dcd05468f6815097b31354aae8bd899670d6c6594cc7a2fe1ba2232d08508c932fe14a829b0ecd32f64ca8085242a45ec0194cbb855a0a9490e4cb3a99a3f7a656c27d1709329e06782dd0c712eae95e8baa9923276430786e6990f034c1494c838a12556263ccd2b1a4931b69ae95690ec931a62d38bda97df0a9c5f74c678d6e1d522e6d3b5210a1732630c19d0bb2154426985d098bf034c7a54c5da05e368a62dc0bf01821cfa60bd39502f6075a5fbc32306bd180630092df17ee429c24a909e8c0343b430090a3092e426a5fbc4a1091e42da232c4d308c90c7e161831f057d2fbe157807504292fa62ea8fa897bf17342e987c51f3e42bc26b4bdd8f023c0c8704b43968652fa1d2c0d307492f6e36287c28a5714ac70040bd819e02f41af4bd98e5e1f825e3d465049a0b025bccd7721112d0e39586a095df10fc14a83ae95db425421e46d78dae1732574ce7924223f9c2f28d7895cb059c3d84add9eba415c1c98ffa95b31914aad863e9587142c29b4abda51a14ca28fc51f245a256655e89590966129c2568e5a9493194437989288e2753645248f390e252afe9fc91b8957b256455e84a9094239da55ece61095e429a4acc959157a128c2528e7c957b39cc25590ca8dbb1b744f54887910e5092552d121152b4d744d249c5938a386a52fc5b31fa214a48ce452194be1482547c6f51c1928ce519867f0d0241ca519cff70cfa400a502cb391d7e491a4f5d06d28c639124e2cff709323fea4e1cfc90dd126e6890869513490c4672f83111cd126c64ca910f1f92197489149958dd21bac043921492b342ac85184b11cb9221e9358e668a5714ac7dc42e79faa3ab41738fec90f70abc84148239372110240dc2ef1e251efe32486ff23e9160e07082108a77160c29d471394924d12353c29722cd0e461c886a70962128c71f46a79c9212948334425884a1a9a2cbc9b10b2e502c72146dd8dba390c24a8e408dbb1274a2b46c98a662b7a353ce4920fa126483845f18e021bfc6b645b38b6617c2290c52120c51a362ea93088c83148c69445f19ac2368c2fb8e8a8b67355c8248e8a8b2f43342468e3e8a7b06ac7c6452b894a3ed2290ce45092641b21c8d07d1c8612ac83041558a4a05521b7c6ad0a4a09e62368d6482ab) (q (ReplayFast.packedGroup 6 0x2e24045806903620e841d68db905f20cc41e184290812475c3c487af12361fcc0c98aad19ee1d4a1d6c71f0c5603fc2859564874306c41a5828a85ff104c3d3876106460d64ab542f986b206c2145c1b100d2022c20495c5265e519412680311d96522c14582b507823d0c8eb84110a9205a411886c8857305dc60b428b803a00b4a45920683633e9c045418787864eaa034c6f31c16022c3288187167211c423995b726c201a42c681b11aa20a1e1438f24836306c40458651030e2ce423884732b6e4d8403482ff07860be45c486f324862afc06092a11c1a198a034cc670516022c3288187167211c4adb847326c206c43aa86f324860f0417c8abf0572034c15089c308120b6c0348f4285f3104c3d3876127b247341d9912d03fe24d215cc28b030e0ae403586f32486194459c8abf01a6270cadb82db15950ae60458651167236e492181b10de60a2c55f80c108ce2e249508e0d0bf61ebc48d87f3122a230476d818d05f212f44d286fd057231743d5874c85f317ec3d78915118222840c9817315f62be215cc5fb0f5e246c3f984490b661d3473d8a5e851738040c3c1b10f5a189404583c1255a1bcc59c86511c16490c0d884672b6e1d540458b891b72249c145818729d20d5c15a82a105721e9c20b42b986961bcc32894e9078256dc21487ad08123d0c2d585fb031638ac3d784d11236244c4d287f321e21bf415c868905f23d4458a93b715ed0ae63d7819307060fe42b0428b8bc24b8a0c3cb392276522c3798e0b2486022c0c38a8f1da632f20c3c08b07821d540c382a308123d0c0b2843c830f1eb40d8808b0de62ce43288e0b0b562e2449383c108ce56dc6dc82b90516062c0c383a1045a0eb420b87870bf614fc3d78915115e15741c142ff88124cbc16d8c8885f32cd459e8b191602149423f904083631bcc27486f31672022c1e0913b0f8e3b6c208821f29ed059ea348b930386217a045c16701162d6c17c8167002e059c0d8808a85f3059c04580cd8de64a12045c1670d061c8404580cd0df6115a045c2f90d721eb4505808a816f0b14819408b85f21a0c35c886302ce0334390808b15561bec21481a71b721ed448a891b1226247447387f321e223644ed89e70a8a41a46ff870106620c340f683550e9a0bfc20280eb09ee0b1443b9303016e271c26189d093cf327c63a89e913ce15c24edc9db13be31bc2b88c98955731ec6548c71193632c4a2c8c9290c71ae40b38683019a1eb4390835318ca0092390c68302ce005c35cc1670bba4cb40b38683019a4f143418bb502ce033411582f9171236e435c872107ee0354a728bea8e432d94a728b6a8d07059c6ee82f917122d6459c86830e42059c5c482f908ce2f643d692430d721bcc6dc840f0f8e282c3da8915123622bc3f98de117ba070c37e88628e432e2417c8b3908ce2f6434187ad24861ae46dc872123a2282c5a547218e42327c63a88f70f690be60b382f91556033437d87c70df638341a581cd25a1115e3e3834b1c1a0734a0c408b8df6176470f819d11f60a24735808b08ea115c6a04aab82ce377417cc2f902ce005c0b395b716722d3c3418cf1155611cc23882db18ed2aae59c86831b721e443d68ac105f2490c3d88915115e119c5c48aab07e244745bd8cf511ee06b2555ca1715552d3e56086f305f2059c3d680250d064a146dc87910f5a1ec459c846717123d4c5a54ac1ab6e1bcc0b38ac10f8e37842078227042e070c6b2886295831a0c6dc87910f5a2e240b38ac105f21ec459c84670ca256dc3798e0b157e034c4e182db15962d2c9fa8a86969724544578aab16ae0fdc5a78b4a96af0fdc5c04aab922a22bca708aab11ee0ef2565c5df08e611c46a880330ad62b260cc91408d07059c379941685f32b24341858d02ce2f6406682f912be18145a8850b0456103c8ff941885f3059c341858d17b203344af8b510a160be4a4f426784ce528a341c68315931bec5e6468397b2059c066822b26ae059c0d8816717b203341158bb51b721e443d78915118222bc2ee8b8905f22d5c56483f70456177456594e517722e443418ba095972ecc5c5924517352b2606a8acb159253943418c1096af2d5c1fb8c37181a307434180d485f3059c5ec80cd05f24c325ecc6f3179b4c340b34bcb8de64c325dad4ff02cd2e762948bca97032efc5c68bb50a462f2c5ea4b57979a2e345ce868317690be600b822b0bba06749c6846905f248248db952116a12d3e47b8cad17012d2ea698b96877b0ef460e4acb983a53946104683a9261a0c9c94ac9986e539461d48f792361fcc48a88a111ed2b063288b390de60094a0b87190dce3efc5ec4561923a236448a88af114215840db81bb1bd63d046034ab596960fec563413987f204e2559c8a30e521e94687928b27f12aae600827d180929f638c92cc857b103c8e241f1846645fa0b3cc8502ce1bec70692c320120d2c23d90df07ae0ae20b3cc8503e2059c6d386c10dee377c7658e2706b246b432982bd128f013c23a493b940a2b221c1c3831275059e0b381f1128e0fe41fb859f1555251e0b381f11712167c49d493f95f62b020f8cc8503e21b0437b8e471c4e0d648d69299052655320f8c167190a2e240f886638b4229f20f8c94722a1059e5c4819302ce198c0f88b8916ae32142148b891b721ed448d87f3155a) (ReplayFast.packedGroup 6 0x3c6c3c084db09aa0304068864a8f031bdc81486f70f0219c45ec87818dee3c6c3c08651254e2f7a5ecc6f71e3650a402d934c93531bdc4d486511c0e141c9fc92c1279926a67cf915713512f36032807f09f620525dfc6b52afd179e2f38f68976b2e24a174bb38d82275a5d0c2ad0b2d275ea7f80170de2275c01292d30ca23da42ef93cc8ecb4ff491087648bcf1bc437185e693af1bdc9868bef0d7e1bdc79082d9250a4c44328927d279a53241238e0713ae11d422983dd084a1bc436293d507ba0b048b8875d1dc12e6e1fc8ae097234c1c3c1904294e74aec5394b8d87ae29425c5c1350f612e1e8a682fb2211087e48a8913118243c410f4b818d2a4d725bcc0dd1b152d964ac8e050e252d5e8108f9e96a3408426a4b4f994e06949a14b4b817e4992144d31704ea1e0c14447dba4924d743ed4b499692148c2928bbe96932e1c5c6473f8a1a1cfa59ac2af1e451b5e2ec86d695d3041c3058ae916f12c367fb85011ffd2c060b590f686230c4473a4afb8bd22c32188c3110932129484e4af98f0237d48704af7858a51e2569c5e528112b2e23f8da28c33176c2d2877721c211c42b7411b823606cc30c4ac3855e19d2560d24913b2121c22e85ca957f46bc9cf8ff105852aee6b58d49270e348a55cc64923e92ad600b82b6955f19444e14aab8f524a543598aaa955b14cc8594aab851e46ea46ec6ad11b92a3e2f78a5e9513081ca4a866e94bf18845448ea0949339644984a0b8d6a1ef2325c6f122fe1d9220dc64b157110661b8834f0df23e84965930705ae025c20d8a0b198d0ed61b892cb13a24c1c20c8a0b076a0d3492f4a0b8cba066490a826101324802502d02109b51a8e351860d27b10c5e294831693d70dc4965438b86e227441c548dd91ba21624f4c47f0bde3de24f3d59b19f5276e68183f118a9237646e8c1a8fcb148c3f248398f4e20e2320d0d50c8236824e8c371083a4b2a4e3ce6f01a91d064ca86ed0a263faa10ec0cf01a21d020adc15b043920e620e88388d0717640cd8682937b103ca2e93e9287a504c3ee498981d6038c721495f8696460247fcd652a1115c648e88d912361fcc48a88a1257e15c2431c86326c521de89694c490cf3ad43438ee690c70b6c43342f98dfa548a10fd57105f24f220f8c21f03e118e61b582d7260e3eac31c802f03490a2e3c0828a90bf17dc4de408d811a130c77847178de21aec38b481796920fec56247f19712064a3d5c40f1e8917362ec85cc8ec356dc524419f8bae067a014c01d005100461c98010899f1974267475387ba31a2098c2750261084e1eb82128e67020c731472b8bba3402391c51922311c863d2873285232e241484143a632050a1e9c31b07a511f6021847c84e7030c13946b9a41a3b6a341c08b25ad00a60148722862f1e5447f4011862e004233bc6c1102d198e5c482b68bf72ad41fb83f9155d0ade15b83f715a50ade15b8aba8a932814344411985ae046447c44118dea01ac9008e1f01020264208925d20621e0c90a8199260d146e3c88c7e88230b5c96c83eb2a12144c8fc43b58dea0b5c95986390e56270a1d9c6f509d10ec618787f0875b4aa4991421581f20852143c4d104a905fe29d817f17c9022e04180870b9d008604583b3004109be3bd941525e506c675f898882a34e540e74021836209bc0a880210762022c3d3841d202e469498e426f83620a1c46d826e850f05441d8806904072e248604151836200840458b390ca21bcc3d3837126620a1c89d815080430ec40d880210406177c9968016840706c4066802180d20ec45c480210f5a3d4a010c0690f5a0ec40d880251712104486086fb020e14cc04585ab040619d433b8207078e008415189ea84071eb41d880691b721ed448a81b1004a2e2420890c1159a022c30582030b5622bcae481070a66119c1d683b5078e0cfc81d43b5877a0fc41da4411836237741d887ad0c4a36e42fd87af1672119c37981b1004a2e24a0b8b4a87631524208851b0762022a2b0c7db252e4f722a4c1b10bba4cb4045841100d236e45c485fb0f620dc4872891321e224544738aa72666188a209c915115e104a28dd4ff03610a1eadb8b3908e211cc9b086511bba0a1c56544138aba4582208c6f3261a06c217fd3b702e60be637e951e83630be404582ff03620ec63d38371071710749f9900726390bfe04582f90f4e0bfcadb8b390ca211cc23893610f0e0ec487082db19e10be617c806908210be65c4808b05f201a46dc838a88232e246fb43c3924e060a17fcb8900d20e8417f438b871647421d0c59f1ba50bfe034808b171236e40d882f91b7e274c3da89151226239c87882ff202e0b148198e7e8717245448988e721e20bfa0d8c4bf03610bfe6df8df72952274a17ccfe103610a2e93786e683632e2403484cc828b1e040a2957480d3022c14587610f4e104c034841103610a2e0d8834b05f216340d8828b0f5a009417f8069011636e41d087ad21d634fc1c5822329c90bfe5a882ff12bd0a2e0d8834b05f22e241458662875b52549f8851a85170a2c1d681b087430f0c09d822307424e540c544578b424e1220bc3c108124ad2208c32306b20eccab543a18bbe478217cc2f92912022a17cc2f920120e821d9c7a90d6e47f21d0c08b05f201a49a842ff81fe2b0a17cc1b1069606c4034808b05fe)))) (q (q (ReplayFast.packedGroup 6 0x1e404988051a6a3fcc40788ab112a215c06b8325017e3ffc07e8ff9089a3c5c26485ad0d8e198442886170e86445a07ec0f71fde03d47d180ed1d5a01e469a8ff308aa13747f6845101f9140e0b68f4c817f03d47d181e1017d137637183df1be61a3c9fd4451807e215c03c808f1ff603041849337124634843638f811ffe171c26e4325811e3fec06084e11ff211547cd84d71fda1b1c33593371fa9024e027820b09c23fe422a809308ea15ac787420b949e03f61578fd4817f03b4756807901ea3e8c07b8fef011e3fec27a806501ae05dc0b68f0f1e9a06d4081809310122014405882b1a6a211448782451fe6082c1c689fb1ffd024e228866b1fa9023e07980f91d5a386c933808f200603e470d80fd1f4603cc75680ff1fde030405f87fb0ffa1ffc44a88070126140c7ff850524e63fd425590010eb21a5419289d90e76111c7fc86c709c613f426445059c36017c03c8ff727862c3424f8d3516f240047f98fed0cd63f5442a81ab07c63e02281ce1b08163ff431785031fee127c80087590a65140e9208ff5170212ac800440b895212cc24e8ff520023e5c7fb409383c2024c7ff8ffd09521274172cff524823fda049c1e103be3ffc7048ff2811f03e420593c301263ffc2058ff501fe3fbc18780f91c36017c0798ead006a03f47d191211ff213fc27189231f02023c933409381fe3fbc18780f91c3603cc756803500f203f47d180d70a0a0784480408f8ffa201c3fd840b1fea03fc7f7830f01f2386c02f80f31d5a00d403c80fd1f46035c2818d3510223fcc0ee8f4d0126138c7fc952f034e023c28f409381260b9428fc3e31fd9140e28184ff1fee13169f68ff8881703e470d92731fee102c234c49d1ff9102e9398ff70a0603fc7f7830f01f2386c0798ead006a01e406b890101fa3e8c0f081df03b607747ff8ff31f023d343179335083a0ee21f4c7a10f750e4e2c89426860353a4180437b8d82381a1a0c6dd06f6279c5c48c4b068215a21a9c40f06a64644a87850d24ba536c0798fa086834f545c48c4b0ad2088c20586eb07260d042214393881636b437584c501a206541f4846907d61dfc6cb892105ae14a439d87dd0dd6102c0ca83eb05ae147c86f84691b2e0fa43c28ca51b6235dc80a909707263dd40ff92f921a217a46c344c588161bac39a84c51b521bd496582d70f06270a262c735098a1cf46d8840b1b5a365c5208d87275206743c286d68e7b102c42d86ea8e6b131420586eb1522489406088ff263a1f5c6c38d6b0a8e465446188b116b62aea262c40b0dd612f496c8f6b1b52361c2618d22881736b4375851f194a0ff4205840f1b621e5c37d87351b5249d41e8892b125e239c3f9873d16664c346cb884d058a13143238529191a1d32426d2c30dd51cf65c483f918951cd637d82d7155d1bae5e483f70db9147e1e082a10812147c5c48c4b0f4e3b6c97891a915d206742b446dd9712312a28fc4170a3d15a61fc8b328a3f0a845d44469a39208ac2ee846903a603c442d809e887f03848cc422f844a11ea00cc63d0f8a15a401086eb2296006402d866b0a3d0066321822f0c8618f43e285dd0ad20084375914b0032256456f86dd0a2e1d6c7f582ad087e374a36ec9590042167c1568e2e80330064015851f08ea0c9456f45698ad21b74362863d0f8a1db4390c2a50f851bae1538e388dbb18f42ee86dd0c8515a631e85d50bba1f148a586c10eaa24443388ecb097e44ec2b446dd84623b922b4c783169d14e62f794211ea111660c2812b80aa02046eb94d102564bccac0435790160fdc50e42138896138c2b492dd012105465fa8c41066a2d32062c359068a0d5c1eb82230a722f7c1098073056a0a7c06286dd02a2146460b88e50e421cf44c5916d0efa52ec305415187ae084c15a82a70696054414e8755002d0546109835906ae0f5c29c8073056a03141a58bdf0e6a054411182b90f8a1774220801707c61baa0a8c2a70446054422c81771099116611181850c0204ac09d948b224611649e786708e6b0d641ab83d7044614e403982b5018a1cd436ec223005646849dc847502ee1802109c0c51c9e10241eb835906ae088c29c84250dba165c72782010696084c0c0813b0d86199c98685aa8a7314e48b691128a73496c9cc8538818b03145f748e580ce239260bd23d27012fbe11183d70a2a1cd2109c15d24a6006c1094be5906649825efc22307ae021c28887358e6a262a0a8c16102a12f7615080168a73031c29c4aef820a13462d785f885b306ac76a42a188120f048d483c10812110411183c1081210fc6da8b892b4e106c15083c106e23f5c99782d909a23aa4901898b0a2a008415382a9084913460b583c1210e0aa401042a185420f0476d84091b6a178c577829505520ebc7838e1d088213440b4816b21f92bbe01084d19712569c6da841a85430dc47eb83c11db61024220843f03de262c26894891e0e2bbc20483c108823b6c21f83711fae07bc4c584d11e0e3d0c150875497b304d487b441b88364b1a546c22b017526a66ee8fe08d4f193c35a87a10d4d046698e8ddd0231221e37b840f06b24dec7ad9299235a487416e8a8c8f0309b40104479804642d481941a1934a194437b86bf203e381c01c87670a0e44047e093cd034211e2325c3d90d8a221a2a2c1350a89135604386f71352) (q (ReplayFast.packedGroup 6 0x3fe403f84f309be05ec7d1816d01d202d47a68ead00c211ec0d385dd11e24664a888841108e225c4558e250a5a1b1c38287431fb2400a020c03f1fea3fec02084a502f6386a020c03f1fea3fec7d183df2242140c7fa8ffb1ff2137c279807f01d2185c0018f0f011e01840ee80b51d5a020423d81a711e246644208847060e225c4558dbb1c4a14b428b8705200500fe7fa8ffb006b12847fe400380060444087802f00a23fdc01f8ff5006a3ff425084a70081000e0288ff7007e3fd401a8ffd000603dc25084a91ff6386c0258b890296176c2b7854d21fd014601f8ff5006a082a01fc03f0ada042201fc0511fee043400180d71ff6375c7568059006a3ff407b8617093a126c70d900102c205c415782b51e9a2e247d18fd51fde077401f82e910d62a4c7f981ab1f02370c0fc81b31c3a17f49199506821b035c7fd808f021904ae24e8e1a821b11548ab80872a2e56ac0978f472485035e02880d68213545c0018b891355035e7fb803501e9014601a8ffd0006014406b8e1b0cc205847a6927309f23fea06bc0d7020349cc7fd40d7806a02f62578ffc80a3000c047856908a6042c7a6810d1f02078c088810f020200d47fe80f70c2e16440a9882b10860c647d181711c3612bc25980419ff640042848484806b010401a8ff50ad6137201ac0d701ee05dc70d80511d5a00d406c861708a23fec31d86350c5e3e8c7ff81e102123fe427e844b09c604ac7c081c50b0602f40af8898817b10a47fc8003098e16b40d981f91fe610bc7f7926901790716421815f8ffe499a095c1ab04250426890804081af04247fd800302ee386c02084a509623fd4800856b01ae1982084c08f01ee01042848d45251901460478003250d01060bb89c51fee03dc0bb8e1b00823fd424f90010cce4a32020c1772782386a001c05100063ab40e580f70bba191402085051fe901460208ff501ee17740478051098a386a028c0031d5a014407b808f0212142404f82850a6d04267fb80411fea05dc105404180063ab40e58fa3038a3e040ed8051034e03dc047804129a249cc142815f1c3605dc09582b502c23ff47f785371e9a039c285810915023ffa0afcff70c2e03841068843108a1ffc0af8fd52b0a12747f78ffd037f272c946415fa9a20bdc1798b871fde3fb45868f1881eb12547fe404180063ab40e580f70bba010470d81770c8901060018ead03963e8c0e28f8103b603dc30b81a71ff603a410688450962400433584e4800703dc0208ff50006057c0df80031c3601047fa80f70e7a3ff494692731fee199c07a473da4e61cd624e8ff6837f4f7492089c482bf000c0208ff5034e03dc0df8f810e6a057c7a6473583c61cd4319863b1ffe3ff479d8829106a55842d685af22023fe239acbe51ff6386c06c8805269e3fe4112d1211389000e0018ffb00823fd40bb8ffd044a12547fb422582761372001c0411fea04ec00184dd1fed000e0208ff502c23d340d380f70c2e08940b88fa311e2210c415883f03ba018409d808f02ee0a747fe80790bba15f40a9800315260b7ca8b845525a63fe429b84fb01a61434408835f0dd7400c1878fee844b036c1128fa28083010406c80db1c3605c47d1404180823ff4282c46701ee177404781771c3612947fd84c589564f0c80085091bb101060208f4d09521412049c48f1fed010602081a701ee185c375857d0af63fdc7ff8093037e3e8c4788841100e024427184c481273e0402081a70126461c048409389c6024a375c041034e1bac405848f147602447fb8ffb09c63fe47b6910d0a1203dc047915d0a6d1bae0d380f70c2e20b4422825d11e23e040df8fa28dbb1d0c3b187591fde400c18791b08d1f14646dd4569a50e3ab207bc0f702ee386c2b48ff50d1e12947fd468f8ad203dc0bb808f246e4f0a07bc0f71ffa18947fe92fb0ad23fd42478ff70d1e1b5e2548e1a8d1f15a47fa910309423fea2b4c0f70ad23fdc3478ffd0c4a126c36190008d1f05dc70d80f70b5615a47fb89c50a661afc07a40d78222043c22980d68cc32e2444d456981ee1372272c80101c246ac7ea44dd80b248b207bc0f71ff613747fe84e51fee15a427c8f4c8b2315ec91f8ffe89f3018404784a1095a12bc7fa90011c360abc15a8f9702e23f547f7900302763e8c27c830f0e9207745bf92a11d5915a626e8ffd01ee3fec257850582c2386a272c4dd1ffa03dc24a8ffa89bb15ac7fa80f71ff611460bb83df894a386a07bc08f01ee3fd491b832502ee4f0a192cff70417123c7fe40f7811e48dc2b5856d07462d2c2998535234e14344d2923320021f0c3508a33026a0d0207ac49f200103b6258900081af449c24340c19fe60f7c7f640bf97024002049d1211ff1023e0478ffb0182024c7fe84a1092a3fd49188ff68127023c7fd80c1012602fc80084a301ad02fe0498b810126030480180bf01af48c47fa40bf817e3ffc0478ffb09f2035c2528e1b01ee03b407a8fef1d5a3e8c3a484e5041618748ed40bf811e3fec27c809301ae49048908ff51ff2129403f84df1c3605ec07b80ed02da3e8c7f78ead1e9a082c187806103ba46ca049c08f1ff6035c4e28ff701ee03b407a806509ea123424b8fef1d5a3e8c7fa900100f2024c40380bf20060c3c40980fd83ba140a05fc0f71fde01940478ffb09ea03d47d180ed1d5a) (ReplayFast.packedGroup 6 0x24e890810f1d5a02f47d180031e1e06d405981090125044602f8f4d02da386a087c111021d066e23d82852729044605e8fa30126023c283810908b64434ad68111246d02f604980bd02f606ca0cbce1b1fde057e24882b52001043e05e8ff51ff6123419140bd8126000c78780bd1d5a448408780b3036a3e8c0a5c17b1389043e0499121038902f602a808f013a4de422a8b5b08e9024e00181bb1d5a02f4024814b01260d947fa4093821e069c0498f8102be3ffc0f380031e1e04147fe912f244d052e7fe8ff7017a000c2478ff502960d5c7fd40bd897a02f20afc1bb1d5a3ff40cb8ff502be4e5436b415f832e3fd40dd8ead1ffa057c02486d682bf065c7fa851100063c3c0498f81020a06ec7568ffd011e02740d39227103a20cc0af8fa3039a4c0426c85ad0322078c2548f4d02ca386a0afc0031e1e3ff40498f81020a489c410815e832f06ec756808f26f2260c9808f2c8127024c7fd83571ff9043e0dd8ead097a11ec05e409383763ab4047850703ca170404981a7021d024e0f285c9011e06ec75681d91ffa024c0cb847b1bae386c2548ff4812707942e0808f03763ab428391a70126043e04e8737003e4c0426b409383ca023c0dd8ead03b23ffc2838ffd010e12f40e0819b1f46078404984d7017a1b1c1838049272a00cc16f82d1046e0b547f682cb295a043a049c45508b6024a0f2c5071ffa4fe4886809381263fd20ecc0870b8e07ec7b791cb003e197404f86f5256644246b291c283773ff40dd8e1b22421cd20ddd12100060c947fa814b00063c3c0dd80b2822350fc95c40bd9ffa3fe470d80bd095e3fea05ecffd017a3fd42478110817b141c00184552202455c99081d9017a50fc32893cc83b3023cad540bd9c3619ac7ea808f0e861d8c3ac8fef2006038c187958510061fbc8d880bd0675072e9398ff681bf02cc16f8fd505d23fbc04482e7063a072c06f9001011e14d491b80210a0e1a845198341134a1c5416e41cb81661d8c29940df8a6602ce06f81cb0582084c33580b28397037c70d80b31ff612c4154900081bf02cc0018f0f03ca040c7a68ffb055e037c80040b3816640040e580031e1e07940818f4d1ff6037e0b684ad1ff902ce0e58fd500063c3c0f281051f02020c0818f4d1ff6037c01e808f056a3fbc0b6816505d221547fe8fa3101a187c5498fd30fde02cc0f08ff306763ffc92c822483970afc0e58e1b00063c3c7fd80df007a01c43fe8807269e07647fc41e59ff607947fe835706310d9622a894322190d5e24a8323a2423fda18cc1e51ffa084c7fd80df00063c3c01e8ff909c20244404880f104222ac09484af1c361254256859b1fee400488b82b51f2e3fbc112c749200507967fd80df00063c3c01e81e51c3608947fc934b269d089611281e58b1a084c2338ffb01be000c787804f02f63e8c0b68f4d05ee3fdc27a83191ff211540f2803d072a463a0f2c0871ff6037c30b861d1ffe14443498f810a4601840018f0f007a023c048892303ca0c1ca118ff2863313d403080df007a01e4270844d012237444048805104220ac3f48895024e4bd41b284c90afe161432693a485ef084c0bd8fa302da3d340ee8ffb00063c3c9208fff224218747fc84e10169084e7fd80031e1e00f47fa84a51476386c40488210942128c7fe900104260abc093837f1fa9084e0018f0f0206140a004c4530b56158c004878683b3023c89089c50ec656aa0e5ce1b1faa10dc7f741c58a0e04247b18fa28367386c7fa84a509523fec7fe85071ec506be7a6817103ba000c7878205035e3fd427180b50c2e06aa0d7cf4d000649cc0c28ff72a5a54520d5c08f246e5314a8c417180063c3c08181b5007a4bd4414882d231a0d5c093410da5ea3d32084cff70a0e023c08681711c3654b429b85351ffe04247568049013e0a1423d417180063c3c03780e1025620044228171034e06d47568dd7278505c6283808f0a6a058630b862f041a07847ff412b8006366c787410d9fee08140018f0f1f0204140d481db021a05844208835032204ac9e14161840a3fdc0868e1b01c2000c7878f8103b606a4283808f07aa0832086cf810a0e000c047952d0a6a3ffc31a810d1d5a01240e8809c82bf000c7878837242d043e191832f1fde043c7f9414b88aa013c4d1412fa4821cd2095c5ad220104466fc8ff6821f039c8fd41098a0e185c047810f1f4618ec0f78de31ffa0c1c08481eb1e9a059409541099ffa01e42838087011e042406e8fef1d0a47c42478ff5259a455a084c5790a02019408488ca821f01e4280806500063c3c04781e101b606d48cc820d060e210c8d3882b03ee3d342c094de821b000c7878617035e04347fe863b1f46557c18c410d80063c3c08285010af217e4084c5ad2202123c7fa40f7811e021492c8fff00063c3c2d1850d1f46302c07381e11f0206a42d7820d2a92394a076cf4d0206091206bc0031e1e023c7e9886b017b3ab416f937880b315e42c085031ff9014699482a71b5500fe01f8453128e3fec70d80ed1ff600fc22991211ff2012c70d80e500063c3c01b861700a2445c90988a880a300fc3358ffb08a644847fc804b217a400ca4a848311460344047876100421ad463c404b89c211d402a8eac80833fec05e8e1a807f3fec7fa803f00820f7c0ec8ff50c2e3fec0018f0f2242))) (q (ReplayFast.packedGroup 6 0x2fc07e8f4d02da042205ac4e30169042605f86350c2e005403380931ff2001c27e81e10bc601fc70d805f087e069c78385cb2786154487f40fd81ae185c00a80031e1e019c7fa804501263fe400384fd03c201fc0478103231e066c8d181a71d5a16047fb8fc721fd035e06b853280b305b402c810c81ef019c7fa80e101ce065a06bc0d7002a000c78780671fea01140498ff9000e13f40f0807f1c36038448040d7817e019c0498ff901ae3ab40b681ae81af113c9ca40bf81263fe40338ff5000e000c787808f1ffa035c7c08083017e07dc2478ff70a1236ec5a58ffd00ce3fd40498ff900063c3c00380d71f0202fc0fb8113091e3fdc28484a72002023ca7b8dd881af04140d485af244e03066ea8e52802b019c7fa80070bc6024c7fc80031e1e023c18380150182386c06b8ff70a1243fc244802b08ba36ec07b8ffd017e15cc3e0855b03ee3e042e985af294234f207bc0c11c36005404780d71fee43fc00f83070a1200ac6dd80931ff205b407b8f81035e07e47568ff3061a0c6c7f79003037e3c0207bc0c11c36001c00a816d1e9a02a40498ff900063c3c0d485af1ca620cc41f81610355035e02c8006818301bc0338ff509564f0c800850909121a5434b90030ee20c6c18a80c0802b019c7fa80d71e9a005470d93c3060e023c28490ff091200ac255927120023fcc34a831b2005005606b8f4d01ee3fbc18380671fea000c7878015020a3e0404181f7121a3fdc24780b182da3ff200ac0d71e9a03dc7f782a71faa02c405480671fea001c0f080931ff2000c787808f01fa3fb43f1831504763fcc801801524323c0442280830102185cab7820c81fb035c7a680f71fde0c1c0338ff5010a03f4801831b1fe607f4486815f1fed03f60498ff9000e13f40018f0f1d0a3c040fb86171f0206a426840f7811e0c34184830f1fe63fb480180852431035e05880931ff2019c7fa844b00063c3c022800703c201fc08192f52472035c70d81711d5a03f47f7830901ee3fb405e82bb05e6275c8d740fd80920a9c7ea823b036503de0498ff9011e0c34184830f1fe63fb480180f70a1a568a06bc82d100204aa05ec7630eb21baa033c0bd1e9a000c787800701ae4bd4415884300ce03f405488f10c2e023c0b88ead29a214cc29a834f0a1a1baa07ec007017a3d3406b80031e1e040c0498ff909fa0784102807f23460edc06d80e11fde3ab470d82b50092534422c89cb069e2af206bc581039502f60498ff9000e13f40f0807f00063c3c05e8e1b006e038406b8f8103ee240406fc083011e0c1c6dd850d20060c6c18a851f1fe5035e70d80031e1e024c7fc88f5000d02f603380931ff2001c27e80031e1e05b47fe861b017a035c5778f8081af020c0e5800702da3ff430d806701263fe427e81e100fe023c032849b20020abc15a8fd51fde039c06b91991fe60c3c90c9002817b15e40e5406780063c3c0d381b51bae3ab2003cfff017a024c7fc800709f63fdc27f8067200502fe00182050309019e7fe92411fea129c05f4007800e400c05e8ffd0816386c06f80671fe6077c7ff820501263fe403f8003011e03f47fa818503fe490449a8ff71fda1f8c032849b103240043f782af056a3f5436d8fee81fb001c80180bd1ffa123c25380bf1fed037e7ff80bd040a000c07480db01ce3fec7568fef01023a140ff8184800f001c7fa80bd1ffa3ffc06f812f1c35037e07e8ead00063c3c0da80db000e3fd40338ff306361bf40ef80bd1ffa3ffc0498ff900fe49047fb80650936204c8cc9001100e185c15780df143903f60038ff500ce3fcc18d80bd1ffa3ffc04792411fee019407e8ffb0a1653446a291090a6903f60ef80931ff201fc04780e90c3e043c8cc400780ce02f47fe80931ff2000c787855b0952386c084800700ca3fdc0cd8ead08ce02f47fe84a1094e3fec07e90008337138c6e8410981263fe403f80bd1ffa019c7f981df063612a470d846700063c3c250848f094e3fec7fb900101fa3ab406d84e32b4a204a07ecff3017a3ff47ff820500061c6c15a85771fde10f4924842f0d7a431a033c0bd1ffa04247fa86d700063c3c05e8ffd02123fd42ad8fff01263fe404780fd2006019c92c8ead0106138c6e881051f0103f60018f0f02123fd40228fff0402023c07e850b267a3fb405e820501263fe418a819b24b6020c0408f81039e2124756893309c6248a0cdc0931ff23fb436580031e1e023c7f781bb055e3f5411d8a571d5a14d40cd853683773ff47fa84a7200104267ff80fd017a3ff40848e1b24823fdc0dd849b200106ee100808f0a164cf47f682af056a3f547f781bb1bca400a0ddc0e701263fe404791bf0e8614da084c0fd017a1cf47fe40fd9ffe3fec05e8ffd0942125417240bd9ffe024c7fc807f00063c3c05e8ff700ca13ec22681091ff602cc4e280e9091a125c75680fd1fea400415a82af02da3fbc7ea8f4d0086040c0dd8ff300ce400c187874910da0edc8cd879d08fe15fc1b3823f11924e820ddc0931ff201fc06b8529067a34d4432410982123ffa0d9d36b1fd9043e0d392a08167000c78781b501650426047952a817b08140478003017a490428a848308ba042472a803e821349248f585150906117400f808f000602f492085ab22b655d4895860d013a06040fd8ead10920bda05ec5151d11) (q (ReplayFast.packedGroup 6 0xd67fa80371ff600d401ec00702f63e8a01bc0071f4605ec00a9273000e3e8c01b81651e9900de7fe8ff5002a14240038fa303760abc7ea80371d5a01244d79234806f024c7fc844b09c6000c787855b008a11bc0018f0f000e3e8c44188810fde209ca998fff0dba445200ac0071f4600547fb81651c3605a423440159fee001c7d18f4d006e00542be817b1ff9005601b801500063c3c7a6810301263fe47fb844d09f601940038fa300fe012c4148897100e3c5c26486c700aa3ffc2d78f8100b2069c0e08ead007a024406e80950fce3fbc16f8237058e51947f64059800e3e8c0f781eb00063c3c08180931ff213ec03f817b1ffa123c24a849b1fea3fec80082b51bae037c7f78d131d5901567fb80931ff2113427d8f4d002a0154240804b1052225c26486490d8e3c5c2d6882f10f2201c33c8037000e3e8c04781f500b224d47f6809d00ce027c7f980b11f0246240d240b1862610a437e8679000e3e8c0498ff900063c3c0f185b124364d04203879b071e3ab43e488df009242c4a288106813f14643ec94da813b069c04e8a211f0102760d380071f46000c787808303823e3c7568fef007a037404840599fee024c7fc844d09f63d3400a80550902012c4148897099219243638f17105e21e48c6803700063c3c081806500fe400c51993bf0e1e1a1437f870d20020abc7ea80430fce08dc11e80591f02078c2d8809d00ce069c93c409d921221cc0038fa3011e02741fe9347064e10241cc850b05ba103c9158cb0813b10a42038ff280cf001c7d181f5011e027202cc06501263fe403f80031e1e040c22680430fce001c7d181f5011e0f8c7f981e900b2019c04ec23513ea18c407a8ffa80cf000c7878043231a201c0038fa3034e07040938ead04b6025202cc429080d012e0498ff91fee3d3400a8055089a13ec240803700063c3c081806500fe023c122825d2b423ffc7c08ff3010649645199001055e3f54021804b099222643f4823b0a3d012e047808324b2024c025405580063c3c08180931ff2113427d808f110a222444b882d0992091412e95a11ffe3e047f9808324b2012e1f193be806f01540018f0f1c3600dc00a8f4d0206024c7fc8ff7089a13ec03280071f4601fc4e2849d093e3ff48008f9d2006012c7ff81eb048a48e44148831046e225c44684c909021b1c9df870f2346038c06c8fef1d5a0bc4a3240559c3600547a680931ff23fdc27d80071f4616042be8fff1ffa07d431889c508fe127c88a911b251240043a185ad0f923e7405e8f172006233444e404b800e3e8c0478066802b3fdc00a8ff52786001c7d1817b041500567a680151ff63fdc0038fa3011e012c75680551c3605ec7fe80671ffe07ac02c849b01ba400415a8fee80cf18cca624059800e3e8c02a8e1b02f63ff42be80031e1e040c0498ff909f6019403f808f29be468c415849b20020ad405e8fef0a6e299c286900280ab11a406c80031e1e040c0498ff909f6001c7d1807f011e18ec29994c503563ffc0f5849f234602f4800404b9e9a00547fd8ff7000e3e8c6eb81cd0096015470d849d1ffa18ec481853280ab375c0e68c29045e14cc91982ba8097375c0e68055139649a48858532802b024c7fc8ff7000e3e8c04784e109be3ab47fa8055187e4de461a81a71f0200540728e1b02f603d200ac1e300063c3c0818ff7000e3e8c0498ff9002a20a44158835179a064418385af1ffe07d4951851920060c3c18a8fef05e23fb200ac1e30a3a000c7878ff7000e3e8ca6f857d02963ff2003c0031e1e023c00381e1002a3fec05980e90c3a3ab402c8ff52542069c10688431056012c7fb809d01d9012e00a8ffb01663ab402c8ff5011e019c9508055013e024c7fc845316b6012a033c01500b23fd40038ffb0c3a178c102806700c2017c0328f4d1c363fdc0b68ffd0c8612b480082b51f2e3fbc801874914f61aeca4a4067800e00547fd861d01d2024c7fc84fd03c201fc0018f0f00ce06dc8cc406780b23fd40338f4d013a3a7c801830f016a3fba04ec0151ff63fdc4e284950161019e00a80071ff6187407481e100063c3c0338fef016a400c04e882b1086032204ec0031e1e040c02c8ff5013a001a05ac01501663ab402c8ff500aa0c540d9406780063c3c08180591fea001c00a8ffb0c3a03a40498ff909fa078403f83b12006019c29688a9105602761228e9f1fed019e0018f0f020601647fa8007002a3fec30e80e903c21d2c199900104223e5c4218ff71056091202cc015000e3fec30e80e901263fe427e81e100fe137c2528e1b0942128c2468ffd20023fdc0b682b51e9a3fbc03083b11702400a00ac0bf002a019c7fa800703c2024c7fc80031e1e030402c8ead01b6138c50980b5101220142f2882b1ee64bd40884059817e0054033800703c2024c7fc80031e1e02747fb80f7179a20ac02c93c2818303040498ff900ce3fd422580031e1e001c27e80e11d5a02747fb80d7112e11b4263409d811e0272070c44b09c6284c96e84c6813b43fc00f850901c248dc986809c81c3351490440d7802a024c7fc800709fa078403f806501ee204a060c0031e1e019c7fa8045000e024c7fc80d71f0204140d485af018204a206bc0bf00ce3fd400381e101263fe40018f0f01ae185c05a8ead01fa03840738e1b1fde01240df40fd81ae) (ReplayFast.packedGroup 6 0x2f2c11594e501a9028623f8d70809f1afc01240198dee4ae400c40378346067a00cc6c10031009ea0f8036803f3dec011401d97122dca00cc01d003e1bdc3bd80a10dee007c3bd866f003a1694046847508a600ac89d86710efe4c442d48027016a006499c87a7004a2e24aca8cb30cb6056c6dd852f0849006605a801d0b4a1bdc00f877b0ce219bc89d8019004616a41368bb48033009c00c86f70ede4c3432d818106b2474c0c38e50803f007400f804f0dee028616695c6809f007437b85a52622007c01380190cde44ec5c4867129fe196c0c08f07016a09b4a458bc70f0e0d841f5401f803a1e0c2d2801f2502193c103804e813f3924838849320cd013e00e80270dee4a3429d401f8dee4c3400d86550f0602d425f8b4e803b1bdc027808d013e007c3c180190c7e006c00e85db0bba009c05a80a11222545c0c1818b078e057425f8ca6814309c4027408da9c619c2027c6f7009e19bc04f80190c7e176c23a802b291653cc2aa85dd016a190c0138b8904da249c04a818303163c1c16680b10ecd013e04f80190c7e176c37b94f3004e194c32786650eca1c4a013c09f00321bdc36080270ce224443c1877b009e4a042ed8738804f1bdc36082a70eda14c494c80b504da02549ca82ab26161d9c86b8299003253fc9f580a1004e061478380031092023409a8023204e40f476a9359071a29d2046cf07011a02c690c83ea804f013437b86c1054e1db45c482ab2616027c00c80a10c7e176ca7f826d27d64e5405a87670dfa0a6432d89ab124e370c01392951f661d94323826f00460d0406480b10005032659b8b1715a22c8c57f88ef15c102c605886811d9a14f47db40b19f220b647de40a18dee1b0415395c6813f1b0405a843b01b2028430186051fca53fc25f809f01623f049cf82a500420232058c6f722123d6a04fc6f70d824a6405a80a129fe12fc04a86030c0a46b41d5869d00322afc0648f5b0ece14c404f8a5b0161032605a843b01b20284a7f84bf0d822afc37b86030c0a46b41d58fe51f82023401082a722120322050c0d90d8202d437b80cd014200945ed92fd22aa0a9406b40a18dee1b0406680d90142036a066c0cd018e185206dc6c10dee02d400c821d0ece052456c40a1a8c202d425f80a10dee1b0494c80db01b22e2421d80191c8e4a548aa8aab0046023406681ff01ba13a4493818481bb09c45c482ab0c320f0a06dc6f70d824424a2640d98c524b4a06bc21d0ecd0336a3091ef223d032683e8e49095e420a046c2fd131e259c54d8a2d011a29b200cc6f722161bdc5c4957d00321f1a05ac6c1019202d437b87672b6e1db4298917f03e202ca064d2d30bba1d54060cb89017f09b426640b58d8202d432886f709d24f3205ec6c10bcd02d64d286f70ca21d6c3aa86ed05de2ecc5c48359099902ce2068442803318dc3168018816341747c88fbd204e40f441d8ed4813b28cc6db409585ba51946e440938bb24112047d2db07d9019e00b816725c501961fc868880b329248a4405580aa019406a805784da26a202ac06501aa1bcc02c80570326019c9868a2700aa245445783bd08ce381c59c87c716f60ab40b340678326019406a86f318ae4c3432886f300ae30dc02c8c1d1882289c047916e80cb01640328a270d8e04d43da89151182019c6208c1d00ae30dc2a18c0d292e51648ca8c5680cf01640328a270d8e04d43da89151182008c1b88c4100ae30dc60e936718ae30342608e3a80cb01945fd8b7b0df64c3403340658d8e04d402b949700ca315c3c58059183a30dc2a187b1122a2304764406580b2307402b8c370a86465461588c30b263b0a02bc0931882175403280931882175402b813500b23074010819d049607542e68c2b0bc617fc2c98c57164e112408f89c72012495a049c0570042185c1368b5280af37f401089b70122024c923824900ae4214a4d819280af008402b805313c2064a049c4bd00b2310460e8c0d18561504a0640918ca2410c13282772b72134c019408f8a86087a02cc02104da064c06680590f022d4a02cd4a700b1019e1fa8ace80b3016461b80210bb61f1c33685a52369016602c8c5722de24544608067181a2f2c06a8ef71855019e2ed8065a65a064a02cc0651cfe30ac2a385db00ce230c48b87b50d5204d402c94ae80cf16b49719497232901962ed806504564a146158547181a2f2c99680d5026a1ed448a88c121f23a4c0c685e3279e074c07993dc80cb4cb45bd40598de62acc70340558f6a43a40b58be680971c04a22404988fe2c5a020c7a11b9a551c505883d00b648b201ec0490d8601240208cc907b200f45cb87bd0ef62172024cd43007a1e045cb40458d82221a020cb8915a900fe2ec9300807b2e249574037848e0cb465f4035a61e29ba00ac229001317fc945832f0fbd001eab6905c800700d47fd801500123fd40018e1b000e3e8c2548c471ff900d60048ff500060f7a004c03d006e3fec00a80350006386ca4a86970d2212bc7fe86bd001100f601b8003002a00fc2d28040806f49cc00a4035802a040480080030962386a001c0371ff600f47fe8003095a4002001c03d1ffa005401a8453000e3e8c04781651e9a16440018f0f0206024c7fc80371ff613cc03f8f97055e0ad48018fd51fde0c3c0758749234646fc0f581e91fda3ffc7f98515268d))))) (q (q (q (ReplayFast.packedGroup 6 0x7565c486d280a7014c54c81d512ca1764541810d002e079c0f7d0451539079e55081d91455014e5c489bb03aa259403b8c61033a0fdc4c682d708224c1c701805326a907965c489bb03c70fdc4c641d980fe01e403e92f7256107561fc81cd971226ea086d3e31712103c2e281cd12ca0674a4d87d725f218241f587dd126a04343718ca0839b0fe44dd41cb87f2256a0e2cb890da6505a0e0cb45007e30120dfc03f196e06de5de81b721b906ee5c48bf0836f063425e8b90836b1924928812e83670fd44a441b180664d54ac341afa15a433c2528e8083570aac69541a98dd22a5c37641a7a06e414c2178fb6834b07d43474191963617bc0c8419785f649fa0a0c6570d2a4434373413b890e12240188c868237165418b40cb87fa036a061c0cb07ae06940cb80cb0e3e18ac1189469191e030c9c891ee819706940cb858d0046032c00487a720aa0dc47bd8e3b27d2180c08d813b0e55032e2cc8141034a008c1b481a7020e246c3f981970b1a04d400c896f01961c049db876a8283069467083f1028230ba0d2c5991712069413341a781aa0fc466d41a5832e06942c693ee834b066c0cb8a2f0741065e0cb819f97121eb450b802107ee09b454341978b322e242c685a101ea29341fb83f9174a2c3c0cb92e88337205c1fb8d9e832f153c2a68261004105060a083cf27b6008a065d1d11236244c3f990f10195061e0cb818716360fec9c78bb0832f532c1fd8b1b163206462f28b24830f2bec1fd901a830b0ab4703417f8df21b147b8417d8d8628fa0bac59502b505c6328820f155e316c1804167a08a09542ec843a811f0674047413182d61ec2027c04f0261059615e801682c31e843db8a890849057e23f90b282b714a454741518f220e6a071d5b701c5052e3638544829311b43f241478a220a1a097c6ad10b104ae360944c8253193c5df41278de24f9a014c02d0051044e02a8c54822305fc300410f8d5a3eea086c22b0e45022e04581b082130f6c2d4829c81b70f6c9c040418d6a1bdc94a80db08e20102083c16b23a1011e25f826d11b6011a082cc971b320ffc67741018ca2410cadc939681fb1b04804950f23221434935918506a654ea07ac0f701e903ee3c688ce80d3005403380fb188609b403440fb81f6040406a40fb802a019c07b8c4320124b0c05b8c3c81ef019c00a80ed86964b0c1369540802b005461e900900cd005600a86a900ce03b407b8c430d5604d49768c4081ef00543548cc301db00540768c430d5219e403380f70d5a310207bc8b90df60d3c3818f5e81db019c355813518820b5c62740158cf22fd40768c45002a310c5c1891321e203dc5f18f2b0dfa019c6b78022802b03b4622867917ea03ec62081051bd2379c5f180fd06e2035499988e711fa10ac00a4105925e1fcc49588e701da311407d8c410e0e19e403386fb0202035432486d107760052080c8b900cd03f603383fd13d503ee07686c500ce1be47af834f0eda143433b40ed81ea1e7c0768c410d7e3b8a07bc0f501da0f2462040f580ce1e0462140ed80ce2fd4603852501da310c45c806701aa192437f8eb3098630c45668e3081db1e0403340e58f3e0e2a033d11d00ce310c1ec86c301ca310407a8c3d0d5a03b4612847f0de62a2483840e581da1bc40338c43134e039488e40f5a23a019c7528c4281cb1f1c362835907b20ea2033c93b00ce310407680e514fa2ecc010406781da03d461e878d0d561ec448a88af0de6019c2339285282e095ca70406780420394703911d055a019a072c0f5187a311407b8c410e0e1aac00f90f7066205441fe80e501da2ce47148e0681ef209449d40f581da03d407286b71c0d03d607687ab2239039607280ed802e24ea072c93b180e31143c587ad01da039496640ed81da00843358467188a1eb40128c41180e1e2c29282571e16410461e847704d21b92076cc070ca21bcc622878b0f5a1b9c072c0250dfa310412b8e7a81c702444d440df891652543298fb281bb0f748f540dba3d61a9c4b140478d7e12fc1a78304803f1c1c3559402802b40343a740098bfe002478485eb003e036c5c480150bd63b9200ac04700121e949cd88a3002a5072023cb89001217fc2ea9577008e387449e889b0cb62baa023c00914aa05d465585ff1e121e94023878516ad011e5c480090bfe3c2452a946f01bd00260238009283a0372070c8671df503765c485eb0baa051a004c00901ba1b7c34f80e10efa152c2b28b8920ca2ce2070c5d501c200242ff92d50b9503862ff800925161f843be870907c64b32004c0dd0baa17fcabb804719560384945850d00121a32070ccab0bda17fc2ea877d0b962e2406fc0df1f3d002602385ff0fbe002494581f90e661cea06fc5a5135503763eb819d008e32ac945850d001217fc2ea85cf01ba158436c930c81bb38f434640db8baa17fc9cd85a91c95011e2ff8f7b0bd617fc2ea8019008e03ec9968bf71a9d011e2ff85d5008e387453985cb0c761df43c2855108464ae40be817b0b2e522c333866d256e0afa023c5ff0baa036c94587e113b21df438480dd083e011c6ab87c7141e199c2cb40dd82f618f420f804681b7006428980db0e761b6495c40db8baa4cb42ff89dd0e6217ac5c48023285d0366380853881af454c62a40cd9aca4caa064cacd097d02d635a83e88163) (ReplayFast.packedGroup 6 0x6c648a88a112ea4afc95c897e80cf0fdc5c48915114201fc03c828d07f625249868067256226620b3c99b11162682086c355043206f2049c1b1121606e40b380931412000403f807d038e245448988e721e2072c5089303140e27ac1fe8b011bce04320e5c1c7122a23040b380931412000403b807b00fe0dc44e890172662281c23c82d313f206f444589f115f24ce20e3c00102ce05ac3d8878f13ed059e0d8890b0002008c6ee83f91299024e00c81c7039624544608167129a01ec03f8017086627c4445809313f1072e00081350393030c3da41c78362059c4a68ddd121507165c4896c80a7179486e85470f3211fc2ca91d480030714000805317123d5a0e2c3f900a600047aa41b9929a059e1fc81b0821b0be40de400180020734029800107e22832000c053021a00020a1c3f107e625b2000cb890002050c1f9890b12d9050e000897317120fdc4cb40a587e62642027ca9f0bde2962000c00100fe01e402780a507963b3a052c00100f201fc027807d1d7a0e9c1f18195038a02948b5860a814b000403c807f009e01f475e82d7074e0f8c76c8dc51dde050c2ef80a48287013c03f807900023bbc03e8ebd05ae0e9c1f18dc51db2050c052d0450149050e027807f00f20004777807d1d7a0e9c1f18dc51db207140e381c30286059c0dc8ea2814b07142d981e303b227f41ff89d4809f45a40e2800100f601e4886804f05ae10ec8e5846327e2136c12a846124fa029474b8e95091a3a6a052c1c528a60292027d169038a0004701819503de0794027945308760954052c1cb014a07dc0e441e587c207944c08c5e83df01e403e83cb1d71079626c8b511f421e8c3cf90a0809f01dc7d082d72a12380c289804e837301fc03c87cb1de61434775861d085a27f20b3c00100f201fc1d3807d1d7a0f8c76c819505ae071403b861102ce3bbc46d90450686050c0e18ec71d4610bc4fc85e913f9059e03c807f00fa3af46de86111de63bbc3e581e2814b07140e39045039607240f281f4809f065419f4001809e06e404b809905be02940068001015a01dc03d807f00fa04a40b394531f060bd417982f124fe3dfc7c48f7d04be212c43484310671059e04b80990bb23144a0b893905ea181c1f5841f1b7504a698382d706f20fac21080cc809f06e409488db0df2026403d807f00fa1afc6ee804f02ce3e0c17994f2828701ec03f8079142229c45188a451116231445284ed07e2119c14489be8253050c09481e3950a07d451841298372050c09480970132078c4fe8a6303de07e42fb8a4a83df4c1c1b583f101ed078e03b807b00fa076498386f505ae1e0c1bc8533132a3e141f5874124b23ddc30e8f8683b301fc0f78a1914822892094c07b00fe29fc5048a9f14d24b942f488c7126227fc4f18371280a0fb41fe82f30fa204a40de4143837207fc0a18a0914522a7c29181d907fa0ffca0289e283b317642998097013201ec03f807d1f323e147ca83271272144410084ca828702640a141b19712265a0a1c5d900ee00fc49c8c5311f6178c0d8855124fa050c0f189ed140e076450841e383c601fc03e8209144a27243cb83ff1bf5082695f81d9113e38cc4ef41ff8bb206e404c807f00fa27f453f8a8503fe00fc49c88fb14f2170c380930324fa23ac4ea892f1e5507fe03b85d10aa615440d841f980f6287c53c8a7f150a2ac453141f783ea07bc0f28a0904120fc44da41f580f601fc03c8a9f14e2298495892c523bd07960f781e5141107be03f80792562076444f88bf120d079603d8a6913c64f9452c41e387e226fa0e5c07f00fa27f453c8a7f150a4c0c475892f1c2a27540ce87a306e228120e4c07f145228c45128a41033a28620dcc1c9039504365c481b880a7014c08681d58b5205f20dcc6d3261904360ea805300f601fc95c8a6b021a231c2dc854714b904360298019153a043454c807f00fa23b4981835528f22a8437e87b903790436086896503720fec4c641b9821a014c37a92b912ca0fe44dd86510c71043602981e5021a52ac54c410d83ca04341fe80530bba01fc03e840f08122a844f287971bf607ba086c1cd00a647241a581e280a7014c08681f503722e2420789bb07f2393c4b241b980a604340fa8aa114ba043402981f503f201fc03d8a6b03ee290c44588c3117622c42c7913d28fe12340dc41f980a604340fa8a6b0bca29720fbc053021a07d41e789bb0da64a141fc896483eb2e2403b83db03ea3a340be85a71472291c5388149143107d60be85a70da6163403d807f03ea28dc0fb8e4c83eb01dc1ed817d0b4e07d474688c111a6163403d81f9148a0eb41cf41f98bca151c0be85a703ea230c45d858d00f601fc72684671b9a45dc0de41f580f601fc44590dd146d04360298a8314c604340e5cb890da61f1a086c07727ae2a146da89d514961e5c3e2817d0b1a01ec03f85470bee16ec46188b11176169c2c3803d08fe44fc0de84671b99014e0868053171207d407b86d3282e072a0facb8903ea07543e3941703f225a44a7814912a907e62ec85d712a107d6369944707f207d20fbc46d142907d64df899b133205244cf41f18da6511a070c1bd00f601e403e80e103e23a3c7558eaf0d4a19f475b40e1837a079c03d807900fa3a7476086a501c107c603c867f0d023ba43718d7283cf01fc03c8edf1d61)) (q (ReplayFast.packedGroup 6 0x11c4ae8147199904763c080bd023a008a0bfc1a3003200f466981f502fe006467a817f19a206246698e1904a20ff437e9509117905fe0c48ccb19a61e4c00c803d03ee03740bf8f5f0a3a1bf43e6893111b218842c692fa83ef334c00c803d03eb17bc66241f39bba374a0d1cb8917f906265c4824e828f1b1c101411d8792006406985ab01a6006431283870f4e02f437b8b89002e1ae49028f7b083a0dc44a593f325de44b4360929906b64c4416e876d0f0e4d0c079865303463d1c01082e116f9042e3928a7724f5034e05e80ab0dee511c06940518dee19c400c82a7042a0142069c11d0032034c05e810b00324dec09583590faa0e8c9b48442823b1bdca23840f00321f7c43b812a8217020c9d340bd8216544c7df8a7d258202f2085c6511f6656dc38c8b892a263efc32881f7023a490c3358f47243a32ec0fa810b028e3f04153818903e6135208ed5131f7e1c64a8986512b6e1b04921957d03ea48747a38507023a3f040fe84d483ef56dc38c9377003216aa0facfb3220255f2069c0cf01a610543938b6083e316ac36441ef8b2e4a3429040b18032015487980b10bf504c60f3816b0f6a030c098878f03de0fdc1f882a113a22dc20f7c16b0262079c5c487b501861e343c78c272b062e244e8946a83cf05ac3da91d116ee2e240b591d102621e3c61783f7175e1ed406183b308ad059e43c816683cb406414b908a83c72e2496741d99712307c136924e823307643c1877f1bbe4b0c20782cf023107663c186b72afd01760d9805c8003000491c41d3800246620e8c00107a50736000847c8397000448041c98002466a0e3c0012a790716000886c837b000449241b9800229920dbc001234506ce00087e68363000440841a9800220520b3c0011031054e0008282828700048c1410da4464822083cf8d1f16124c6f740fb8a5252c2071cc5f0c2503862d3817c815f2e2461b80af1e7903765c49160815f4f8c04940ad97122eda055c019040502962078a8c81470fc427340938126365405286c30146207c6ad8d931b0614a406e8d8908fe23746c78aa50a6642da052c0931b2a0f740518d930d5a47ac6c440a3971230ec1fc8b2527aa3cca049cb8918760fdc3c08bb88123381c95e407f80fe40fc3a5907e80ff1d143a3903880fb29440be817b21224ecc1a5832a80f723bc5c740778fa61b9a033c7e10de616f44d2404f8f3e2e243eb841a808b421c340906e807f142c6e34015881a065405981d103a64db41f5400d96762cdc3808b3e8017093475a4001808a0fcc0008015122a002c098878f12f2002c03e89d10002005448a800b02621e3c0838a608017005448a8001001600343c892e68017002c006c045171200fa005c01512562454439807d000201143c887b1009e0ffc79589ff0dfa002c33f8f491ade0fcc0e2400b802a245400090e910e601f4363800d001602bc05580ad0e2223cc415885305020e5c2bd8152809f000400a89150f221ec4027804500fa10a40338a9f17124a3c5bd406780fa00040228015122a1e443d886a900ee1bc48cf8875014900fe1f88992802b2e2403d809300ce230403e8045085200045c4807f002a06cc01f899f036e268203fc3b300f901e6071838880cf019c022807f171201e2033c067008a2e241f888c100fa01dc048816680ff0fcc022407d800201f4010804507e609b44c2407d800204d403e88e9122e072203ec001008a10a4011810d00fe01f432486d481270fc4022407b8286011203cc3f112d9013e35781bc808b2e24022804f136a00043c0884e809f013c04980010d8204ac9bd878100ce01e409a816b1aa61c5c880910529a206f459481e680f3024c09580010f02019c9bd86c100fe01e403e914d1d822fe4778406780420002022c001008a4b9c000878f0f22273c000878d037a3fa4049404f8002019c027804500f6278c3c880a3257229fc5378a588147028c000407b8002011403d80fb037901ee0338b89008a000403d8009257201b4051c6f3171501ee0f880010042098c03b8271210a193c35b90090f5a1b4c31285ab00fe01e49e6949b01463bb2033c045012600040b587b10f1a3fa40de404f809e4bc4049404f81261bdca0b800100f201f4360878102564a640278067012a1cdc7604067808a000404983590e2e4874572404fa6f604ac00087810d821bdc09a8db91aa6194438b8b29192253440de80e103cd011604980671712245446088a10002013c0d88781008a194400087ad02ca1bdc3e3807b00f201f497081b91f7e071c0d485c11d21071e0dc86e326f506e600087ad02ca4b8401086510dee532437381bd16521b04703860f03cd011602280010f5a059437b80190372071c010913710364af422180d3065249520e3c001026a1bdc03f807900fa40ac75e86b30ed106e67df8bd082cb00640b28024836326d442786fb00fe01e41fc8961261a28a49648a7e809f01ec03f8edb25e226d41fb89870df60fe44b0930d033a065453f8a690d46013c2db40fd803203f20b3c07b00fe059a033c067012505c616b817080cf00043c0891500ce000401082591712239c1aa86fd00fa51e40de807f260606c43dc89908363239c1aa88a110c201fc03c807d05da1d241fb84eb1331019e0338893036225f44ba807f00f62454460888b12ee228495f84e912fd) (q (ReplayFast.packedGroup 6 0xf43d283410ef6059cac081918d5205520c2c053009e04b2050c053025a0284027c79f07e20fe402786f9069e505c579817f81be50620a3c77b0efe051a0afd581009d02863d2879f01e602846858d4d0a4e1dec0af8167809e014a0afcd5f292a16ac6828aac8143057c096836300a61e7c3d280f30f121dec2a08167009e357c02b80a082f3037ca3440a1868216ac2998641292a42cc6aa80a082cf014c3bd84671abe013a0afc12d00a61e7c1fc87d7162d014e3cf87a5068203cc3bd8aa300a6358c6998d591a2a11b4a43855d1ae222cc37980bd114a1fcc6ba86ad05fd014e3cf87a5068203cc3d3878900a631f464e8c9518e61794565407787e233aa029c15f0f3e2a8c07980771a7a342c2f2879f0f4a0d043c48d0500a645dc3fc84bd1176352ca8988d51232353203bc15f0f3e1e941a080771a36148c23f82790d5a364405e86f702cd01de3cf812d02be17941b187a5068203cc3c480771a4e192469280a11b4501de0af86f30f3e1e941a080f30b562a9403b415f825a1e7c55187a5068203cc3c4803d1a3a05e43248d9d017a16ac55285330c82057a0bcc36308da4e920b3c79f0b562a8c09687a5068203cc3d387890ef605e40b386c11bbe3ecc8d68c6d03b2119c123855d115a22d445b817f030a322c6c28d70830b11fc8bb90bb2016179433d8779192905fe6b18c9d1b024f446ce417995461ab40bc8d63193a367423f83630f7d05e65518179191635c41b181b482f314a446e8d4b15a636320b3cdb31b4232bc6ba8d910c920d8c693407788fe1dec2f28053097a01dc85c412d97121e7c0b38113183e30b407a87a506821dec0bc958104da1bec354867508ce04b20bcc79f171250bc3cf81790de61e7c5c4877f1bc244d43e381c3083505e65c4816082cf2e243cf816702c20af4a1741678ef647620b0c0170835051e96587d5256503ce3cf862481bf00e49f1840f04462e24159841a814b1eac1eb80a50072483c15086c3068208c410d85330c824b344d2907f21be2764001868720d5029615086f325321b3410d822d134a029416083450872423c3f040a58eaa0a9cac440398f0200e2020c937177a45948a14039804201042078953287a1f740528039002e498c6f08227034900e601080a50082103c3ee943d1726254c01c83cd226a4e9c12583790de61f1c2f0937303090296020840f0fba019ca1e8953007202943028d37079a36ec9d382331bc101060208021081e02ea020c231008103163798ac31c0d025637994491c0d010604a95b7017a1dfc89a8d6d134a1cbc0204095804200e43bf8ef517764af2033d44f0fbd011e062918080830f5c020908128d101061eb898b2b1100e601c80090f5a16ac02083d700420aa4ac440418082103c0338de080831e04020840f0f8e4e9c2df88f90fc23c541e2404187ae1bcc09a80c3004219a484140398042175c20787c70cda456c0bc91b4804f2e2402386bf0032009c4ae89ad2181009e01386bf00321bdc01c902307724a2488f40398082009c35f86f70072025410e9314812b009c35f8047003200e486040278d7e009c06f82a50f7a1dec7d98095275a1dfc13888d70dee051c1e4834706b60d6494c804701e6159c5d593cd034209cc8bf40df804e1bdc35f80df25320d1c1e4804105260f7415f40df8d7e0a9c15892771c59025635f80271dc61dec71682a7008e009c1ac86f70d7e051c771877f0ef63ecc04a817f02c1025601383590792235c04a90a10dee011c35f9299194d025635f8027171202543a983dd1dc61dec7168fb3054e037c35f8ee30efe0f248464095812a1afc01386f7008e0d640a39299068e0f24020829302ce0a943de877b1f6605fc153816082ff1d7464040958d7e009c1ac835b0dee051c94c8347079201041498167054a011c00c80951e42512a04ac0470dee1afc94c80950f7a1dfc6f183ee82cf1afca7341478e424bf206fc1811c5a011c35f86f7279a249c00c8bb3248e005a013c6bf00321bdc3b68215004e1afc37b876d0ece1434939929501bd009e37b8027107a47aa013c6bf0dee0f7416080270585042e0c88b1b15f62c62072c6c101ca5602079cfa90115039625f878301ca3f5c32986c126b61b849b140e5819203f40728c5f097e0f2401240e58c9e03243c183850d821bec7b240c98d8201f637d80c923b21e0c3bd8fd7021601f43ef842115ea0d0c99480f31bb501f600c807c807f00fc0fd911e80fb3aa430640678436019a035c06b19b22e24a1d406b9712051c03586a9184e0f6403e816680d72e246138167028e0f645c48c27069629440728d6707f22c4403581971f4103960a3864b1ad20f64528820501ca05fc6ae817d0b1a17c44828d1082ff07540a3416787ee2e9a0a3c3411712309c1fb8781174d039652993d6803f007c0bf8cca81bb3d1c010401f81ba051c667801f0e0e334c37f8ccd13a2068a00fc1a3003e413c668401f81ca334c0d1838d028e333c4f781e71602246c1fe87f306e2007c5b792cb07ce02dc666401f9e1a07b400f93ff061a0cdc27b8167080903960728cd117121e048b040e59712051c33c81a301ca45820d1c17f1996051c66781a319a607d401e8175198907d60c48cd103e71b0c40f41a38312503c6684189804603745c481f282ff40240d1414782fe0064360811d19a2) (ReplayFast.packedGroup 6 0x15c0278d17143634341ed80db1d1a0ff408d809280d305d40514059971201a402c80b5009d01a61f88c3300d2035c049406987e2308c0278027186e05d40f9806881af503c027405987e2308c02780cd17c216a42d380f7182a016405140cda09e013a058c70101a902266ee80e4809f02243c0804f07ee02c48f3404f8162013a009c2630bbe3f6c0098ac91e8d02fe8e8891321e2246c3f9878b07a2052ca469375080610040e340b18112015c3c08b89017e00e40128c3701622f2c07a809304ae1ac42948ec5241502fe04480bf0d6202c404480570f020fdc4bd8bcb176202fc01c809308521e2c8e8891321e217cc48e88d90b4214a474387f70ee6189c38585f501ce050a05fc0890072015c3c08025286102c604480570f022e2401c80b1004a4492058c0890f022e2404481350072024c02b801704a602c4a7293de815b0f5c8db804717864702044cb89015a1bec68d80571bba03946c68d911e624c346c0852704da402475380530682022447688e7114e23f427790a908ce1aa44e640a3a81e024a050c0e1007a0f6c0708d2d004e47ac69d8d3927c605d404940579712015c1fc83f517e617ec07687811871015e2fd8ac70146015c0768b2280af17ec0508057163d02862fd80a100922c8456380a30072024c56d879107e2255c16f86c702961c0409a8df117b21ec40f6840112361fcc0e3948c81432b1c05182a11b6a2c7c5918039012617ec098891321e2245447383712666402458e83f91865026607c95c0810f080421340819bba05c203dc0fb01e901e689089290cae081a029d00925862bdc1a040498d824d6c07289a90202381a020c039023a01245c48e7f00a601040248039171236fc23c89d280a700e40248b892059010601a80410e5226948908ef88083010401c8b8920124302024c08700f2010403d80810072014c01a8b89004256dc125865104e20264050802f017e119c75f89a50dfa067c5bd86b10f6a245448d88af0fe64edc0d683f1009102fe03c80530ca2010403d86f30142133c3d68e07018a1adc24481f0814300d403c80531712020401095b7010e092c32882710132498c379803926c63d1c9aa84211e521e1c29f811724de0a2c687872f1aca4ff42ba80a1272a03c40779209017e0ab40c18e0708ce163420987b2817f283c05ec66b0b2d028611081ce813331849aa9098810f021c04bc2710041021e010807900a6020c0cc9215033a01ec02080351e8e14cc0438e07018a0ab404b83e519fa491a04bc07b00821eb401a845f03e1021e8f683e519e1020602982d70dea02041818fa1069a09ac04b8b91010e04a204bc2d70dea0204181826b1f420d3404180a08103020404b8099025202860cc8195019901ee03c80bd00a501e603c901705b638ec0cc920506e200d4010827f1c0e0a6c156883880f31e0401c8203008301e41648040809f2e2487940418082014c5e58078808310741b88e3b1ef6178c0048131122a22bc460818d008206340988913116e2454460800900720fcc00f813d0b6a33541c98fa519c901060208b9517464e1c5c24041a49a16d201ac04f028e010401c8035009e1bcc5c4930d099901261f98b4480831e7c0248b890f4a010401a8341185a303c00c8113214a0552024c04f006a1bcc986804900f300e403bcb89017e0082024c7a5009e00d43cf86f300320d04020930d07f22c5c59d8aff00920dba027c7a7009e014e01c8022809f00d400c804100122e243cf87a70f4a0d04551804f1b66044c6578d750c92412c45693871a51013e03c80350f3e2e2402780d5179e0b2476b404f8f3e00d4004807915461e941a08b890f4e1e2403b8053009e2d52029c0770dfe192400480a106c621fc4759479278e0b14a4892c300f6014a050cb6905922e6a03bc00901425664324836310fe23ac03b93c681432e245aa82c91dc901e601a80090f3e2a8c3d2834100322e243bf82df07ee30e406b80d50c92303c676818d226a50ba029cd8d0d5a11fc55c40418f3e014c02081e280a701045c4803922c101063c08040809f28bc01a40418f3e2e2460f803505922c2201ac04f007200d43d38188806b2e243c480f3009e00e402987b3122a22bc3d3877f014209f49c984671aa600d4091812d00460fdc1f8804100f100d65c4878900721ecc48a88af04fa119c6a987a7004603d40af803481432e243c487a501e6013c01c80530f661e9c3bd80a102ce03d201acb890ef6300c5f6803507e6119c6af8b4482cf008c0b3815f17da1dac1f981c082cf1aa435595810c45057e23688f68143013c5c487890f4a03cc01c80530f66244c4388915118222bc3d380230efe02842ae855f08ce048c6a9812d07e20fdc1be816702be0e742b8807980f22dd20b3ccb915c606fc5b6415f87e227042b88c62825b567c1f88cb513e615c2050c02104b2150403583810d561564acf83f111ee32d2029c7a7009e00e40118b890142014c2a080bd12dd02863d3803900462e2405e805480a703cc027805307e21e9c01c9293115e157c09187a70072008c05e8ce90fae2bc2029c7a70072008c3cf87891712150c05e8021022609643d9838107f22454457855d08ce354c1f88cf300823372027c053025a1e7c3d283410f4e1dec0508c7d191631cc0278caf0322057a050c79f014206146d08d1d1ac6)))) (q (q (ReplayFast.packedGroup 6 0x156025804117121e0415b404b814e2f2c0538b89014601540208781009604d404c90e517d61e4405640a7971201040258c210f02028c02a8ab5171203d42ce87810ca243941508beb0f221ecc48a891d115e2364053804f04fa119c04a9180814f2e2407a859d016a424c608404b9712028c3c0804b00aa029c00b809701ea2674057886307fa24b460940af971203d4630804f04ae2e72053cb890f02012c5a380a300aa2f2c06a870102962f64198833507fa472400f404b814e012c0518bcb1712015409a80d5018637fc0a5944108560ff419891c92969029e0258b890146015405385e328822f2c06a40a79712015405a80d50b3e45bc48990f10f161b1c0a583d106620ff48e48dcf0045012e5c480a300aa03d42ce80a7009e02bc2f180b5026a012c06a40b5812e02d434140af97120154a4280f4814f16745ce40a380822092050c2a10999027e00b93a28133522487240938e02130c87c87750d9d022e83483d10296523418681ed038d01be20783ea80db381c5e2404d80da009c037804d1bba01bc57383f9135209d45f8404d809a022c65a8cdd19ae149c66d806f0df6402403586490d5a3584046d417009d022e164806f96e20fdc0dd406d97122fc466f83f70f022dc2026cae717120fe45f84039804200e4026817b10f501363d68021005600e4026887b02da05dc59a811f21b50136010829900060a9c037802b0082009430b808b02f605b40bb806d0f5e246c448808d009a147404c82af0972421c7b08fbd207a3c8c28081e10b02040c073830b036d02363d7891b1122018c233866b097612dc7b08fbd207a13d40ee80e906160fe40e9404d804201341578110809b00ac020808b00da1ebc48d889102ee05b4010804d02f6185c14c800300c60a9c0378477224212e40468e071ec241dc7de903d1e4609b403a802303ba13cc074830b236e074c04d90fa811b0abc010408b90f6008201cc02b00420964051808b21063914335935f0a420234049811f146a00e2049d10b031500e63da891500720fc48c5801e811b0084841866b1c8a4d7c01285328117008412c802b0116024c48a886f122621c4051808d07f2027c1f88f35003e047c8d4823103020ff40a68150813f00ac9868ad6811b1eb401585aa811700840538023004a022c33580a3011a027c2cb81ef0a65027e0a0910d15290236010826304e200840538023011619ac05080232b6e0094328859708ca14cc7d68be881171944051802b004a027c046846700b6013c91684252276522c2998fad0baa022a053c02b0f5a029c2d5409f8cde0e4404f86530c9e4882053c42907f2028c01580410042096430b8231261a01b43d783811226047c09088b70302053499a80af0cd6029c946852a814f00843358259005601040368381004a029c4208835242e3e2c0838def092602845c0858b16263e4c4d98701162902be7de8f9103b6029caa4818e8147008401286f30cda19a40118391013e14cc64193aa80f314942368a3d270e01e48f9904080f311b40b94039a09a0e02015c021015e0a6402687ad016a00acadb86510de643841578075018a53d49b9813f018200e40ab935500f22d0a015c135004600ac05780a30042009415783d70a66035c83e40b584c60082015c02104c60084057804d005600943bb80b9018e56dc29b862b004500ae018802b0c3102be01080af0cd602d406080cd01a5035e0128b8900f701ec1fc8cf715fa2caa069c135004a14cc0108b8904da0f5c83e807b07ee2d22066c0c1004a02d42998021015e025cadb847126aa56dc33584710cca19b413183d721c210943c380cd1921030601080a30181033624186990a1e269205ac5db004248bc057c021015e176c2d2856f0efa1e145b286690f8d02be0128533015e008c703802101422e82057c7810072009429980a3015e175c1eb859707221adc56040af804a354c03687b1122643c42998b890c160adc05a80af035e028418840b582160fe479340af8f5a013c061818703264e8c5ce88e08147028c37980210f0202bc3359299002711ccadb8012815f00940518bcb0a66008470382ad055e02842cb4013a6e604cc00940a38f02053c01140a193722a92049c04123a2146c3d8405b8b3e1fd46e04051956a4e8c999836c804b00640498041033e007409a87b5123a2364011842917121eb407280250dee1b0409583590a3a01443138205156a110c21a844480a301042a4401d8ca256dc0498019033e1bdc010837b00b619ac91693cd134a532438e826d00a20b3400e93290cb202ec21a80a0803b0084136809300821eb400e40518e3a194400c8051084a3c0450740a1812601043d680250cc5024e3c080690f5a034c00e40698dee00643608fce809714a402540598a52482c2f185e90bde013c341819a80af0f5c8d4404f80ae0164027806903e6338a034c05700b2013c0138ce919aa024c0348ce48127015c02c8b8920122ffa02bc0a3009e02843b780570446024c6118b8d26e1024e02b804f01b60f6c111809308da155c051817d0b1a03349c388b3115e224446980af0e8614940878533016a44ec8f58e511af652547ae89190b0241aa057c0a30126013c05781491cda35fa057c04f1cda02ba05ac0a3012614cc83085230a4a35fa051c04f0212015a049c04f00ae042402780271a32) (q (ReplayFast.packedGroup 6 0x2c044895f171200246ee8021016a02a404b864907e2014442f804c80171bec02987c7250a00dc01a800b2879014e059800b1ef637745c4808900420024059809707e2402405a8649013e01dc37f88ef0099002e5ad80530112002c2f18b891bba008405580b11c26150c057400b8df63774942840f02fe037c01a895300ce0d4400580a3023102ce01b932c81572e2400493e1012d028e20681fb0166206c1f5404783aa2e2402380ac811f044c29280988103165429c406187b21fb2027c49920f901260ce804e806f17640274015842e0052000c061000100661eb947480173f5c4de400980a61bec04c80370032044c0558021009201e401a800901ea521c027808100164f1ca3c84bd058a023c05140818156008401b80190226012437d8035001203d447388fd025d002601b8019015619e4004930d1a6e280c0514049806e006408980ab00421bec27480a111ba03d201bc0490226402437d804b0e86020405a80210c921c1c04c80a110be013c05b88b3125e3a842f18037270e01e201bc26d0df600dc70e945f097a149475940b791c6306a055cddd0146021616b92c280fb3d440504037805e00da037cb89014d00fe5c480a280331b0403e801900de049c01f879f171202da01fc06f024e2e2400c8085007e4302042c06f024e006410187c501be1d5a01fc06f0eda516c093840f274e50f41ae8953007d01be0378019074501be00c8b4b00de021405c80c9015502e690e8f6901fe469a042c40f01be50646bc834880df00645c48083010a247c03780c92181025e1f8809680a7402405a400b8016014a05bc00b02c10036005800c816b002c1a040b18016276a057c00b277502b6005841a8153002c6bb40a7801650ba051c00b1dc902860058c2c813f002c681409b80162e3a04cc00b181d025e0058cc0812b002c596408b80162cea03cc00b183d01de0058c6a80e3002c5cf405d80162f4a02dc00b178101660058bd680ab002c4c740518016341a025c00b18b101060058b688073002c59f402b80162eb2012c00b16a9008e0058b168043002c5c480d51dae2e2406a800b07ee0fc45e7895f19fd00760058bd3179e1c045eb40138016316405881128017002c01180768017002c015802500261e9c01095b70ca2025c13190e10081004e00580232b92004c2a7854d01b9004e005933f001600ac01280232b92007401080a300250096012800b2b8a00aa012c00b00560084131827121c2009401c804186e21e1a01cc781001600ac098891321e22454473802317121dfc3d387a90c4602649998aa6804b002c01086650289008e00580250f02008a012c00b005657141e08417054210249978edb049a00841d7826310360564783937315da456a011c02b003f4e0c5ee400b8f02002a00ec4190769002e00f87ad004a372c00e8023071a002c5c48383201e4f541eb80391a6100961fb800a803b167c011838d00160d8c3c8801f00822e241fb83f10f66244c438839d003a04d455a809f017e00945a9401d80461e4400583630f66244c438839d071a007c48a88af003a012c1f883f707f22e2488e8b6d004a15c45bd401d87ee0fe46a9846704fa013c3799417003a1ac455b40398d6200e2025c3d70071008e0058041004605ac6a9846707ee2d745b5953716bd008e011804b0262244c878891511ce007c0208b8921820dc400b8fe900a1012e010802305421944379804b026224544578b890b3e0154233866b04fa1574027853f279a526c26640558016008c02580550f16007c12c859f0702049409081310ca2244c3d68e07018a0254156829b000601642d5906280b3018c2ac846b048606cc02e87fd01520c2c0388e3480ab01045c480550542439202ac041003e2e2455a404b803e002c5c4838317ba403a011c00b247600841388263003e01040058b890f5a008c1fb8b5916d62d8c00b81650b3a01645b340238272002a00fc04b1796007c00c8b8906e9007e0258bcb0de6008c00f800b23a224541fc83f7115e4ae45548a3d009d012e011878b003e00640058b89026a474448d89130fe643c41fb83f100962dec7f189710115012e94e81350f160064010825904e2012c2ee822b01760ff4a2a872d0bc6163443e8381023e0434697404b87e20fdc1fc8135171204e40c993a3128a02fa011c00b00822e2401182b721c60fdca448b6a8047010400c804b026a002c5c4838d0f22008c15b83f7015a2f52025cb8900822f2c15b401f801601049488b89003e2f2c1c1401f8096007c1eb813500aa0ff4a2a85e30032012c00f878b0016016c11593dd236e147419887731a61016e5c4838280ab012c00f8b8900aa45b41c1405580422e2415291c90705012e1f8800b8f02012c5c483830142002c06a86f3003a064c02a92b9127e013c358846d00b501565c4804b0142002c06a801d03260e0c02a878b01ea16748b78915114222bc2948f0b00f224fa005c04b0142015402080250d8e04d48e8891321e2246c3f9891511ce02845c484cd08521e2c0c98701029651041e8948d01d607b427b80a720a2008435b8271015e0b8c17586d10c9a06f40f295010136002c76040af8d8e04d45c48b4112d602fa053c6c7026a474448d87f3291a052c07588e30d16090481940a1971213340508fe925e24cbc06a8291016e064a051c2db06e5) (ReplayFast.packedGroup 6 0x1af424480bc802b000415382a91c8641f400a84ab20c20064a4a402d802e00242788001207200b482b8c5f0f3e50b435e82af0fb602f2016c0250046000c1858063003600b40d881a90ff600447ae816d02c605a47218f1f1b363ee2016c01b03d2077c014cf5d02d23ee2012c01b1312039c0bd8fb8800b008c001830b003606f40a9800515ba072c0b68e428047002400b80010532390c02f80230cf20a3c14a903913120a6c661907d002a12ac34d906120fe01fc918924118be41ec0e8905680470024011829b283d008e14c813b0536005200ec58101c641ea000c009003a09ec00086c3057d000600b8025004641d47ee801d0472018c00d816d02ee05ec7ae8f1f1f7207740218103005200b4835844d039a06cc000905710521604190890f20f60e34043402d801247ac01482b5040e525433940298012006c0b68f5d02ee3c7c0818fdd008605ec7dc81dd004641d400e823904f6018c81c82bb0616039c35e83bf20d64d74924848720fe430c22381c8804b503c00440238026007e004801b224241ac2d3907d00461244039932520c100760048003003a0a8cadf8009003a0a7c81c801b02f63ee40b68f5d03ba05dc78f81030546507c00480e71fba010c83e801b0b4e437c09d902520d608ec1848491077e418483a948b264e36947688fd320ad007600486c30012390ca0f80152b7e04ea00dc0090f82002400e9079292a4184253801a803b002483c906b0936006e361907c802f00241ec801f007200c400b803d07f200d200bc0090036005c5c480ed0335006e004802901da1b0c00e803f006205f42c680250a52056c00d80d907ee119c0364029801203b400b80290fe1006e004801b040a00c40be858d0a520ddc016401d801203b4014803902f2005c018804108da0fe4597802d1679006e0148a510036005c3f8401b801200cc01b846d08ce009401f85290082006c361801d088a110419883fd0f9e1624383806a808305e400b8823006100de528801f1712005c1c14033803e29445c4801700660e0a01ac0090052007c01f8179002e05f42c68b0716162c140ad8b02806700240128a51005200fc0bc801702fa163400987bd0f1200cc0168b31162a27a459e402d802e2e24294819b001200fc00b803102fa163401692a480670fe4018402980660022012c03102f2005c214803900c900769c4803480371e4c3ca806a802f088c9ea80390a6600e40048445003a0a9c2208321003e3a941a582a90f7a008c3bd801b002e48b401240178b2e0244890935d0dde005a00ec44506960024220844506424f540be8029272a05dc94d81d7039e3a9415a87c5006e020ca16807307c62a2c00b801d136100d600491470f7900a6004801f1d4a1b0c6da831f291600a200dc0090036110409b81811b6a3942018c0091712075407a8ea500d203ec018806b18561ab4a0780ed185e4dbc4a080cb158900c60048b8903aa03d403480fb1d4a007c0be858d008200c46068c01005a3022019c17d06b200cc0bd8444806300245c481d501ea148c0208ea5003e05f42c68031183a312489e879908fe22cc7bc88910bde12d46738c56806300240ea8b8901ea148c0208031281e00247528b8903aa03d400f8035184100c60048b8903aa03d40208ea5003e05f42c685ef151e18840188c18808300247528b8903aa03d400f817d0b1a119c013940f0d8603ec70380d5008211b460c8c1d151e3082020c009171203d40be858d181a0364608403f9d4a002201cc1d5001100d6004817d0b1a2e246178c57189a14a4016403380120f240048ea50d8a0182012ce41002b008c00a9070803f03840044019a3d6002200ac4b120d5004e3618008801b0f74004400b819e45ca004c025001a2e2400480150e8600cc02580a10f2a02b4005801927d6015c009833107fa023c3e74009801a2e24004400d8066007c1fc8025002a00d4042800c806b00cc517801e802b2e24019801501fa02b401993d5002b00cc5c4811307f20fdc00a808a8067014c01f4031a2c644f2016d13d111e11fc35684b4804b00941eb8178804b0094037401f9712007c0564025a7c20092005c0190016005a015c66b283d008e011849f092e390a011c04f1c910036005802501fa003401c8095004614a40404025801600fa010d0611c86124c83540198de64c3494280210031007601680310cbe0072010c3f700a1007e1fb8018803b00cc16d89950dda144c8ac4019801601bc00ac015016a00d45e580210c92002c04d8055003e01043cd85dd1a8e1d7c038802506c600642c6802b08da05ba00ac0351796005401a887d0016011c01a40158016016c00f804100ba147400a83fd081e016400e87970f9e0cc48c040158a3a002c01a809b0042016c02e85dd002a4c34115805508860cc474280ff14024f3c02c801d031a01243a888fd1182239c049405ba9fe00d6005805b006a148c04d40358016026c0058079006a016403b806700e2016c03e85e908da2e6203ec0670016372a03cc00b0de6005a03bc00b002e1bcc04640678016005c02982a1029d014e005806e80a302345c480790a8603d401a804b0bd2014408980990a4e002c00b805314be246479f80b511a212f432b90f10dce1bf403e40539712285a028c00b27aa01ba01ac00b261a005c5c480a7014a3782005d0090166))) (q (ReplayFast.packedGroup 4 0x9a00ec00900522e2449091a70e7e2694016400f8026003c212801504da004c004803323ca0072007c01504da004c004813b0912003c1604015802600d4338877b002900d6009875500662e2437d802c803f00d400f401d803a283a01ac00900662e241f880370069007607f801c806f2e2429980fb000100ce0128022804f006c01985291b5e0ffc6514021804e0fc400dc01b0a520082005c00b21dd009e07a85291891008e00980228013009c0044017802e038a01ac0172b3d00ce00b81048063005c62f402d802e4302015d04f001100a6a168008804b16a400440238f860022010c01719dd007e00b804c803b005c1af401b802e33e200ac7bd0011003e00b83a4800b005c511400180120004002800f002a00ac01040158012008c00287a3003605b4a1b400f801200141c680230006000400d85a9224241d400a9039061600940078e4302da05dc0bd82af1eba06ac78f8fb91986040c3f581dd038a13f483d400f8012005481c80250046000c18580050002507c35e866b0912492483084f120f600ec0e5801b03d6078401440058012000401882af2b7e002400b801b006205b47ae817b1f72077400082af20fa330c00a9039004a00b401180030b52007c244907520d613ec340800f003a0012018c009002a00b401180010582) (q (ReplayFast.packedGroup 3 0x400c8003084a00040b680228007121c244802f01a20572000c019002a09b400f8013001200cc011800f054e0a640bd801b0022479400080170006002c27b80068037008c0048b892ad22a2400087c5057201ea008c00f00ea008c00a817b05320a9c136801f002600cc001801d0002002c27b8017000f006c23f80071eb23ec400881b8803700cc0048b890041005e00a800f053200cc004801300522e240189229013a0082005c013005200cc0058017210e125c837400b80460054007817b05320a9c0098029001200cc016800b013a006c01381a7092e4172016c015001e0a64001801300520024019905b008a) (ReplayFast.packedGroup 0 0x6802b0012004c0008023004a000c490815d022a00a499a80048007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37784 : (runProg 6 (evenMask 217) (s37784,get4 s37784 0) p37784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h76 h84 h93 h100 h102 h107 h114 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37784 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3355,(R Z7595 u28 28),(R u1 Z4 1)⟩,⟨(R u71 Z751 71),Z4451,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1571,(R Z5363 u102 102),Z1571,Z1571⟩,⟨Z2431,(R Z6783 u28 28),Z2431,Z2431⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3632,(R Z7763 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z940 u20 20),Z4666,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1791,(R Z5473 u107 107),Z1791,Z1791⟩,⟨Z2623,Z6881,Z2623,Z2623⟩⟩,⟨⟨Z387,Z3829,Z387,Z387⟩,⟨(R Z1126 u94 94),(R Z5011 u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1995 7),Z5649,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2827,Z7048,Z2827,Z2827⟩⟩,⟨⟨(R u76 Z593 76),Z4235,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5258 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2207,Z5821,Z2207,Z2207⟩,⟨(R u121 Z2961 121),(R Z7322 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3415,(R Z7644 u28 28),(R u65 Z25 65)⟩,⟨(R u76 Z795 76),(R Z4534 u102 102),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u93 Z1595 93),Z5381,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6811,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R Z297 u102 102),Z3672,Z7804,(R Z297 u102 102)⟩,⟨(R u84 Z1003 84),Z4731,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u36 Z1829 36),Z5499,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2662,Z6939,Z2662,Z2662⟩⟩,⟨⟨Z450,Z3866,Z450,Z450⟩,⟨(R u71 Z1163 71),Z5033,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2036 36),(R Z5744 u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2857,(R Z7133 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u93 Z641 93),Z4283,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1369,Z5276,Z1369,Z1369⟩,⟨(R u36 Z2259 36),Z5850,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u121 Z3046 121),Z7406,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3470,Z7698,(R u1 Z42 1)⟩,⟨(R u1 Z823 1),Z4582,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5400,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2504 u128 128),(R Z6841 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z3735,Z7833,(R u71 Z322 71)⟩,⟨(R u84 Z1021 84),(R Z4941 u102 102),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1877,(R Z5606 u102 102),Z1877,Z1877⟩,⟨(R u114 (R u84 Z2705 84) 114),Z6980,(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩⟩,⟨⟨(R u76 Z482 76),Z3955,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1210,Z5193,Z1210,Z1210⟩,⟨(R u57 Z2086 57),Z5771,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2877,Z7167,Z2877,Z2877⟩⟩,⟨⟨Z680,Z4317,Z680,Z680⟩,⟨(R u84 Z1425 84),Z5296,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2330,Z6724,Z2330,Z2330⟩,⟨(R Z3121 u122 122),Z7461,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3528,(R Z7743 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z891 84),(R Z4619 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1703 65),Z5435,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 Z2589 114),Z6861,(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨(R u7 Z339 7),Z3787,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1077,Z4964,Z1077,Z1077⟩,⟨Z1928,(R Z5624 u107 107),Z1928,Z1928⟩,⟨Z2758,Z7017,Z2758,Z2758⟩⟩,⟨⟨(R u76 Z574 76),Z4111,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1235,Z5214,Z1235,Z1235⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5799 u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2920,(R Z7255 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z714 7),Z4356,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1485 93),Z5319,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2396 u102 102),Z6756,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7541,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3375,Z7613,(R u1 Z10 1)⟩,⟨Z773,Z4459,Z773,Z773⟩,⟨(R u93 Z1580 93),(R Z5368 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2443,Z6788,Z2443,Z2443⟩⟩,⟨⟨Z247,Z3647,(R Z7767 u28 28),Z247⟩,⟨(R u84 Z947 84),Z4695,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5478 u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2634,Z6896,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z398 1),Z3835,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),Z5019,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),(R Z5710 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2833,Z7077,Z2833,Z2833⟩⟩,⟨⟨(R u76 Z597 76),Z4244,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5263 u102 102),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2212,Z5831,Z2212,Z2212⟩,⟨Z3018,Z7347,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3424,Z7668,(R u65 Z29 65)⟩,⟨Z799,(R Z4543 u102 102),Z799,Z799⟩,⟨Z1606,(R Z5386 u107 107),Z1606,Z1606⟩,⟨Z2481,Z6815,Z2481,Z2481⟩⟩,⟨⟨(R u7 Z305 7),Z3691,Z7812,(R u7 Z305 7)⟩,⟨(R u84 Z1009 84),(R Z4926 u102 102),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u36 Z1833 36),Z5503,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2666,Z6955,Z2666,Z2666⟩⟩,⟨⟨(R Z462 u12 12),Z3881,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u71 Z1171 71),Z5038,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2047 36),(R Z5750 u102 102),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2862,Z7147,Z2862,Z2862⟩⟩,⟨⟨Z653,Z4294,Z653,Z653⟩,⟨Z1381,(R Z5281 u107 107),Z1381,Z1381⟩,⟨(R u76 Z2287 76),Z5864,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u121 Z3059 121),Z7418,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,Z7714,(R u65 Z62 65)⟩,⟨(R u65 Z843 65),(R Z4594 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z5409,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),(R Z6846 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z327 71),Z3752,Z7843,(R u71 Z327 71)⟩,⟨(R Z1044 u29 29),Z4945,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1894,Z5610,Z1894,Z1894⟩,⟨Z2731,Z6987,Z2731,Z2731⟩⟩,⟨⟨Z486,Z4059,Z486,Z486⟩,⟨Z1217,(R Z5199 u107 107),Z1217,Z1217⟩,⟨(R u57 Z2097 57),Z5781,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2888,Z7208,Z2888,Z2888⟩⟩,⟨⟨Z687,(R Z4327 u102 102),Z687,Z687⟩,⟨(R u84 Z1429 84),Z5305,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2339,Z6733,Z2339,Z2339⟩,⟨Z3211,Z7469,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3547,(R Z7747 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z901 84),Z4639,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1713 36),Z5440,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R u114 Z2599 114),Z6866,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u7 Z343 7),Z3805,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1088,Z4983,Z1088,Z1088⟩,⟨(R Z1946 u46 46),Z5629,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2767 u125 125),Z7021,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u76 Z579 76),Z4119,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1265 121),Z5220,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2175,(R Z5808 u107 107),Z2175,Z2175⟩,⟨(R Z2928 u128 128),Z7273,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4367,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5325,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2404,Z6761,Z2404,Z2404⟩,⟨Z3321,Z7557,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,Z7623,(R u1 Z15 1)⟩,⟨(R Z783 u12 12),Z4467,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1584,(R Z5372 u102 102),Z1584,Z1584⟩,⟨Z2451,Z6798,Z2451,Z2451⟩⟩,⟨⟨Z269,Z3656,Z7787,Z269⟩,⟨Z961,Z4704,Z961,Z961⟩,⟨(R u36 Z1821 36),Z5484,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2642,Z6920,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z422 65),Z3854,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1141 7),(R Z5024 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R (R Z5720 u102 102) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2848,Z7099,Z2848,Z2848⟩⟩,⟨⟨Z621,Z4251,Z621,Z621⟩,⟨Z1355,(R Z5267 u102 102),Z1355,Z1355⟩,⟨(R u36 Z2244 36),Z5835,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u57 Z3022 57),(R Z7360 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3430,Z7685,(R u65 Z33 65)⟩,⟨(R u76 Z803 76),(R Z4551 u102 102),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u30 Z1620 30),Z5390,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2487,Z6822,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z312 7),Z3710,Z7821,(R u7 Z312 7)⟩,⟨(R u84 Z1013 84),Z4930,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u36 Z1837 36),Z5507,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2683 36),Z6965,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z472,Z3885,Z472,Z472⟩,⟨Z1182,Z5048,Z1182,Z1182⟩,⟨Z2076,(R Z5758 u107 107),Z2076,Z2076⟩,⟨Z2866,Z7153,Z2866,Z2866⟩⟩,⟨⟨(R u30 Z658 30),Z4300,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1389,Z5285,Z1389,Z1389⟩,⟨Z2313,Z5868,Z2313,Z2313⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7437,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,Z7725,(R u65 Z66 65)⟩,⟨(R u65 Z853 65),(R Z4603 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1680,Z5413,Z1680,Z1680⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6851,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3758,Z7847,(R u71 Z331 71)⟩,⟨Z1053,Z4950,Z1053,Z1053⟩,⟨Z1911,Z5615,Z1911,Z1911⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6996 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z514 u12 12),Z4083,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1222,Z5204,Z1222,Z1222⟩,⟨(R u121 Z2126 121),Z5788,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7222,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),Z4337,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1433,Z5309,Z1433,Z1433⟩,⟨(R Z2346 u125 125),Z6740,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7479,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3572,(R Z7752 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨(R u114 (R u84 Z906 84) 114),Z4647,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R u114 Z1746 114),(R Z5461 u102 102),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6872,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨(R u71 Z363 71),Z3820,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1105,Z4988,Z1105,Z1105⟩,⟨Z1977,Z5634,Z1977,Z1977⟩,⟨(R u126 Z2800 126),Z7025,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z583 76),Z4201,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5238 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2185 u122 122),(R Z5812 u107 107),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2940 57),Z7283,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4431,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5343 u107 107),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2408,Z6771,Z2408,Z2408⟩,⟨Z3328,Z7583,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3388,Z7632,(R u65 Z20 65)⟩,⟨Z788,(R Z4523 u102 102),Z788,Z788⟩,⟨(R u93 Z1590 93),Z5377,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2459,Z6807,Z2459,Z2459⟩⟩,⟨⟨Z290,Z3665,Z7798,Z290⟩,⟨(R u84 Z999 84),Z4715,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u36 Z1825 36),Z5490,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2656,Z6926,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z430 65),Z3861,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1148 7),(R Z5028 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R Z5729 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2853,Z7121,Z2853,Z2853⟩⟩,⟨⟨(R u93 Z631 93),(R Z4271 u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1363 u28 28),Z5272,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u36 Z2250 36),Z5846,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u57 Z3032 57),Z7383,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3446,(R Z7692 u28 28),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),Z4559,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1640,Z5395,Z1640,Z1640⟩,⟨Z2495,Z6832,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z318 71),Z3718,Z7827,(R u71 Z318 71)⟩,⟨(R u84 Z1017 84),Z4935,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u36 Z1843 36),(R Z5601 u102 102),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2697,(R Z6972 u28 28),Z2697,Z2697⟩⟩,⟨⟨(R u76 Z478 76),Z3923,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1203 u20 20),Z5053,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2080 u102 102),Z5763,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2873,Z7163,Z2873,Z2873⟩⟩,⟨⟨(R u30 Z666 30),Z4306,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1393,Z5291,Z1393,Z1393⟩,⟨(R (R Z2320 u46 46) u61 61),Z5872,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3117,(R Z7448 u28 28),Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,(R Z7737 u28 28),(R u65 Z70 65)⟩,⟨Z864,(R Z4611 u107 107),Z864,Z864⟩,⟨(R u65 Z1695 65),Z5417,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z6857,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3762,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u93 Z1064 93),(R Z4957 u107 107),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z1921 u102 102),(R Z5620 u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2748,Z7003,Z2748,Z2748⟩⟩,⟨⟨(R u76 Z522 76),Z4094,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1226 84),Z5209,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2145,(R Z5794 u107 107),Z2145,Z2145⟩,⟨Z2910,(R Z7250 u28 28),Z2910,Z2910⟩⟩,⟨⟨Z705,Z4351,Z705,Z705⟩,⟨(R u84 Z1438 84),Z5314,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2384 126),Z6745,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3257,Z7517,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3611,(R Z7759 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u114 Z910 114),Z4659,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u36 Z1767 36),Z5469,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2613,Z6877,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z367 71),Z3825,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1118,(R Z5004 u102 102),Z1118,Z1118⟩,⟨(R u7 Z1987 7),Z5644,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2813 126),Z7030,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4219 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5243,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2194,(R Z5816 u107 107),Z2194,Z2194⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7297 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z745 71),Z4439,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5348,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2423,Z6777,Z2423,Z2423⟩,⟨Z3341,(R Z7591 u28 28),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,(R Z7596 u28 28),(R u1 Z5 1)⟩,⟨Z754,Z4452,Z754,Z754⟩,⟨Z1572,(R (R Z5364 u102 102) u107 107),Z1572,Z1572⟩,⟨Z2435,Z6785,Z2435,Z2435⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3639,(R Z7764 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z942 u20 20),Z4667,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5474 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2625,Z6883,Z2625,Z2625⟩⟩,⟨⟨(R u1 Z389 1),Z3830,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1127 u94 94),(R Z5012 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1996 7),Z5650,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2828,(R Z7058 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u76 Z594 76),Z4236,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5259 u102 102) u107 107),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2208,Z5822,Z2208,Z2208⟩,⟨(R u121 Z2962 121),Z7337,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3417,(R Z7645 u28 28),(R u65 Z26 65)⟩,⟨(R u76 Z796 76),(R Z4535 u102 102),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1597,(R Z5382 u107 107),Z1597,Z1597⟩,⟨(R (R Z2477 u46 46) u64 64),Z6812,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),Z3674,Z7808,(R Z298 u102 102)⟩,⟨(R u84 Z1006 84),Z4921,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u36 Z1830 36),Z5500,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2663,Z6940,Z2663,Z2663⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨(R u71 Z1165 71),Z5034,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2041 36),(R Z5745 u102 102),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2858,(R Z7135 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u93 Z644 93),Z4286,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1374,(R Z5277 u107 107),Z1374,Z1374⟩,⟨Z2280,Z5851,Z2280,Z2280⟩,⟨(R u121 Z3048 121),(R Z7413 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3471,Z7707,(R u1 Z43 1)⟩,⟨(R u1 Z825 1),Z4583,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5401,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2505 u128 128),(R Z6843 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z3737,Z7834,(R u71 Z324 71)⟩,⟨(R u84 Z1022 84),Z4942,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1879,(R Z5607 u102 102),Z1879,Z1879⟩,⟨(R u114 (R u84 Z2707 84) 114),(R Z6982 u28 28),(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨Z483,Z3967,Z483,Z483⟩,⟨Z1212,Z5195,Z1212,Z1212⟩,⟨(R u57 Z2089 57),Z5772,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2878,Z7168,Z2878,Z2878⟩⟩,⟨⟨Z682,Z4319,Z682,Z682⟩,⟨(R u76 Z1426 76),Z5297,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2332,Z6726,Z2332,Z2332⟩,⟨(R (R Z3123 u122 122) u128 128),Z7463,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3533,(R Z7744 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u114 (R u84 Z894 84) 114),Z4623,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u65 Z1704 65),Z5436,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u114 Z2592 114),Z6863,(R u114 Z2592 114),(R u114 Z2592 114)⟩⟩,⟨⟨(R u7 Z340 7),Z3789,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u30 Z1078 30),(R Z4980 u102 102),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1931,Z5625,Z1931,Z1931⟩,⟨Z2761,Z7018,Z2761,Z2761⟩⟩,⟨⟨(R u76 Z576 76),Z4114,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u57 Z1239 57),Z5215,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2164,(R Z5800 u107 107),Z2164,Z2164⟩,⟨Z2923,Z7265,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z716 7),Z4359,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1487 93),Z5320,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2401,Z6757,Z2401,Z2401⟩,⟨(R Z3263 u125 125),Z7547,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3376,Z7614,(R u1 Z12 1)⟩,⟨(R Z779 u12 12),Z4462,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u93 Z1581 93),(R Z5369 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2448 u107 107),Z6789,(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨Z262,Z3649,(R Z7768 u28 28),Z262⟩,⟨(R u84 Z948 84),Z4699,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1817 u107 107),(R Z5479 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2635,Z6910,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z415 65),Z3837,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1135 7),Z5020,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R Z5715 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2834,Z7088,Z2834,Z2834⟩⟩,⟨⟨(R u76 Z598 76),Z4246,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5264 u102 102),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2213,Z5832,Z2213,Z2213⟩,⟨(R u57 Z3019 57),(R Z7354 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3425,Z7676,(R u65 Z30 65)⟩,⟨Z800,(R Z4547 u102 102),Z800,Z800⟩,⟨(R u30 Z1608 30),(R Z5387 u107 107),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2482,Z6816,Z2482,Z2482⟩⟩,⟨⟨(R u7 Z308 7),Z3696,Z7813,(R u7 Z308 7)⟩,⟨(R u84 Z1010 84),Z4927,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u36 Z1834 36),Z5504,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2671,Z6959,Z2671,Z2671⟩⟩,⟨⟨(R u76 Z467 76),Z3882,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u71 Z1172 71),Z5039,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2048 36),(R Z5752 u102 102),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2863,Z7148,Z2863,Z2863⟩⟩,⟨⟨Z654,Z4295,Z654,Z654⟩,⟨Z1384,(R Z5282 u107 107),Z1384,Z1384⟩,⟨(R (R Z2289 u100 100) u107 107),Z5865,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R Z3069 u107 107),Z7427,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,Z7715,(R u65 Z63 65)⟩,⟨(R u65 Z845 65),(R Z4595 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),Z5410,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2524 57),(R Z6847 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z328 71),Z3754,Z7844,(R u71 Z328 71)⟩,⟨Z1046,Z4947,Z1046,Z1046⟩,⟨Z1897,Z5612,Z1897,Z1897⟩,⟨Z2735,Z6988,Z2735,Z2735⟩⟩,⟨⟨Z491,Z4060,Z491,Z491⟩,⟨(R u84 Z1219 84),Z5200,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2115 121),Z5784,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2897,Z7210,Z2897,Z2897⟩⟩,⟨⟨Z689,Z4330,Z689,Z689⟩,⟨(R u76 Z1430 76),Z5306,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2342 u125 125),Z6735,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3231,Z7470,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3548,(R Z7749 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z902 84),Z4643,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u36 Z1714 36),Z5441,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u114 Z2602 114),Z6867,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u7 Z344 7),Z3806,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u30 Z1090 30),Z4984,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5630,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2769 u125 125),Z7022,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u76 Z580 76),Z4189,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5221,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2177,(R Z5809 u107 107),Z2177,Z2177⟩,⟨(R Z2929 u128 128),Z7274,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4425 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5326,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2405,Z6762,Z2405,Z2405⟩,⟨Z3323,Z7559,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3384,Z7625,(R u1 Z17 1)⟩,⟨(R Z784 u12 12),(R (R Z4518 u102 102) u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1586,(R Z5373 u107 107),Z1586,Z1586⟩,⟨(R Z2452 u107 107),Z6799,(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨Z270,Z3658,Z7788,Z270⟩,⟨Z969,Z4706,Z969,Z969⟩,⟨(R u36 Z1822 36),Z5485,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2644,(R Z6922 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u65 Z424 65),Z3858,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1143 7),(R Z5025 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R (R Z5722 u102 102) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2849,Z7100,Z2849,Z2849⟩⟩,⟨⟨(R Z623 u29 29),Z4255,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1358,(R Z5268 u107 107),Z1358,Z1358⟩,⟨Z2245,Z5836,Z2245,Z2245⟩,⟨(R u57 Z3029 57),(R Z7361 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3441,Z7686,(R u65 Z34 65)⟩,⟨Z804,(R Z4552 u102 102),Z804,Z804⟩,⟨(R (R Z1631 u28 28) u64 64),Z5392,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2489,Z6824,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z314 7),Z3712,Z7823,(R u7 Z314 7)⟩,⟨(R u84 Z1014 84),Z4932,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u36 Z1838 36),(R Z5598 u102 102),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u114 Z2693 114),Z6966,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z473,Z3898,Z473,Z473⟩,⟨Z1191,Z5049,Z1191,Z1191⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5759 u107 107),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2868,Z7154,Z2868,Z2868⟩⟩,⟨⟨(R u30 Z660 30),Z4302,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1390,Z5288,Z1390,Z1390⟩,⟨(R (R Z2316 u46 46) u61 61),Z5869,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7439,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,(R Z7734 u28 28),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),(R Z4604 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z5414,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6852,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3759,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1054 93),Z4951,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1914,Z5616,Z1914,Z1914⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6997 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4086 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1223,Z5205,Z1223,Z1223⟩,⟨(R u121 Z2128 121),(R Z5789 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7241,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4342,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5310,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R Z2347 u125 125),Z6741,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3254,Z7481,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3574,(R Z7753 u28 28),(R u84 (R u76 Z181 76) 84)⟩,⟨Z907,Z4648,Z907,Z907⟩,⟨(R u114 Z1758 114),(R Z5462 u102 102),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6874,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u71 Z364 71),Z3821,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1108,Z4989,Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z5635,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u114 Z2803 114) 126),Z7026,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4203,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u121 Z1276 121),Z5239,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2186 u122 122),(R Z5813 u107 107),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2941 57),Z7285,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4433 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5344,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2409,Z6772,Z2409,Z2409⟩,⟨Z3335,(R Z7588 u28 28),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,Z7636,(R u65 Z21 65)⟩,⟨(R u76 Z790 76),(R Z4524 u102 102),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u93 Z1591 93),Z5378,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2461,(R Z6808 u28 28),Z2461,Z2461⟩⟩,⟨⟨Z294,Z3666,Z7799,Z294⟩,⟨(R u84 Z1000 84),Z4716,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u36 Z1826 36),Z5491,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2658,Z6927,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z431 65),Z3862,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1149 7),Z5029,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2024,(R Z5730 u102 102),Z2024,Z2024⟩,⟨Z2854,Z7123,Z2854,Z2854⟩⟩,⟨⟨Z632,Z4275,Z632,Z632⟩,⟨(R Z1364 u28 28),Z5273,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u36 Z2253 36),Z5847,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u57 Z3033 57),Z7389,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3447,(R Z7693 u28 28),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),Z4562,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1649,Z5396,Z1649,Z1649⟩,⟨Z2498,Z6834,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z319 71),Z3719,Z7828,(R u71 Z319 71)⟩,⟨(R u84 Z1018 84),Z4936,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u36 Z1844 36),(R Z5603 u102 102),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u84 Z2699 84),Z6975,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u76 Z479 76),(R Z3931 u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1205 u20 20),Z5054,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2081 u100 100),Z5765,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2874,Z7164,Z2874,Z2874⟩⟩,⟨⟨(R u30 Z669 30),Z4307,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u84 Z1422 84),Z5293,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2321 u61 61),Z6718,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R Z3118 u122 122) u128 128),(R Z7449 u28 28),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,(R Z7738 u28 28),(R u65 Z71 65)⟩,⟨Z869,(R Z4614 u107 107),Z869,Z869⟩,⟨(R u65 Z1698 65),(R Z5432 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z6858,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3763,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 Z1067 93),Z4958,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z1922 u102 102),(R Z5621 u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2749,Z7004,Z2749,Z2749⟩⟩,⟨⟨(R u76 Z525 76),Z4095,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u84 Z1227 84),(R Z5211 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2151,(R Z5795 u107 107),Z2151,Z2151⟩,⟨Z2911,(R Z7251 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z707 7),Z4353,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u76 Z1439 76),(R Z5316 u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2386 126),Z6746,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7518,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3613,(R Z7760 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,Z4661,Z917,Z917⟩,⟨(R u36 Z1768 36),Z5470,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2617,Z6878,Z2617,Z2617⟩⟩,⟨⟨(R u71 Z368 71),Z3826,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1121,(R Z5005 u102 102),Z1121,Z1121⟩,⟨(R u7 Z1990 7),Z5645,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7036,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u76 Z590 76),Z4221,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1288,Z5244,Z1288,Z1288⟩,⟨Z2196,Z5818,Z2196,Z2196⟩,⟨(R u121 Z2955 121),Z7300,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4442,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5349,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2426,Z6779,Z2426,Z2426⟩,⟨Z3351,(R Z7592 u28 28),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3372,Z7607,(R u1 Z6 1)⟩,⟨Z758,Z4453,Z758,Z758⟩,⟨(R Z1574 u29 29),(R Z5365 u102 102),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2437,Z6786,Z2437,Z2437⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3644,(R Z7765 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z943,Z4671,Z943,Z943⟩,⟨(R Z1814 u100 100),(R Z5476 u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2630,(R Z6891 u28 28),Z2630,Z2630⟩⟩,⟨⟨(R u1 Z392 1),Z3831,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1128 u94 94),Z5016,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1997 7),Z5651,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2829,(R Z7072 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u76 Z595 76),Z4239,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5260 u102 102),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2209,Z5829,Z2209,Z2209⟩,⟨(R u121 Z2963 121),Z7338,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3418,(R Z7647 u28 28),(R u65 Z27 65)⟩,⟨(R u76 Z797 76),(R Z4539 u102 102),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1598,(R Z5383 u107 107),Z1598,Z1598⟩,⟨(R (R Z2478 u46 46) u64 64),Z6813,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z3675,Z7809,(R u7 Z302 7)⟩,⟨(R u84 Z1007 84),Z4922,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u36 Z1831 36),Z5501,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2664,Z6941,Z2664,Z2664⟩⟩,⟨⟨Z460,Z3875,Z460,Z460⟩,⟨(R u71 Z1167 71),Z5035,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2042 36),(R Z5748 u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2859,Z7140,Z2859,Z2859⟩⟩,⟨⟨Z647,Z4287,Z647,Z647⟩,⟨Z1378,(R Z5278 u107 107),Z1378,Z1378⟩,⟨(R u76 Z2281 76),Z5852,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u121 Z3055 121),Z7415,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3472,Z7709,(R u1 Z44 1)⟩,⟨(R u1 Z827 1),Z4587,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5402,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2506 u128 128),(R Z6844 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z3738,Z7835,(R u71 Z325 71)⟩,⟨Z1023,(R Z4943 u107 107),Z1023,Z1023⟩,⟨Z1883,(R Z5608 u107 107),Z1883,Z1883⟩,⟨(R u84 Z2710 84),Z6985,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z484,Z4053,Z484,Z484⟩,⟨(R u84 Z1213 84),(R Z5197 u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2093 57),Z5773,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2884,Z7170,Z2884,Z2884⟩⟩,⟨⟨Z683,Z4320,Z683,Z683⟩,⟨Z1427,Z5303,Z1427,Z1427⟩,⟨Z2334,Z6727,Z2334,Z2334⟩,⟨(R u126 Z3207 126),Z7465,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3545,(R Z7745 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u114 Z897 114),Z4631,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1706,Z5438,Z1706,Z1706⟩,⟨(R u114 Z2596 114),Z6864,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u7 Z341 7),Z3801,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1079,Z4981,Z1079,Z1079⟩,⟨Z1937,Z5627,Z1937,Z1937⟩,⟨Z2764,Z7019,Z2764,Z2764⟩⟩,⟨⟨(R u76 Z577 76),Z4115,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u57 Z1244 57),Z5218,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2171,(R Z5801 u107 107),Z2171,Z2171⟩,⟨(R Z2925 u128 128),Z7267,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4363,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1490 93),Z5323,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2402,Z6759,Z2402,Z2402⟩,⟨Z3317,Z7548,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3378,Z7615,(R u1 Z13 1)⟩,⟨(R Z780 u12 12),Z4463,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u93 Z1582 93),(R Z5370 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2449 u107 107),Z6790,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨Z267,Z3651,Z7777,Z267⟩,⟨(R u84 Z950 84),Z4702,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u36 Z1819 36),(R Z5480 u107 107),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2637,Z6912,Z2637,Z2637⟩⟩,⟨⟨(R u65 Z418 65),Z3839,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1137 7),(R Z5021 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),(R (R Z5717 u102 102) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2836,Z7090,Z2836,Z2836⟩⟩,⟨⟨Z599,Z4247,Z599,Z599⟩,⟨Z1341,(R Z5265 u102 102),Z1341,Z1341⟩,⟨Z2242,Z5833,Z2242,Z2242⟩,⟨(R u57 Z3020 57),(R Z7355 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,Z7679,(R u65 Z31 65)⟩,⟨(R u76 Z801 76),(R Z4548 u102 102),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u30 Z1609 30),(R Z5388 u107 107),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2484,Z6817,Z2484,Z2484⟩⟩,⟨⟨(R u7 Z309 7),Z3707,Z7815,(R u7 Z309 7)⟩,⟨(R u84 Z1011 84),(R Z4928 u107 107),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u36 Z1835 36),Z5505,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u36 Z2672 36),(R Z6961 u28 28),(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u76 Z469 76),Z3883,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u71 Z1174 71),Z5040,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2054,(R Z5753 u107 107),Z2054,Z2054⟩,⟨Z2864,Z7149,Z2864,Z2864⟩⟩,⟨⟨(R u30 Z655 30),Z4298,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1387,(R Z5283 u107 107),Z1387,Z1387⟩,⟨Z2295,Z5866,Z2295,Z2295⟩,⟨Z3071,(R Z7434 u28 28),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,Z7716,(R u65 Z64 65)⟩,⟨(R u65 Z849 65),(R Z4596 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),Z5411,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2525 57),Z6848,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z329 71),Z3756,Z7845,(R u71 Z329 71)⟩,⟨(R Z1049 u29 29),Z4948,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1908,Z5613,Z1908,Z1908⟩,⟨Z2738,(R Z6994 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z493,Z4071,Z493,Z493⟩,⟨(R u84 Z1220 84),Z5201,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2117 121),Z5786,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7217 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z693,(R Z4334 u107 107),Z693,Z693⟩,⟨(R u84 Z1431 84),Z5307,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2344 u125 125),(R Z6738 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7471,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3550,(R Z7750 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u114 (R u84 Z903 84) 114),Z4644,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R u36 Z1723 36),(R Z5456 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u114 Z2605 114),Z6868,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u71 Z361 71),Z3808,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1099 u54 54),Z4986,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5631,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2770 u125 125),Z7023,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u76 Z581 76),Z4191,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1270 121),(R Z5236 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2180,(R Z5810 u107 107),Z2180,Z2180⟩,⟨(R Z2930 u128 128),Z7275,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4427 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5341 u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2406,Z6766,Z2406,Z2406⟩,⟨Z3325,(R Z7568 u28 28),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,Z7626,(R u1 Z18 1)⟩,⟨(R u76 Z785 76),(R (R Z4519 u102 102) u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1588,Z5374,Z1588,Z1588⟩,⟨(R Z2453 u107 107),Z6801,(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨Z272,Z3661,Z7789,Z272⟩,⟨(R u84 Z997 84),Z4707,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u36 Z1823 36),Z5486,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2645,Z6924,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z427 65),Z3859,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1145 7),(R Z5026 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),(R (R Z5723 u102 102) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2850,Z7102,Z2850,Z2850⟩⟩,⟨⟨(R u93 Z628 93),Z4256,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1361,Z5269,Z1361,Z1361⟩,⟨(R u36 Z2247 36),Z5837,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u57 Z3030 57),Z7365,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3443,(R Z7689 u28 28),(R u1 Z36 1)⟩,⟨Z808,(R Z4554 u107 107),Z808,Z808⟩,⟨Z1637,Z5393,Z1637,Z1637⟩,⟨Z2491,(R Z6829 u28 28),Z2491,Z2491⟩⟩,⟨⟨(R u7 Z316 7),Z3713,Z7824,(R u7 Z316 7)⟩,⟨(R u84 Z1015 84),Z4933,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u36 Z1839 36),(R (R Z5599 u102 102) u107 107),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u114 Z2694 114),Z6969,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z476,Z3911,Z476,Z476⟩,⟨Z1197,Z5050,Z1197,Z1197⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5760 u107 107),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2869,Z7155,Z2869,Z2869⟩⟩,⟨⟨Z663,Z4303,Z663,Z663⟩,⟨Z1391,Z5289,Z1391,Z1391⟩,⟨(R (R Z2318 u46 46) u61 61),Z5870,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7445 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,(R Z7735 u28 28),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),(R Z4607 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),Z5415,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6854,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u71 Z333 71),Z3760,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1056,Z4953,Z1056,Z1056⟩,⟨(R Z1919 u102 102),(R Z5617 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6999 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z519,(R Z4087 u107 107),Z519,Z519⟩,⟨Z1224,Z5206,Z1224,Z1224⟩,⟨(R Z2131 u107 107),(R Z5792 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z2905,Z7243,Z2905,Z2905⟩⟩,⟨⟨(R Z703 u94 94),Z4343,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u76 Z1436 76),Z5311,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2377 126),Z6743,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3255,(R Z7491 u28 28),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3579,(R Z7754 u28 28),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u114 Z908 114),Z4654,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5463 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6875,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),Z3823,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1112,Z4990,Z1112,Z1112⟩,⟨(R u7 Z1984 7),Z5636,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2807 126),Z7028,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4211 u102 102),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u121 Z1277 121),Z5240,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2187 u122 122),(R Z5814 u107 107),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2945 57),Z7286,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4434 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5345,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2411,Z6774,Z2411,Z2411⟩,⟨Z3337,(R Z7589 u28 28),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,Z7639,(R u65 Z22 65)⟩,⟨(R u76 Z791 76),(R Z4526 u102 102),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u93 Z1592 93),Z5379,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2463,Z6809,Z2463,Z2463⟩⟩,⟨⟨(R Z295 u102 102),Z3668,Z7800,(R Z295 u102 102)⟩,⟨(R u84 Z1001 84),Z4723,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u36 Z1827 36),Z5492,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2660,Z6930,Z2660,Z2660⟩⟩,⟨⟨Z436,Z3863,Z436,Z436⟩,⟨(R u71 Z1158 71),Z5031,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,(R Z5736 u102 102),Z2030,Z2030⟩,⟨Z2855,(R Z7130 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u93 Z635 93),Z4276,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1365 u28 28),Z5274,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2254,Z5848,Z2254,Z2254⟩,⟨(R u57 Z3034 57),Z7390,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,(R Z7695 u28 28),(R u1 Z40 1)⟩,⟨(R u1 Z819 1),Z4570,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1653 u94 94),Z5398,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2501 u128 128),Z6835,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z3722,Z7830,(R u71 Z320 71)⟩,⟨(R u84 Z1019 84),Z4937,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1871,(R Z5604 u102 102),Z1871,Z1871⟩,⟨(R u84 Z2701 84),Z6976,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u76 Z480 76),(R Z3939 u107 107),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1207 u20 20),Z5055,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5766,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2875,Z7165,Z2875,Z2875⟩⟩,⟨⟨(R Z674 u46 46),Z4308,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u76 Z1423 76),Z5294,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2323,(R Z6721 u28 28),Z2323,Z2323⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7451 u28 28),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3524,(R Z7739 u28 28),Z88⟩,⟨(R Z885 u20 20),(R Z4615 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1700 65),Z5433,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),Z6859,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3784,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1072,Z4959,Z1072,Z1072⟩,⟨Z1923,(R Z5622 u107 107),Z1923,Z1923⟩,⟨Z2755,Z7012,Z2755,Z2755⟩⟩,⟨⟨(R Z545 u107 107),Z4102,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1228,Z5212,Z1228,Z1228⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5797 u107 107),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2914,(R Z7252 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z710 7),Z4354,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5317,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u126 Z2390 126),Z6749,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7526 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3616,(R Z7761 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z928,Z4662,Z928,Z928⟩,⟨(R u36 Z1770 36),Z5471,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2619,Z6879,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z369 71),Z3827,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1123 u94 94),(R Z5009 u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1992 7),Z5647,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2825,Z7045,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z591 76),Z4223,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u30 Z1294 30),Z5245,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2198,Z5819,Z2198,Z2198⟩,⟨(R u121 Z2956 121),Z7301,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4443,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,Z5350,Z1553,Z1553⟩,⟨Z2429,Z6780,Z2429,Z2429⟩,⟨Z3352,(R Z7593 u28 28),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3373,Z7609,(R u1 Z9 1)⟩,⟨Z762,Z4455,Z762,Z762⟩,⟨(R Z1577 u29 29),(R Z5366 u102 102),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2441,Z6787,Z2441,Z2441⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3645,(R Z7766 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z945 84),Z4672,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5477 u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2632,Z6893,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z395 1),Z3833,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1129,Z5018,Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z5652,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2830,Z7075,Z2830,Z2830⟩⟩,⟨⟨(R u76 Z596 76),Z4243,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1338 u122 122),(R Z5261 u102 102),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2210,Z5830,Z2210,Z2210⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7340,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3422,(R Z7650 u28 28),(R u65 Z28 65)⟩,⟨Z798,(R Z4542 u102 102),Z798,Z798⟩,⟨Z1604,(R Z5385 u107 107),Z1604,Z1604⟩,⟨(R (R Z2480 u46 46) u64 64),Z6814,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z3677,Z7810,(R u7 Z304 7)⟩,⟨(R u84 Z1008 84),Z4924,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u36 Z1832 36),Z5502,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2665,Z6954,Z2665,Z2665⟩⟩,⟨⟨(R Z461 u12 12),Z3880,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1169 71),Z5037,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,(R Z5749 u102 102),Z2044,Z2044⟩,⟨Z2860,Z7145,Z2860,Z2860⟩⟩,⟨⟨Z652,Z4288,Z652,Z652⟩,⟨Z1379,(R Z5280 u107 107),Z1379,Z1379⟩,⟨(R u76 Z2284 76),Z5863,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u121 Z3057 121),Z7416,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3475,Z7713,(R u1 Z45 1)⟩,⟨(R u65 Z840 65),(R Z4591 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,Z5408,Z1659,Z1659⟩,⟨Z2507,(R Z6845 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z326 71),Z3739,Z7840,(R u71 Z326 71)⟩,⟨Z1030,Z4944,Z1030,Z1030⟩,⟨Z1893,Z5609,Z1893,Z1893⟩,⟨Z2719,Z6986,Z2719,Z2719⟩⟩,⟨⟨Z485,Z4056,Z485,Z485⟩,⟨(R u84 Z1215 84),Z5198,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2095 57),Z5780,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2885,Z7195,Z2885,Z2885⟩⟩,⟨⟨Z685,(R Z4325 u102 102),Z685,Z685⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5304,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2336,Z6731,Z2336,Z2336⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7466,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3546,(R Z7746 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u114 Z899 114),Z4635,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1712,Z5439,Z1712,Z1712⟩,⟨(R u114 Z2598 114),Z6865,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u7 Z342 7),Z3803,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1082,(R Z4982 u107 107),Z1082,Z1082⟩,⟨(R (R Z1945 u46 46) u54 54),Z5628,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2766 u125 125),Z7020,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u76 Z578 76),Z4116,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u57 Z1250 57),Z5219,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2173,(R Z5807 u107 107),Z2173,Z2173⟩,⟨(R Z2926 u128 128),Z7268,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4365,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5324,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2403,Z6760,Z2403,Z2403⟩,⟨Z3319,Z7549,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3380,Z7616,(R u1 Z14 1)⟩,⟨(R Z781 u12 12),Z4464,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u93 Z1583 93),(R Z5371 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2450 u107 107),Z6791,(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨Z268,Z3653,Z7780,Z268⟩,⟨(R u84 Z952 84),Z4703,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u36 Z1820 36),Z5481,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2640,Z6919,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z421 65),Z3840,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1139 7),(R Z5022 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),(R (R Z5718 u102 102) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2838,(R Z7097 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R Z620 u29 29),Z4248,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1353,(R Z5266 u102 102),Z1353,Z1353⟩,⟨Z2243,Z5834,Z2243,Z2243⟩,⟨(R u57 Z3021 57),(R Z7358 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3428,Z7680,(R u65 Z32 65)⟩,⟨(R u76 Z802 76),(R Z4550 u102 102),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1614,(R Z5389 u107 107),Z1614,Z1614⟩,⟨Z2485,Z6821,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z310 7),Z3708,Z7819,(R u7 Z310 7)⟩,⟨(R u84 Z1012 84),Z4929,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u36 Z1836 36),Z5506,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u36 Z2674 36),Z6964,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u76 Z470 76),Z3884,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u71 Z1175 71),Z5041,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2064,(R Z5754 u107 107),Z2064,Z2064⟩,⟨Z2865,Z7150,Z2865,Z2865⟩⟩,⟨⟨Z657,Z4299,Z657,Z657⟩,⟨Z1388,(R Z5284 u107 107),Z1388,Z1388⟩,⟨Z2310,Z5867,Z2310,Z2310⟩,⟨(R (R Z3092 u58 58) u64 64),Z7436,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3498,Z7723,(R u65 Z65 65)⟩,⟨(R u65 Z851 65),(R Z4602 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1678 1),Z5412,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6849,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3757,Z7846,(R u71 Z330 71)⟩,⟨(R u93 Z1051 93),Z4949,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1909,Z5614,Z1909,Z1909⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6995 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z512,(R Z4079 u102 102),Z512,Z512⟩,⟨(R u84 Z1221 84),Z5203,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2119 121),Z5787,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7220,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4335 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u76 Z1432 76),Z5308,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2345 u125 125),Z6739,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7472,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3564,(R Z7751 u28 28),Z141⟩,⟨(R u114 (R u84 Z905 84) 114),Z4646,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R Z1737 u50 50),(R Z5460 u102 102),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6869,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨(R u71 Z362 71),Z3818,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1103,Z4987,Z1103,Z1103⟩,⟨(R (R Z1950 u46 46) u54 54),Z5633,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2771 u125 125),Z7024,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 Z582 76),Z4192,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u121 Z1271 121),Z5237,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2183 u122 122),(R Z5811 u107 107),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2939 57),Z7276,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4429,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5342,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2407,(R Z6769 u28 28),Z2407,Z2407⟩,⟨Z3326,(R Z7578 u28 28),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3386,Z7630,(R u65 Z19 65)⟩,⟨Z787,(R Z4522 u102 102),Z787,Z787⟩,⟨Z1589,Z5375,Z1589,Z1589⟩,⟨Z2454,Z6806,Z2454,Z2454⟩⟩,⟨⟨Z287,Z3663,Z7790,Z287⟩,⟨(R u84 Z998 84),Z4713,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u36 Z1824 36),Z5489,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2647,Z6925,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z428 65),Z3860,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1146 7),(R Z5027 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R Z5725 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2852,Z7120,Z2852,Z2852⟩⟩,⟨⟨Z629,Z4263,Z629,Z629⟩,⟨(R Z1362 u28 28),Z5270,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2248,Z5845,Z2248,Z2248⟩,⟨(R u57 Z3031 57),Z7378,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3445,(R Z7690 u28 28),(R u1 Z37 1)⟩,⟨Z811,(R Z4555 u107 107),Z811,Z811⟩,⟨Z1638,Z5394,Z1638,Z1638⟩,⟨Z2493,Z6831,Z2493,Z2493⟩⟩,⟨⟨(R u7 Z317 7),Z3716,Z7825,(R u7 Z317 7)⟩,⟨(R u84 Z1016 84),Z4934,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u36 Z1842 36),(R Z5600 u102 102),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u114 (R u84 Z2696 84) 114),Z6970,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨(R u76 Z477 76),Z3915,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1198,Z5052,Z1198,Z1198⟩,⟨(R (R Z2079 u100 100) u102 102),Z5761,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2872,Z7156,Z2872,Z2872⟩⟩,⟨⟨(R u30 Z664 30),Z4304,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1392,Z5290,Z1392,Z1392⟩,⟨(R (R Z2319 u46 46) u61 61),Z5871,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3107,(R Z7446 u28 28),Z3107,Z3107⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R Z7736 u28 28),(R u65 Z69 65)⟩,⟨Z859,(R Z4610 u107 107),Z859,Z859⟩,⟨(R u65 Z1694 65),Z5416,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),Z6856,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z334,Z3761,Z334,Z334⟩,⟨(R u93 Z1058 93),Z4956,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1920 u102 102),(R Z5618 u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2745 u61 61),Z7002,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u76 Z520 76),Z4089,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u84 Z1225 84),Z5207,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2136,(R Z5793 u107 107),Z2136,Z2136⟩,⟨Z2908,(R Z7249 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R Z704 u94 94),Z4350,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5312,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u126 Z2380 126),Z6744,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3256,Z7508,Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z194,Z3610,(R Z7757 u28 28),Z194⟩,⟨(R u114 Z909 114),Z4655,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1765,Z5466,Z1765,Z1765⟩,⟨(R (R u114 Z2612 114) u122 122),Z6876,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z3824,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1114,(R (R Z5003 u102 102) u107 107),Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z5637,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z7029,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u76 Z587 76),Z4215,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5242,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2188 u122 122),(R Z5815 u107 107),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2947 57),Z7295,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4435 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5347,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2413,Z6775,Z2413,Z2413⟩,⟨Z3339,(R Z7590 u28 28),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,Z7641,(R u65 Z23 65)⟩,⟨Z794,(R Z4527 u102 102),Z794,Z794⟩,⟨(R u93 Z1594 93),Z5380,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2472,Z6810,Z2472,Z2472⟩⟩,⟨⟨(R Z296 u102 102),Z3671,Z7801,(R Z296 u102 102)⟩,⟨(R u84 Z1002 84),Z4727,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u36 Z1828 36),Z5493,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2661,(R Z6936 u28 28),Z2661,Z2661⟩⟩,⟨⟨Z440,Z3864,Z440,Z440⟩,⟨(R u71 Z1161 71),Z5032,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2035 36),(R Z5737 u102 102),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2856,(R Z7132 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u93 Z637 93),(R Z4279 u107 107),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1366 u28 28),Z5275,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u36 Z2256 36),Z5849,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u121 Z3045 121),Z7404,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3469,(R Z7696 u28 28),(R u1 Z41 1)⟩,⟨(R u1 Z821 1),Z4571,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5399,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2503 u128 128),(R Z6840 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z3733,Z7832,(R u71 Z321 71)⟩,⟨(R u84 Z1020 84),Z4939,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1874,(R Z5605 u102 102),Z1874,Z1874⟩,⟨(R u114 Z2703 114),Z6978,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u76 Z481 76),Z3947,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u84 Z1209 84),Z5056,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2083,Z5770,Z2083,Z2083⟩,⟨Z2876,Z7166,Z2876,Z2876⟩⟩,⟨⟨Z679,Z4311,Z679,Z679⟩,⟨Z1424,Z5295,Z1424,Z1424⟩,⟨Z2325,Z6723,Z2325,Z2325⟩,⟨(R (R Z3120 u122 122) u128 128),Z7454,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3527,(R Z7741 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z4618 u107 107),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u65 Z1701 65),(R Z5434 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),Z6860,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3786,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1076,Z4962,Z1076,Z1076⟩,⟨Z1925,(R Z5623 u107 107),Z1925,Z1925⟩,⟨Z2757,Z7016,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z573 76),Z4103,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1232,(R Z5213 u107 107),Z1232,Z1232⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5798 u107 107),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2916,(R Z7253 u28 28),Z2916,Z2916⟩⟩,⟨⟨(R u7 Z713 7),Z4355,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1484 93),(R Z5318 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2393 126),(R Z6754 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7527 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3627,(R Z7762 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z938 u20 20),Z4663,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z1773 36),Z5472,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2620,Z6880,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z370 71),Z3828,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1124 u94 94),(R Z5010 u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1993 7),Z5648,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2826,Z7046,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z592 76),Z4227,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u30 Z1305 30),Z5246,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2204,Z5820,Z2204,Z2204⟩,⟨(R u121 Z2957 121),Z7314,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4450,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1560,Z5351,Z1560,Z1560⟩,⟨Z2430,Z6782,Z2430,Z2430⟩,⟨Z3353,(R Z7594 u28 28),Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37784 ok37784)
