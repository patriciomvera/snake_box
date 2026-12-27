import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s17867 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978477548437532) (lf 90117) (lf 90117)) (node (lf 837765199746654346) (lf 8191029983444245594120) (lf 837765199746654346) (lf 837765199746654346)) (lf 14295916741) (lf 3375405)) (node (node (lf 1155085) (lf 7527172400960118521908) (lf 1155085) (lf 1155085)) (node (lf 93696104703966975552176150) (lf 891789699013197836) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1843297) (lf 3252619)) (node (node (lf 954862087250788484) (lf 963872583295090746) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 14161600707) (lf 891800693055733792) (lf 14161600707) (lf 14161600707)) (lf 1630363545429098538) (lf 100064886784054)) (node (node (lf 87046201075363972919787536) (lf 963880279876485192) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729259970569) (lf 999903577189843006) (lf 57729259970569) (lf 57729259970569)) (lf 16712130743) (lf 8412417942723020161048))) (node (node (node (lf 1204363) (lf 9150620974244193681436) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486564) (lf 8191246156226359771144) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1108007568553951382) (lf 3359031)) (node (node (lf 1695889) (lf 9150620987438333214772) (lf 1695889) (lf 1695889)) (node (lf 66524279119897) (lf 7010591492808599076886) (lf 66524279119897) (lf 66524279119897)) (lf 7181492323) (lf 954846692946640920)) (node (node (lf 31337759301641) (lf 1008918473160097856) (lf 31337759301641) (lf 31337759301641)) (node (lf 125908377182403) (lf 90166933520420) (lf 125908377182403) (lf 125908377182403)) (lf 132507192058063) (lf 117656804573248)) (node (node (lf 12013887651) (lf 9150611993433217990732) (lf 12013887651) (lf 12013887651)) (node (lf 13758980291) (lf 999907975907491910) (lf 13758980291) (lf 13758980291)) (lf 2007277) (lf 810731504266543128))) (node (node (node (lf 11074117765) (lf 94565114052652) (lf 11074117765) (lf 11074117765)) (node (lf 1369155863667154960) (lf 7453178237092054122508) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 66526426865737) (lf 3342673)) (node (node (lf 10805715085) (lf 1008906378532094006) (lf 10805715085) (lf 10805715085)) (node (lf 1414164371814563866) (lf 6272613645666841002010) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1099004218327990436) (lf 85770362912779)) (node (node (lf 1269787) (lf 1080981565829988416) (lf 1269787) (lf 1269787)) (node (lf 56630687899719) (lf 855777393594843178) (lf 56630687899719) (lf 56630687899719)) (lf 974931) (lf 1026930672914726923)) (node (node (lf 1368103) (lf 116556689129556) (lf 1368103) (lf 1368103)) (lf 5436465227) (lf 925793) (lf 83571339952152))) (node (node (node (lf 9740205143287027277830) (lf 9150404814656219037748) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12550824083) (lf 765688908372852748) (lf 12550824083) (lf 12550824083)) (lf 1810645) (lf 3539301)) (node (node (lf 12147990675) (lf 1035927978309894198) (lf 12147990675) (lf 12147990675)) (node (lf 69823350956087) (lf 747685504442744864) (lf 69823350956087) (lf 69823350956087)) (lf 1071983720075411622) (lf 94566456066059)) (node (node (lf 14832345243) (lf 1117019159478976576) (lf 14832345243) (lf 14832345243)) (node (lf 1646665) (lf 909828285704781880) (lf 1646665) (lf 1646665)) (lf 2040053) (lf 123153758814219)) (node (node (lf 12416589989) (lf 1117015861346893920) (lf 12416589989) (lf 12416589989)) (lf 1728595) (lf 3326235) (lf 9150593950447406153752)))) (node (node (node (node (lf 548875) (lf 8265060165114212745244) (lf 548875) (lf 548875)) (node (lf 26941055131685) (lf 7453250292487068925960) (lf 26941055131685) (lf 26941055131685)) (lf 48934106587159) (lf 3522861)) (node (node (lf 6346382602072256233604) (lf 900818889976905780) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9076653869361651925142) (lf 909804097522712588) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510338081) (lf 3473785)) (node (node (lf 100615582834835) (lf 1035930177333149754) (lf 100615582834835) (lf 100615582834835)) (node (lf 8338874188302428700867) (lf 999887084515426336) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175177933) (lf 1080963973643681803)) (node (node (lf 88521156264080) (lf 9150611991234194735176) (lf 88521156264080) (lf 88521156264080)) (node (lf 57730333745161) (lf 891820483728162884) (lf 57730333745161) (lf 57730333745161)) (lf 1117028512710705334) (lf 9150287705672744402968))) (node (node (node (lf 1597587) (lf 6863008545114027376684) (lf 1597587) (lf 1597587)) (node (lf 11879702695) (lf 999873890375893000) (lf 11879702695) (lf 11879702695)) (lf 48934106603593) (lf 3359035)) (node (node (lf 1695879) (lf 1116991672091082804) (lf 1695879) (lf 1695879)) (node (lf 101717107974297) (lf 855766398478565398) (lf 101717107974297) (lf 101717107974297)) (lf 15504007363) (lf 1026904284635267083)) (node (node (lf 48932092846089) (lf 112158642372672) (lf 48932092846089) (lf 48932092846089)) (node (lf 117111478853765) (lf 8781505954281794551846) (lf 117111478853765) (lf 117111478853765)) (lf 1080995317645164718) (lf 125351036977163)) (node (node (lf 55528357404707) (lf 1117004866230616140) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535388921925) (lf 1071978764487688286) (lf 44535388921925) (lf 44535388921925)) (lf 1810621) (lf 837753097870065688))) (node (node (node (lf 13221798021) (lf 9150485875051465343020) (lf 13221798021) (lf 13221798021)) (node (lf 16174686353) (lf 7453205258689818394636) (lf 16174686353) (lf 16174686353)) (lf 53332287234073) (lf 3473749)) (node (node (lf 11879587985) (lf 1080963973643763766) (lf 11879587985) (lf 11879587985)) (node (lf 855787295844221082) (lf 7305676349792728727578) (lf 855787295844221082) (lf 855787295844221082)) (lf 61029942616135) (lf 94567328645164)) (node (node (lf 12550627475) (lf 1035951066443415616) (lf 12550627475) (lf 12550627475)) (node (lf 118210990497987) (lf 909820589123387434) (lf 118210990497987) (lf 118210990497987)) (lf 679987) (lf 1080976068271767563)) (node (node (lf 12282290339) (lf 1008923972731666518) (lf 12282290339) (lf 12282290339)) (lf 13893198023) (lf 3195139) (lf 918817895323631640))) (node (node (node (lf 13490069641) (lf 837768495193604148) (lf 13490069641) (lf 13490069641)) (node (lf 169328347856932) (lf 7010555458514021908492) (lf 169328347856932) (lf 169328347856932)) (lf 15101305037) (lf 3342697)) (node (node (lf 12147990681) (lf 900822184887844922) (lf 12147990681) (lf 12147990681)) (node (lf 12819316918) (lf 7305703374689027883040) (lf 12819316918) (lf 12819316918)) (lf 62129454243941) (lf 900818886352863243)) (node (node (lf 121506840682637) (lf 8456585280) (lf 121506840682637) (lf 121506840682637)) (node (lf 40136939708425) (lf 7305793463174249873470) (lf 40136939708425) (lf 40136939708425)) (lf 8523817079) (lf 1117018060974129252)) (node (node (lf 828759099600830600) (lf 1117018059967381604) (lf 828759099600830600) (lf 828759099600830600)) (lf 1745107) (lf 3522845) (lf 1080947481909264408)))) (node (node (node (node (lf 1138821) (lf 8265105201110486532124) (lf 1138821) (lf 1138821)) (node (lf 1351106279510458380) (lf 7305766411889671651336) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 47834326425623) (lf 3309873)) (node (node (lf 7527046286980775231620) (lf 7896161325630509187124) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737953558581) (lf 7010483406417541988374) (lf 35737953558581) (lf 35737953558581)) (lf 123709958095008) (lf 3219847)) (node (node (lf 963853893275631750) (lf 963880277192015936) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 46734412161093) (lf 7453250307880231714852) (lf 46734412161093) (lf 46734412161093)) (lf 15906480301) (lf 1080966172666970123)) (node (node (lf 2617548835) (lf 1035937873914544200) (lf 2617548835) (lf 2617548835)) (node (lf 13490503876) (lf 107759119499332) (lf 13490503876) (lf 13490503876)) (lf 8121032793) (lf 9150359763266782461976))) (node (node (node (lf 4630585349) (lf 837764092986343468) (lf 4630585349) (lf 4630585349)) (node (lf 12819226795) (lf 6493929530858903093260) (lf 12819226795) (lf 12819226795)) (lf 66526963769431) (lf 3506491)) (node (node (lf 3288473613) (lf 8412553067204515938358) (lf 3288473613) (lf 3288473613)) (node (lf 136901614297241) (lf 882787996242837526) (lf 136901614297241) (lf 136901614297241)) (lf 57731139264581) (lf 774704907143184412)) (node (node (lf 10268893321) (lf 1035944469373550656) (lf 10268893321) (lf 10268893321)) (node (lf 8412670172896167502018) (lf 999890383050309670) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1974385) (lf 131948912050187)) (node (node (lf 12148056227) (lf 963886876946251860) (lf 12148056227) (lf 12148056227)) (lf 1495239061920104460) (lf 69826438225983) (lf 954846689523925016))) (node (node (node (lf 581639) (lf 954857687458938924) (lf 581639) (lf 581639)) (node (lf 12282405043) (lf 7010501415318493364236) (lf 12282405043) (lf 12282405043)) (lf 14966939803) (lf 3408215)) (node (node (lf 1269907) (lf 918834387998048310) (lf 1269907) (lf 1269907)) (node (lf 12685107373) (lf 828746999737548826) (lf 12685107373) (lf 12685107373)) (lf 108203214782563847118798918) (lf 954857684640038923)) (node (node (lf 1279039888305635340) (lf 123153758814272) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 127008023060679) (lf 855780692129726512) (lf 127008023060679) (lf 127008023060679)) (lf 2007219) (lf 1008922874092453972)) (node (node (lf 15503646887) (lf 117656200757334) (lf 15503646887) (lf 15503646887)) (lf 16040714439) (lf 3178761) (lf 954846692342661144))) (node (node (node (lf 106507) (lf 963869282075672628) (lf 106507) (lf 106507)) (node (lf 12416622757) (lf 7231979437793722482700) (lf 12416622757) (lf 12416622757)) (lf 14832738461) (lf 3457387)) (node (node (lf 14295670937) (lf 1008908577555349562) (lf 14295670937) (lf 14295670937)) (node (lf 35738356162593) (lf 7231979448788838760480) (lf 35738356162593) (lf 35738356162593)) (lf 62129454243913) (lf 1026919677798285323)) (node (node (lf 6375858207) (lf 8486421118188385828936) (lf 6375858207) (lf 6375858207)) (node (lf 57730333745223) (lf 891817185193279550) (lf 57730333745223) (lf 57730333745223)) (lf 8523800679) (lf 136348770959466)) (node (node (lf 101166882275464) (lf 9150666050922397696102) (lf 101166882275464) (lf 101166882275464)) (lf 14430134467) (lf 3227941) (lf 810733699129049116)))) (node (node (node (node (lf 1138823) (lf 1008892085552283676) (lf 1138823) (lf 1138823)) (node (lf 130303739125901) (lf 882780299661443080) (lf 130303739125901) (lf 130303739125901)) (lf 103367511432038939215052822) (lf 3424565)) (node (node (lf 9961593097067841011718) (lf 9150548929844295155764) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 66524816023607) (lf 6493992586751244533782) (lf 66524816023607) (lf 66524816023607)) (lf 1859683) (lf 819738704125280280)) (node (node (lf 1253401) (lf 1080973869248479296) (lf 1253401) (lf 1253401)) (node (lf 117111478853827) (lf 891802891542118436) (lf 117111478853827) (lf 117111478853827)) (lf 69826572574827) (lf 109960223064128)) (node (node (lf 15235063971) (lf 8486457149184428113996) (lf 15235063971) (lf 15235063971)) (node (lf 13490503816) (lf 108858631127110) (lf 13490503816) (lf 13490503816)) (lf 16712122612) (lf 810731500105793560))) (node (node (node (lf 1122437) (lf 954857684640202796) (lf 1122437) (lf 1122437)) (node (lf 1450033) (lf 675616916899020812) (lf 1450033) (lf 1450033)) (lf 66526426882073) (lf 3293511)) (node (node (lf 3288604689) (lf 900819985864589366) (lf 3288604689) (lf 3288604689)) (node (lf 1116994424628740248) (lf 999881586957221910) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 1603336999258325028) (lf 85771235622940)) (node (node (lf 12416458905) (lf 1008923970718318656) (lf 12416458905) (lf 12416458905)) (node (lf 8412670172895966150788) (lf 7453277332776530870314) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175186156) (lf 9329164352)) (node (node (lf 12148056197) (lf 9150611997831264501844) (lf 12148056197) (lf 12148056197)) (lf 1062962225558880396) (lf 1040449) (lf 1035911484024553496))) (node (node (node (lf 1630343) (lf 9150620983040286703660) (lf 1630343) (lf 1630343)) (node (lf 12550856883) (lf 7231889365801174908940) (lf 12550856883) (lf 12550856883)) (lf 122060556288154) (lf 3391845)) (node (node (lf 14161207443) (lf 963870384271835190) (lf 14161207443) (lf 14161207443)) (node (lf 12684992669) (lf 7305649331493499338784) (lf 12684992669) (lf 12684992669)) (lf 135805726941383) (lf 1080958476085461003)) (node (node (lf 10805813403) (lf 1117018059967332416) (lf 10805813403) (lf 10805813403)) (node (lf 8486430125394151096454) (lf 96764003287088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1859795) (lf 1008923973604081750)) (node (node (lf 11879637157) (lf 1035951068054077536) (lf 11879637157) (lf 11879637157)) (lf 44535388905489) (lf 3162383) (lf 8412724187497681911832))) (node (node (node (lf 1155211) (lf 98963160563764) (lf 1155211) (lf 1155211)) (node (lf 31339772698647) (lf 882782498684698636) (lf 31339772698647) (lf 31339772698647)) (lf 15101321423) (lf 3359091)) (node (node (lf 14295670917) (lf 102263037624378) (lf 14295670917) (lf 14295670917)) (node (lf 13624713411) (lf 882793493800976416) (lf 13624713411) (lf 13624713411)) (lf 66527500738633) (lf 1116991672963498036)) (node (node (lf 35736342732825) (lf 9150539933640156676168) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729796874309) (lf 8781541996272953114686) (lf 57729796874309) (lf 57729796874309)) (lf 7986798647) (lf 6346382606463792283672)) (node (node (lf 10994520700901422022666) (lf 1117024657439916144) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 1531272257522516036) (lf 3309863) (lf 1026906483658850332))))) (node (node (node (node (node (lf 286725) (lf 85770363207708) (lf 286725) (lf 286725)) (node (lf 837764100167843978) (lf 6272586614173472079880) (lf 837764100167843978) (lf 837764100167843978)) (lf 1098999269653364932) (lf 3440941)) (node (node (lf 42334217805837) (lf 7822320306140008218676) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802505339063) (lf 909804095912099852) (lf 135802505339063) (lf 135802505339063)) (lf 53332690018385) (lf 3375481)) (node (node (lf 954862087519223940) (lf 1008908579568877626) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 15235342531) (lf 891800694129475616) (lf 15235342531) (lf 15235342531)) (lf 1630361895557480490) (lf 900819990092513334)) (node (node (lf 123705863938201) (lf 9150593976835685220424) (lf 123705863938201) (lf 123705863938201)) (node (lf 57730333810761) (lf 104460584681534) (lf 57730333810761) (lf 57730333810761)) (lf 16577781975) (lf 8486204919017992585240))) (node (node (node (lf 1335435) (lf 1116978477951549468) (lf 1335435) (lf 1335435)) (node (lf 8707655931444491223180) (lf 891787499989942280) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1108003719927611542) (lf 3408183)) (node (node (lf 1433739) (lf 1035926878798266420) (lf 1433739) (lf 1433739)) (node (lf 66524816023577) (lf 828744800714293270) (lf 66524816023577) (lf 66524816023577)) (lf 15504023779) (lf 963853892201398296)) (node (node (lf 48929945346057) (lf 1035940071326974016) (lf 48929945346057) (lf 48929945346057)) (node (lf 117111747322053) (lf 7305766428382346068006) (lf 117111747322053) (lf 117111747322053)) (lf 132507192058031) (lf 117657073008704)) (node (node (lf 15235113123) (lf 9150621000632472748108) (lf 15235113123) (lf 15235113123)) (node (lf 13893198019) (lf 8781650087062056714310) (lf 13893198019) (lf 13893198019)) (lf 2007261) (lf 819738699360550936))) (node (node (node (lf 13221601413) (lf 1080958476085624876) (lf 13221601413) (lf 13221601413)) (node (lf 11879702701) (lf 8781343810401557757964) (lf 11879702701) (lf 11879702701)) (lf 48933972287513) (lf 3375445)) (node (node (lf 11879456909) (lf 1026920777310011446) (lf 11879456909) (lf 11879456909)) (node (lf 1414162721943142426) (lf 720660609754202138) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 9003074083391570215076) (lf 810742494416699403)) (node (node (lf 85231410240267290920763402) (lf 1117010363385823296) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 56630687948871) (lf 7453367404769078444074) (lf 56630687948871) (lf 56630687948871)) (lf 974899) (lf 109960223506504)) (node (node (lf 56628540137507) (lf 1080980467258097748) (lf 56628540137507) (lf 56628540137507)) (lf 5436465223) (lf 925761) (lf 9150485864056349065240))) (node (node (node (lf 10268778629) (lf 819754096684089396) (lf 10268778629) (lf 10268778629)) (node (lf 1482805) (lf 8191120057635816423436) (lf 1482805) (lf 1482805)) (lf 1810637) (lf 3359079)) (node (node (lf 14295474323) (lf 100064014712886) (lf 14295474323) (lf 14295474323)) (node (lf 69823216705591) (lf 747685506053357600) (lf 69823216705591) (lf 69823216705591)) (lf 1108012517094375590) (lf 819754091852234763)) (node (node (lf 10805813389) (lf 126452293746752) (lf 10805813389) (lf 10805813389)) (node (lf 44535120453701) (lf 101160975990840) (lf 44535120453701) (lf 44535120453701)) (lf 2007269) (lf 123154631475296)) (node (node (lf 11879620745) (lf 8855473108646722584676) (lf 11879620745) (lf 11879620745)) (lf 5839167571) (lf 3440925) (lf 1026904286380720152)))) (node (node (node (node (lf 548899) (lf 8855355975473992138780) (lf 548899) (lf 548899)) (node (lf 26941055131661) (lf 7010591485112017682440) (lf 26941055131661) (lf 26941055131661)) (lf 52232775721031) (lf 3178801)) (node (node (lf 7526974222789667537028) (lf 7822338320538517733428) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076626847213796245654) (lf 8781559983183671934988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332287299617) (lf 3506553)) (node (node (lf 118209782161559) (lf 1116994970625966138) (lf 118209782161559) (lf 118209782161559)) (node (lf 1613893) (lf 87967910264864) (lf 1613893) (lf 1613893)) (lf 16175177901) (lf 1116992772475125814)) (node (node (lf 123156108116120) (lf 1026930674659786824) (lf 123156108116120) (lf 123156108116120)) (node (lf 99135754527527676485877828) (lf 891820484265033796) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 2039929) (lf 6715389545532692463640))) (node (node (node (lf 1597603) (lf 819749694476828716) (lf 1597603) (lf 1597603)) (node (lf 12819243183) (lf 74773770731528) (lf 12819243183) (lf 12819243183)) (lf 66526426882133) (lf 3391803)) (node (node (lf 1695919) (lf 7822257256844736544822) (lf 1695919) (lf 1695919)) (node (lf 136901614297269) (lf 8191210135125922136086) (lf 136901614297269) (lf 136901614297269)) (lf 15504007331) (lf 1080947480969019403)) (node (node (lf 10330573028833030774806) (lf 963886874261880896) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 125907571875973) (lf 882796792335859750) (lf 125907571875973) (lf 125907571875973)) (lf 131957436039342) (lf 126450682822667)) (node (node (lf 55528894341157) (lf 8265105231896812109908) (lf 55528894341157) (lf 55528894341157)) (lf 44535388921869) (lf 134156258083004) (lf 9150422813661565763608))) (node (node (node (lf 73735) (lf 900814491930394668) (lf 73735) (lf 73735)) (node (lf 3691421747) (lf 720652911562194956) (lf 3691421747) (lf 3691421747)) (lf 66526963769369) (lf 3490133)) (node (node (lf 1204243) (lf 1116992771199598646) (lf 1204243) (lf 1204243)) (node (lf 855787295844155546) (lf 7453250302382673575962) (lf 855787295844155546) (lf 855787295844155546)) (lf 61029942616103) (lf 900814492534374444)) (node (node (lf 837755303000948874) (lf 123152416636992) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 127007083520195) (lf 8191264189316566958122) (lf 127007083520195) (lf 127007083520195)) (lf 1666396739890462770) (lf 112158642372619)) (node (node (lf 15503515811) (lf 9150611998930776129622) (lf 15503515811) (lf 15503515811)) (lf 14966972619) (lf 3318163) (lf 7896161310237346398232))) (node (node (node (lf 13490135177) (lf 900818886352961588) (lf 13490135177) (lf 13490135177)) (node (lf 169328549208100) (lf 7453277316283856453644) (lf 169328549208100) (lf 169328549208100)) (lf 15101304989) (lf 3359083)) (node (node (lf 14295474329) (lf 918836583665762362) (lf 14295474329) (lf 14295474329)) (node (lf 12819316910) (lf 792721500716531744) (lf 12819316910) (lf 12819316910)) (lf 66527500755045) (lf 918833285130780683)) (node (node (lf 8117414157133615939724) (lf 1117024657037197376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933703852103) (lf 882809985938522174) (lf 48933703852103) (lf 48933703852103)) (lf 8121147495) (lf 125352782102539)) (node (node (lf 101166882275492) (lf 9150666049822886068324) (lf 101166882275492) (lf 101166882275492)) (lf 14295916739) (lf 3178785) (lf 1116976278928293912)))) (node (node (node (node (lf 1204357) (lf 9150548916650155622428) (lf 1204357) (lf 1204357)) (node (lf 1351104630041640972) (lf 855758701360300040) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 52232641372183) (lf 3326257)) (node (node (lf 139275) (lf 8412670159695316156468) (lf 139275) (lf 139275)) (node (lf 31339772813337) (lf 720658409657204758) (lf 31339772813337) (lf 31339772813337)) (lf 123709958095008) (lf 3416479)) (node (node (lf 7896026202252887867526) (lf 1008916274136809536) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 55530505183301) (lf 7010555471708161441828) (lf 55530505183301) (lf 55530505183301)) (lf 1080994217999302828) (lf 1116994971498381370)) (node (node (lf 2885984291) (lf 9150666034429723279432) (lf 2885984291) (lf 2885984291)) (node (lf 110514207752328) (lf 107759119564868) (lf 110514207752328) (lf 110514207752328)) (lf 8121032761) (lf 774702707247513624))) (node (node (node (lf 2483134469) (lf 837764097147093036) (lf 2483134469) (lf 2483134469)) (node (lf 16040452267) (lf 7231799293808627335180) (lf 16040452267) (lf 16040452267)) (lf 53332287348761) (lf 3350935)) (node (node (lf 5435957261) (lf 8486340043499488362550) (lf 5435957261) (lf 5435957261)) (node (lf 12416622745) (lf 891795196571336726) (lf 12416622745) (lf 12416622745)) (lf 57731139018789) (lf 810733698323546123)) (node (node (lf 12416393367) (lf 1080980466318344256) (lf 12416393367) (lf 12416393367)) (node (lf 7822338331541218279556) (lf 999890383721447462) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 62129856913457) (lf 136347495432203)) (node (node (lf 15369281699) (lf 9150593983432754987092) (lf 15369281699) (lf 15369281699)) (lf 1495237412451287052) (lf 1040505) (lf 963853888912883736))) (node (node (node (lf 1122439) (lf 9150548925446248644652) (lf 1122439) (lf 1122439)) (node (lf 12550840499) (lf 7453223273088327909388) (lf 12550840499) (lf 12550840499)) (lf 14161633435) (lf 3342687)) (node (node (lf 1466515) (lf 9150539923744552026166) (lf 1466515) (lf 1466515)) (node (lf 12685107357) (lf 7231979445490303877146) (lf 12685107357) (lf 12685107357)) (lf 108203214755541699262988326) (lf 963864884028997643)) (node (node (lf 1279039888305635340) (lf 1035953265466703936) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 127008023044291) (lf 882802289893998640) (lf 127008023044291) (lf 127008023044291)) (lf 2023651) (lf 116555346771979)) (node (node (lf 100617059360931) (lf 1080981566769725526) (lf 100617059360931) (lf 100617059360931)) (lf 16040845519) (lf 3227913) (lf 8265105198911463276568))) (node (node (node (lf 221195) (lf 1008905279020466228) (lf 221195) (lf 221195)) (node (lf 12685058213) (lf 7453340366678639755276) (lf 12685058213) (lf 12685058213)) (lf 1826911) (lf 3506539)) (node (node (lf 12147990661) (lf 1026922976333267002) (lf 12147990661) (lf 12147990661)) (node (lf 35737953509409) (lf 855771895499833376) (lf 35737953509409) (lf 35737953509409)) (lf 66527500755017) (lf 98963160465419)) (node (node (lf 1318945) (lf 9150503904843137646664) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 891817185730150462) (lf 48933166964745) (lf 48933166964745)) (lf 8523800663) (lf 131949851967499)) (node (node (lf 101166882259080) (lf 1117019159881777254) (lf 101166882259080) (lf 101166882259080)) (lf 14430134419) (lf 3162407) (lf 9150395794262824747036)))) (node (node (node (node (lf 1204359) (lf 8855446047466539712540) (lf 1204359) (lf 1204359)) (node (lf 97318390243469) (lf 882780300735184904) (lf 97318390243469) (lf 97318390243469)) (lf 103367511432038389123694614) (lf 3473717)) (node (node (lf 1187979) (lf 9150593965840568942644) (lf 1187979) (lf 1187979)) (node (lf 66524279136281) (lf 7305658333195195957270) (lf 66524279136281) (lf 66524279136281)) (lf 6913040483) (lf 819738698689216523)) (node (node (lf 18143619768329) (lf 1117002666804314176) (lf 18143619768329) (lf 18143619768329)) (node (lf 125907571876035) (lf 891802892078989348) (lf 125907571876035) (lf 125907571876035)) (lf 69826572574823) (lf 109960491499584)) (node (node (lf 11476983971) (lf 9150539935839179931724) (lf 11476983971) (lf 11476983971)) (node (lf 13490487432) (lf 999907975236354118) (lf 13490487432) (lf 13490487432)) (lf 136905708437688) (lf 7379508360984463310872))) (node (node (node (lf 11074084997) (lf 963864884029161516) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446957) (lf 6125012663782550487052) (lf 62126769446957) (lf 62126769446957)) (lf 53332287332425) (lf 3490121)) (node (node (lf 5436088337) (lf 918834384642506806) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 999881586957287446) (lf 1531963) (lf 1531963)) (lf 1603338648727093284) (lf 1008892084880637963)) (node (node (lf 12416393353) (lf 1026938369496236096) (lf 12416393353) (lf 12416393353)) (node (lf 8412670172896167501956) (lf 7010591503803715354666) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 132507124990128) (lf 954873081225707592)) (node (node (lf 15369412773) (lf 1026937271729553492) (lf 15369412773) (lf 15369412773)) (lf 1062970472097464460) (lf 991345) (lf 83569997774872))) (node (node (node (lf 1122313) (lf 1116987274044571692) (lf 1122313) (lf 1122313)) (node (lf 12282388643) (lf 7305676342096147333132) (lf 12282388643) (lf 12282388643)) (lf 120960373571738) (lf 3424613)) (node (node (lf 14161240211) (lf 1008906380545622070) (lf 14161240211) (lf 14161240211)) (node (lf 851282596235411612) (lf 738678305187987488) (lf 851282596235411612) (lf 851282596235411612)) (lf 135805726941351) (lf 1116987274648551468)) (node (node (lf 103914654638235) (lf 125352782102592) (lf 103914654638235) (lf 103914654638235)) (node (lf 8486466154191170060422) (lf 855785090176237624) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1859763) (lf 1026943867054456843)) (node (node (lf 11208532105) (lf 1117015860944126048) (lf 11208532105) (lf 11208532105)) (lf 62128917192777) (lf 3211535) (lf 8486511163792654336024))) (node (node (node (lf 1269899) (lf 1080962874132135988) (lf 1269899) (lf 1269899)) (node (lf 34638307581975) (lf 7453376395475658784780) (lf 34638307581975) (lf 34638307581975)) (lf 123710025162959) (lf 3391859)) (node (node (lf 810733705035399300) (lf 8412670162993851039802) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 14161584323) (lf 882793494874718240) (lf 14161584323) (lf 14161584323)) (lf 66528037642313) (lf 98964502642699)) (node (node (lf 53328528777241) (lf 954873080621727816) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120437257) (lf 104459510874174) (lf 44535120437257) (lf 44535120437257)) (lf 7986667575) (lf 6641530511643681980440)) (node (node (lf 102815948431523) (lf 6272523563778688778248) (lf 102815948431523) (lf 102815948431523)) (lf 186922882998354) (lf 3326247) (lf 1035913683047809052))))) (node (node (node (node (node (lf 548869) (lf 8265042150715703230492) (lf 548869) (lf 548869)) (node (lf 837765199679471754) (lf 7010483398720960593928) (lf 837765199679471754) (lf 837765199679471754)) (lf 1761367) (lf 3457325)) (node (node (lf 81000834017446539126980612) (lf 8412616116499787612212) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010591510958326464662) (lf 909804096448970764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53332690018337) (lf 3408249)) (node (node (lf 954862087519273092) (lf 9150611983537613340730) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 14161633475) (lf 8781541979780278698016) (lf 14161633475) (lf 14161633475)) (lf 13355938164155175485482) (lf 1008906378532012043)) (node (node (lf 123705863938193) (lf 8486529204579442917448) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933703852041) (lf 1071961172301512766) (lf 48933703852041) (lf 48933703852041)) (lf 16577781943) (lf 702645111867277336))) (node (node (node (lf 1597579) (lf 9150395803058917769260) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488437388) (lf 74772696924168) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1108007568553853078) (lf 3424567)) (node (node (lf 1695883) (lf 98964503085108) (lf 1695883) (lf 1695883)) (node (lf 11511056563710617616408) (lf 8191183113528157863958) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 15369789635) (lf 1008889888475185176)) (node (node (lf 48932092846103) (lf 112157300195392) (lf 48932092846103) (lf 48932092846103)) (node (lf 112713432342661) (lf 855775194571587622) (lf 112713432342661) (lf 112713432342661)) (lf 131957436235982) (lf 123151745286151)) (node (node (lf 8338730055520019054755) (lf 1035940072937799756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 111057654448202) (lf 927853687049044106) (lf 927853687049044106)) (lf 1941725) (lf 8855256894083166552088))) (node (node (node (lf 1351813) (lf 1116987273641459756) (lf 1351813) (lf 1351813)) (node (lf 16174686383) (lf 6272613637970259607564) (lf 16174686383) (lf 16174686383)) (lf 66526426865689) (lf 3391829)) (node (node (lf 10805715081) (lf 1035927976698970166) (lf 10805715081) (lf 10805715081)) (node (lf 105015911211163) (lf 6494019610548032061466) (lf 105015911211163) (lf 105015911211163)) (lf 1099008066820014244) (lf 819749693805658123)) (node (node (lf 10537361555) (lf 117656200593472) (lf 10537361555) (lf 10537361555)) (node (lf 98530627489893313900199942) (lf 882798991359115306) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 811091) (lf 1026932871938015243)) (node (node (lf 1324087979878400006) (lf 1117009264277127252) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 5302214727) (lf 794689) (lf 900803496814116888))) (node (node (node (lf 13490004101) (lf 837768491032854580) (lf 13490004101) (lf 13490004101)) (node (lf 1387139475112869924) (lf 765688909446594572) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 1810589) (lf 3408231)) (node (node (lf 14295670931) (lf 1080963974583681078) (lf 14295670931) (lf 14295670931)) (node (lf 105015911309487) (lf 7305676353091263610912) (lf 105015911309487) (lf 105015911309487)) (lf 1108016365720617126) (lf 837768490630152203)) (node (node (lf 12684894365) (lf 131948912394304) (lf 12684894365) (lf 12684894365)) (node (lf 48933166964805) (lf 999900278654959672) (lf 48933166964805) (lf 48933166964805)) (lf 2007253) (lf 125351439925259)) (node (node (lf 12416491657) (lf 9150621013826612281444) (lf 12416491657) (lf 12416491657)) (lf 5839151123) (lf 3473693) (lf 9150620972045170425880)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150539909450900865052) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 8191183105831576469512) (lf 24741897609229) (lf 24741897609229)) (lf 52232775720983) (lf 3211569)) (node (node (lf 7527046280383705464964) (lf 8412634130898297126964) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651826838) (lf 999876089399083020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510223393) (lf 3539321)) (node (node (lf 118209782145171) (lf 918844280247222336) (lf 118209782145171) (lf 118209782145171)) (node (lf 55530236715075) (lf 1071944679627227168) (lf 55530236715075) (lf 55530236715075)) (lf 15906676941) (lf 102258876825611)) (node (node (lf 123156108116112) (lf 8855473093253559795784) (lf 123156108116112) (lf 123156108116112)) (node (lf 99135754527523827993837576) (lf 891820485338775620) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 8121147481) (lf 774702703086764056))) (node (node (node (lf 7158066364012550996100) (lf 7896026213243641315372) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040468655) (lf 6051207673089068548108) (lf 16040468655) (lf 16040468655)) (lf 48934106603545) (lf 3440955)) (node (node (lf 927837190414745734) (lf 7896044233139708969014) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12416639129) (lf 7453367393773962166294) (lf 12416639129) (lf 12416639129)) (lf 1035953273856082082) (lf 1116976279800709144)) (node (node (lf 10330573028832560988168) (lf 1008922871206674496) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 125908377247941) (lf 891803991590617126) (lf 125908377247941) (lf 125908377247941)) (lf 1080995317645164718) (lf 7114063883)) (node (node (lf 10773348923200854310916) (lf 8412679184486756958292) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 42336231399437) (lf 8523735103) (lf 900803493190172696))) (node (node (node (lf 188423) (lf 8412670155297269645356) (lf 188423) (lf 188423)) (node (lf 3959857203) (lf 720652913172807692) (lf 3959857203) (lf 3959857203)) (lf 66526426767385) (lf 3539285)) (node (node (lf 1812127763) (lf 100064014368822) (lf 1812127763) (lf 1812127763)) (node (lf 846779546229620890) (lf 765696604417376282) (lf 846779546229620890) (lf 846779546229620890)) (lf 57731273252903) (lf 900814488306286603)) (node (node (lf 1286173) (lf 1080987063388209216) (lf 1286173) (lf 1286173)) (node (lf 118211393167559) (lf 909820590197129258) (lf 118211393167559) (lf 118211393167559)) (lf 2007267) (lf 963886877818667092)) (node (node (lf 12282355879) (lf 1026938371241181270) (lf 12282355879) (lf 12282355879)) (lf 16040714443) (lf 3326211) (lf 8265096191712208519192))) (node (node (node (lf 7379382255801213173892) (lf 918833285130879028) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12685058227) (lf 7010591487311040937996) (lf 12685058227) (lf 12685058227)) (lf 14832804045) (lf 3391851)) (node (node (lf 12147957893) (lf 954865381221597242) (lf 12147957893) (lf 12147957893)) (node (lf 12819284142) (lf 792721502327144480) (lf 12819284142) (lf 12819284142)) (lf 57731273498697) (lf 954862082686615563)) (node (node (lf 2214846487) (lf 131949851967552) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874311) (lf 882809986475393086) (lf 57729796874311) (lf 57729796874311)) (lf 8121147479) (lf 126452293746699)) (node (node (lf 96768164659336) (lf 1117018060370149476) (lf 96768164659336) (lf 96768164659336)) (lf 14295916691) (lf 3244321) (lf 774704902110019612)))) (node (node (node (node (lf 1335429) (lf 8412724189696705167388) (lf 1335429) (lf 1335429)) (node (lf 1351106279510409228) (lf 855758701897170952) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 103367511432038939215151126) (lf 3375413)) (node (node (lf 253963) (lf 9150539922645040398388) (lf 253963) (lf 253963)) (node (lf 66524279136309) (lf 720658410730946582) (lf 66524279136309) (lf 66524279136309)) (lf 15101313184) (lf 3383707)) (node (node (lf 963870386017198214) (lf 1026930672914726976) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 55531042054213) (lf 828752497295687716) (lf 55531042054213) (lf 55531042054213)) (lf 1957999) (lf 102263037575179)) (node (node (lf 11476967587) (lf 1080973870188331080) (lf 11476967587) (lf 11476967587)) (node (lf 110514207752328) (lf 1071964470836527172) (lf 110514207752328) (lf 110514207752328)) (lf 8120901689) (lf 6715425574329711493144))) (node (node (node (lf 4630814725) (lf 900814488306450476) (lf 4630814725) (lf 4630814725)) (node (lf 12819226791) (lf 7453160222693544607756) (lf 12819226791) (lf 12819226791)) (lf 66526426882121) (lf 3547567)) (node (node (lf 2214731785) (lf 9150422830154240180278) (lf 2214731785) (lf 2214731785)) (node (lf 16711622837) (lf 8781541974282720559126) (lf 16711622837) (lf 16711622837)) (lf 1603338648727339076) (lf 819740897712504843)) (node (node (lf 101715631349911) (lf 1117009263874179136) (lf 101715631349911) (lf 101715631349911)) (node (lf 8412634141899923931268) (lf 8781650069469870669862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129454063665) (lf 136348770959424)) (node (node (lf 12148121765) (lf 1008922873220038740) (lf 12148121765) (lf 12148121765)) (lf 1062970472097464516) (lf 1040497) (lf 1008889885857677336))) (node (node (node (lf 1237127) (lf 963864886713696300) (lf 1237127) (lf 1237127)) (node (lf 12148170915) (lf 7453232280287582666764) (lf 12148170915) (lf 12148170915)) (lf 122060556353738) (lf 3514795)) (node (node (lf 1728659) (lf 954863185017077814) (lf 1728659) (lf 1728659)) (node (lf 12685058221) (lf 891797395594592282) (lf 12685058221) (lf 12685058221)) (lf 131407143526599) (lf 1008900880973791243)) (node (node (lf 156132597514252) (lf 125351439925312) (lf 156132597514252) (lf 156132597514252)) (node (lf 127008023109831) (lf 891809488611885104) (lf 127008023109831) (lf 127008023109831)) (lf 2023635) (lf 1080980466318344203)) (node (node (lf 127005875364007) (lf 1117010363788755030) (lf 127005875364007) (lf 127005875364007)) (lf 53331750395977) (lf 3293449) (lf 9150548914451132366872))) (node (node (node (lf 352267) (lf 1026919677798383668) (lf 352267) (lf 352267)) (node (lf 9002857885867424759972) (lf 7305793435686459179020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 12913288357932668928030) (lf 3539307)) (node (node (lf 14295474309) (lf 1035930175722225722) (lf 14295474309) (lf 14295474309)) (node (lf 4362477601) (lf 855771896036704288) (lf 4362477601) (lf 4362477601)) (lf 66528037642341) (lf 1080962874132037643)) (node (node (lf 18144022470681) (lf 7896161336625625464904) (lf 18144022470681) (lf 18144022470681)) (node (lf 57729259986953) (lf 8191246185913173721150) (lf 57729259986953) (lf 57729259986953)) (lf 8523800631) (lf 136347898544139)) (node (node (lf 1400875) (lf 1117024657037197418) (lf 1400875) (lf 1400875)) (lf 1728707) (lf 3211559) (lf 900805692213428252)))) (node (node (node (node (lf 1335431) (lf 1008892086894460956) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 891787498379329544) (lf 130304007577741) (lf 130304007577741)) (lf 1108007568553951430) (lf 3506485)) (node (node (lf 1187975) (lf 1008905281033994292) (lf 1187975) (lf 1187975)) (node (lf 35737953542169) (lf 747680008495218710) (lf 35737953542169) (lf 35737953542169)) (lf 7181475939) (lf 83567178874891)) (node (node (lf 31338296188951) (lf 109959619084352) (lf 31338296188951) (lf 31338296188951)) (node (lf 117111747289283) (lf 891802893152731172) (lf 117111747289283) (lf 117111747289283)) (lf 69826438324327) (lf 112155286831115)) (node (node (lf 12013854883) (lf 963882478899740748) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 108858631192646) (lf 1663051) (lf 1663051)) (lf 136905708437688) (lf 7527082313574408159256))) (node (node (node (lf 13221568645) (lf 1008900880973955116) (lf 13221568645) (lf 13221568645)) (node (lf 1369129474381414416) (lf 6272586616372495335436) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 66526963769429) (lf 3457357)) (node (node (lf 5436219409) (lf 954863182198341686) (lf 5436219409) (lf 5436219409)) (node (lf 1414164371814629418) (lf 82470352125974) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1099008066820260036) (lf 1026906483658555403)) (node (node (lf 101715631349897) (lf 1035945568885194816) (lf 101715631349897) (lf 101715631349897)) (node (lf 1630279) (lf 828755795830571050) (lf 1630279) (lf 1630279)) (lf 16175186096) (lf 963880280480464968)) (node (node (lf 15369281669) (lf 1035944470984310868) (lf 15369281669) (lf 15369281669)) (lf 8707854107422429315212) (lf 991329) (lf 1080947480969347096))) (node (node (node (lf 9739988966106397196292) (lf 819754092523339828) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282388627) (lf 7453250294686092181516) (lf 12282388627) (lf 12282388627)) (lf 122059885199514) (lf 3457381)) (node (node (lf 12147957907) (lf 9150611981338590085174) (lf 12147957907) (lf 12147957907)) (node (lf 35738356244535) (lf 738678306798600224) (lf 35738356244535) (lf 35738356244535)) (lf 135805189808295) (lf 1116987273641295883)) (node (node (lf 10537361549) (lf 126450951569472) (lf 10537361549) (lf 10537361549)) (node (lf 8486466157489772093574) (lf 882806687940509752) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1728691) (lf 1080987063388209163)) (node (node (lf 11879637129) (lf 9150666047623862812768) (lf 11879637129) (lf 11879637129)) (lf 101553901283135817486237712) (lf 3244303) (lf 1008889886529028120))) (node (node (node (lf 1400971) (lf 1116991671687970868) (lf 1400971) (lf 1400971)) (node (lf 93696104730989123407855654) (lf 891789697402585100) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 14967038159) (lf 3424627)) (node (node (lf 954848893111255172) (lf 9150539925943575281722) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 15235326147) (lf 7453376406470775062560) (lf 15235326147) (lf 15235326147)) (lf 13282196226605860044872) (lf 98965375664180)) (node (node (lf 53330676293661) (lf 8265105225299742343240) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333745221) (lf 999903577189777470) (lf 57730333745221) (lf 57730333745221)) (lf 16712130791) (lf 702645109048705048)) (node (node (lf 6862972516324592599178) (lf 7453115184498247565320) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 186922681647172) (lf 3195179) (lf 85769021030428))))) (node (node (node (node (node (lf 286731) (lf 9150485866255372320796) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 738665111585325064) (lf 1417261) (lf 1417261)) (lf 48934106587207) (lf 3506477)) (node (node (lf 112710479126669) (lf 9150485879449511854132) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653869361651925158) (lf 8191264172823892541452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332689952801) (lf 3449251)) (node (node (lf 47832447000599) (lf 1026922978078392378) (lf 47832447000599) (lf 47832447000599)) (node (lf 15235375299) (lf 87967910199328) (lf 15235375299) (lf 15235375299)) (lf 16175177957) (lf 1026920777309929483)) (node (node (lf 123705863905425) (lf 8855464086054305038408) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729796874249) (lf 1071961172301643838) (lf 57729796874249) (lf 57729796874249)) (lf 16577650871) (lf 8855139800492854706200))) (node (node (node (lf 1335443) (lf 810742499382820908) (lf 1335443) (lf 1335443)) (node (lf 11879702699) (lf 74773770665992) (lf 11879702699) (lf 11879702699)) (lf 53332287348821) (lf 3227961)) (node (node (lf 1433735) (lf 1080962875072053300) (lf 1433735) (lf 1433735)) (node (lf 12416639157) (lf 7305766419586253045782) (lf 12416639157) (lf 12416639157)) (lf 15369789603) (lf 1008889885857349643)) (node (node (lf 48930482233353) (lf 1117004865827602496) (lf 48930482233353) (lf 48930482233353)) (node (lf 125908377215173) (lf 855775195645329446) (lf 125908377215173) (lf 125908377215173)) (lf 131957436235950) (lf 123151745286155)) (node (node (lf 1351717) (lf 1117004865827848268) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 6980042832) (lf 1679437) (lf 1679437)) (lf 1941693) (lf 9150404799263056248856))) (node (node (node (lf 1613957) (lf 94566456229932) (lf 1613957) (lf 1613957)) (node (lf 16174686381) (lf 7305631306099873546252) (lf 16174686381) (lf 16174686381)) (lf 66526963769417) (lf 3424597)) (node (node (lf 11879456905) (lf 100062672191542) (lf 11879456905) (lf 11879456905)) (node (lf 855787295844221098) (lf 7231889373497756303386) (lf 855787295844221098) (lf 855787295844221098)) (lf 1892455) (lf 94562295316491)) (node (node (lf 12550643867) (lf 1026943867054456896) (lf 12550643867) (lf 12550643867)) (node (lf 98531217785703672605851654) (lf 909820588586516522) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 811059) (lf 112157300195339)) (node (node (lf 1324114368157466630) (lf 9150593984532266614870) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 7449731143) (lf 3187075) (lf 9150503878454858579992))) (node (node (node (lf 10268844169) (lf 9150422829054728552500) (lf 10268844169) (lf 10268844169)) (node (lf 169328549208114) (lf 8781415867995595816972) (lf 169328549208114) (lf 169328549208114)) (lf 15101305045) (lf 3457383)) (node (node (lf 10537345157) (lf 1116992771602710582) (lf 10537345157) (lf 10537345157)) (node (lf 105015844192430) (lf 7453250305681208459296) (lf 105015844192430) (lf 105015844192430)) (lf 9076870067985174806694) (lf 98960341893131)) (node (node (lf 103914654638221) (lf 136347495776320) (lf 103914654638221) (lf 103914654638221)) (node (lf 57729259987013) (lf 101162049798200) (lf 57729259987013) (lf 57729259987013)) (lf 2007221) (lf 1080989262411497483)) (node (node (lf 12416589961) (lf 1035953267077333092) (lf 12416589961) (lf 12416589961)) (lf 14430150867) (lf 3490077) (lf 1116976278525526040)))) (node (node (node (node (lf 1106053) (lf 954848891365916700) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 7231979435594699227144) (lf 26941055082509) (lf 26941055082509)) (lf 48934106488855) (lf 3244337)) (node (node (lf 7527046286980976582794) (lf 9150503893848021368884) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1515577) (lf 76972793987084) (lf 1515577) (lf 1515577)) (lf 15101313244) (lf 3187075)) (node (node (lf 819738705199775878) (lf 954873077803057216) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 55530505150531) (lf 7010528450110397169700) (lf 55530505150531) (lf 55530505150531)) (lf 15906676909) (lf 102263910039610)) (node (node (lf 123156108083344) (lf 9150620998433449492552) (lf 123156108083344) (lf 123156108083344)) (node (lf 110514274869385) (lf 107758045757508) (lf 110514274869385) (lf 110514274869385)) (lf 8121147449) (lf 8264916047727113371672))) (node (node (node (lf 2483101701) (lf 819749698637578284) (lf 2483101701) (lf 2483101701)) (node (lf 11745452199) (lf 6272568601973985820684) (lf 11745452199) (lf 11745452199)) (lf 53332287348809) (lf 3473723)) (node (node (lf 2214731789) (lf 8264979114614571089974) (lf 2214731789) (lf 2214731789)) (node (lf 16711622839) (lf 882787995705966614) (lf 16711622839) (lf 16711622839)) (lf 1876069) (lf 774704900767711243)) (node (node (lf 10805780631) (lf 1026937269984591936) (lf 10805780631) (lf 10805780631)) (node (lf 125908377182341) (lf 8191246172719034187814) (lf 125908377182341) (lf 125908377182341)) (lf 131407076245678) (lf 131948912050183)) (node (node (lf 11611185315) (lf 9150548947436481200212) (lf 11611185315) (lf 11611185315)) (lf 44535388872717) (lf 8523604031) (lf 918817891968090136))) (node (node (node (lf 319495) (lf 9150539918246993887276) (lf 319495) (lf 319495)) (node (lf 3959873587) (lf 6272631652368769122316) (lf 3959873587) (lf 3959873587)) (lf 14832722075) (lf 3359063)) (node (node (lf 1237139) (lf 900819989488533558) (lf 1237139) (lf 1237139)) (node (lf 12685107381) (lf 7010591495007622332442) (lf 12685107381) (lf 12685107381)) (lf 61029808136231) (lf 918828887084204043)) (node (node (lf 18143888236557) (lf 1117015860944044096) (lf 18143888236557) (lf 18143888236557)) (node (lf 127007486189767) (lf 93465468403754) (lf 127007486189767) (lf 127007486189767)) (lf 2007251) (lf 1008922873824018516)) (node (node (lf 15503581351) (lf 1035945570495938646) (lf 15503581351) (lf 15503581351)) (lf 14966972615) (lf 3514795) (lf 9150539907251877609496))) (node (node (node (lf 1138699) (lf 954862082686713908) (lf 1138699) (lf 1138699)) (node (lf 12148170917) (lf 828739303156154380) (lf 12148170917) (lf 12148170917)) (lf 14832803997) (lf 3441003)) (node (node (lf 14295441541) (lf 963872580610555962) (lf 14295441541) (lf 14295441541)) (node (lf 105015844192430) (lf 7010591498306157215776) (lf 105015844192430) (lf 105015844192430)) (lf 66528037642343) (lf 963869282075574283)) (node (node (lf 2080595991) (lf 136347898544192) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453641) (lf 882809987549134910) (lf 44535120453641) (lf 44535120453641)) (lf 8121147447) (lf 131948912394251)) (node (node (lf 101166211170440) (lf 1117019159479009382) (lf 101166211170440) (lf 101166211170440)) (lf 1761491) (lf 3195173) (lf 8264916049926136627228)))) (node (node (node (node (lf 1597573) (lf 8486511165991677591580) (lf 1597573) (lf 1597573)) (node (lf 130304007577771) (lf 882780299124572168) (lf 130304007577771) (lf 130304007577771)) (lf 103367511405016791359471638) (lf 3391797)) (node (node (lf 647179) (lf 954862085505450036) (lf 647179) (lf 647179)) (node (lf 35737953558553) (lf 6272631657866327261206) (lf 35737953558553) (lf 35737953558553)) (lf 15101296800) (lf 774702701744422923)) (node (node (lf 963870385950048390) (lf 1035937872303685696) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 55531042086981) (lf 855774095059959844) (lf 55531042086981) (lf 55531042086981)) (lf 62129856929895) (lf 102263910547514)) (node (node (lf 12013838499) (lf 1117002667207360584) (lf 12013838499) (lf 12013838499)) (node (lf 110514207752328) (lf 108857557385286) (lf 110514207752328) (lf 110514207752328)) (lf 13872496543862660726840) (lf 6862999526919656341528))) (node (node (node (lf 9463472261) (lf 918828887084367916) (lf 9463472261) (lf 9463472261)) (node (lf 16040583343) (lf 675616915288408076) (lf 16040583343) (lf 16040583343)) (lf 48934106505241) (lf 3162439)) (node (node (lf 3288473609) (lf 837769594705231926) (lf 3288473609) (lf 3288473609)) (node (lf 16711622809) (lf 909809593470238742) (lf 16711622809) (lf 16711622809)) (lf 1603338648727339044) (lf 85766202163211)) (node (node (lf 10805780617) (lf 116556688949312) (lf 10805780617) (lf 10805780617)) (node (lf 8412670170696942895236) (lf 7010555475006696325162) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 132507192107185) (lf 8456241163)) (node (node (lf 11611185285) (lf 8486529211176512684116) (lf 11611185285) (lf 11611185285)) (lf 990904631520952460) (lf 1040481) (lf 1026904284635594776))) (node (node (node (lf 1368199) (lf 9150611975841031946284) (lf 1368199) (lf 1368199)) (node (lf 12148170899) (lf 7010528436916257636364) (lf 12148170899) (lf 12148170899)) (lf 122060556353690) (lf 3375461)) (node (node (lf 10403111059) (lf 8486466144289054965814) (lf 10403111059) (lf 10403111059)) (node (lf 12685058205) (lf 84669375381530) (lf 12685058205) (lf 12685058205)) (lf 131407143526567) (lf 94565113888779)) (node (node (lf 156132798865420) (lf 1080989262411497536) (lf 156132798865420) (lf 156132798865420)) (node (lf 7896134315035445444742) (lf 891809490222497840) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2023603) (lf 1008923973335646294)) (node (node (lf 8486322024707295297670) (lf 9150612004428334268512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 62127843418185) (lf 3195149) (lf 963853891597418520))) (node (node (node (lf 614411) (lf 1035926877187342388) (lf 614411) (lf 614411)) (node (lf 1499191) (lf 7453367388276404027404) (lf 1499191) (lf 1499191)) (lf 15101321431) (lf 3482023)) (node (node (lf 14295670941) (lf 1116994970222854202) (lf 14295670941) (lf 14295670941)) (node (lf 13356277955) (lf 8191210140623480274976) (lf 13356277955) (lf 13356277955)) (lf 62129454227529) (lf 1116991672695062580)) (node (node (lf 18143888220177) (lf 8265096218100487585864) (lf 18143888220177) (lf 18143888220177)) (node (lf 48933703852101) (lf 891817186803892286) (lf 48933703852101) (lf 48933703852101)) (lf 7986798679) (lf 136348771008632)) (node (node (lf 58827831877675) (lf 136347898544234) (lf 58827831877675) (lf 58827831877675)) (lf 1728659) (lf 3227943) (lf 963856087936139292)))) (node (node (node (node (lf 1597575) (lf 9150611967044938924060) (lf 1597575) (lf 1597575)) (node (lf 6936768500368374268044) (lf 891787498916200456) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 999917328870719638) (lf 3522869)) (node (node (lf 1433745) (lf 1026919679543509044) (lf 1433745) (lf 1433745)) (node (lf 66524816023605) (lf 6494019608349008805910) (lf 66524816023605) (lf 66524816023605)) (lf 6778806339) (lf 900803497418096664)) (node (node (lf 48930482233367) (lf 963882476215304256) (lf 48930482233367) (lf 48930482233367)) (node (lf 125907840311491) (lf 90165859713060) (lf 125907840311491) (lf 125907840311491)) (lf 61030076833871) (lf 116557561364544)) (node (node (lf 15235080355) (lf 8486529206778466173004) (lf 15235080355) (lf 15235080355)) (node (lf 13893214411) (lf 1071965570348023878) (lf 13893214411) (lf 13893214411)) (lf 16712106168) (lf 9150395792063801491480))) (node (node (node (lf 1155205) (lf 1035922479140831276) (lf 1155205) (lf 1155205)) (node (lf 1369155862660481040) (lf 7305604284502109274124) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 53332287332377) (lf 3490125)) (node (node (lf 9731940489) (lf 963870381587300406) (lf 9731940489) (lf 9731940489)) (node (lf 1414164371814629402) (lf 1071939182068957206) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1099008066820260004) (lf 1080949679992307723)) (node (node (lf 828750302635278472) (lf 117654858416192) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 56629748359235) (lf 7231979454286396899370) (lf 56629748359235) (lf 56629748359235)) (lf 16175169712) (lf 1008916276754251848)) (node (node (lf 8412526040113556504708) (lf 1117009263874359380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1062970472097415308) (lf 991297) (lf 1116976278525181976))) (node (node (node (lf 9740205138888510980100) (lf 7822239241346715402292) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550824099) (lf 765688907835981836) (lf 12550824099) (lf 12550824099)) (lf 1843421) (lf 3506533)) (node (node (lf 14295441555) (lf 1026920779055136822) (lf 14295441555) (lf 14295441555)) (node (lf 69823350956091) (lf 7305658338692754096160) (lf 69823350956091) (lf 69823350956091)) (lf 1108016365720846502) (lf 1116987274916986924)) (node (node (lf 12684861595) (lf 1080990361923141696) (lf 12684861595) (lf 12684861595)) (node (lf 8486466157489704943750) (lf 891813888269008952) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1108019663920054450) (lf 1117015862219309152)) (node (node (lf 12416508041) (lf 1080987064327864416) (lf 12416508041) (lf 12416508041)) (lf 101553901350691461298454544) (lf 3408153) (lf 8855446045267516456984))) (node (node (node (lf 1663115) (lf 98964502741044) (lf 1663115) (lf 1663115)) (node (lf 93696104730989123407855638) (lf 891789697939456012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123160269340878) (lf 3506547)) (node (node (lf 954862087519273106) (lf 954865384040333370) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 13624729795) (lf 891800692518862880) (lf 13624729795) (lf 13624729795)) (lf 1630363545429098570) (lf 100059853537291)) (node (node (lf 53330676293657) (lf 9150548940839411433544) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933166948361) (lf 104460584615998) (lf 48933166948361) (lf 48933166948361)) (lf 16712130775) (lf 7895909108658213191704)) (node (node (lf 783720904639398026) (lf 7010438362724686807048) (lf 783720904639398026) (lf 783720904639398026)) (lf 186922882998340) (lf 3244331) (lf 1080949679992602652))))))
set_option maxRecDepth 524288 in
private def p17867 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x261e27c84f5131913be27784f309d6261a63bcc7518ee16d42dc896a98ef27e42e1896e98eb16ec2d985bf12d931ce1f78c3698e3127425c4ab595662ad42658a9a83f308240fc414382de03340a14c6b806631aa637c07d046202b2636c04900590f1e25485850abd0d1e1e384c9068d31ae1d5820f010a175c11f4c69879e0d72633c21d01860232632c49b096d318e331865698c311ac2484c5f88ce16aa62ec4670805316e2c0859a98b30fbc22b410581a2052a07fc105002603fa62bc559097918a61f4862898ab08c41764c5388f20e92628c3e90805313e31a866e8677141c29f43318662005c19d4c4d97ba312e2a984be9893187c1324c4784a60b322a2c6450cb212d42a283f885830b7c1604c458b0e0a22621c6690c01310619684c2987f067c5fa4c3d8b0e042c1444c3b88ca30da61cc06b073530de0a3845697a70c9c5e94c35894e12940164c3387d21152618c2d10b5530be0c280ac985b18241094c2b837609d2161c24d058530a60ca81fe984f01dc03a876d893a140a395c72b0b721db25fcc34717f2017a05bc031016e0e0402f4c259516133c53d4c23806e022a610c0d70295307e1f7845f08ee115226cc0d102b2052a06dc14b01b6115226ac4d509b2157a60ec5a70a71306e23785aa98330c0c180855e982f0b5c13a4c1588d20ed25f4cbe917f9304e03083329823142429c4c0f87ce100a0e2cbbf091d0326064818880bb064402e8be903893036128827498170f3c1af4bcb80aa02b25e0c49b09712ef607e810501a609d234ac0cf022d1a4603083368d0f08dc5de4681899a2a2233fc09f05d919f617b83328cf300ac19a460b8ac216aa299c4cb0a66182c5fe467785ee0d7a146c46d0b55065e0cb81be8447173430a421f8446169c10f4285846e0bb211ec2f7066905a611f85c30479059e0b381690b55018617e82fb0abd014614285570519012e0258060800b014400246718ac22f0232dc3851795017e025805e828701cc0a141c5809e0712042c07101090d1e0288346868b01441a245998ac2166232ac6870cf9189634386248c6b1a1c32d46278d02189a30fc6350c3d182631a86088bd318d42f4464b8caa192a31fc6550c7d18ee32a863a8bcf19542f3466b8cee19c2333c6770ccd18f633b863c8cbb19dc32e45cd8d2a1732334c6950cd5198e34a86628c6718cc33446538c66194a320c6330c8117be34885ee8a9719fc2a545cd8cf2152a006c5cd00192f5e03e8bd697ab01f45ea409180f20242046c079011912fe2b184be874b01fc1d241d780ae075a102c07d040907fe03e81fe840301f410041fd80fa07f2101c07d04050d6602c8358822b015408a411780aa045a036c05300d9022e03c808a811301e4044408f80f2023a089c0550225044602a8110897b158c25e44c58ac61312260c5630981130e2b184c28807159420142758ace09d20a5c07b02950d6e02c835a86bb01641ae435780b20d5a5e3c57d17b92f0e2b38bc697570bfc5e1413580ae2eaa087c055026a043a5f5c055025e2faa030c48b070a0182604c0cf180f0154087460d8426181630d85ff8cee18122fec2d50a2208822ccc57f0b31071e02785ff038e17f21afc05906bd17de23f85f187de116a0e3c6810d2217c42fb860d035a071c274823e980b00a419c4c0381a200b2600c02b06712ffe119852e97fb013c0e34bfb848a02b25fcc6370ba12f2615682868d2701f411380ac8cf7032405645db8142063a030c061179206022ecc6930cf6152a02ec04b005e017204cc0990bb206022e4c00d0132176c2e44bf7845a14ba315c22d0a7107e603a81f88be71a4c315421b80f2030c10d85f28b9f173c32546458d2619125fac24d04cd0afe12682be97e716fc4fb45c7817e171a5f8c5bf108d2fbe34085f6979317b42e9c6810ba518e64b385b312d117e601c8bc88be7010404445cb8162083c11f45c780f200dc04440058be617e42e385cb0ba218e400245dd8bba0262002c00500bd175e2eb86910c1918462e58610800b00141a34be997d217ca347c235051518de34786368bb71a442ed45eb84560baa2ecc5d90bd52fb6145823505d52fae067810e97d31a3c2e846b1829e1ac2336c6930cd9176634785d897c7027c175468b846e0baa314c565064611b4201419f97c618a20cec19d033e157a2e7c5cf0d152f9e085828a8c2f1a4c30b4be5832e00b2310c6950c412f8e34a861497c3041c13f467d8cfa152a5efc5e30c8f1a1c323459b8ac2166a5eec5610b31193e34a864e97b70b24165825f03fd1866343861897b3009c01484ac810f11c4043818502d52f5e0d1823303fd2f5611781fe97a7158c25e85a508052f462148bcf87c60fe25e6c01300520cca50fc2c9059a01f40ca823103fd287650e8a2506da287a50ecbcb144e0dc450e460b847e17cc347860a97970e0c1b58a229793014c062813700d92f1e167825304e92f1605280a90059065e0cb81990abd2f0e02c83c906ad2f0602c85990afa15fc1af4bbf8a7214fc1168bbd87a602b25ddc5530ab210825dcc0cf01f9167e23483be884b15842cf441f884a155420f4bb78ace06ec2624bb588e216aa0fec19b03f92ece34286598d2619625d8c4690b5516762aa854f056216725d7c3eb07da00b25d6c24f05ba0af25d5c19b045e075a1c5c3410715) (ReplayFast.packedGroup 6 0x28f45638ac9011a319c06080bf159a2b145608a0306c6017c2ea861105ea09023a4c07300e2066c10181ff013e08c4119808d0592290c51f8a3b0aae18f626784e70e5517fe03b807100ea17fc31e866b04260ecc28181a70616126426047478ee616e439847458b6e1dca394c5a500ee01c4287850b0ece309c339863f07660c2c18b8c510ea91b5e3b7850b0dad1c7603880750d8e1b4439446f383561ca236ec07100ea1b843b586d18356084a367c1470d31191e2da85c30e6d180630085070a1a1b443a446018c021d1428487670b6a1daa300c07100ea180432386cf0a121dbc36c86d3984e06ac61686748d9f191c03880750d9e06ac3a382131886309a323c50b0a221d22300c6010c8e1444368c5c30e39180603a80710356084c3008669184e170c39646478de61b3436786d7184e19bc32386d10b761b72368c6290da2166436987130d2f288434b46f38de616d437085110e951bce27b807100ea06ac10986030c3218d425b854704d11bae375879b0de91bb61958bea8dd71bcc28386f1184e19cc31f807700e2142437583b30a161b0c03a86750c121bb425982128ddb141c37886f3184e19bc31a849d0a121bac25a85a506160c5c62886ec930b15545ee479b8b6a1bea294c55d051500161e682330a51000e00180048f2f0114081476985460a7c3cb4757862e31c227dc4f709e213ec4f2437586ea287232dc65b10d60a843d6465b853e0a8c3cd45cf86ea289c32d8a2a86eb0dd42e744f589d213dc27a898e89df262427789848e9f02fc611473d8072033c09880fc8d330fa422b4527895600b20cdc19b17a9149623582d90d3105be29280ab0a4d010e0218088819b01cc066816f0b911cee2168433087226ca381c4cf17f91bde038807714a9021610780848db707dc5d646a18c9a187c135469f8d3e0dd435046a3835609ac56784ba86eb0dcc1ba836f174d1a8634f80590b9d1a7e02c8053143a288c02c8053143a28ac02c8053143a0dac51346998a1616aa2e7c5cf070a0e1c5ce45cf972e0e245cc44e58b9e165a224c4a3097d0ade2ac855308450abe2b38bb4815313942a984e0803f02a400f800a814f1b6c37b81ab0ed102760d584ba801714241d240038016000c5fc40578a0e12f202ac49b0969006e22480a700361a8c02c805314520dbc5cd401b8e9e015c224809d00aa006c007869f141a0ad4157818f19421c0c5498b09020e1a6439e873b0201015e22480a700b2015c02a8053056e1d3c5368b6514522aec5988b9b04f20dbc39f8702889328843a786a10afe11223a7c05900a60e6239fc5810562166a390c57f0e751a9651b8c64814f029c351c69917b91a8635084490e761c82350c6a508921a7c39d843b0d411126351873f0eae112439e473f886610dc39f46a38d4a1a7c21786a28e77016402a83e708451c863908443087e1cfa390c74f08921cea34cc0a90afe11fa053c057154a2cc402a8abb0e42280421280a7013a28840c78b0902360abc34c827b05da2e02552c05515721c842078a010246109451082af00b2015c59780a70d3209ec1768b7494430adc2124a0180b201540298a291402103c510472180aa016420f872094db02a45364a0d815201545068b351742048c5368aa497432cd40548a6d16c92cd650680a900aa04840948abb14db29b423f4a0d815201540298a6d08fe28a4506812514012cce5d08b33165e132459a4ba197522e842658ba2975313342678ba89947185c1334ca18e7e1a7c0bf8718976b0b5c5da4c9f97ea187432587128e431d5c2e28720993b128c2714005800a2ff20d2c5590aba06923c4c19117f91df601b80bf00d91dee3c4877d053e1dea64dc0a1013e14ba64cc2d31769325e1f88c95860e157a649c12f0221324602383990669323e1ce84fe8963185430f85cd0d1a12c42cb41578106055a646c3e71917161c2af4c898b020abc2cd4c87862a1c3e24e84b48a87161c21045418a82150c3874c85862613e425a4c838b4e16940b58c49807e02325efc4a309790cae2c3841c86370c6c195802c82af055c5ef83fc980b004c6024be180860242557c49d096e28de6248660946714bc29e43ad80fe01ec232845887530eb451b83a914650eb61d583ad155d1dc623487708ec716cc3b1454b8a960fe632583f89677192c2a54b138a0e16aa3b8c5090ee12bbe25b8acf8cba186a534c24b04cd2946106820914d11dde528820b16251dc603f807907751d7e24e84b6822f01fc03d8461022d1c5e2bd8be08e270f8c21683fa8e1f0fec380c2670267187c326411787d2116a087c10f0042301c08b813314da1ae639a85b90eed0bbe335862e85cf197425a410f81460bbc0108beb180e04cc08782e70b7e1c02173c2e70b7e1ae2173c71705cd1c2e03f807b0be1043e08786df8b7e0b9e2d98738821f008460381330e1e045c051810f05b20b5c173807d14da1c2c39a86df0df20b741488b3b03ee1dc2087c021180e045c389810f030629b439a85c50ebd1c4e03c807b08ca05aa387c021180e045c09987130b7e1c3a389c71314db15fc2cd471780f20a64567871714da053c5774acf80f62b3c38bc2dd05c21c5a640c043011931fe0d081a30abd2bc62af81a305992b4e578814f15a517760b885dc98fb0f441ae4c7b807601b263cc315172526362d985bf12c5)) (q (ReplayFast.packedGroup 6 0x140c643437586ea173a31ec5b3100518de2b08c768c2723e42db88f08a07313c28146118c2224dc2da89328c2316e42e189c28c031804303c5b90b8a26d2300c92d0b6e24da2ffc92b0b7226c2282c4a10a3a14122f2c6550cde140a1d8c5e50b8617141d845e58bca16dc2da894c8bcb25b42e089508bbb25142db8938847f08fc44e85b910e5174618a8bd08b5f0a3c2cd450f852229a2270c463091d123632a866e891312242da85c310fd122645385b910f5114e2d985bb114d10ee48185b911e10f7e123803a876716fc4a543b193be16e44a6434782f61eda1a2c6a107fd0cf62e282f1926e0b162d98934858716cc4ad423f8b8a16dc43f422f8b8a25b210ec43b087a109c4bf421788621f2a103c9b30b6626d20fec5b3103905ce2d9889c82a721f405bc5b310fd025e52887768127013c2ee408580660212037c5651919012e2758986808308ac33d403b8a1214fa00fc4650439003e23086ce801311946394007845e07f2001c04104820232000c6470dd618041d3807300ee01c403a8007001e00ec0008a8714ba290400180090db2144c2ff862f044e1c441628a730b5e1dca004c07100ea01dc52e86010126025c103850f042e1d9c5358c27047e19cc309863f0c820ecc1d8831307be120c5424003807601cc03880770002290403a8a5d000e2a1c375850b0a0e066c37b8003015607fc1008195058a294c539800900ee01c429083d115121cac2668a7a80132a2c2d8876b03561b82001c03b0002000c038803b00ea01dc0008a5d0a16066c283807314821bac04f81ff040206541628a53049202da001c07100ee2a0c0018a7b00b201c403a807714ba0024349853c800701c403a807714ba142c0cd833d0dee01dc038800313fa014c0048c2501521caa004c07100ee01d452e806f0c21000e049809700ee01c41b786810005000601d86eb0c8e001c0078601074e169416180010db2144c2ff85e50c5e089c38880090d7e114c178400980e601c40a9817309261d74244848d151900063758647058600ec30083a700e201d42838001014201041d2802b002e0be417f81bf14b2296c5278a5f06c60d1403483948003141c3758647000e0b0c01d8601074e16940498009000201c403a804b08a6007c1e683c914be299c52d84e1149e181c1a389fa89c301c403a8a5f00e628f45318159148a124c24386d503561d6a1a3c36f00be174431b834714c9007e01d807500e216943758601074e001c32382c30096114c531801f0a0e01bc1d2802b002e0be405681bf14b2293c122807100ea299429e84b3046e1dac2d78a5688a701cc038819b05ea02ac1e683c903fe08040d1814708ae28ec5218a3f0aaa18f217ac3a500560c1461b82028097012c375803b000e01c403a8a630c020e9c52f8453002e0e941e48a5b05ea00e44fd4453807601c403a8a5f0dd6191c00382c30a0e01cc51e8a630c020e9c2d284e10792296c17a89fb01a203ec081806b08a60e8c19a84028c0f078c29e45d583ce14f217ac09300020dbc17a805e89c301c403a8a5f0a0e1bac1d2802b00520be417f81bf14b2296c5278363068a0e5403580fa868b1d040d586cc85eb002404b807100ea174431b834508162982120c015002e08660ff80ab0749012e37586470586066c0078601074e08640558233074a0bfc0254219833618041d381ff00560e941e683c90097141c03b807501521cac02586750c121b742dc871c80971284281403b8dd6191c00385a500960904060849300761d143ae403b8482169406084930186003c10c807700e201d4283803b16962d1c57384870daa1b4c3ad403b813e066c0ff8201032a00ea120c00f043218041d38c48843b051c22c42198c02024c04b807700e201d4103850f0a16087410c876716962ce46138673047e18fc30983b30762190418983df09062d22025c6eb0c8e001c0078601074e169417a80a1074a005c18284570482012a17ac601074e0b0c62442f18b4e16940a384570aba0b32161c00f04831ca4300400f8c02169403b807100ea003a113c07300ea0b0a04ac5a5091d010604f80a103fe00ac1d240078c8e1bac30085a500ee01c403a8007001f1dbc36b85070eca06ac10986070c7e0ecc185831718a21d4a003c6eb0c8e18041d3807300ee01c403a87290e8e09040038acb14ba003c020804b82ba0242007c07700ea01c452e85070c021ca41d3806f1622012c0618c67169a2d1c640800f006e2d0c504837b09661d041ca8245079e02b2025c6010e5201dc03a8b3900e229740498095044e030405f8b4715ce28245a482f5024e012a113c07500ee01c452e8073159618041d3815d011d001e12086eb0c8e1d1c30087290336001c04f81ff04020654124803b8a0e01cc03b80710076290452982c5016f0bc406281ec807702fc0f640078dd618043238729033609043a38507000e01dc03885d50dee089c53586f3032a06fc0ff8a890076012411989fd14ee2a2c05b84cb17d1089e038807703361bdc29b822715122a2c0ff84cb003a068c3958693079e1382379c06f03da014c29e86c787a6184611980ac85e301dc0388a7314d6292417886f30d8d17560cd8601074e023400a8037008207fc11381ec84831bac32386010e520e9c2d38093000201cc038807507960e94015801705f20c1c17f84510e92) (q (ReplayFast.packedGroup 6 0xb4c0a382c9059a08c452f801d143e2a142b3827505062bc41f0800308d607d41fd86490cd61db41ce801f08f22d2a155c14705a6287c52f82cd1662068c511859d154a0aac13a40878a12000c1698147010e007452f408788d60b4c0a3879b05920b34043847918dd0e7e1698147166a0e7c1644b6588d6125a1cfc2e505a62a14001814714be021c00e80ad073e11e400f4b4d862a25ca00dc57b003620725a5cc2f092d1d6e0d5875b18e12d262c1855f0a4f12a42934b478a120c8c1da44b18ade12c25a1c4ab0396138a531ca6300592ce60a38ab8962725bc14e87ea959306c40dc802c951316140e884a90696138a522c159143d1d5e1a883908007000c3664721862e1d2c3ab470b87e20f1a258c24b052a17342a584b10d060994259859688fb092429e4473888a10ac3e944478c8a0fea111c5091931063e1ce876c826704cc1fe40e787c22912004c24b05262292001c00305a611c422383b080070024001401b8496088a004c00908e6006c169856107de051c2bf8af104c20964129847d08ca17dc3858a93013e039c603818f0e422c4a073c00908fa0b4c2b083ef028e15fc57884650e16039c38c83a50846005c046812f02d5039e1d080e71511063e0c78ac8962715fc38c842295ef0ad42cd47218afe11c42b082d307ce303c39080f516262bc2223c5090c150ac624e8500842706ac109860504d5000e232814705a6111c2aa855d07d20fdc52f82cd15ee00540cd80e9000611fc55c80a1056202341458c9302d52bc65788a5e800711940a3800308b1111e23281471876111c22d4af7828e0b4c50f8af717860aac55c46098c12198259ac14716630b4c55c4b2f81ea2c4e18e8a88962306ac5574b098c2e177a57bc2d3154a297a579c4ed18c9194e0d58974801b194c0064ae798320d7a25dc63f09752b3618b8a089383141c62689c108492b2e2ab8bdc959305ac01f8100958f028423f4ac586822e72560c1bb09812aee2ab859a95730b3462a82c8954b0054013810095270bb45ed4a8d87960e92545c31117a126ce1a883989307128c260497d8a0e11224bbc5070989217e00a802b06651f0e0de84c48f3f0a7c45e465b8cb6221c3e1829d12351e563d387950f320a643cf4447879611fa217c89510de0a6442f421d92ee0874223842e92ef25dc4be898292ef26ac4d9843512ed25f6215844112f92a1603d802314bd1e9e3d187a71509260e4c18429138d10be4d7842f12f1122e0888050890b0d2c05442cb85920b2c03e8a888907120c5be848b15ed120e242848315e5121e57a8b7b090e2e02544c25f04c200b2543c56f0ada22fa3d3c29f05220a743d34a8591960a4c3df47a3852a0a8414f87a29507158c5894a7b8a92099a53bc4e309be29ce1e8835694db142c61841d383a60b940284a6b8b4a14e2533c46118a109a60d5826894c71614255855e94bf0b34164823103fd01be12c806e94bb119c2474a5987060df41b88b8884d318641344a559766165a529c46107d2100c17c80470669294625381b3097d293e2838bde949324a40418846948b0c2c2014a378b06157a4b6c96d18e128a628385389447158412c85810abd287617682c6941328243874a0d87c60c546438a0987f2197a3c8c29d0f21280e2de85bf128d28064cb85b7130527f64f685b912b1151618b854493f701ac1cc49e1905e2154083879293bf07fc16340c181820222379c62b0de51a962df8839125e24c445e81ab09d6092c14a86a493bb0a3c21249db937616e449747018e020ffa4ebc75318e1270e2df89288e971d2c32f49c183c214fa4dac24b0af217324c3c2490a7d25fe27688a092eb092c132496d959e09aa315c62b0a7d25ae5fb853e929f0964453c58505150cae1f7832a8f370b4c0a3879a8ce7179c33948a58e021c4a44ec24917f51d563aa887e9137092c1488264903b092c14881ab04c9200e18b81ab0936092c1488a3709711f662c582c48f97092c14a82648f0b117c3054305860a325217ac58b0c71090645285b910f1076622480a903b214f210cc5b317e10686250851d09fd000e10c82410006066c03f82f505a6051c004816b01560e8c5e2845717b606842aa8101192604e43c2479b88ae153c2d5478585160bb23bbc5b313811dbe30f82688ed706ac3b3c24b04d11d964f685b713ad1d760c181008433009c014821883fb16f40fe475b959e09a23a2c7450c7b16fc31e47538cbe198430f864b0ea609a23aac51d10ed1d4e2a483fc8e97192c1ff47498ada2512349c30709590ece34985bd07651d1e22f848e8e8b208c2dc88008e83249c2dc89a88e5307cc38ec74f04491c6617f83c907491bde1c8803d07311bce1e6852e8ddb17142db87368dc31bb420f46dd82fa05e43ec46d980fe2ebc20182f901c7038c0164347868e1fe236bc17d0f091b5603f840305f2300a369c0d101f5136626c8490867b1a7c38c42c5867a16e4162433d926e16fc4e24207867a081a2e0c5c10b8616fc2e289dc8b8317042de85bb129917064b585c1129d18e631c85b917e51b3636686cf8b7a16fc2d989508d9b1b342dc85c513c11b364b785b7129d1a4e4b385c513b51a0634080b78b7e02da340c8a90b7221f20b9c6810b7a05ca340c89b0b8a21f233ac10b083d18fe325865e8b9f0c2c25e44478862111c4ba4503893a) (ReplayFast.packedGroup 6 0x1f403d82cf188d32b605182ea897f154c2ab84be9957091c285853e8c17142c305422185aa06d41104a6b94d6123a304c5bb1281085610a8609097132a623b848e8b43168429f4ca78b662512652c9c70b8a250a650c54704c9234e3f5842f8b721efa148c49b1369097e12f842f11a60a4449a4c998ac21b3264ac0690731324e2dc89d4991b09140e681f09917168c2d081c4990719ec29c4c1b8aca0b6460d4679802a19e2640c03f012125762df87b48cf70f4c33d48f5907e25740fb88f4811b0f9c2c3810b084500de01b808c98f7119c639c047080531be171824f057905a610780b117de183c0b4453181a214c2606c2a71819319e2d987c0915b15544564b438b062d0c625802c98b3258c47a82e311893156119820492e70c4c25a45498a92105a40bc02701f51e0e28585091092020c4b94487902e1e0c0bf87fa8907120c24340d781ae04421e4c3c905fe0d7a3bfcc5502fe05f43bf4c558f6605ec3fb4c538b4e14fa628c479091d313e085813e9803012460081be989b01240df4c41856a06ec55d82750b4e310225fc2750b4e12fa625c4a906a6138a17ec507037629445db84bf05fa011c624c0dd00590c1e2ac845708b60c1c5464c438aba155c21043c78ace0f1a620cc4b0b351a6623086989877156c2a9828a986f09342e64bdf8a0e0c9c5ef4c3188d2125a0a3c465028d2d1e2368b46985b14346204085816202125d9c45f1765051623281448773033c64943b7877216941db4c259752000a611c467092d301e0238bcd01f9300e01c806c97f70b540da827497f312f4528831a97ef0b542d5467b845a19ea463c5bf118d25ae4b58538838b14fc12481c4877b01e403f83bc97e701ec03f845a97e3043421183590841218e43188cd052a21fa084c10905151be612285230a791ab63ca85b30d5a1cd414e86f8915316140e88a76817f239c4b782911151023605f808c97d7129419084bc97d316cc3ca47a7898a12fc2528332852f0a5c3d386d890c70a6414f886284bf097c2174bdb8a0e0cbc3e1491b92c612844b441658a0e158c36683c108d6059424b439f92360e7a5eac4db0abd246e2d985b912360b125e8c563097e156c2a98047182519f628384490946074459a81bd0cf92cd62c284e287e32cd44b7430987e20c2259bc25911d9246e48d8429128505ae16b816b01c22cda1e3c251078d2ed623b8bb302b612420b1c163085611044884bb388ee31625d6c5b30b7e1f025d4c2d307811a3630f868d0b2d2cde03d802c961f141c25f4097812e2cdc52b820f161d2d8e03f8b6290530b8416f8828974729145cd4ba185ba218a0a2c1450a612e6e1f78c8a8bef17dc22c4b89993614ea0cac19504052df606b8c0696c70be40164b6182220a2a5a5c2370a5d0d661e7835895e32bc442d4b3592160b744734b2f951a116a58acbcb051521e62c28a450abd1b263648878962723e40fb896881b30a2c06c855e95e327dc0fb890a95a312fc2ad8274959712fc25284a7154703840164a8584aa095c0164a4584b60974016487991ee0b8c4654755918e147446242238eaa21e20a6c223029923b62c38be6916b042c02848ad8aba0a1a3cac8ad0f2a2c4c45448ad8f8225bc150887e8f2b0a7c3ca47e985be0b84456479f808e0ccc080825100c11b2e47682e311791b2617082df11691906235860a81a7034c06a855e8bc30974143453187ee115a1eec85d05c621921e0c46b0b550eae1698a4504e90e7e1d5839f088610a43eb43ab93621f4421b897a829b053449a4223844610ac11184450f650e7e4c0842d0f890c8e6448c7685930b242e185b90fd10b263de85b50f8109861e78398844724ac21c87b0829b250c21687be810f05341118551010d097e3cf858b052a10ba0b1c90f086a24aa0a6cc7717ba155c1cf414383062d92075c7d70b721eca059c3490731029e001846b092e094c578401d803a029c565825901d62cd45a5801d014e2b2c001846b0aba100c0758b350b162a1412c82b904be03d40df87a3162a06ac191826105a6053415d836106322f141d28b61059214c424b8b6302b2058c5f583c115a229bc551814301660eac2f0864107b90b262b2846b05910c8e19186c90d962cba364c5bf0d912d3660384229697162c3d185b30b7e18e44668847123a092c27c8b10966b029c2c58a850d012cc624e8c848d971a7c365479590fe0a8c3d046d98b161e54151829b10b9029e542801d000611ac565855d0aae097c12c80eb01ea2f740df82b9052e2c5405386d9028f051c22d4acb803a15945658223001d2b2e5658c76801f000c16983e9028e297c015800e95e30b4c0ac8ab895972b2c644800308d62cc4552c159092d003e235800f18a6116a43ec2f706b50a5e3d3829689ff127427f486183e231ec0f542978f2a21f414b8860952713b44f84a8581ee0072511c6850b2d24661258b1090872b2413a475d8b7e16ec421459d8b7616fc499401d803a16743ae479b862e2d322cec00308d6154416985ab044616723aec01d159631da2cec25904a609842ae800308d60b4c0a38c3b08b611e403f8a93074a027c00b875d1905144e4ca85b912310b2628985aa855721142dc885a8507265c118c5b912350076155863905a6051c55c8231003a0b12118c2d3000611ac0a38a5f154a007e0c18496803b)))) (q (q (ReplayFast.packedGroup 6 0x220e2b38882953b149400e4a2d8e260a743504a2384a60acc5fd4a018a2228b24ebc1ab13ad25e61f185770936152a0cfc19f10391166127854a81b7036c22c45458a8a288a489ca010b7e16f4489479b92f21e6c4c44a4181ba210e029884293eb0c5c487474382b2062234fc05301e62a8a088c0cf022118d62228aa6867b0c5424d89f480b318d42f140538d3e0164029833d07321d0a51acb87165213345bc433d8b720cf2207c40f1555278e1858a6693a7142c516489388262afa446c40f155113a624d84e909690cf6029833c91070b3c454450d9106224c188888c88930cdc199850d08911d661b387588c4f2e4c5ce8363174d17b60b18943085224d205dc0bd01750a9603880771481047603d83f4817702ec57440b981720bcc08e85ed0c4e0a92213cc4705d503be2b680ee842f109c10b440f881e104c2068b72881f2dd42078b8087ef142c29d43f58abe0ebe1fb83f500590ea61d489e3146a0ebc55b499f8b72274a4ccc45f1951040e3cb810309851b1e03e86c692e325c44cc8315133d0a362b2828c90cf219c5dd404d809a013c54e4ba1807a0ce2210c3ef08412e5e2d987d693f3169400f45198a3227e21ddc4690a7e0eec0618042954f0c5c3a587cc938f102c2068aa69297155c2ad84de80870eec02183b4838b16a42d381c491b313b424d897290d3271c273468d94421ec22ebc68d17e9021604285d70b951fce1f3808d01be0bdc20147ab848e0cea3b4c7690fe60a743d5486786b20ada19ec05907320cf2347c0a3148a1a3a419c8cd0b66232a0dbc1af036e00b23e3cbcd02051a3e2c3868f0f8d20660c4849690030f9c62e405f86c2017a3f9c76910cd1fc65d088688c27184c2dc85c512051dee3bd88010fe60a8c3f848018ef60a8414e88008fbf16a42d3830709851f7623b84e08daf1b5c4a5881902f21f723c3c7df0f7a05f43c34831906220ca26ccbb308ee13620a5c14b08b503be2b7856911b1037e06f80ef00591d362b2874c9613117c62847fd88d62ed200ec4af003915362a687fc9577142460a4aad8b06312a54fc46118651e8e1f38c7a8f3f2f343cf40d984ba0362066c04d019902c60588c6a8757094c1d546d98f461b620c0c04517c904760b6811d030103ee07d80ff008e299a294c5550a5107662838521069e07623fec5530ab61542173c49b09d610ac17346d78dae05ec0bf87fc8daf1b5c3dd40f58a16306a071c50d065a2fac02b84a701ea038a173c2e7179d2a661cd867707312a5e127871693eb0b9c2e849f18632100a33ec67d149d218e2b28c5e85cf0b9c3244157862e0f8c0ab4235846a04d416345198a3227c428e89f48a33146428d89ee817f218c05f49f993e627e428b89f69527089410f82d118a928be641853e841311b42014081810208245174a638846033c5a64281820e0a0243cc10710f108d611a81d694632aec13a49eb8356196430b8ca1096d13be27784de887b10f42568bd9002a03ea4f1c3a9155902060408209152e083c54f49c798320d5a4d7c015004e03f2442c09f0311220e442888191020c5c441469181e6038429342ef808e1a420c6c09b03190af628082ef05790f1e5ff8b4b058d0ca612883c714c506761a4858707ce15941948a4501be23b40ce802c8be304142f849ab807e022a43cc29302562c24534455198320d6a1a9c58303a22f9c45a810b166e15742a8855b0842108c5f183cf06a602b443c822b00c601140f444fb8fd222fa025c04b09f626ac27c84f313c526ae27d89eb095e13ec54948a98a122ec23f0c3e707d622a23e1cbf914a230d418d87c28f9b0c5c25a42a984a20aa461e473b86a20744054447384a20aa4476444b85aa06d4606443d8052005c07d44278e76109c222844b135501fe03f83cb0159109e39d89c70e7610fc4d74217842e1f843e784270fa9085e10b84730f99085e21e8216945b159c5fb49938aa615545e944f583ee31ba277c55b0aa60a1a025c4ef009613d44c9495d89ae2f52484c1dd0151241e24b85a50a7d113e1e8835e846701846364205899a2ff2002c233079a00141d2802b089e081453681fe857f30fc15f46878d0e123a478c0650735230613a888f808a03f23cec79d111e0a8414e8926911f21b4151888e916716f44ae42218a16091c110476594061d92458cc5912120b74470483391be256c16e8906906320c446182e311e520c617082df116120a662c82e105be22ca364c6c9105620c417188468d9320a441782dd10650fc636483f08417230417188f08413082c10682091461082e516820b15311f1e5228c4488e311c41da479d8f8e1e7414f87ae8207011c0814a3785f20cda457c2df05c222ba47fc8d511fe0b7449b4a299202236416e89448f5b22242dc886a8ec716e43d6475986f22e5a3a8c51514511d361f38a368c6707440f84431886210ac21e875888631d34218875088bb028c29743fb87c610ac1fd41018a1a04021dec1bb12f905ae1938c5718b90406236832d077901e61938c0e804716f43b140218dbe117200cc117003201e401280210022008c07e816b0201119600c8079004a0044011816b88ca05aa2fbc0a500fe01ec2fb445d88ba1ae22fdc6330bf51176052807f00f62f742aa857f08ba11fc658c45f08b511765ee807b0aaa01fc22e4caf83a2138c2ad8286988f) (ReplayFast.packedGroup 6 0x144436786f9040201042c985b311f2256c466884712d2093c24e81f70eae18a45f28a4914c11d5e02088cd0ade24dc59e86f7128a0fec1f18b3a8def00841a889b30eae1bdc07d81df180a2d0a242c02104a60b3c5e182c7143e034429181cf090a2afa163c2ed058d238e47584f512490b1e12982cf178630a416344b3802e02221a2c0b70a220d144be81a7149e0c2c5ef858b185e0a542c883bf97e20b121a2c0b7185e0a541a283bf0a2201042c585b30b221b345fb8c2317ca29bc09c82b8837f01140df43458fb202dc4718295077e12cc2c885bf0b660d144ad8317125112ce14a8a690c3a192c1fd85110b22092c14a85b30e020c2c25987571399238e1df8c3d008216442d988df11c61c844684c3d808216cc41781ab11bd0efe2888629077d30d641c81ab125d0efe2c582c5185e162c3408295049629a430e864b07f60efc18585910e010efe28883bf0b8e0e541a88c338b7e329a617c041131b16fc46bc5b311990efe2848463077d179612785e483d70b542858221036a091c09a822503da07ac159877c8adb15b42b788d68437141c196803b0b3e086c4bb4971862225c2288caf50a2213cc4c6467d82820552288c67d15e90a36288828c8cfb19f463a4c1b8642305612a84a8970f15945c3467d97a6141c29c85210cf92ffe14c829b0f6d2fc61a286808297117c0a54bb5852a2ed2430c09f039e21825e9c4f917cd2ed614c887494ef149c26f43558a420d54054471d8e3a07b22e7c0690735034e06980fc8a87128c64e82f714ed0cee124833a87db0fcc5f841b398ba129c1f583ed036513162d387c2898312642e7432b837630320decc1f0e320caa020c04118e906ce0de81b30059129e26084c50ab22ed2024c4a5094e12a2020c0410a0e1b3c024862b0a7214fc0108a510f8600a45ff8bd30a8606ec34f8c0d12d616a4607c3d3175321e424945438082141c36780490a7e00843e1862b17fe150c5e9816b0ac6164c07f8ba90b7e16cc49b887f128a1f0464f88f88a87141c1f9810d0a8611ec4b54bd397a629aa5ffc24903b202b21e0c2d707812fde2df8a490c79012602480410d9e141c29c867d08ce2b261e9848e8cfb141c010853f049218ac056404980822fdc2c28a4f0946074433e831f14ee25f452780490946158c0108ac897f3225c14f893683ab161429181d509bd113e227853897e3161c5f847db890e05e40be87da97ef16cc2df8bf690cf12944334bf792c613cc48e4bd997b2034a5e6cc110a122f341dd4bf597c200dc0478091072a11f400b844e808301045f3c5bf05852f965f08037073529ae4fd8c390cee0f3c1e88a6a808316fc27580410b66258a379cc110a121bcc1dd4b4798222d1c5e6c515191d2f2e44e81ec97932b1c0214b3587a227ea58ac69907961cee1f484610dab052c068845a8d43044414545e18bc214f229dc5a70a750b9617280ac8bc316844ae44ab98e61b52254c0f917990cd6236833508060c7406f433587d6037a156c4ab0952037a07dc0210a1213845178c308083010407d42a18f460cd4400404198ea01040e883510e760ab42918021192a02b2020c04101f716fc2d98be4808331d42c58b350d0231d40e882ad0d9e010437c8b350b0a162c01085bf0542053452280fa854316fc2f0828f18ea1b3c6558041166a161415080fb0b6624dc4a2895b108e06ac35083fa854316fc63a86cf1956074415680410df2008455b8c230b6624dc3e0894512b60a8400e88f8948b11ac55b84968bc331d40e882ad0df22a242c28021148a2274319448b8bc2122a522c06500d2291458a42ad8a420d3c05440418df200841568bc900d627ec319834f049201045e5813e966b07442c28251054e2cd45f1828697cb247427c895a97c71be41754bc9855a07442c28021179232bc4a583d10a4602b444e80670c650d4e15683528543093415088a497ab0f241ca4bd382160ab40358c4f030e2f4c0e68051166e17ac0f84bd3804202b41a689fa83070ab40358183189d0cae23b832a979b039401644ef8b0a074415681090ace03b4194422d8b0a08b207dc45f0aca18a407d80d1060e034a116c22b045a13ba084c25d02112cd65e181b9059e159c12c80210b0a074414580cf1086149c60c8b34977f227c14f895a97770f3c0564bb58b4a100a5d8c0d101f92ebe57a8282884311dc2104af58b6616fc48e4a0188d2280208dcaa9142a046c57a4ba398fe080a2f2c1f70bc903d607a8002970f0f9c5a44b8183ee1db243cc0a1031121a60f781eb018e01b23f0c5590fc111be2ac855d10d1007e237801e8187030c04746c782f221e2029c0530d8d0476029811c87eb014c1fa43af80a60eba3f9c0530fe506060298180836f014c0db40df80a6037a0e2c05303891a3e029868e945f014c51740e380a6038a44ec05311390676029819c80ff014c03f452780a6149a5a4c05316911a46029869086a7014c1a9432980a60ca2119c05304651a1e029868696f3014c61a4b4380a62d0a5bac05319150bf602982fc96c7014c624467b80a619ea3e1c0530f852b2e0298aca9653014c5b14ac980a62e8a542c053150929160298a44957f014c56442cb80a60b2a36ac0530da90c6e029831a8083014c0204ab780a630ba555c053177d02b602980ac805b014c0164aa380a62eba332c66d0cc9)) (q (ReplayFast.packedGroup 6 0xe742f241738b6625141008a870b2e1a14322800d0b160fec16241358a0e2eda080c1151579032e0798aca809f159c1e0400d8b1618e4006898d006b16cc2df829b0f8100362dd85bf1162125410085970d12199c0068035118a22fc46484a1094e05c445c4035801a080445884950b2e1a2433385bd0b7e162c2538c770a0e29445f5835b006a0cb402780f7037607ac5f08b0f0932032c43182cf040604d40808171124620fc3fd88f501062992080c83b123e1fdc08088ee82e30d043a884d0826b20d448687f511d2040604181f714c9032e4898939158a2522027c2010b160ae45b340358b1612542df85bb0b2e129c63b8507176e1a1430b858b057200d443d887912bd00d64bb8057034e15343e58b5f10d621dc1a08870801b263410088b1092a165c3428659019604d40808af517ce1c3c1858201116212542cb86830c9e188434486670d0a19b432c85b30b7616f42df875f0e1e2cc41868035001a257c3c0818e801b309c24e804f0f7a2504397851f0682134c0e1800c809f309c24e80f70f02013c41d891f1576220c1ce8b8111dd013e28f834109a6013c0e1800d179a1eba006c1070a92105c20c83e502e2003423a4101840212542cb86850c2e16fc0ba849d0ffe040443b82930f7104063448667020205cc435417592a621e443a41738682088c26841358d06193c34286590b7a16fc2c5891314061ed449c89490e1e2cc408383410616248420b83e10411032e24a85970d0a1964065813506161c3c5f3413598ba0fac1c88c0b14b9032e34486670d0a19b430b86590b7a16fc24a858b0b82280c3da89390e4e1c944a4875f093a1c3c083851f006a2d1c490830f10e607f40c5829302e604d441e81a901062fd45268a3902ea05dc08980cb0b9121ce07b810110e521e62508100894f0c9c1cd84a703ca2d9a3ffc7b3052621c209acb470269147e250851f06861342080c6850c2e1a0c53d89b4809330b40808048831f248c4418abb11ea063a3c0c46713a51b763ff817f10350d1e3c086dd068e251a433c35b0602100a10dc25310f1038e071821a902b128c433422d845208b23fcc45f09b10a4e1498a68854b01cc15243298ace0ca224fc2511181071e0c881c681c70404071430d861a127c25a47818ff21e040bf8814916303bc3d2c58b05721b641008b6689ab0b4450e4447888e1a12262c0471779111e1f18446891b03f40688ab8884f1cec1d28105162903be0778339995631d2077c0ef023b162c0dd897d18ed03be0778c75023a09442c282a703a20a1c14580a312122f8a077c0ef18ea1b3c078833901f62bd410083310b160b145f3844118f10ce6035839b13f60d2c07680fb06710bee2628c5c81df31d4367842701de220c45886cf18ea03bc441842704020bec26a8af481df109c63a86cf0f4a22c4608851501de162c2df85b3058a2f9c31c898d128a121447c83e3093a0ac4127848c916308042c5871d0b6616fc1628be70c72251449483e315991e9617d87a518221dc43ebc03b0a4222723d2caf5040213562c585bf0b660b145f3898d0f8224a4220856f0536151217dc35107220e6417d80690a121dc455584e0884f31d43678427188e094c44184ef09aa26342d982010fae03bc2c58af50b7e2f9c31c89290f8212743d28c848faf16cc57a844d086a1f5a26ac56701ee308c0c480c508fa0fa426a839889df159c1f387a301ca2d22213c6cf18ea109c277483791c620da277c0f709dd1e9614d8a5489df03bc100858b11622bd427785bf0b662f9c31c898d0f82127414d85970d0a196433689730d172f3449444ef889a10d45cb442788ce1362151c2a305320a6c3de42a391920a8c3d2411d84a2161415381d1050e0a2c08e8bc30bd604c40f4411d81da0a9c2c281d10212094414380a30a4e159c55f811d18320b3c34540a38146109a08ec2a7036209442c281d1050e0424076856709de2afc293811d0602297c345c68b09cd24265e181110e1709442c282a703a20a2c2b3810d0e162afa10bc497042d152608385490e2d009e1598a85004d23ae1f58842898b0c64254431b92760fec497402796c6009c42140b380d630e4059833884af06ec12b82b304ea037426242578ab6095412b831b158122c6533862916121cec18c83a490f30acc1678a40905304dc24b41a5834a2a8a258c42b07c612c217dcc051366160c1a882fb174106960fd81a48eaf2a840918a0a8e3b162c2df814c8403162c1008c7687ef091c1fb46f793e2037a33ec351168515b629286cc85f70bec5a6422187320e6c1a58338826b091c28582d5044204d40da871c840332ac100456b905222c224ac56b0ad9080610084950cfa141c367846b0d3f14e4564896a8a2300840dd8aca892b144410086cf0cfa141c29c896b07a227ec64d83d30312125233ec2010b6616fc5f384eb12c5164e64d847c8403144410080210b261b3a2f4c58306a20f9c53144859626211a0e5c48503621a7a0d2c1cb0349164e37c8a450a420d3c29e8909073116462ae82571699121660b80f315090d162db87c084030d141de858b0e8a16fc36783450a2201042c58201090a220c15985930dee05342d985908b270acc1298021184621e4138889d03120fa42f0806903d91646524892912b60b3c1298937062e0ffc4d7864d14be17a433e42018b22) (q (ReplayFast.packedGroup 6 0x6e417480c702d600340bb83f10b4a043c0f1853e822713144788bbc821f04840928756818f05c408780cf02e6044a04dc019018e06c40dc837b01360cde034836685f72a8c17d409b884a09bc19b809b06cf062461143378ace12a45518319066e0c0c1cb4255848e142c39440c784ea09542ae8019018e119c17d809b1031031e13a855715ee1b3200cc37b0032300c2fc80c7120e0c9e2128c76863b0d8c5b7424586da0d9c5b541298b8616e44ca40af84a6123200cc42500322f0c0d8825317f631dc163824503e2218411a4019815e026c0c48018815f04a41748229015e31040dd8275098a25dc2ae855713063024193800d02de298c1f88519073e2e12057c129045202bc21281fd85722eba094c37b08ce039418e840303fa0dfc1be4121955228540908b5a824b049409489fe86ff306c615431d8aba23aa0fec31d03f90df6529873a86f710943664327864e0d6a1b4c7db0f71055e4ea89a913da27140ab882286b302b41a78398869727dc4d489c50e4227b219bc31906920e5a199c24f03ee147415e432d80d207c2181c34b060616242af42f785f20e42014c02907d90a8640082f705410c9e1ac8c428637117c24b42b986360ae41c4837d0706285a17ac32705ea0da41bd8b70864f2dac507836f16d10c6e15c831b06fe0ddc513431b94360e145c842b985720c6c1bc837b14550c6e5128381174d0c3e5bc8b0e861b29cc29c42f594220d8c50942c38a0e2b4215ccb93171e0e1c50c42a3940e2c7c1b78b1a815f011c19b4099815e026214ac9bf0622269a114c029002e03f2104c2510b0a1a82100c3eb080507f660a884283d706440b48bfc83b323ec0fb884c83af0c543a58c86836707dc427417184ea01145dc416b86a2160c2c8842304ea0fcc4474163862a12ec2e840e78b0e042c21040c98192125a02bc327036500d61f4805705f2116a006c98d05ea003401a87dd0d9d00d600686cf08be307c23b83ef0e321b842484025862627d2006c5bf0019007615981bb1785003663a801d0d9e0034073803501de06ec17e8a6b12ee004401287710665039e2c585b3017e007436781d7001a08043d580350ade162c0b581630b2e1a1434486170cce0764073866d0c8a141c0f5817104122a2c2a3824b179a21b20b8c931094205c20f5c90f10d6092c10441d9949e25f418581a7077d05ae2838a6b067618ac0ec86df015900d600e85070d9e05ac0068a5117d6037c391871b086a00745ed820103ae1b3c3d580e3012200d2065c5070195039e5348870803b00745f3407989660eda00ec5b3003a01e44a28595001a08041f182231412039c57a407980f21f6200ecbe700f215bc10085bb03d6075c367801d00f207f42d9856f04021f6411486850b2e10ac4a242298b66127432c866d0f9a1a2a0fec5bb0ade08040c581eb926625040fe842b088d01e600e80f10019007600682010b16007403c8295176a097c438822307c610ac504886b01cf0c2c61c4079803a01e4114861d0c960c6a03cc201003a162c03c81eb0d0212741258aaf096230d203cc5bb0b161a0424e8079096232ac4a0401d8b16007414a8680803b1b3c2b7820105462bd400e81eb086a165c34286170b160ae200ec5bb003a119c2b2856f061a0b0c073893b10ea255c21a8a6d0bae23ca073c49d096a039c2e642c38ade198432e861f0d120b0a186c56f0c2a1a0c161ca690b2e10d443842a3801a1b3c10082a2803b119c2b2824b003a29b443d42a38b160b0c5f3870f06160a8a161c6610c3e0ae653486808547119c24b813707350a6e11189388533028454c422994d221d2111c4351419082632283e3179e13042ec41fd8b2e10ac30441d7801a050c3674079995624ca02bc3e9165e1a62006c2f5131a16fc63381d70b7e319c2df81fd001a113421c86cf08ce015c03c8af480af24441938c5d0ab2015c63a41fd8b7e0034226843905360ce410085b318ea2bd43678c2303fa03dc0c489450bd2164a0fec5b30b161a045f38919108d07ae438883b123224ea0ebc00d088a1f6200ec24b0039070e6558c76835305ec41e418f82f21b720c5c45f13a5032e1dd803b182218ac12483cd015900362df88d7001a0bd2011cbd901f9003663a85bf00461e9400681bb12ee0c2c07787ab019608040c585b30c7a1bcc5248be1151d062e2b7858b040e22cc14d84e507fd032e3d581bb17b601240488201006b16cc5fb8a8e8047162c63b800d0a0e1e940dd804f0046032a006c00d18e900761278864801b2f9c00e8339001a08042df803482ef164c40c40358ade05dc24e85970a8a1a1433686cf179a062a00ecbe7001a0ce43d28035003a03bc2b782010b2e151434286590be619b4387830b0b7e063c2848471073a13fc3b684850a3a23d20c7c8371251062e2d98928801b1f642df800d02ef0a6c633400d801a0b0c100856f0b2e1a1432c870f0616200436741738aae16441a48a84801b05cc463817701de12540b9800d0eee16fc100818f0b2e1a14322818a831f0a6414d87ba83170fec49f417782e6231c12086d9040215bc125859719461a120b9c5bf02e505d611481d682e726342dd8a87001a05cc14786d905460a6c07787b111661ee43d983e3195612843c6817517fe06ec09a8bc3061611643d4417589420f8c173831706161ebc4418abb0f52) (ReplayFast.packedGroup 6 0x574655801902ba094c167801105660ad409f806d0a46148450e8c2900ca1b3443184670a6e072c0f6406d82ba0044159847d02ea14e4033c5a51031019612982cf188e26bc52f8bb1113a019200cc15d04a6311c00882b30ace019c00c81b5048e142c0ab8a930efa00fc0f684db12ba135c0d280d280330b3c129815d00ce148c50e81f50a42145400680110566049c15a813f185207fc5eb897d002a00ac4d7874d14e605d44418863074a320433c853703da01b433f8ab9028202cc0b58019075226a20b5c7450c7205ac0aa8673056102ce4c480b302d9019e0ae83f702ba094c1678c4700220acc2b3813f015205d4441817310c6119c277850700ce066e2338c5d18e608f20b9c253059e04fc0548011056605cc12982cf02ba04fc1aa8c470313227429e417580220ad4366417384a60b3c4d7822901560d5a0aec011056a31da0abc1fb036a094c16784d5059a027c12185fd043e05744d5412796fa2ae2091c00d12ce232c42284f511ed019603281ec823f048c093811f13fd048e5028123152104fe0e7819b1439048619288f081931fac411885b12de05e40ab40b392b2237417089ec815702ac10d89de80cf15642aa846f09ce0f3c5d4401993aa1fac08388e6802300642d383270192019c0358011037625f409040118032019c06480f1064e0dec0e280110ee202660ba80b280cf032419380190b4e09141bd806703760bf400887710f4d019e00c82cf064e03241bd8425175e169c2d482d705aa09140c485c700c6019c136833104aa0ba4110817303fa04fc04c8b6906e22db2136c59f146e010a0c4c327084a08840b9858900320b3c1228255175e0ba42d381fd03120bd20fecc7d0a7106262b3826d05dd05ce1108019059e0b5c16a824506f6109412a8baf05d21f7419881fd0b8e003404d817303122dba0fec33103f9088600c82cf05ae0ba4122837b084a2ebc16a8255001a09bc11085c70bf230c404d8331020a29c45b68ad3102610a4406422180320b3c1748327019209141bd8425175e095413782d505ae169c2b3826d04e603b40f7827905ea0cc4110844884f3137460c830c84df00345d787dd01360cc45b68b6f07062daa12ac00d07e104865288120848b03c406440998136026427989708193006419382d70b52169c1bd80c90a7d08c601e806c84430be41dd41cb80d220620acc531151a1b52089c00d10b600344fb890b12de1b6c47340e18a2616d42e1891c818f24140fb88568033159c00c837b08d60c9c0638a6d0756125a063c37b0ace0c9c4548327018e072c0dc8159044210942c480190ace06c4070826f048a078c29e8113046201841c84245873208c660c8bc515cd0566193837b018e1be400c846b039606e40d8826f04620564122847900422912122c3ad075e115a118c6f9037206c4235846509260ebc23c889d015a178419640c78032072c0dd81b501d208840ca842505d200341f880f7018d08861bd801908d613620e5c2e900320dec2358567064e0034074827501ee15742ab852511522a0c2cd8ba307e2088406381cb16ca056465882ff05ed072e00c80210395031e1988baf073e031a110c01906f609d42ab855d08d62fcc60f847703960bfc20e421b81560bb20f8c49b09a2318c25b41b3937e06cc47e417189961324591416d827e09145b4837916e104fe5bb831d16fd044e0e58bc508b90136481895105ba236a013ca2909f60b8c3f488ee80330064013811311060c9a00ec067030e04fa00cc027188e006410d82530ace00742128221003227ec00ec1130032009c51180ed0122311c10d801d01e2013417f8425183e0034141800d06622f0c0d3809b058a05b42f68429192505b61a5813182d629e205cc9610b7227ca04cc4f309f226da026c019004e0074078833102262f0c623821b0056288c12980ed0232159c193842502e208d40f881e3026e04c41188589060a2ebc19884810122098c162804d0bda10a42208c92809b01345e9809b15f22d745588b53165609e405c404d974a01345858abd173a2d645b38a8f00ee0f140b682f3013108c615b841f0612114455c41f1864e07c4089417182e202a40e782c683e3009c6238019043600ac51182531612227416381f10df208d20b7c5b3046102be0b78a59015e2e441b58b8c84430d24180830282df05bc31341718a460b1a0b7c759171e0db45c540af86ee0d945cc4027804e06d451880270d9a280401381b504aa31da025c04b0a3205bc5ca409b813602bc4dc4027864e109401381bb0585009e193837b0ace22a400c80ed06f603c4193802701662ebc198809105d200340b983f1013629c4110819502e1088604d856704ea15742ab8ba302e102ce0598a6a83b32f9c4fe418989f213b404d8a71134621640418820804f006407880ed004e05d60358220804f006407881730662009c5d74173801a27f2013c00d07e20064076809101e20ba404d8a710042009c015820302e32cfc578816b8e8a16e44228083124d049647f86cb05be0b84455412183e605d40f7411380322884366410f8b722452063cb6d16820a5404d81d9015f0c4418a89a081370c4c18a899a8033026c00c8bc3037202ba00cc4250032234c5d680198032026c1bd8c7702260ba40638115001a0fc4087806903c6062448340c78032026c1bd8c770226))))) (q (q (q (ReplayFast.packedGroup 6 0x4e02680110056008c079802d0b5211841148012805b0134008802b0046159c12883ef0b0e17c464b806c8057322400840238046117c3664023805a013400882510ace00ac044807b036206ec0dc8c77004629ac025402b805a1554036802b04521b3403eca6b18ed00ae016855500da005c0158bf301dd01ee016804d0022034c606406d8daa2a340828456809717dc1d7806d07e900b60268011191200b43668105176500b6023804d0022112c03e80ed012203c403d809b01ba00b40d381b1032a031c025814b00420eba025c09b043a02cc3b2402d80fa037402380f1009a004403d80ed04a2159c60685a901ca07240e682eb005a0a24610830700420fd2016c1cd039216a404d83310096155436a8bf3005a0e8c2978c1c81cb01340088c0d0b52011c03e80f100f6026c198804b0116155436a8bf301ca0144610873d08ae07a41e5889c81cb0bac11b822b0a75036e1a081f081930ebc05188ac818f0e741e480fd00b2195c33480b901b618e203dc0ed04a2159c0dd832b01ba01ec0638c1280fb011c0268011089603941cf807d0662026c0648c81026101f6072804d002206ec19585a7180e130c2a9807c81cb03941be40fd9342207c42b89cb13ca02ac4c480830682296a072c0f901ca013400881bb0656109c190807a81e7004412880f311d9034e0698c7681df0bec36640db83422bc43b640d381a61b3204dc09b0f350346026832680f7169c3ef84c300f62de2063c5550aae154c13a85a70b52130c36a885f165102ce02c865f040e192c5e78ca48157031c4f4409987b60f5c4044089884e0c1439d4049866e012203ec32b0b4e159c3cf8bb680b312e4638849b13dd012614c8366808f011c2258018808f016408e805900320cac2d38bb700b206ec055804900320cac2d38251054e305c5e18041008e0c7c04c80b318ea261c17e86f3011201f40c680d081670a9c085868f0165034603d843115ae2c845a78a8f1616083435840ab80b202ac09a8c74815701640dd80190656169c04c80f117a21b7c12b409980b206ec00c82a7008e094460b8bc3013203f406784bf17da0a2204cc0590376011c07280990dbe2de204cc58b161e31da02cc0ef18ea01342b3801904a202ac62382cf1786287c0d881b901a200b404c8587192e08cc02c84630a120ed202cc019009a02ac5e182cf04a2287c0018141034e010402c400387560c6c00140998032094405582cf009a2f0c0d88a1f01a2311c0dc802d18ea159c04c85091106309423183a1075e2f2422a4099809a00640558251059e2f0c50f8141034e010404c80f700b3162c3a28be70b6618e45fb875f00b2055204cc01904a202ac167804d1786287c020858b013203a41d58161042e036a04cc04d003231d40558251059e2f0c50f8c47037201045d880990246049e22f848f08f20f1c0c440998b16026436640ab98ea02ac28486cf055e1bca091c58b0b7a16fc10383b30eca0a6c57a40ab98ea162c05580f701e21b342338176814f16cc2df80a682272e6c3498c1e8157006405580410226162c5f385b30b7e0b1448d89290c6a1f02089c47301e7073405940ab8032010405580e90e3a036e2c58be70b6616fc162891b154e24a2055c0190082162c0558af517ce16cc2df80d5858a18e41118944815702ac63a80190d9e0134069849f0452035422f815881a7169c2d480da8157006406986cf18ea06e404c845f036202ac1ce86d50dbe0eba055c04101562bd206dc53914d6303c4b540d3803201341288c17181a16a42d38c750d9e14e44b58479079a036a059c2eb055102ae2c585b317ce16fc1628639090a140a009c2510026127a045c251182e09441438bc30bd6022a054c945085624da053c7c1088a24da009c013021a311434782ea81170a2c39e81e8804b05fc012406d8d261b52032cbd5076901361538018804b05e43f74019809a004415a801902ba00940dd800d07e22c3c24c850714a20ef44bb82e9040601940ba86f317c201b42dc885b10462bc44d4808314ad01b600683f1108a25844b388cb12de0ccc47b406581e61442026ccab02b900960088019004a0ad412a402582ba32ac026817500220ad401289ed00220ad447382b30fd60064485828f15e2044c4fb862d0c5e18943358a970eda27541ce8c1e804b16e4012404d8b7e00960ae8cab00220ad40068959108a232c00c88f7049e25bc2ba82b30f7e1cd40ba82e902ba0a3c2b38967024612740fb862d057a189432a85150a3a2a5c13e83e112c2250c0e0894b0152160c60884ef06a22e8c4938331004a2cfa01fc04d115e082a00cc011056a019400c815d0ace15b200cc065036a0b3c0ae850b048e089401f801902ea220c5c4808a80cb029c00c80110566019412982cf078e02ac1e683d3153e26ba032c15d08fa004415982b500ca0d9c366406580da006412982cf02ba00441598271135e08d4055806480db006412982cf188e057400885d500da06ec2838a51016501b6008815d0baa05d403681e10a7901b60ae88830032094c1678c4700220acc059806d135d02ce11a80ab179501b62338497110a0fa450e8c5d0cf207fa00cc01102ba0ad42b380190ada00640ae8c470ace000c612806d0a46148429b8ab7120d01b60ae8253059e04fc00c8003110602a438c8c470d22137c2aa81468033) (ReplayFast.packedGroup 6 0xc1c06c403988be161460884df1876035c183400f8d9a007c0018013095e0a3c2b2800f0b0e20040318c7700720124046825900de018425681a3087a0b4c01e4049803e000c3ca801300fa147404d40398f460f9c2c3856503a2014433e8aad030200e2007c09104b2004c001801f00fe1b342338565014601f463b8a6d011e018c00187950a3a119c2b28a6d0ae61a040d580ad0cb618a40078048815b13b406d40a3803e0a3c0e88111129d024600f80130122000c03e800300c631dc3ca851d011a026e05181f705621a0404d866e81230a3c00f809118ed028e655808e81370934134409183a216145f1848a811f21143c88824811b1da447b407f91321f5414e894280fb1f944b0829d1141018e12087e7053a259a02dc7cf126a0a7444a405184ba033c028401f803e004c39f86b8803f00ac39f801f095e0a3c02d806300f9016e03f808d00561cfc00f80030026039c162808f00b625fc443405b858a023c02d884909da2162047c681011e016e0d5805a811f2124429833d10b10236046807f995601fa046c73f003e000c00984af00fe023404d82c50d020aac4eb863880fb01f400ec1830039018e00180d1014630e405b8c0080b702e4032806300b605ba046c7d718210196649894280c7265c4ea89f300b713b40b14043909606ac444401f80ca000c147807f003e016c19a8c310392010c12381af026e07a202dc28f00ca01fc031801f08ce1594257805b14da0df2031c06b14ba308c0c38c8d177627ea02dc0650e7e159400984af051e023404781c903a2016c2aa855d1546154403183750505016e147801300ca01fc04781d1095e007c233800318ba066c185805b0122077409b890681231cfc00181f30472092424783751556221c4038849131e1e0c0d5849b0429023e2578003011e024462e805b03dd024623380d2811f119c414407f8e7e31da032c73f0d99004e36f801280a3074445340138006013400980e70d9d0076085801d01660734056847b069a19d2022c25b039223b2009c0030b2a01fc022833900821b3c032808f15ea01ac535801306160142047c08f0d9e01942df85b3062a0244061408f8b6601fc5fc4065808a01fc14780b7011d004e2348065072627e41e48c31091e0edc00980c0816f01ac319822d0b0a074408480fb13f604841a7852b14ed02762b4874880ff011419c858b051e1b3c00f8c77008714242368565066a30c42708187008601fc45482db025e074a022c003008a0ce42ca80410b7e16cc2c582c50d02211c4948945062e2f3c0d580c881230b9c4a2408f808202da028c4530eba014431f809c808b000c3678467067212bc01a80d5008a02440cc8c75092e29ac0c381d5011d035602d8a6681a714a40978496807307bc01c886881a316140e88109151206dc051409188ce0242064c58b0c9219743af8638818f074445a8b37195a0d4a061c8a3053e258a05bc58b0b6616fc06a8af4816701ac0598b37116a17ac0f440b38b0e000c084879681232a8c37b408997aa11c202ecb77099e2c9a02dc679189900d601a8be701661b3c2d980b7001a0244061858f0b2a00d40788089051e162c63b805b014629aa02dc03513c61b7c2df8119008209dc57a805b0b0a074415684e30fc2066a02dc94512c6126c46c83410cae197c331863b09a60e2c1c683d900b6017452e8c69054502261478801011a022439c829f0df902462df80c30b6602dc147800d0082162c2ca80c703a2024457a82c503ae18e2063c00d0082162c162896309362a9a061c5b3016e162c0018794811b0a8404640b78166000c00680c70082162c2d980c30aca02dc2df8c770d9a119c536884713c61a8a061c00d008216cc2df83390185031e2df800d016e01042d988f912d209345888339108d030e43f8847126e0c5c35140b38b66270a055c003016d028e0e8809180d607ba047c06b06b1022e4c98bdc81130674046407b8006065a036cacf01390166061808f193614f2028c5bb0b7e16745e78940806b00d44be8c74806b162c01a86cc807b11ac55282cc806b162c63b803508d6141c34f40358b1631dc2c586cd007a00d44bb8321084d00d64bb803d065e119c08b830f029200d2027c5b30b7e02a2026c58b17d100f600180ff007a162c63b85070a722cd44b5403d8b1631dc4bb8c75001a158c587855b0aa612940238c1306b600f41ba8af4808f042c40a402d826629a200cc5a90449005e0c881690e05004e00b8c0a8007000c0098c47059e094c00c82a703a2229c60680cf036206e40648328802700641538251000607440098583050e028c00182510b060a9c0e888a7021a1c2c04580f9170d004e016800300321614128804d03a20a1c2b3801301da042404580a305d62afc29382371832139a016c0f100270064001804d03a20822001c0191912000c0098c770d9a1424027401398ee006422580030de61b32008c651082d000e009804d0022094c5fd8002802301340088c5b009a004401681bd0d9900b63668567008e0134008844b04a2004c16b832b01d203dc60681a703620654016846b18ee164c24b848f0772012c0ed81e300a214f405186868097098454c402d805a044c366402d86620e7c04d8b45036602ac3a5805880270134008801300573224366401380260b3c1298c47024e0342011cc5b18ed)) (q (ReplayFast.packedGroup 6 0x2440274093808616d428985b90f5a023c0d58cab1069010e3d6808f123a04a40498cab0085024e047849b175e32245108599119e026c030889b0012186c4bd80918cba278c25c40838b72245a03dc40b112501de2e289c880bb00a405b805d146901d6052847e80bb05c402e40698c22013e3008cab004201a449a804f00fe1a32027c021125e20e4001886f035601a449a807512621c7c64488bd0b32288412586530af224ac3d8861b0c2a041c32e862104fe00f4579845f024a0c2c487808317ba169c2ab8b39009d01a6001892f00ea24c4275858b107221bc03489eb0d4a1a1401a4075978e0bc2027c5cf103100d62d985bf0b7a2544020800f006a16fc02740358ff216fc020800f0b66162c63b86cd00ea15942338a6d006a013e04e804f0b2d00d642385650042256c020800f0b0e0f9c3d1880100f60c2c351887f110600d203ac041001e16cc2df858b0d9a01d42cb80a701ce02a203ac5bf001e16cc49b858b0b1a000c2a0868080030004049404991020c4c024407383562bbc44d407184961d6a003c1ab1459000600085bf000216cc39b4001800201d434e80030dce030c00385e30c320a4c64486fe800f01c4003807302a901d651080c28003000403a807700061b0a03bc0750002030c34b80750002001c061807300e205e40a885e30c320a4c64486c480eb030c5108075019e01d4001823f000e05e403a80c300e601c40a885e30c320a4c2e28c890e0901d606180770122170c06480751442031a03ac07100ea1b44302881c81933224510869a812301dc00380c300e601c403a817900fe170c10981510bc61864149809119120084383409199121c2203bc0c31912000c37580c30dc6288403e85c30dea00842cc86f10dde02b408386e9086e2f1c39584ed0121001e00380770d6a32240614077800e000c35986b700021abc038807500ee0324306889a819308ec35f81ab0d7a00840684077800e000435786b700061acc03880750422180c30c850e800301dc064807700021bec0c586470ee5000603b80c9019601dc38a82d104c6030c0008784819701dc00380cb0d8103462e286ba819701cc03880cb00ee089c00186fa819718c42f3815480ef01dc2dc872c80ef032c323807701a2035437680d281ab01cc03a871105821cc2069c07300ea034c160872703161b9a069c6e50316184a068c0770196089c2dc870c80ef01dc03a862f0cd614143958bc70185032e2dc82d10186191c398860b08be032a003c00701871ccc2dc8774800f001c06140cf8b8a1a9a065c6ed0e4d030e37680c281931bb43b040c38e4e16e43b04007800e0b6400180c2800f000c0008bc70c820b4c395846b0ac201cc0388075092e123c0c2816702b628f41528053000e290c51d84cf147e1ff41e440838106125a063c6a900421aaa061c0010c8103061e7867080db01b432940bf86ea21f415c40b9804231da05bc9cf0b7224f2027cc33000610d4006800f009e1b3c2c58af50c5218e463b868114ce00841858be7006a069c4b64025804a1de43c6817d0f1d009601281a90fd902ce0c981f8815b14fc2128bc703ce012c3a340a399561e4c2dc878c81371d8c3e24099801e02fa048c1190201023e087898a8043117c0108496810f1ec42dc87d08043141c3a38021145d020e517874680c7128403184d080ff0464022c9dd0006011203ec7990b721e82037c607125901ae3a78525006d0136026878680af015c1b44069801e097a014c0291119005600a881680c326042dc891080b7102c2098abc80b32cb42068a9a80af046424387db02f62522026c6dd02f6063c4a64047889e0e52022c00f052d00f60d58bc08057047c08d4029938e103a011c77f0fa5003e011800f0e7e1b7c35c4023800600f4007c003001d007640280991035003e00e83230f5600a40078c890b66008a014c323003a1eac644800f12b216e4011cbbf13d9007602680590056008c14780c7008a024402d801d0052050c02287dd006a06fc023850700ad0166026802b051e016c02c806b14d618cc646824906b10166015805b009a008c034850700c2050c0fe80cb00b201042d980c30b7e2bd45fb894506822a02034c023001e2f9a02dcc750045013602680238046266401540578122040a011c087051e008c283805700c201a43e14057810e008c283802b00ae016c53587c30a7e0cec29c80ff00de2aac630406f8cf6051202dc0870046015c0158c8902ca032c032850700b60594162805905560a0c3a0874500de02e202bc08700560a3c02b8c5b004601842838a5100b62fac06f807f00ae038c2838a5117d6037c32d807d0682023c3ca842f0cb610dc3ce81650ef601640418a7e80470a3c011409188ce1fca046c3c9153d021e0078c8913f901be1a0808306221f1c53a40698ac616140e884a301b1018e332850080c3161452781d10a85016e2a6887d097901560bc881080a31d2c02a401f8b722722007c003003e003c01ec03d0d59012618a888a801f003c01ec5810b5d003e007803993321b32009c0690531003e0098003003e00e463b800f0d9a32ac047805b00fe01f43ca80630aee126c1f186810b7206ac3df814d0e26190c3908c370f3a023404386f28073007c63b86cd051e07442c2845f091600e4290852305d60b9412c894f04922d8406b803b0b42) (q (ReplayFast.packedGroup 6 0x308c005805d007d002e00f805d0015007e611800b8202002c00f806a80530314533400b801600a402ec0b908ce123c08780af00ab0314073402980160ba405c810101be299c06280cb0052017456381210461002e17481011846002c02a8695011a00a202ac0b90202032c34a802880170ec41748101158e0fa423080b90806043c00180550282116c1e582f9001601bc02e8123046101be05c853f023e0302015c02b0866046c08f8127071e01ba069c5b901a5025629c8095001e0302069c0d3098e020c3aa40d38006034c28e824081a716e408984cf0996034c24d824b04ee15c426381330b6209ec06e85d90ca2106c07440dd82320f84080813508c2037434a8ab2826716e408984cf0996092c13b8571098e04e43118111020201ac09983e107c610240348461026a04da099c0d30522185409941398c2e04ca089c5b9022504de06e8b9c826b01ac1f18069011a1a5409a8b9d08122aca09ac411080e2af208cc06907c603a2089c0d30226126c125851d0a3615c428a8965023201a40068c1d0216210208cc10100d60f8c2ec862301360fdc020878c8227034c12585710ed606ac30d86150cba188463284cb0b5a044a069c51d0b72034c4aa40e9820201aa069c5b90a361474003896480df2c945bd8b83162e2d445b984cd0f1214d403740c58632040405c8119018a0d7c6058a5d0bb5031618c8119080203a4062874301a5040e2b58831007a033a069c00d0c52040a02ac05501a500f602a803c80db0154036409b80aa026a016c055005904ce02a8a6882630154380412f80aa1c5a096c055194504ae02a88a4801f1754007412980aa04aa093c1df001d048e09d800e824304f4007411f83ce003a08ec05504cd046e0f2800e823304e4007411780aa04b2089c05504f9044602a827e81d3039c314831901163242073c101017217e405f40e598a60ec202ac28f001d008e03580230efe015206fc1010d2903765d58c6908a90166174805880bb037c02e80dd01d2284206fca1316e203945bd40cf81861fc443f405d942a039c5b9405980ba15ac01380591665007600e80cf01be202a087c3cf001a04041af8677040104362da88c8800f270400340ad815a001a045c08b000d042e305800682132614003410597ba001a07ec581000d03e62bf800681a315f400340c1800e16640254091800e1664048407b8066083c2fa8bef0bde183c0d6807b0b950236003846107d2100c18c8101178e030404640cb801a040443e8866818716e41ee40b9978e001a055c0690c0e184400380610006225c04188d500fe10140348a2100ce1f4406d86c68133001c5e3801280cf001c5e380ad0026019a041cc89000d01fe08085fe80e3093412588b680930124286406f8bf602aa032c2d105a6009201cc433085a01ba006c4670762001c21281010b4a14fc01c81e7001900e600385a50a7e10940f38038808328840034039800e2f742be81010b4a14e41cc83d11531003e2128006801b001c5ee857d017d001e05c80030d02001c061803903860032003c1c3000601040a9800713c600e400788330c7201c40ec4039800e07644f181ab12da18e2010c3e30ae61732003cc770106001c00186810d9a0b142dc80390042026432681d90c3e070c03f800c807300e407e8064810701a40e1803900d60f8c020800302a6001c366802103b206ac3a980d107f9001e00380690d9a00840ec831701f6032a003c6cd058a00840ec8cab000603e40418681001a00e4003806481f30c2c0108c3901f1040e22d8a8d08ad04062cc8038817302e436640fd87c60ff207cc08f03b1031e063808f12f103ce2dc806a81e3000c43b403d80fe2b3c01e40ab86c202aa021c33f008503be1b1804281db0db402140e986d6010a073c36f008503961b9804281c70e0c02140e18886010a06fc3db008503761c2804281b710dc02140d98682010a03dc4f70085016e46f85b91185016603d805b00b22ad202dc4c900b501ee03d8ab5081a2e7a02cc059081a132c5ce40af872202bc02140bf817e010a06bc5c500d503560cf86da81a708fc15f843a81a312e432685470edd033e1ea8042801b00341554065801a0192065c00d124d02ae00684fc80830034422403589da010a006c6cf18ea00845f38c751956003405581ab04310036001800d006a1a1430b86590082003c2c584b70a8e099434040c98006227a063c4290085030e2dc8098816f0fe430e40a994fa2d541078b1880ff06ac13540198b4a0062035c06b00fe1ecc51080a880d72514054806b1282322445f800310e202dc28480c7127616dc49c80ad07be010c41d81ab0ca6186c32e8af3012102de2ee891f018601ac4a080b7195620ea05bc0a9178e031c49d80a9016e126c64488bf0ca6186c30a865d136a00f41f0830b062e317403440c78152270403589408187000c43840a9994e250a035c5b512890116022806a814f011454e4005808a0012052c04514d9027602285aa813715ec140409389e2010a048cbc7016d023e18a804281072eb446940618b7201a2022c5a30a9e2fcc022404f8fc616e43db404599322dd431b404380862f1c5d74043808a010c0414045975e2f1c4c88043975e010c4e080e08087000c04787ad008616d42dc85130126126c5d78c891442166445c809b008a01844ba80090c36) (ReplayFast.packedGroup 5 0xa141e985a70a6e012c02983c7023600dc06780970b72209a006c00d004a020c42e887f0aea008c43a810100d6007c24d803501a6036425a8c6309a1003611f887f004621d4020807d010602e4080800b001a00640338095014e0a1408a80c315510096002823f004621d4034831710da03ec0054023800e002a00fc0b901e1002e020800a803b0014055880e8017002c1644019800a01a4216806a802b001407080db1121002e0058014802f0014024401580061222006c00301062174083806a8017020c00680150016043200ac5b90019003e0028060801b002c00680831199003600585c301062392005c24b00160014034812b01d1002e00286110a1e187432587130202170c4cf400581720054611801f0246007c08f801f001a046c3be8101001e0d74014800b000a008c02b8577007e036458e8a8116ae083c0128019043e029436b81f5009a145c0314005803a007c006811b0efa0404007835d002a005c0028adb15d62bfc525812700a9001600f800d02361df4080800f06ba005400582bb01da291c56c8ae9017600cc1078535024e2b7c0e3819101660214058853315ca0e9c57e80051609005e00f800d02361df4080800f06ba00545838b0315da2b7452680ef15f608c4093809f15c628cc00b852d1619007600f800d02361df4080800f06ba005400e8083024e04540158b0716062bb456e8a4d15862b8c54a83c3017a00cc0c881eb00860332015c11b0efa00540158adb15d62bfc525805595c2064403d82048057005407180ed1601007600f800d02361df4080800f06ba00a4005802300ae0364015803f163a2a0456a8b57041e053c0128065051a0064085801c807f024c01a804d000e0d1a015c1010046036400580a91732009403280930032042c026400f801a007c05080411805003600f800d0212047c201831918e6003c00580290246000c36980e50595003e00f810501fa086c1d88b4b001d00a600580f50761007e080801f153e0f241cc8101017d007e08080c1017d0056084800d00aa100a005c083001600a400f400b80161204080801f001a00fc03a83e908060c64020802b01ee0054254402b8016007c00683e908060c2c015808b106202e42b585b7019e040c03886c9023a186c32e84e9195608ba015c0590202007c005869505d2010402e8345001a0fa4015840280bb171400540598202035c005403f80160ba4241801f001a02e4045800b09020fa434c8a9f080612ac1858041002a03dc0af8103013a1b2428583b0802b000c00a401f80161204080810501a2032c34a80bf0246047c0938c03013e02845638a330a5a0162005c00b007e)))) (q (q (ReplayFast.packedGroup 4 0x29c4f0890101aa274200cc005001604040088007002e092c04180690b7226c400e8019025e188c30b881d003f32ac4284019800a049405386008023001400b80230082001c00881010032013c00f800113b5007e07989cc800315e412583e3020e04b42ef86230ca2045c094812f0136105420b80b5068600042e9805f005e00c405b87668033013c00280190b7226ec21689cc80230014011801f0022038406d81011359007e0118041009d0046002802313b6001c00b80230022007c08089cc803f001c00b85b901d200462bc824b07c6041c06c812d0021005e041802300b6020c00b800500c2235200bc4c7002e0c2c04783170056009200bc00b1956005c08280f9000e00f404180410f1610b441640178016020c2638007002e007c1ef802b061600f4014882e8057002c01d8249023e14241ef810101120e5402383c900f1007e0418007005600f418b801e8057002c0148083195620ba014c00b0b72020c655882a804b020c00fc8d10b7222ea00bc08f006a014200ac041014500360478130800f08fc002804101fe002c07d804100fa007c08080150016001c0068017014e16e40644017800a002c003801f002e0cc4020807d0202005404180cf05d22db200fc23f00160404041800d013202e40828cab012a02b407d85570e8e) (ReplayFast.packedGroup 3 0x32ac07d885510062672009c0010022126c00380170496002c0208013085a0f8c00d80210b72009200dc00b0082001c3e08cab00361e4a009c0050016000426381010026005c0418041001e1f4401c81071956025405680fb0e8e214429b81150096014c08d8045010100060028011002e01040038001010e002c00c849b0496010400e87c10042009665586150ed61e3200ec019093615e42dc83e30496010400d854b0f260c5c1ef87c88033040402080ea8003002c0808011002e15e404180070032000403585b90a1e1854310801d004e01dc0808041014e019a00ec10100d6092c0418041022217144e48cab00ce)) (q (ReplayFast.packedGroup 2 0x1a400080070172010404187b9118a00240744001800e005c1258011000200d400680c7000a126c0058069001e01cc00f400d801a001403f400d8022000400b8007001a00440008035000e005c047806d002a002a006c0e104960032000c0050022005c005800702020004009806b003216e44d8843f1392) (q (ReplayFast.packedGroup 1 0x2405c80010b72008c006800513ce276400180070016020c04880fb11c20f8c4d283170059003600185c5001100060018000800b00144de4009800a) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17867 : (runProg 6 (evenMask 217) (s17867,get4 s17867 0) p17867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h23 h64 h74 h79 h84 h96 h104 h108 h109 h116 h117 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u45 := (R u109 Z2295 109)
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
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s17867 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4989 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1073 u117 117),Z6761,(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R u74 Z2171 74),Z3527⟩,⟨⟨Z247,Z5352,Z247,Z247⟩,⟨Z1365,(R Z7020 u116 116),Z1365,Z1365⟩,Z2454,Z3854⟩,⟨⟨(R u74 Z490 74),(R Z5558 u127 127),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u65 Z1700 65),(R Z7470 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2741 u54 54) u61 61),(R Z4320 u96 96)⟩,⟨⟨Z783,(R Z5679 u127 127),Z783,Z783⟩,⟨Z1834,(R Z7791 u108 108),Z1834,Z1834⟩,(R u121 Z3048 121),Z4745⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5049,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1124,Z6866,Z1124,Z1124⟩,(R Z2238 u108 108),Z3572⟩,⟨⟨(R u71 Z322 71),Z5410,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1410,Z7248,Z1410,Z1410⟩,(R u57 Z2518 57),Z4010⟩,⟨⟨Z554,(R Z5601 u96 96),Z554,Z554⟩,⟨Z1746,(R (R Z7562 u108 108) u116 116),Z1746,Z1746⟩,Z2857,(R Z4434 u96 96)⟩,⟨⟨(R u65 Z854 65),Z5741,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u109 Z1902 109),(R Z7830 u116 116),(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u126 Z3204 126),(R Z4798 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5243 u96 96) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1207 u20 20) u23 23),Z6926,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,Z2256,Z3696⟩,⟨⟨(R u71 Z362 71),(R Z5436 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z7295,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R Z2610 u116 116),(R Z4119 u127 127)⟩,⟨⟨Z599,(R Z5622 u96 96),Z599,Z599⟩,⟨Z1773,(R Z7656 u108 108),Z1773,Z1773⟩,(R u57 Z2940 57),Z4491⟩,⟨⟨Z917,(R (R Z5785 u117 117) u127 127),Z917,Z917⟩,(R u7 Z1981 7),(R u64 (R u62 Z3278 62) 64),(R (R Z4837 u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5325,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u121 Z1280 121),(R Z6978 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 (R u109 Z2380 109) 126),Z3783⟩,⟨⟨(R u74 Z472 74),(R Z5502 u127 127),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1560,(R Z7418 u104 104),Z1560,Z1560⟩,(R Z2662 u116 116),(R Z4251 u127 127)⟩,⟨⟨(R u74 Z685 74),(R Z5645 u96 96),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1818,(R Z7755 u108 108),Z1818,Z1818⟩,(R u126 (R u121 Z2992 121) 126),(R Z4671 u127 127)⟩,⟨⟨(R u84 Z1007 84),(R Z5852 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2083,Z3449,Z4887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5005,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1077,Z6823,Z1077,Z1077⟩,Z2193,Z3534⟩,⟨⟨Z294,(R Z5362 u127 127),Z294,Z294⟩,⟨Z1390,(R Z7025 u116 116),Z1390,Z1390⟩,(R u64 Z2464 64),Z3862⟩,⟨⟨Z522,(R Z5580 u127 127),Z522,Z522⟩,⟨Z1706,(R Z7483 u108 108),Z1706,Z1706⟩,(R u126 Z2812 126),Z4359⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z5696,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1838,(R Z7798 u104 104),Z1838,Z1838⟩,(R Z3069 u127 127),Z4749⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5208,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1161 71),(R Z6878 u108 108),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2244,Z3589⟩,⟨⟨(R u71 Z329 71),(R Z5417 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1423,(R Z7261 u108 108),Z1423,Z1423⟩,(R u121 Z2547 121),Z4027⟩,⟨⟨Z566,(R (R Z5607 u96 96) u127 127),Z566,Z566⟩,⟨Z1753,Z7604,Z1753,Z1753⟩,(R Z2874 u117 117),(R Z4447 u96 96)⟩,⟨⟨Z871,(R Z5752 u127 127),Z871,Z871⟩,⟨Z1925,(R Z7852 u116 116),Z1925,Z1925⟩,(R u126 Z3209 126),(R Z4813 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5256,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1227 84),Z6940,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2260,Z3712⟩,⟨⟨(R u71 Z368 71),(R Z5440 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1496 u125 125),Z7336,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2619,(R Z4204 u96 96)⟩,⟨⟨(R u109 Z644 109),(R Z5633 u96 96),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1793,(R Z7674 u108 108),Z1793,Z1793⟩,(R u57 Z2947 57),Z4543⟩,⟨⟨(R u84 Z945 84),(R Z5801 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u71 Z2016 71),Z3319,(R Z4858 u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5339 u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),Z6983,(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,(R u126 Z2388 126),Z3800⟩,⟨⟨(R u74 Z478 74),(R Z5509 u96 96),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z7437,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,Z2667,Z4267⟩,⟨⟨Z693,(R (R (R Z5649 u96 96) u117 117) u127 127),Z693,Z693⟩,⟨Z1822,Z7769,Z1822,Z1822⟩,(R u57 Z3019 57),Z4686⟩,⟨⟨(R u84 Z1017 84),(R Z5858 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u121 (R u109 Z2115 109) 121),Z3458,(R Z4902 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5022,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6849,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2204,Z3550⟩,⟨⟨Z298,Z5373,Z298,Z298⟩,⟨Z1395,Z7193,Z1395,Z1395⟩,(R (R Z2503 u108 108) u128 128),Z3868⟩,⟨⟨(R Z541 u79 79),(R Z5589 u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1723,Z7506,Z1723,Z1723⟩,(R u126 Z2818 126),Z4411⟩,⟨⟨(R u1 Z814 1),(R Z5701 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R Z7810 u104 104) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,(R u64 Z3088 64),Z4782⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5222 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1169 71),Z6906,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2248,Z3595⟩,⟨⟨(R u7 Z337 7),Z5425,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1430,(R Z7268 u108 108),Z1430,Z1430⟩,Z2563,Z4056⟩,⟨⟨(R u74 Z574 74),(R Z5612 u96 96),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1759,(R Z7627 u108 108),Z1759,Z1759⟩,Z2878,(R Z4459 u96 96)⟩,⟨⟨(R u84 Z892 84),(R Z5760 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R Z1948 u46 46) u54 54),Z3231,(R Z4828 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5276 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1265 121),Z6950,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u109 Z2336 109),Z3718⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5463 u127 127),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u126 Z1535 126),(R Z7358 u108 108),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2634,Z4215⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R (R Z5637 u96 96) u127 127),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨Z1799,(R Z7701 u108 108),Z1799,Z1799⟩,(R u121 Z2953 121),Z4564⟩,⟨⟨(R u84 Z952 84),(R (R Z5813 u117 117) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u71 Z2022 71),Z3351,(R Z4867 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5343 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u74 Z1328 74),Z7001,(R u74 Z1328 74),(R u74 Z1328 74)⟩,(R u126 Z2394 126),Z3806⟩,⟨⟨(R u74 Z482 74),(R Z5514 u96 96),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1614,Z7453,Z1614,Z1614⟩,Z2672,Z4291⟩,⟨⟨(R u7 Z725 7),Z5658,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1826,(R Z7777 u104 104),Z1826,Z1826⟩,(R u57 Z3029 57),(R Z4716 u117 117)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5866,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u121 Z2123 121),Z3491,(R Z4939 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5038 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1112,(R Z6859 u108 108),Z1112,Z1112⟩,Z2214,Z3566⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5388,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1401,Z7204,Z1401,Z1401⟩,Z2507,Z3990⟩,⟨⟨Z546,(R Z5595 u96 96),Z546,Z546⟩,⟨Z1740,(R Z7547 u104 104),Z1740,Z1740⟩,Z2827,(R Z4422 u96 96)⟩,⟨⟨(R u65 Z847 65),Z5712,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R Z7825 u104 104) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z4786 u96 96)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z5237 u96 96),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1182,(R Z6915 u116 116),Z1182,Z1182⟩,Z2252,Z3649⟩,⟨⟨(R u7 Z342 7),(R Z5431 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1443 u96 96),(R Z7284 u104 104),(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R (R Z2585 u54 54) u58 58),(R Z4072 u96 96)⟩,⟨⟨(R u74 Z584 74),(R Z5618 u96 96),(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1763,Z7637,Z1763,Z1763⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z4468 u96 96) u127 127)⟩,⟨⟨(R u84 Z904 84),Z5777,(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z1973 u104 104),(R u64 (R u62 Z3268 62) 64),(R Z4833 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5305,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1274 121),Z6974,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R u109 Z2345 109) u125 125),Z3776⟩,⟨⟨(R u65 Z428 65),(R Z5480 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1546 126),Z7404,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2656,Z4243⟩,⟨⟨(R u74 Z679 74),(R Z5641 u96 96),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1814,(R (R Z7728 u108 108) u116 116),Z1814,Z1814⟩,(R u121 Z2961 121),Z4596⟩,⟨⟨(R u84 Z997 84),(R Z5846 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,Z2043,Z3382,Z4883⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5348 u96 96) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1349,(R Z7012 u108 108),Z1349,Z1349⟩,(R u109 Z2429 109),Z3833⟩,⟨⟨(R u74 Z486 74),(R (R Z5520 u96 96) u127 127),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u65 Z1692 65),(R Z7464 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2680,Z4308⟩,⟨⟨Z770,Z5670,Z770,Z770⟩,⟨Z1830,Z7781,Z1830,Z1830⟩,(R u57 Z3033 57),Z4734⟩,⟨⟨(R Z1044 u23 23),(R Z5872 u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,(R (R Z2157 u46 46) u58 58),Z3505,(R Z4985 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4990 u96 96) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1074 u117 117),Z6767,(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R Z2183 u108 108),Z3530⟩,⟨⟨Z267,Z5353,Z267,Z267⟩,⟨Z1374,(R Z7022 u104 104),Z1374,Z1374⟩,Z2459,Z3858⟩,⟨⟨(R u74 Z491 74),(R Z5571 u127 127),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u65 Z1701 65),(R Z7472 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2744 u54 54) u61 61),Z4322⟩,⟨⟨Z797,Z5691,Z797,Z797⟩,⟨Z1835,(R (R Z7792 u108 108) u116 116),Z1835,Z1835⟩,(R u121 Z3058 121),Z4746⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5056 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1125,(R Z6867 u116 116),Z1125,Z1125⟩,(R Z2239 u108 108),Z3574⟩,⟨⟨(R u71 Z325 71),(R Z5411 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1413,(R Z7253 u108 108),Z1413,Z1413⟩,(R u121 Z2535 121),Z4014⟩,⟨⟨Z555,(R Z5603 u96 96),Z555,Z555⟩,⟨Z1749,Z7598,Z1749,Z1749⟩,Z2858,(R Z4436 u96 96)⟩,⟨⟨(R u65 Z856 65),Z5745,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u109 Z1908 109),Z7831,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u126 Z3205 126),(R Z4800 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5244 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1209 84),Z6931,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2257,Z3707⟩,⟨⟨(R u71 Z363 71),(R Z5437 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7305 u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2611,Z4191⟩,⟨⟨Z620,(R Z5623 u96 96),Z620,Z620⟩,⟨Z1782,Z7661,Z1782,Z1782⟩,(R u57 Z2941 57),(R Z4510 u127 127)⟩,⟨⟨Z932,(R Z5787 u127 127),Z932,Z932⟩,(R u7 Z1984 7),(R u64 (R u62 Z3279 62) 64),Z4847⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5326 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1288,Z6979,Z1288,Z1288⟩,(R u126 (R u109 Z2382 109) 126),Z3784⟩,⟨⟨(R u74 Z473 74),(R (R Z5505 u117 117) u127 127),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1566,(R Z7421 u116 116),Z1566,Z1566⟩,(R Z2663 u116 116),Z4255⟩,⟨⟨(R u74 Z689 74),(R (R Z5646 u96 96) u127 127),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1819,(R (R Z7759 u104 104) u108 108),Z1819,Z1819⟩,(R u126 (R u121 Z2996 121) 126),(R Z4672 u127 127)⟩,⟨⟨(R u84 Z1008 84),Z5854,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u57 Z2086 57),Z3454,(R Z4893 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5009,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1079,Z6839,Z1079,Z1079⟩,Z2194,Z3545⟩,⟨⟨Z295,Z5363,Z295,Z295⟩,⟨Z1391,Z7026,Z1391,Z1391⟩,Z2472,Z3863⟩,⟨⟨Z529,(R Z5586 u127 127),Z529,Z529⟩,⟨Z1712,(R (R Z7484 u108 108) u116 116),Z1712,Z1712⟩,(R u126 Z2813 126),Z4364⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R Z5697 u127 127),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1839,(R Z7799 u108 108),Z1839,Z1839⟩,Z3071,Z4769⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5209 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1163 71),(R (R Z6879 u108 108) u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2245,Z3591⟩,⟨⟨(R u71 Z332 71),Z5421,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1424,Z7262,Z1424,Z1424⟩,(R u121 Z2548 121),Z4039⟩,⟨⟨(R Z569 u10 10),(R Z5608 u96 96),(R Z569 u10 10),(R Z569 u10 10)⟩,⟨Z1754,(R Z7608 u108 108),Z1754,Z1754⟩,(R (R Z2875 u117 117) u127 127),(R Z4451 u96 96)⟩,⟨⟨Z882,Z5754,Z882,Z882⟩,Z1928,(R (R u126 (R Z3210 u125 125) 126) u128 128),Z4824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5257 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1239 57),(R Z6941 u104 104),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2261,Z3713⟩,⟨⟨Z387,(R Z5441 u96 96),Z387,Z387⟩,⟨(R Z1497 u125 125),Z7337,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2620,Z4206⟩,⟨⟨(R Z646 u79 79),(R (R Z5634 u96 96) u117 117),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1794,Z7675,Z1794,Z1794⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4551 u127 127)⟩,⟨⟨(R u84 Z947 84),Z5805,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u71 Z2018 71),Z3326,Z4859⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5340 u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),Z6986,(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,(R u126 Z2390 126),Z3801⟩,⟨⟨(R u74 Z479 74),(R Z5510 u96 96),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z7439 u104 104),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,Z2668,Z4271⟩,⟨⟨Z702,(R Z5650 u96 96),Z702,Z702⟩,⟨Z1823,(R Z7771 u104 104),Z1823,Z1823⟩,(R u57 Z3020 57),(R Z4691 u127 127)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5860,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u121 Z2117 121),Z3469,(R Z4903 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5027,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6851 u104 104),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2207,Z3551⟩,⟨⟨(R u7 Z302 7),Z5376,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1397,(R Z7198 u108 108),Z1397,Z1397⟩,(R (R Z2504 u104 104) u128 128),Z3875⟩,⟨⟨Z543,(R Z5591 u96 96),Z543,Z543⟩,⟨Z1724,Z7513,Z1724,Z1724⟩,(R Z2821 u117 117),Z4416⟩,⟨⟨(R u1 Z817 1),Z5705,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7813 u108 108) u116 116),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u64 Z3089 64),(R Z4783 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5234 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1171 71),Z6909,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2249,Z3613⟩,⟨⟨(R u7 Z338 7),Z5426,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1434 84),(R Z7276 u116 116),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2576,Z4059⟩,⟨⟨(R u74 Z575 74),(R Z5614 u96 96),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1760,(R Z7630 u116 116),Z1760,Z1760⟩,Z2885,(R Z4463 u96 96)⟩,⟨⟨(R u84 Z894 84),Z5772,(R u84 Z894 84),(R u84 Z894 84)⟩,(R (R Z1949 u46 46) u54 54),(R u64 (R u62 Z3265 62) 64),(R Z4829 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5283,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1268 121),Z6953,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u109 Z2339 109),Z3757⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z5471,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u126 Z1536 126),Z7362,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2637,Z4219⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5638 u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1805,(R Z7708 u108 108),Z1805,Z1805⟩,(R u121 Z2955 121),(R Z4575 u117 117)⟩,⟨⟨Z954,(R Z5815 u127 127),Z954,Z954⟩,(R u71 Z2023 71),Z3353,Z4869⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5345 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u74 Z1331 74),Z7003,(R u74 Z1331 74),(R u74 Z1331 74)⟩,Z2401,Z3808⟩,⟨⟨(R u74 Z483 74),(R Z5515 u96 96),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1623,(R Z7456 u104 104),Z1623,Z1623⟩,Z2674,(R Z4299 u117 117)⟩,⟨⟨Z758,Z5661,Z758,Z758⟩,⟨Z1827,(R Z7778 u108 108),Z1827,Z1827⟩,(R u57 Z3030 57),(R Z4727 u127 127)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5868 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u121 Z2125 121),Z3498,Z4950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5039,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,(R Z6861 u116 116),Z1114,Z1114⟩,Z2215,Z3568⟩,⟨⟨(R u71 Z318 71),Z5401,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1404,Z7220,Z1404,Z1404⟩,(R u57 Z2509 57),Z3991⟩,⟨⟨Z551,(R Z5596 u96 96),Z551,Z551⟩,⟨Z1741,(R Z7548 u108 108),Z1741,Z1741⟩,Z2830,(R Z4424 u96 96)⟩,⟨⟨(R u65 Z849 65),Z5715,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z7827 u108 108),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,(R (R Z3119 u116 116) u128 128),Z4787⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5238 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1197,Z6919,Z1197,Z1197⟩,Z2253,Z3658⟩,⟨⟨(R u7 Z343 7),(R Z5432 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1447,(R Z7287 u108 108),Z1447,Z1447⟩,(R (R Z2586 u54 54) u58 58),Z4095⟩,⟨⟨(R u74 Z586 74),(R Z5619 u96 96),(R u74 Z586 74),(R u74 Z586 74)⟩,⟨Z1764,Z7643,Z1764,Z1764⟩,(R (R Z2926 u116 116) u128 128),Z4474⟩,⟨⟨(R u84 Z905 84),(R Z5778 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,(R Z1974 u104 104),(R u64 (R u62 Z3275 62) 64),(R (R Z4834 u96 96) u117 117)⟩⟩,⟨⟨⟨Z141,(R Z5312 u127 127),Z141,Z141⟩,⟨(R u121 Z1276 121),Z6975,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R u109 Z2346 109) u125 125),Z3778⟩,⟨⟨(R u65 Z431 65),(R Z5493 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1547 u96 96),(R Z7406 u104 104),(R Z1547 u96 96),(R Z1547 u96 96)⟩,Z2657,Z4246⟩,⟨⟨Z681,(R (R Z5642 u96 96) u127 127),Z681,Z681⟩,⟨Z1815,(R Z7737 u108 108),Z1815,Z1815⟩,(R u121 Z2962 121),Z4651⟩,⟨⟨(R u84 Z999 84),(R Z5848 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2047,Z3384,Z4884⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5349 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1358,Z7016,Z1358,Z1358⟩,Z2432,Z3835⟩,⟨⟨(R u74 Z487 74),Z5545,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u65 Z1694 65),(R Z7466 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2683,(R Z4311 u127 127)⟩,⟨⟨Z771,(R Z5671 u127 127),Z771,Z771⟩,⟨Z1831,(R (R Z7787 u104 104) u108 108),Z1831,Z1831⟩,(R u57 Z3034 57),Z4735⟩,⟨⟨Z1054,Z6719,Z1054,Z1054⟩,(R (R (R Z2159 u10 10) u46 46) u58 58),Z3506,(R Z4986 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4995,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1075 u117 117),Z6784,(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2189,Z3531⟩,⟨⟨Z270,Z5357,Z270,Z270⟩,⟨Z1388,(R Z7023 u108 108),Z1388,Z1388⟩,Z2461,Z3859⟩,⟨⟨(R u74 Z492 74),Z5575,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u65 Z1703 65),Z7473,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2745 u61 61),Z4343⟩,⟨⟨Z799,Z5693,Z799,Z799⟩,⟨Z1836,(R Z7793 u108 108),Z1836,Z1836⟩,(R u121 Z3059 121),(R Z4747 u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5206,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1128,(R (R Z6874 u104 104) u108 108),Z1128,Z1128⟩,(R Z2240 u108 108),Z3575⟩,⟨⟨(R u71 Z326 71),(R (R Z5414 u117 117) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1415 u20 20),Z7254,(R Z1415 u20 20),(R Z1415 u20 20)⟩,(R u121 Z2541 121),Z4022⟩,⟨⟨Z556,(R (R Z5604 u96 96) u117 117),Z556,Z556⟩,⟨Z1751,(R Z7601 u108 108),Z1751,Z1751⟩,(R (R Z2872 u117 117) u127 127),(R Z4441 u96 96)⟩,⟨⟨Z859,(R Z5746 u127 127),Z859,Z859⟩,⟨(R Z1920 u117 117),(R (R Z7838 u108 108) u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 Z3207 126),Z4810⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5245 u96 96),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z1215 84),Z6934,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2258,Z3708⟩,⟨⟨(R u71 Z365 71),(R Z5438 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1487,Z7332,Z1487,Z1487⟩,(R Z2612 u116 116),Z4195⟩,⟨⟨(R u109 Z632 109),(R (R Z5624 u96 96) u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1787,(R Z7663 u108 108),Z1787,Z1787⟩,(R u57 Z2945 57),Z4531⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R Z5788 u127 127),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,(R u7 Z1990 7),(R u64 (R u62 Z3280 62) 64),(R Z4848 u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5327 u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z6980 u116 116),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u126 (R u109 Z2384 109) 126),Z3786⟩,⟨⟨(R u74 Z476 74),(R Z5507 u127 127),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1590,Z7427,Z1590,Z1590⟩,(R Z2664 u116 116),Z4259⟩,⟨⟨(R u74 Z690 74),(R (R Z5647 u96 96) u117 117),(R u74 Z690 74),(R u74 Z690 74)⟩,⟨Z1820,(R Z7763 u108 108),Z1820,Z1820⟩,(R u126 (R u121 Z2997 121) 126),(R Z4679 u117 117)⟩,⟨⟨(R u84 Z1010 84),Z5855,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u57 Z2099 57),Z3455,Z4896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5019,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,Z6845,Z1082,Z1082⟩,Z2196,Z3546⟩,⟨⟨Z296,Z5367,Z296,Z296⟩,⟨Z1392,(R Z7028 u104 104),Z1392,Z1392⟩,(R u64 Z2474 64),Z3864⟩,⟨⟨Z535,(R Z5587 u96 96),Z535,Z535⟩,⟨Z1715,(R Z7488 u116 116),Z1715,Z1715⟩,(R u126 Z2815 126),(R Z4371 u96 96)⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5699,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1842,(R Z7801 u116 116),Z1842,Z1842⟩,(R u64 Z3077 64),(R Z4771 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5213,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1165 71),Z6903,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2246,Z3593⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z5422,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u84 Z1428 84),Z7266,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R Z2556 u117 117),Z4044⟩,⟨⟨(R Z570 u10 10),(R Z5610 u96 96),(R Z570 u10 10),(R Z570 u10 10)⟩,⟨Z1755,(R Z7614 u108 108),Z1755,Z1755⟩,(R Z2876 u127 127),(R (R Z4455 u96 96) u117 117)⟩,⟨⟨(R Z887 u20 20),Z5755,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1931,(R u64 Z3220 64),(R Z4826 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5271,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1242 57),(R Z6944 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2262,Z3715⟩,⟨⟨(R u1 Z398 1),(R (R Z5442 u96 96) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1498 u125 125),(R Z7338 u104 104),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2623,Z4207⟩,⟨⟨Z652,(R Z5635 u96 96),Z652,Z652⟩,⟨Z1796,(R Z7676 u116 116),Z1796,Z1796⟩,(R u121 Z2951 121),Z4556⟩,⟨⟨(R u84 Z948 84),(R Z5806 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u71 Z2019 71),Z3327,Z4861⟩⟩,⟨⟨⟨Z189,(R Z5341 u96 96),Z189,Z189⟩,⟨(R u74 Z1320 74),Z6992,(R u74 Z1320 74),(R u74 Z1320 74)⟩,(R u126 Z2391 126),Z3803⟩,⟨⟨(R u74 Z480 74),(R Z5511 u96 96),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z7442 u116 116),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,Z2669,Z4275⟩,⟨⟨(R u7 Z710 7),(R (R Z5651 u96 96) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1824,(R Z7772 u108 108),Z1824,Z1824⟩,(R u57 Z3021 57),(R Z4707 u127 127)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5862 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u121 Z2119 121),Z3471,(R Z4924 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5036,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6852 u108 108),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2212,Z3563⟩,⟨⟨(R u7 Z308 7),Z5380,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1398,(R Z7200 u116 116),Z1398,Z1398⟩,(R (R (R Z2505 u104 104) u108 108) u128 128),Z3881⟩,⟨⟨(R Z544 u79 79),(R Z5592 u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1726,(R Z7527 u108 108),Z1726,Z1726⟩,Z2825,(R Z4419 u127 127)⟩,⟨⟨(R u65 Z843 65),(R Z5706 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z7817 u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u64 Z3090 64),Z4784⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5235 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1172 71),Z6911,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2250,Z3620⟩,⟨⟨(R u7 Z339 7),Z5429,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1435 84),Z7277,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R Z2581 u54 54) u58 58),Z4063⟩,⟨⟨Z578,(R Z5615 u96 96),Z578,Z578⟩,⟨Z1761,Z7631,Z1761,Z1761⟩,Z2897,(R Z4464 u96 96)⟩,⟨⟨(R u84 Z901 84),(R Z5773 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1971 u104 104),(R u64 (R u62 Z3266 62) 64),(R Z4831 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5284 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1270 121),Z6965,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R u109 Z2342 109) u125 125),Z3763⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z5472 u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u126 Z1544 126),(R Z7381 u116 116),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2651,Z4227⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R (R Z5639 u96 96) u117 117),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1808,(R Z7713 u104 104),Z1808,Z1808⟩,(R u121 Z2956 121),Z4579⟩,⟨⟨Z961,(R Z5816 u127 127),Z961,Z961⟩,Z2041,Z3357,Z4874⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5346 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1336,Z7009,Z1336,Z1336⟩,(R Z2425 u45 45),Z3809⟩,⟨⟨(R u74 Z484 74),(R Z5516 u96 96),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u64 Z1626 64),(R Z7457 u108 108),(R u64 Z1626 64),(R u64 Z1626 64)⟩,Z2677,Z4303⟩,⟨⟨Z759,Z5663,Z759,Z759⟩,⟨Z1828,Z7779,Z1828,Z1828⟩,(R u57 Z3031 57),(R Z4731 u127 127)⟩,⟨⟨Z1023,(R Z5869 u117 117),Z1023,Z1023⟩,(R u121 (R u109 Z2126 109) 121),Z3500,(R Z4979 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5041 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1118,(R Z6864 u104 104),Z1118,Z1118⟩,(R Z2236 u108 108),Z3569⟩,⟨⟨(R u71 Z319 71),(R Z5402 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1406,(R Z7225 u116 116),Z1406,Z1406⟩,(R u57 Z2512 57),(R Z3999 u96 96)⟩,⟨⟨Z552,(R (R Z5597 u96 96) u127 127),Z552,Z552⟩,⟨Z1743,(R Z7550 u116 116),Z1743,Z1743⟩,Z2836,(R Z4427 u96 96)⟩,⟨⟨(R u65 Z851 65),(R Z5724 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R (R Z7828 u108 108) u116 116),Z1871,Z1871⟩,(R (R Z3120 u108 108) u128 128),Z4788⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5240 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1203 u20 20) u23 23),Z6920,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,Z2254,Z3675⟩,⟨⟨(R u7 Z344 7),(R Z5433 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z7288 u108 108) u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2607 u116 116),Z4099⟩,⟨⟨Z589,(R Z5620 u96 96),Z589,Z589⟩,⟨Z1765,(R Z7648 u108 108),Z1765,Z1765⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),Z4478⟩,⟨⟨(R u84 Z906 84),(R Z5782 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,Z1975,(R u64 (R u62 Z3276 62) 64),(R Z4835 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5314 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u121 Z1277 121),Z6976,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R u109 Z2347 109) u125 125),Z3780⟩,⟨⟨(R u74 Z469 74),Z5497,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1554,(R Z7409 u116 116),Z1554,Z1554⟩,Z2659,Z4247⟩,⟨⟨(R u74 Z683 74),(R (R Z5643 u96 96) u117 117),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1816,(R Z7744 u108 108),Z1816,Z1816⟩,(R u121 Z2963 121),Z4663⟩,⟨⟨(R u84 Z1002 84),Z5850,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2053,Z3385,(R Z4885 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5350 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1363,(R Z7017 u104 104),Z1363,Z1363⟩,(R u109 Z2438 109),Z3837⟩,⟨⟨(R u74 Z488 74),Z5549,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u65 Z1695 65),Z7468,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2691 u20 20),(R Z4312 u127 127)⟩,⟨⟨Z774,Z5673,Z774,Z774⟩,⟨Z1832,(R Z7788 u104 104),Z1832,Z1832⟩,(R u121 Z3046 121),(R Z4738 u96 96)⟩,⟨⟨Z1070,Z6725,Z1070,Z1070⟩,(R (R (R Z2161 u10 10) u46 46) u58 58),Z3519,(R (R Z4987 u96 96) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5000,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,(R Z6802 u108 108),Z1076,Z1076⟩,Z2191,Z3533⟩,⟨⟨Z288,Z5361,Z288,Z288⟩,⟨Z1389,Z7024,Z1389,Z1389⟩,Z2463,Z3861⟩,⟨⟨Z503,(R Z5576 u127 127),Z503,Z503⟩,⟨(R u65 Z1704 65),(R (R Z7481 u104 104) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2809 126),Z4347⟩,⟨⟨Z802,Z5695,Z802,Z802⟩,⟨Z1837,(R Z7796 u116 116),Z1837,Z1837⟩,(R u121 Z3060 121),Z4748⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5207 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1158 71),(R (R Z6876 u104 104) u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2243,Z3583⟩,⟨⟨(R u71 Z328 71),(R Z5416 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1422 84),Z7258,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u121 Z2542 121),Z4023⟩,⟨⟨Z564,(R Z5606 u96 96),Z564,Z564⟩,⟨Z1752,(R Z7603 u116 116),Z1752,Z1752⟩,(R (R Z2873 u117 117) u127 127),(R Z4443 u96 96)⟩,⟨⟨Z864,(R Z5748 u117 117),Z864,Z864⟩,⟨Z1924,(R (R (R Z7844 u104 104) u108 108) u116 116),Z1924,Z1924⟩,(R u126 Z3208 126),Z4811⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z5246 u96 96) u127 127),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z1221 84),Z6939,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2259,Z3710⟩,⟨⟨(R u71 Z366 71),(R (R Z5439 u96 96) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1495 u125 125),Z7335,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2613,(R Z4203 u96 96)⟩,⟨⟨(R u109 Z635 109),(R Z5632 u96 96),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1788,(R Z7673 u104 104),Z1788,Z1788⟩,(R u57 Z2946 57),(R Z4539 u117 117)⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z5800,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,(R u7 Z1996 7),Z3318,Z4857⟩⟩,⟨⟨⟨(R u84 Z184 84),Z5338,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),Z6981,(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,(R u126 Z2386 126),Z3789⟩,⟨⟨(R u74 Z477 74),(R Z5508 u127 127),(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R (R Z1600 u79 79) u96 96),Z7428,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,Z2665,(R Z4263 u96 96)⟩,⟨⟨Z692,(R (R Z5648 u96 96) u117 117),Z692,Z692⟩,⟨Z1821,(R (R Z7764 u108 108) u116 116),Z1821,Z1821⟩,(R u126 (R u121 Z2998 121) 126),Z4683⟩,⟨⟨(R u84 Z1013 84),(R Z5856 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u121 Z2112 121),Z3456,(R Z4899 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5020 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1088,Z6848,Z1088,Z1088⟩,Z2198,Z3547⟩,⟨⟨Z297,Z5371,Z297,Z297⟩,⟨Z1394,(R (R Z7032 u108 108) u116 116),Z1394,Z1394⟩,(R (R (R Z2501 u104 104) u108 108) u128 128),Z3866⟩,⟨⟨(R Z540 u79 79),(R Z5588 u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1718,Z7503,Z1718,Z1718⟩,(R u126 Z2816 126),(R Z4372 u96 96)⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5700,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1848,(R (R Z7808 u104 104) u108 108),Z1848,Z1848⟩,(R u64 Z3078 64),Z4777⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5221 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1167 71),Z6905,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2247,Z3594⟩,⟨⟨(R u7 Z336 7),Z5424,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1429 84),(R Z7267 u104 104),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2560,Z4055⟩,⟨⟨(R u74 Z573 74),(R Z5611 u96 96),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1758,Z7615,Z1758,Z1758⟩,(R (R Z2877 u117 117) u127 127),(R Z4457 u96 96)⟩,⟨⟨(R u84 Z891 84),Z5759,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1937,(R u64 Z3221 64),(R Z4827 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5275,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1248 57),Z6947,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u109 Z2330 109),Z3716⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5453 u127 127),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u126 Z1533 126),Z7353,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2632,Z4211⟩,⟨⟨Z654,(R Z5636 u96 96),Z654,Z654⟩,⟨Z1797,(R (R Z7683 u108 108) u116 116),Z1797,Z1797⟩,(R u121 Z2952 121),Z4562⟩,⟨⟨(R u84 Z950 84),(R Z5810 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u71 Z2021 71),Z3337,Z4866⟩⟩,⟨⟨⟨Z194,(R Z5342 u96 96),Z194,Z194⟩,⟨(R u74 Z1322 74),(R Z6997 u108 108),(R u74 Z1322 74),(R u74 Z1322 74)⟩,(R u126 Z2393 126),Z3805⟩,⟨⟨(R u74 Z481 74),(R Z5512 u96 96),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R (R Z1605 u79 79) u127 127),Z7444,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,Z2671,Z4279⟩,⟨⟨(R u7 Z716 7),(R (R Z5652 u96 96) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1825,(R Z7774 u116 116),Z1825,Z1825⟩,(R u57 Z3022 57),(R Z4711 u117 117)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z5864 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u121 (R u109 Z2121 109) 121),Z3489,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5037,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1106,(R Z6858 u104 104),Z1106,Z1106⟩,Z2213,Z3564⟩,⟨⟨(R u7 Z310 7),(R Z5381 u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1400,Z7203,Z1400,Z1400⟩,(R (R (R Z2506 u104 104) u108 108) u128 128),Z3983⟩,⟨⟨(R Z545 u79 79),(R Z5593 u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1729,(R Z7535 u108 108),Z1729,Z1729⟩,Z2826,(R Z4420 u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z5707 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z7823 u104 104) u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R Z3095 u58 58),Z4785⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5236 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1175 71),(R Z6912 u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2251,Z3642⟩,⟨⟨(R u7 Z340 7),(R Z5430 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1440 84),(R Z7278 u104 104),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R (R Z2582 u54 54) u58 58),(R Z4071 u96 96)⟩,⟨⟨(R u74 Z583 74),(R (R Z5616 u96 96) u127 127),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1762,Z7634,Z1762,Z1762⟩,Z2908,(R (R Z4467 u96 96) u127 127)⟩,⟨⟨(R u84 Z902 84),Z5774,(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z1972 u104 104),(R u64 (R u62 Z3267 62) 64),(R Z4832 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5301,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1271 121),Z6973,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R u109 Z2344 109) u125 125),Z3775⟩,⟨⟨(R u65 Z424 65),Z5476,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1545 126),(R (R Z7393 u108 108) u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2652,(R Z4239 u117 117)⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R Z5640 u96 96),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1813,(R Z7716 u116 116),Z1813,Z1813⟩,(R u121 Z2957 121),Z4594⟩,⟨⟨Z969,Z5841,Z969,Z969⟩,Z2042,Z3373,(R Z4875 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5347 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1341,Z7010,Z1341,Z1341⟩,(R u109 Z2428 109),Z3830⟩,⟨⟨(R u74 Z485 74),(R Z5519 u96 96),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u65 Z1689 65),Z7458,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2678,Z4306⟩,⟨⟨Z769,Z5665,Z769,Z769⟩,⟨Z1829,(R Z7780 u116 116),Z1829,Z1829⟩,(R u57 Z3032 57),(R Z4732 u127 127)⟩,⟨⟨Z1032,(R (R Z5871 u117 117) u127 127),Z1032,Z1032⟩,(R u121 (R u109 Z2128 109) 121),Z3501,(R Z4982 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5045,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1123,(R Z6865 u108 108),Z1123,Z1123⟩,(R Z2237 u108 108),Z3570⟩,⟨⟨(R u71 Z321 71),(R Z5407 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1407,Z7227,Z1407,Z1407⟩,(R u57 Z2515 57),Z4002⟩,⟨⟨Z553,(R Z5599 u96 96),Z553,Z553⟩,⟨Z1744,(R (R Z7557 u104 104) u108 108),Z1744,Z1744⟩,Z2837,(R Z4432 u96 96)⟩,⟨⟨(R u65 Z853 65),Z5738,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u109 Z1899 109),(R Z7829 u108 108),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R (R (R Z3123 u108 108) u116 116) u128 128),Z4797⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z5242 u96 96),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1205 u20 20) u23 23),Z6925,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,Z2255,Z3677⟩,⟨⟨(R u71 Z361 71),(R Z5434 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7289 u108 108),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2608 u116 116),Z4111⟩,⟨⟨(R Z597 u108 108),(R (R Z5621 u96 96) u117 117),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1768,Z7652,Z1768,Z1768⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),Z4486⟩,⟨⟨Z915,(R Z5784 u117 117),Z915,Z915⟩,(R Z1976 u104 104),(R u64 (R u62 Z3277 62) 64),(R Z4836 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5317,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u121 Z1279 121),(R Z6977 u104 104),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u126 (R u109 Z2377 109) 126),Z3782⟩,⟨⟨(R u74 Z470 74),(R Z5498 u127 127),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1557,Z7416,Z1557,Z1557⟩,(R Z2661 u116 116),Z4248⟩,⟨⟨(R u74 Z684 74),(R Z5644 u96 96),(R u74 Z684 74),(R u74 Z684 74)⟩,⟨Z1817,(R Z7752 u116 116),Z1817,Z1817⟩,(R (R u121 Z2964 121) u125 125),Z4668⟩,⟨⟨(R u84 Z1004 84),(R Z5851 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2055,Z3433,Z4886⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5351 u96 96) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1364,(R Z7018 u108 108),Z1364,Z1364⟩,(R (R Z2452 u79 79) u127 127),Z3840⟩,⟨⟨(R u74 Z489 74),(R Z5550 u127 127),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u65 Z1698 65),(R Z7469 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2740 u54 54) u61 61),(R Z4319 u96 96)⟩,⟨⟨Z777,Z5678,Z777,Z777⟩,⟨Z1833,(R (R Z7789 u104 104) u116 116),Z1833,Z1833⟩,(R u121 Z3047 121),Z4742⟩,⟨⟨(R Z1072 u117 117),Z6755,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R (R (R Z2162 u10 10) u46 46) u58 58),Z3521,(R Z4988 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17867 ok17867)
