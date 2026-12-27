import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s45691 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 134156258083004) (lf 57349) (lf 57349)) (node (lf 103914386186389) (lf 1116998269764829248) (lf 103914386186389) (lf 103914386186389)) (node (lf 66524279136309) (lf 1053947873035092032) (lf 66524279136309) (lf 66524279136309)) (node (lf 1531270608053633044) (lf 666609714423037964) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 684626317392527492) (lf 3440925) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611185315) (lf 83568655663128) (lf 11611185315) (lf 11611185315)) (node (lf 12819292319) (lf 9150639015030982262860) (lf 12819292319) (lf 12819292319)) (node (lf 1576312102422429726) (lf 891794094777696276) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 936845489248239752) (lf 3260741) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 129204361715875) (lf 100067101294636) (lf 129204361715875) (lf 129204361715875)) (node (lf 98531217785703672605851654) (lf 134700107235348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777123) (lf 7010528444612839030810) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 819738705199775878) (lf 3359083) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106114751783085) (lf 119858847760436) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323595) (lf 1103496271203270726) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503516619794991923246) (lf 8560172049193664806954) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 1597573) (lf 3260675) (lf 1597573) (lf 1597573)) (node (lf 2080595991) (lf 15704342539) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814629418) (lf 1053947873035206720) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 103367511432038939215151126) (lf 7010456379322219577356) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 95118293049477) (lf 3260711) (lf 95118293049477) (lf 95118293049477)) (node (lf 8412526040113556504708) (lf 9150611964845915668504) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953567408) (lf 14630469718) (lf 12953567408) (lf 12953567408)) (node (lf 6913040483) (lf 7674737328758622568468) (lf 6913040483) (lf 6913040483))) (node (node (lf 1220629) (lf 3457357) (lf 1220629) (lf 1220629)) (node (lf 97318390292645) (lf 954857684774584364) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453641) (lf 134703462531104) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266394310) (lf 1044919782925336602) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 48930482233365) (lf 3506547) (lf 48930482233365) (lf 48930482233365)) (node (lf 12282388643) (lf 8043645207327418089526) (lf 12282388643) (lf 12282388643)) (node (lf 1695823) (lf 5682263782215928414216) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 1044943972181000248) (lf 811059) (lf 811059)))) (node (node (node (lf 4630683653) (lf 3260685) (lf 4630683653) (lf 4630683653)) (node (lf 87045020344130017658339344) (lf 774702704563159064) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12685107373) (lf 981896874993221704) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 7305676342096147333132) (lf 1794139) (lf 1794139))) (node (node (lf 385055) (lf 3260721) (lf 385055) (lf 385055)) (node (lf 8486322024707295297670) (lf 102265050841116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 136354743648356) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1044917583901622294) (lf 1876069) (lf 1876069))) (node (node (lf 117108525670547) (lf 3424599) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488486540) (lf 7822239241346715402292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663051) (lf 1103509463195516966) (lf 1663051) (lf 1663051)) (node (lf 16712016103) (lf 127550328864800) (lf 16712016103) (lf 16712016103))) (node (node (lf 1269787) (lf 819738704125280280) (lf 1269787) (lf 1269787)) (node (lf 1098981675319574676) (lf 12214517814) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14966972619) (lf 7305604282303086018568) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 8560226106682844512324) (lf 2007253) (lf 2007253)))) (node (node (node (lf 319495) (lf 3211543) (lf 319495) (lf 319495)) (node (lf 12013854883) (lf 9150404799263056248856) (lf 12013854883) (lf 12013854883)) (node (lf 11732417495893935570974) (lf 1035953265466703944) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 999920078253801626) (lf 909804096448970764) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1140957193) (lf 3359035) (lf 1140957193) (lf 1140957193)) (node (lf 127555161325704) (lf 9150539909450900865052) (lf 127555161325704) (lf 127555161325704)) (node (lf 125907840311429) (lf 1103496267042521096) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041039229092) (lf 855766398478565398) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7822230220957683957892) (lf 3342687) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819243183) (lf 105565196386356) (lf 12819243183) (lf 12819243183)) (node (lf 129207314768067) (lf 134702925594680) (lf 129207314768067) (lf 129207314768067)) (node (lf 129207851638955) (lf 909818389160460326) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 120409073868947) (lf 819754097288069172) (lf 120409073868947) (lf 120409073868947)) (node (lf 93696104730989123407757334) (lf 102260353335354) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6107603027) (lf 7674728314962298044424) (lf 6107603027) (lf 6107603027)) (lf 8121147497)))) (node (node (node (node (lf 548869) (lf 16040845503) (lf 548869) (lf 548869)) (node (lf 121506572181645) (lf 136348502523976) (lf 121506572181645) (lf 121506572181645)) (node (lf 35737953542169) (lf 8486421113790339317824) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510330671253) (lf 7453151215494289850380) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 614411) (lf 3178785) (lf 614411) (lf 614411)) (node (lf 125905692565667) (lf 112160387203096) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356228129) (lf 1053958868151484500) (lf 35738356228129) (lf 35738356228129)) (node (lf 1827035) (lf 747678907909849108) (lf 1827035) (lf 1827035))) (node (node (lf 1812127763) (lf 3227975) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 864785692227010604) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 127007486173379) (lf 1103489670912180246) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777095) (lf 7305703371390492999706) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 18143619768341) (lf 3506539) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751766673) (lf 126455917625396) (lf 106114751766673) (lf 106114751766673)) (node (lf 130305886871693) (lf 1103496271471706186) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943847) (lf 96762929283120) (lf 16040943847) (lf 16040943847)))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 6375596055) (lf 6641530511643681980440) (lf 6375596055) (lf 6375596055)) (node (lf 105016045559979) (lf 8486484164185122619456) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526426882133) (lf 693631314334793740) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 774704907479523460) (lf 3195179) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 10847144907794593103878) (lf 94568469331996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5033730115) (lf 15435874390) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 999880487445659668) (lf 7181492323) (lf 7181492323))) (node (node (lf 46731190542357) (lf 3211601) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915460059301) (lf 11543429164) (lf 103915460059301) (lf 103915460059301)) (node (lf 48933703852101) (lf 134701180715044) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266164902) (lf 891806189405683744) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 48930482233353) (lf 3408249) (lf 48930482233353) (lf 48930482233353)) (node (lf 6863008549520194945170) (lf 105565330604086) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7449747535) (lf 666607517547266056) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 114355115524152) (lf 2007267) (lf 2007267)))) (node (node (node (lf 11074084997) (lf 3211535) (lf 11074084997) (lf 11074084997)) (node (lf 10625612834976674545680) (lf 7084360455804573614104) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 12953559197) (lf 981901273039798344) (lf 12953559197) (lf 12953559197)) (node (lf 1558297154224275482) (lf 7674638245168773726220) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 1187975) (lf 3391797) (lf 1187975) (lf 1187975)) (node (lf 11879637129) (lf 8633941003393546321948) (lf 11879637129) (lf 11879637129)) (node (lf 55531042054213) (lf 1103458883646619656) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603338648727339076) (lf 8560027923010472411158) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 117108525703317) (lf 3277145) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 8486322028001467220020) (lf 3288719403) (lf 3288719403)) (node (lf 58829979623499) (lf 1103490771766001706) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 792723700276658212) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 50029725442067) (lf 954846692946640920) (lf 50029725442067) (lf 50029725442067)) (node (lf 1499191) (lf 125356540198966) (lf 1499191) (lf 1499191)) (node (lf 16040845519) (lf 74770549047304) (lf 16040845519) (lf 16040845519)) (node (lf 8121147479) (lf 8781695121958818873412) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1368199) (lf 3326231) (lf 1368199) (lf 1368199)) (node (lf 8338730055520019054755) (lf 9150422813661565763608) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691405495) (lf 15435874376) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832853205) (lf 675621311724306452) (lf 14832853205) (lf 14832853205))) (node (node (lf 2214731785) (lf 3506491) (lf 2214731785) (lf 2214731785)) (node (lf 32438613270563) (lf 8486484144393913319452) (lf 32438613270563) (lf 32438613270563)) (node (lf 1026932878448541828) (lf 1103463281961631756) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 1044917583902081046) (lf 1892455) (lf 1892455))) (node (node (lf 47832447000599) (lf 3391845) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452267) (lf 12080185396) (lf 16040452267) (lf 16040452267)) (node (lf 1053962173263995074) (lf 134704133701688) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1062978719843958954) (lf 1044926379994841126) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 981886983818403986) (lf 12080021515) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015642742935) (lf 1116994970222919738) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698586323) (lf 891787498916200456) (lf 14698586323) (lf 14698586323)) (lf 8120901689)))) (node (node (node (node (lf 548875) (lf 15973728446) (lf 548875) (lf 548875)) (node (lf 990895282651873420) (lf 1106006) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11511056563710617616408) (lf 8043735284817523802176) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 9003002017000365523092) (lf 8559955859918876213260) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 42334217805837) (lf 3293473) (lf 42334217805837) (lf 42334217805837)) (node (lf 15369347237) (lf 9150539907251877609496) (lf 15369347237) (lf 15369347237)) (node (lf 35737953509409) (lf 9150566961834990714964) (lf 35737953509409) (lf 35737953509409)) (node (lf 14967070879) (lf 81369766494228) (lf 14967070879) (lf 14967070879))) (node (node (lf 12013707411) (lf 3408201) (lf 12013707411) (lf 12013707411)) (node (lf 1417261) (lf 9150449846254446313516) (lf 1417261) (lf 1417261)) (node (lf 126457663250566) (lf 1103489671180615706) (lf 126457663250566) (lf 126457663250566)) (node (lf 128108608413863) (lf 936833390257569818) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 18143619768329) (lf 3285391) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691421747) (lf 136351522422836) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 1103509466014089296) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943791) (lf 1044931877553242160) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1089541) (lf 3211529) (lf 1089541) (lf 1089541)) (node (lf 14966579355) (lf 7822122132363240767512) (lf 14966579355) (lf 14966579355)) (node (lf 102816351084699) (lf 125357211287616) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426882073) (lf 891789696731185164) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 918828892453707908) (lf 3326251) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11745419427) (lf 98966515908636) (lf 11745419427) (lf 11745419427)) (node (lf 14161584323) (lf 125358956118106) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 6272586621870053474326) (lf 15369789635) (lf 15369789635))) (node (node (lf 46732801187861) (lf 3375445) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390243469) (lf 8486529189186280128556) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166948361) (lf 134701180977188) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273498697) (lf 108856349229088) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 84628054252196339615170568) (lf 3506553) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1387139475112869924) (lf 1116992771199664182) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 6375989319) (lf 675614714654539784) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 8560172060188781084734) (lf 2023635) (lf 2023635)))) (node (node (node (lf 13221601413) (lf 3326223) (lf 13221601413) (lf 13221601413)) (node (lf 2886000675) (lf 8412526029114077249560) (lf 2886000675) (lf 2886000675)) (node (lf 7084401006900703232156) (lf 1117009263874179144) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 122610379350171) (lf 891789696731381772) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1302663) (lf 3522869) (lf 1302663) (lf 1302663)) (node (lf 15637815461) (lf 85767678918684) (lf 15637815461) (lf 15637815461)) (node (lf 97926681079912863791333380) (lf 1103473177297993736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474425541) (lf 765694403783507990) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 99516339626117) (lf 3391835) (lf 99516339626117) (lf 99516339626117)) (node (lf 3154468903) (lf 102266661453876) (lf 3154468903) (lf 3154468903)) (node (lf 99740291233317385788735498) (lf 134701986021424) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545428901930) (lf 891802892078989348) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 85232590831888008332066826) (lf 1116976279532273688) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 31339772698647) (lf 128655075131446) (lf 31339772698647) (lf 31339772698647)) (node (lf 1513254010252525584) (lf 765686707202113544) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 7986667575) (lf 1044949469739286608) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 9739988966106397196292) (lf 3162395) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 55528894275619) (lf 864774697110732824) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575599) (lf 116561923440716) (lf 12953575599) (lf 12953575599)) (node (lf 1810637) (lf 8559964871516177481748) (lf 1810637) (lf 1810637))) (node (node (lf 5436088337) (lf 3244351) (lf 5436088337) (lf 5436088337)) (node (lf 90068884532267569981440010) (lf 126454307012636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1630279) (lf 1103496267310956556) (lf 1630279) (lf 1630279)) (node (lf 61029808365607) (lf 84668301180954) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 84023517438318590189256710) (lf 3539301) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 9150503893848021368884) (lf 1450033) (lf 1450033)) (node (lf 44535388921869) (lf 1103489673596534846) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726061) (lf 882796792335859750) (lf 15906726061) (lf 15906726061))) (node (node (lf 18143888236557) (lf 12214919222) (lf 18143888236557) (lf 18143888236557)) (node (lf 855784546461073558) (lf 1116994970223034426) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14698569875) (lf 1044909887320686600) (lf 14698569875) (lf 14698569875)) (lf 136905708437736)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214846491) (lf 15301640203) (lf 2214846491) (lf 2214846491)) (node (lf 1531963) (lf 9150539929242110165056) (lf 1531963) (lf 1531963)) (node (lf 48934106488855) (lf 7010438364923710062604) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 112709673787525) (lf 3309861) (lf 112709673787525) (lf 112709673787525)) (node (lf 99517413499013) (lf 1116976278525362200) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691421873) (lf 9150621005030519259220) (lf 106115691421873) (lf 106115691421873)) (node (lf 14899970256) (lf 7305793440084505690132) (lf 14899970256) (lf 14899970256))) (node (node (lf 14161207443) (lf 3244363) (lf 14161207443) (lf 14161207443)) (node (lf 26941055082509) (lf 11543314476) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 134701985955872) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726941383) (lf 8560145018799807512602) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 48929945346057) (lf 3359091) (lf 48929945346057) (lf 48929945346057)) (node (lf 12550840499) (lf 864791188845625398) (lf 12550840499) (lf 12550840499)) (node (lf 8707800064226900869260) (lf 1103509466953613406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 107758045659192) (lf 974947) (lf 974947)))) (node (node (node (lf 4630585349) (lf 3326217) (lf 4630585349) (lf 4630585349)) (node (lf 18144022470681) (lf 85772107743256) (lf 18144022470681) (lf 18144022470681)) (node (lf 846779546229620890) (lf 9150620994035402981440) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526426767385) (lf 747674507715854348) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 647185) (lf 3522861) (lf 647185) (lf 647185)) (node (lf 15503581351) (lf 819740899860201500) (lf 15503581351) (lf 15503581351)) (node (lf 15235342531) (lf 136354072559706) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 693636811892932630) (lf 15504007331) (lf 15504007331))) (node (node (lf 86321931657363) (lf 3490133) (lf 86321931657363) (lf 86321931657363)) (node (lf 130303739076749) (lf 9150638997438796218412) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874249) (lf 1103489671985922086) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757368004680) (lf 104459510726688) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10268885140) (lf 3416479) (lf 10268885140) (lf 10268885140)) (node (lf 103915996995733) (lf 116560447045686) (lf 103915996995733) (lf 103915996995733)) (node (lf 14027448519) (lf 6272586614173472079880) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 8560181070686570725444) (lf 1728691) (lf 1728691)))) (node (node (node (lf 7231862348606289805445) (lf 3227925) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11476967587) (lf 819738699897421848) (lf 11476967587) (lf 11476967587)) (node (lf 35738356244511) (lf 704584) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245001371) (lf 7305766414088694906892) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1695903) (lf 3522871) (lf 1695903) (lf 1695903)) (node (lf 127555161342116) (lf 954848888681562140) (lf 127555161342116) (lf 127555161342116)) (node (lf 125907840311491) (lf 1103486371437723656) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132901) (lf 936831191234314262) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 6641530511650192507012) (lf 3539291) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 8043645206227906461748) (lf 7449468967) (lf 7449468967)) (node (lf 120410282221763) (lf 1103496269726875696) (lf 120410282221763) (lf 120410282221763)) (node (lf 130307900137643) (lf 8781442903887011250214) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 102814874558611) (lf 981879282806915083) (lf 102814874558611) (lf 102814874558611)) (node (lf 93694038668630720082395158) (lf 8633941019886220738618) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027432081) (lf 74772696727560) (lf 14027432081) (lf 14027432081)) (lf 2023655))) (node (node (node (lf 9740205143287027277830) (lf 3293467) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 55528894275589) (lf 105563317338136) (lf 55528894275589) (lf 55528894275589)) (node (lf 12819325111) (lf 119860458373196) (lf 12819325111) (lf 12819325111)) (node (lf 14832738461) (lf 693635712381304852) (lf 14832738461) (lf 14832738461))) (node (node (lf 14026940557) (lf 3547567) (lf 14026940557) (lf 14026940557)) (node (lf 102815948431523) (lf 98967589650476) (lf 102815948431523) (lf 102815948431523)) (node (lf 56630687899719) (lf 1103478675661520916) (lf 56630687899719) (lf 56630687899719)) (node (lf 65427854647335) (lf 738675007189975066) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 100615582834835) (lf 3178857) (lf 100615582834835) (lf 100615582834835)) (node (lf 1369121227842879504) (lf 1035926877187522612) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1495239061920104460) (lf 1103496271069052996) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1067481769849749676) (lf 792726998811541546) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1279039888305635340) (lf 105562176553024) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1107989974220062870) (lf 136351925076026) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 48933972254741) (lf 6051198665889813790732) (lf 48933972254741) (lf 48933972254741)) (lf 2007229))))) (node (node (node (node (node (lf 90117) (lf 16577847519) (lf 90117) (lf 90117)) (node (lf 121506572230805) (lf 112155286896647) (lf 121506572230805) (lf 121506572230805)) (node (lf 35737953558553) (lf 12885491776) (lf 35737953558553) (lf 35737953558553)) (node (lf 1531272257522401300) (lf 7010429357724455305228) (lf 1531272257522401300) (lf 1531272257522401300))) (node (node (lf 106507) (lf 3473693) (lf 106507) (lf 106507)) (node (lf 12148056227) (lf 1026904284635660312) (lf 12148056227) (lf 12148056227)) (node (lf 7084410014100092207262) (lf 136353133035596) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1576312102153994270) (lf 81369766297620) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 1204243) (lf 3342661) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 9150404810258172526636) (lf 129205167055019) (lf 129205167055019)) (node (lf 98531217821732469624815622) (lf 1103509461987557396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608643271) (lf 7305676349792728727578) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 819742003801809030) (lf 3391851) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12953460911) (lf 9150566944242804670516) (lf 12953460911) (lf 12953460911)) (node (lf 114912724082829) (lf 134703462678598) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648378493627121710) (lf 8560181056392919564330) (lf 1648378493627121710) (lf 1648378493627121710)))) (node (node (node (lf 1204359) (lf 3293443) (lf 1204359) (lf 1204359)) (node (lf 4228112411) (lf 16643981319) (lf 4228112411) (lf 4228112411)) (node (lf 1414164371814629402) (lf 12885606464) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 103367511405016791359471638) (lf 7231817308207136849932) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 112710479093893) (lf 3309863) (lf 112710479093893) (lf 112710479093893)) (node (lf 1368103) (lf 126454038577176) (lf 1368103) (lf 1368103)) (node (lf 12953551024) (lf 1117012562409111638) (lf 12953551024) (lf 12953551024)) (node (lf 7181475939) (lf 891794095985967124) (lf 7181475939) (lf 7181475939))) (node (node (lf 29138736029715) (lf 3490125) (lf 29138736029715) (lf 29138736029715)) (node (lf 103915728511147) (lf 116559775957036) (lf 103915728511147) (lf 103915728511147)) (node (lf 57730333745223) (lf 134705744511008) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266394278) (lf 91263223513120) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 31337759285257) (lf 3539315) (lf 31337759285257) (lf 31337759285257)) (node (lf 12282388627) (lf 8412580088802280210486) (lf 12282388627) (lf 12282388627)) (node (lf 5436465227) (lf 666607513789169672) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 1071965570347876408) (lf 679987) (lf 679987)))) (node (node (node (lf 4630814725) (lf 3293453) (lf 4630814725) (lf 4630814725)) (node (lf 10625473221738958618640) (lf 94568200896536) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12685107357) (lf 13690830920) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 7453250294686092181516) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 647199) (lf 3309873) (lf 647199) (lf 647199)) (node (lf 11879637157) (lf 864776895194464284) (lf 11879637157) (lf 11879637157)) (node (lf 55530505150531) (lf 128658296356966) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731139264581) (lf 6125057705276382412822) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 117110136283283) (lf 3490135) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707709974640019669132) (lf 819754093999734836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 50033081294923) (lf 1103512761730449446) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712016101) (lf 747687701855387684) (lf 16712016101) (lf 16712016101))) (node (node (lf 32437673631771) (lf 864774695634010119) (lf 32437673631771) (lf 32437673631771)) (node (lf 1098977826827436180) (lf 1116992771199778870) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16040714443) (lf 7453178234893030866952) (lf 16040714443) (lf 16040714443)) (node (lf 2007221) (lf 999906875724726340) (lf 2007221) (lf 2007221)))) (node (node (node (lf 581639) (lf 3227927) (lf 581639) (lf 581639)) (node (lf 15235080355) (lf 7084387477402337886232) (lf 15235080355) (lf 15235080355)) (node (lf 11732417495893935505438) (lf 15301640264) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 990912328639266970) (lf 1044912086343942156) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 2214731789) (lf 3391803) (lf 2214731789) (lf 2214731789)) (node (lf 1400875) (lf 981870486714236956) (lf 1400875) (lf 1400875)) (node (lf 125908377182341) (lf 134699301928968) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003056068993060733092) (lf 8560145016600784257046) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7822230220957885309060) (lf 3514795) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040468655) (lf 9150449850652492824628) (lf 16040468655) (lf 16040468655)) (node (lf 981897982156300482) (lf 134703328297016) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1071986469458690250) (lf 936839987327336486) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 837756402579759250) (lf 864790093561856052) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015642841255) (lf 1026922976333332538) (lf 105015642841255) (lf 105015642841255)) (node (lf 6107619411) (lf 882780299661443080) (lf 6107619411) (lf 6107619411)) (lf 8121147449)))) (node (node (node (node (lf 155655) (lf 16510730462) (lf 155655) (lf 155655)) (node (lf 846763051944411276) (lf 13690830859) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 66524816023605) (lf 112163071557696) (lf 66524816023605) (lf 66524816023605)) (node (lf 1098999269653364932) (lf 7674512144379207122956) (lf 1098999269653364932) (lf 1098999269653364932))) (node (node (lf 1155085) (lf 3211553) (lf 1155085) (lf 1155085)) (node (lf 125906229436579) (lf 9150503878454858579992) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738356162593) (lf 14227783764) (lf 35738356162593) (lf 35738356162593)) (node (lf 1827023) (lf 8560036929110215540756) (lf 1827023) (lf 1827023))) (node (node (lf 82814444134824463330082835) (lf 3260743) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053944579064430763) (lf 8486367059599694495788) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 113263053914246) (lf 1103509462121775126) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407277777063) (lf 792718202718519322) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13745439023113) (lf 3539307) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953460881) (lf 9150620987438333214772) (lf 12953460881) (lf 12953460881)) (node (lf 130306155323589) (lf 134703731114058) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407411994831) (lf 855780692129726512) (lf 131407411994831) (lf 131407411994831)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 6375858207) (lf 6715317487938654404632) (lf 6375858207) (lf 6375858207)) (node (lf 105015911276715) (lf 8634058116775067467840) (lf 105015911276715) (lf 105015911276715)) (node (lf 48934106603545) (lf 8781343810401557757964) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 918820095555379332) (lf 3244331) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 10847144912192639614982) (lf 9150359765465805717532) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5033746499) (lf 15704342614) (lf 5033746499) (lf 5033746499)) (node (lf 106993846205060452603936802) (lf 1044916484390453268) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 29138736029701) (lf 3244369) (lf 29138736029701) (lf 29138736029701)) (node (lf 95119232770189) (lf 1116987273641639980) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874309) (lf 1103489671851704356) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870067985174806694) (lf 891809487940616224) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 48932092911641) (lf 3424633) (lf 48932092911641) (lf 48932092911641)) (node (lf 1482805) (lf 9150449851752004452406) (lf 1482805) (lf 1482805)) (node (lf 5302214727) (lf 8559955857719852957704) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 1044949469739221048) (lf 2007251) (lf 2007251)))) (node (node (node (lf 13221568645) (lf 3244303) (lf 13221568645) (lf 13221568645)) (node (lf 1335331) (lf 810731500642664472) (lf 1335331) (lf 1335331)) (node (lf 12685058221) (lf 1026937269984591944) (lf 12685058221) (lf 12685058221)) (node (lf 1558297154224209946) (lf 792710506137124876) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 1302673) (lf 3424565) (lf 1302673) (lf 1302673)) (node (lf 15637815463) (lf 105563585773596) (lf 15637815463) (lf 15637815463)) (node (lf 55531042086981) (lf 1103463281693196296) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727339044) (lf 747680005273993238) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 99516071190661) (lf 3293529) (lf 99516071190661) (lf 99516071190661)) (node (lf 3288719399) (lf 100067638165556) (lf 3288719399) (lf 3288719399)) (node (lf 99739700883462732043010058) (lf 1103496269324222506) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 58830516477995) (lf 882795691481956388) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 50031738724379) (lf 83571944112152) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772796967) (lf 9150611981338590085174) (lf 31339772796967) (lf 31339772796967)) (node (lf 1712209) (lf 74772696530952) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 936857580050448454) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1630343) (lf 3408153) (lf 1630343) (lf 1630343)) (node (lf 1351717) (lf 864774696171208728) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 15704342600) (lf 12953575611) (lf 12953575611)) (node (lf 14832853197) (lf 7305586274501646270484) (lf 14832853197) (lf 14832853197))) (node (node (lf 3288473609) (lf 3522875) (lf 3288473609) (lf 3288473609)) (node (lf 58827831877675) (lf 119857237147676) (lf 58827831877675) (lf 58827831877675)) (node (lf 1026937276495052932) (lf 1103473177566429196) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029942616135) (lf 84666153697306) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 47832446984211) (lf 3424613) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819226791) (lf 1116991671688036404) (lf 12819226791) (lf 12819226791)) (node (lf 1053962173398212802) (lf 16442392632) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1071985919098699946) (lf 1071947978161717286) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 981886983952621714) (lf 1116991672695062580) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 135802505322663) (lf 112162668904506) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295916739) (lf 8560181037701221892104) (lf 14295916739) (lf 14295916739)) (lf 66527500640313)))) (node (node (node (node (lf 286739) (lf 135255903944894) (lf 286739) (lf 286739)) (node (lf 8117414155484147122316) (lf 1026940568519524363) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11511308765289750364184) (lf 8412670166292385923136) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1098999269653250196) (lf 8781316788803793485836) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 80999653353768227677749252) (lf 3326241) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148056197) (lf 1026904284635775000) (lf 12148056197) (lf 12148056197)) (node (lf 4362543153) (lf 125358553464916) (lf 4362543153) (lf 4362543153)) (node (lf 14967087313) (lf 1044916484390191124) (lf 14967087313) (lf 14967087313))) (node (node (lf 14161191059) (lf 3457353) (lf 14161191059) (lf 14161191059)) (node (lf 26941055131685) (lf 954857684640268332) (lf 26941055131685) (lf 26941055131685)) (node (lf 1035941177349128326) (lf 1103509462390210586) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526599) (lf 84668301377562) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 31338296188951) (lf 3309935) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959857203) (lf 8412553067204515938358) (lf 3959857203) (lf 3959857203)) (node (lf 130305886822541) (lf 1103512764549021776) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911055) (lf 1071953475720118320) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 872488965) (lf 3227913) (lf 872488965) (lf 872488965)) (node (lf 12819095703) (lf 702645110525100056) (lf 12819095703) (lf 12819095703)) (node (lf 855787295844221098) (lf 9150611986836148224064) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526426865737) (lf 76971719786508) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 139275) (lf 3391789) (lf 139275) (lf 139275)) (node (lf 12282290339) (lf 9150395794262824747036) (lf 12282290339) (lf 12282290339)) (node (lf 15235326147) (lf 126458467762266) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 693636809745448982) (lf 15369789603) (lf 15369789603))) (node (node (lf 83417800140907063963435012) (lf 3391829) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915728511117) (lf 125355869110316) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259970569) (lf 1103509463061299236) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 114354578456608) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 84122774184073) (lf 3539321) (lf 84122774184073) (lf 84122774184073)) (node (lf 1387139475112869908) (lf 112162400469046) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 7449731143) (lf 675614716802023432) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 1044939574134636606) (lf 2023603) (lf 2023603)))) (node (node (node (lf 11074183301) (lf 3522835) (lf 11074183301) (lf 11074183301)) (node (lf 3422871587) (lf 98966247473176) (lf 3422871587) (lf 3422871587)) (node (lf 1564735) (lf 119852807929928) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 76971719983116) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 1433735) (lf 3359031) (lf 1433735) (lf 1433735)) (node (lf 15637717129) (lf 10469572636) (lf 15637717129) (lf 15637717129)) (node (lf 97926681115941660810297348) (lf 1103475376321282056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474425509) (lf 765694405930991638) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 117108525670533) (lf 3440987) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228243499) (lf 7527136372163099492404) (lf 4228243499) (lf 4228243499)) (node (lf 113813212455107) (lf 1103486374122078256) (lf 113813212455107) (lf 113813212455107)) (node (lf 1630361895557480490) (lf 1044925280483475492) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 85232590957989897410068490) (lf 10469212171) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638307680295) (lf 9150639002936354357302) (lf 34638307680295) (lf 34638307680295)) (node (lf 1513254010252492816) (lf 882780298319167496) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 2040055))) (node (node (node (lf 79791760533807327459983364) (lf 3195163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 29140078338053) (lf 8412580072309605793816) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575583) (lf 9150539935839179931724) (lf 12953575583) (lf 12953575583)) (node (lf 1810589) (lf 693635710233821204) (lf 1810589) (lf 1810589))) (node (node (lf 5436219409) (lf 3277119) (lf 5436219409) (lf 5436219409)) (node (lf 96218878664867) (lf 9150620974244193681436) (lf 96218878664867) (lf 96218878664867)) (node (lf 47833655337027) (lf 134699570364428) (lf 47833655337027) (lf 47833655337027)) (node (lf 56631493189671) (lf 738675005042491418) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 84023517546404981246148614) (lf 3359079) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737416622125) (lf 954862082821095476) (lf 35737416622125) (lf 35737416622125)) (node (lf 42336231399437) (lf 1103509464806129726) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 8560172046994641551398) (lf 15906676941) (lf 15906676941))) (node (node (lf 15944730714125) (lf 12214255627) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107989974220161190) (lf 119859250413626) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 981901281160872082) (lf 5534689831825006821388) (lf 981901281160872082) (lf 981901281160872082)) (lf 16712106216)))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 1106053) (lf 1106053)) (node (lf 2214846487) (lf 15435874315) (lf 2214846487) (lf 2214846487)) (node (lf 34638576115739) (lf 981890277923536960) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232641470535) (lf 7453160222693544607756) (lf 52232641470535) (lf 52232641470535))) (node (node (lf 95118293082253) (lf 3162407) (lf 95118293082253) (lf 95118293082253)) (node (lf 125906229502117) (lf 8486484142194890063896) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624304816) (lf 128657088397396) (lf 106115624304816) (lf 106115624304816)) (node (lf 1818832) (lf 882786896731209748) (lf 1818832) (lf 1818832))) (node (node (lf 12013756563) (lf 3342667) (lf 12013756563) (lf 12013756563)) (node (lf 1351106279510458404) (lf 1116987273641525292) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 40136939708425) (lf 16442130464) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941351) (lf 8560172040397571784730) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 48932092846103) (lf 3391859) (lf 48932092846103) (lf 48932092846103)) (node (lf 12148170915) (lf 7527136373262611120182) (lf 12148170915) (lf 12148170915)) (node (lf 8707854109071898132620) (lf 1103512766159634536) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974931) (lf 1044942872669356088) (lf 974931) (lf 974931)))) (node (node (node (lf 1409392645) (lf 3178765) (lf 1409392645) (lf 1409392645)) (node (lf 35736342749213) (lf 9150287705672744402968) (lf 35736342749213) (lf 35736342749213)) (node (lf 855786745484361882) (lf 128655746220096) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12691760790363645214744) (lf 7453232280287582666764) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 385035) (lf 3178801) (lf 385035) (lf 385035)) (node (lf 15503646887) (lf 8486322014807327686684) (lf 15503646887) (lf 15503646887)) (node (lf 14161633475) (lf 126459138850916) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 8559982887014198624278) (lf 15772442819) (lf 15772442819))) (node (node (lf 99516071190675) (lf 3539285) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936768500368374268044) (lf 136350985551916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745161) (lf 1103490771497566246) (lf 57730333745161) (lf 57730333745161)) (node (lf 1621361843598311496) (lf 891820483057057824) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 84122707067016) (lf 3383707) (lf 84122707067016) (lf 84122707067016)) (node (lf 99517816152213) (lf 9150539923744552026166) (lf 99517816152213) (lf 99517816152213)) (node (lf 14966989007) (lf 6493947543058389352456) (lf 14966989007) (lf 14966989007)) (node (lf 1108019663920054450) (lf 909834882774548548) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 1105927) (lf 3277077) (lf 1105927) (lf 1105927)) (node (lf 12013838499) (lf 819738700836945944) (lf 12013838499) (lf 12013838499)) (node (lf 35738356211743) (lf 1026940568519524424) (lf 35738356211743) (lf 35738356211743)) (node (lf 120410684874907) (lf 7453340366678639755276) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1695919) (lf 3227961) (lf 1695919) (lf 1695919)) (node (lf 1044931881714614408) (lf 8043735265026314502172) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 125908377182403) (lf 1103489669972656136) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474179749) (lf 82469278122006) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7822122132367603810436) (lf 3211615) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 8412580087702768582708) (lf 7449600047) (lf 7449600047)) (node (lf 129206375243971) (lf 134701986283568) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 855775192826708006) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 120407060603027) (lf 11543830572) (lf 120407060603027) (lf 120407060603027)) (node (lf 93696104730989123407855654) (lf 105565599039546) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912791199888) (lf 1044909887320424456) (lf 114912791199888) (lf 114912791199888)) (lf 2023607))) (node (node (node (lf 9731907717) (lf 3326235) (lf 9731907717) (lf 9731907717)) (node (lf 10773132750418740527108) (lf 9150449835259330035736) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819325103) (lf 9150611993433217990732) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 8191048004439824875540) (lf 1826911) (lf 1826911))) (node (node (lf 11879456905) (lf 3178821) (lf 11879456905) (lf 11879456905)) (node (lf 129204227498147) (lf 9150395803058917769260) (lf 129204227498147) (lf 129204227498147)) (node (lf 56630687883331) (lf 134700106973204) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798918) (lf 6272640667264605274138) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 100615985504407) (lf 3228009) (lf 100615985504407) (lf 100615985504407)) (node (lf 1369129474381430800) (lf 12080300084) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1495237412451287052) (lf 134703328460868) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1957999) (lf 891806189405798442) (lf 1957999) (lf 1957999))) (node (node (lf 1279038238836817932) (lf 12885426183) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9076653868811560468630) (lf 954868679756546112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1531272257522516036) (lf 6124985642184786214924) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1941725))))) (node (node (node (node (node (lf 155653) (lf 16577847487) (lf 155653) (lf 155653)) (node (lf 103914386186381) (lf 116553870278663) (lf 103914386186381) (lf 103914386186381)) (node (lf 66524816023607) (lf 1116998268757803072) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510330785941) (lf 7231790286609372577804) (lf 121510330785941) (lf 121510330785941))) (node (node (lf 221195) (lf 3490077) (lf 221195) (lf 221195)) (node (lf 15369281699) (lf 10201137176) (lf 15369281699) (lf 15369281699)) (node (lf 1581121) (lf 981901273039814740) (lf 1581121) (lf 1581121)) (node (lf 12913148743045081579550) (lf 1044916484389994516) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1543675923) (lf 3162439) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 102266124582956) (lf 129205167022243) (lf 129205167022243)) (node (lf 98531217821735768226848774) (lf 134700240994326) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608643239) (lf 765696604954247194) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 819742003734659206) (lf 3441003) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953460909) (lf 125356405981236) (lf 12953460909) (lf 12953460909)) (node (lf 121509793849541) (lf 1103509465343000646) (lf 121509793849541) (lf 121509793849541)) (node (lf 1648378493358686254) (lf 8560199070791429079082) (lf 1648378493358686254) (lf 1648378493358686254)))) (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 6375596059) (lf 16644104312) (lf 6375596059) (lf 6375596059)) (node (lf 1414164371814563866) (lf 1116998268757917760) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 103367511432038939215052822) (lf 7305604284502109274124) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 112711552835717) (lf 3326247) (lf 112711552835717) (lf 112711552835717)) (node (lf 30239724199971) (lf 128653061865496) (lf 30239724199971) (lf 30239724199971)) (node (lf 1597507) (lf 15301640278) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 7674755343157132083220) (lf 6778806339) (lf 6778806339))) (node (node (lf 29139004465171) (lf 3539277) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318390292621) (lf 9150539918246993887276) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933166964745) (lf 1103473179177041956) (lf 48933166964745) (lf 48933166964745)) (node (lf 8781695141208057757862) (lf 936839987327189024) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 48929945329673) (lf 3252619) (lf 48929945329673) (lf 48929945329673)) (node (lf 12550824099) (lf 8486367065097252634678) (lf 12550824099) (lf 12550824099)) (node (lf 5436465223) (lf 666607515399782408) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 111056580591672) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 9463472261) (lf 3326221) (lf 9463472261) (lf 9463472261)) (node (lf 10625612834976808796176) (lf 9150359763266782461976) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953559221) (lf 1117004865827602504) (lf 12953559221) (lf 12953559221)) (node (lf 50033349713947) (lf 765688908372852748) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 647215) (lf 3326257) (lf 647215) (lf 647215)) (node (lf 11208532105) (lf 864776896133988380) (lf 11208532105) (lf 11208532105)) (node (lf 46734412161093) (lf 136354877866086) (lf 46734412161093) (lf 46734412161093)) (node (lf 55531981545509) (lf 738672806019235862) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 86321931657349) (lf 3178841) (lf 86321931657349) (lf 86321931657349)) (node (lf 8707709976289488437388) (lf 8043600170231632674868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 58829174317131) (lf 134701583368234) (lf 58829174317131) (lf 58829174317131)) (node (lf 136355080093924) (lf 8560036937906308562980) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 50029859676187) (lf 864774695634010123) (lf 50029859676187) (lf 50029859676187)) (node (lf 9002857884217955877012) (lf 119858981978166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14966972615) (lf 693629115311538184) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 1044942872669519940) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1122439) (lf 3277079) (lf 1122439) (lf 1122439)) (node (lf 12013887651) (lf 837753098406936600) (lf 12013887651) (lf 12013887651)) (node (lf 11732417495893667069982) (lf 1117018059967332424) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 999919527894007962) (lf 5682272796012252938260) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 3288473613) (lf 3440955) (lf 3288473613) (lf 3288473613)) (node (lf 25841543503907) (lf 10469687324) (lf 25841543503907) (lf 25841543503907)) (node (lf 1026937276964839618) (lf 1103509461182251016) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9003074083391570215076) (lf 882787996242837526) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1237015) (lf 3309923) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 954862082686779444) (lf 11745452199) (lf 11745452199)) (node (lf 1053955576194228418) (lf 134703462531128) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1071986469458690218) (lf 91265371144230) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 981871590655615122) (lf 98965106786356) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015642841239) (lf 1035930175722291258) (lf 105015642841239) (lf 105015642841239)) (node (lf 5839151171) (lf 8560172030501967134728) (lf 5839151171) (lf 5839151171)) (lf 8121032793)))) (node (node (node (node (lf 155659) (lf 16510730430) (lf 155659) (lf 155659)) (node (lf 990878240020267148) (lf 14228185172) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 66524279119897) (lf 9150503900445091135552) (lf 66524279119897) (lf 66524279119897)) (node (lf 1098999269653364884) (lf 666609716570521612) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 42333143965709) (lf 3244321) (lf 42333143965709) (lf 42333143965709)) (node (lf 12148121765) (lf 954846689658306584) (lf 12148121765) (lf 12148121765)) (node (lf 4362592305) (lf 1117009263874195540) (lf 4362592305) (lf 4362592305)) (node (lf 1826975) (lf 765693304271880212) (lf 1826975) (lf 1826975))) (node (node (lf 10134659219) (lf 3293511) (lf 10134659219) (lf 10134659219)) (node (lf 1053944578930204834) (lf 8633941012189639344172) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1035941177349128326) (lf 134700509429786) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805324288199) (lf 855768595756941338) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 31337759301653) (lf 3162479) (lf 31337759301653) (lf 31337759301653)) (node (lf 864788446912544912) (lf 128654940913716) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724033677) (lf 1103509465611436106) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411994799) (lf 7305793455477668479024) (lf 131407411994799) (lf 131407411994799)))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 10671579287) (lf 7084252369413516525592) (lf 10671579287) (lf 10671579287)) (node (lf 105015911276699) (lf 119859653066816) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882121) (lf 76969572302860) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 918828891648401540) (lf 3260715) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 10847144912193109417990) (lf 6715425576528734748700) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13356277955) (lf 1117021358502264918) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 8781695095570539806740) (lf 15504023779) (lf 15504023779))) (node (node (lf 46732801155093) (lf 3293521) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915460059277) (lf 119858310889516) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535120437257) (lf 1103490771363348516) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 96762929217568) (lf 1908841) (lf 1908841))) (node (node (lf 48932092846089) (lf 3449251) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339638579237) (lf 1035927976699035702) (lf 31339638579237) (lf 31339638579237)) (node (lf 6375989323) (lf 5682272789415183171592) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 127550328864824) (lf 2007219) (lf 2007219)))) (node (node (node (lf 10000375941) (lf 3260687) (lf 10000375941) (lf 10000375941)) (node (lf 2617548835) (lf 7527082313574408159256) (lf 2617548835) (lf 2617548835)) (node (lf 12685058205) (lf 1053958868151468104) (lf 12685058205) (lf 12685058205)) (node (lf 1558295504352788506) (lf 855760899175546892) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 1433745) (lf 3473717) (lf 1433745) (lf 1433745)) (node (lf 15637733513) (lf 9150449837458353291292) (lf 15637733513) (lf 15637733513)) (node (lf 55530505150469) (lf 134699301470216) (lf 55530505150469) (lf 55530505150469)) (node (lf 1603336999258325028) (lf 747680007421476886) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 117108257235077) (lf 3342681) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228259887) (lf 9150404814656219037748) (lf 4228259887) (lf 4228259887)) (node (lf 99740291179273090748661770) (lf 134701583630378) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098570) (lf 90165859516452) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 50031738740763) (lf 1035911486239457304) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638441930791) (lf 126456051843126) (lf 34638441930791) (lf 34638441930791)) (node (lf 12396576851988690042896) (lf 1044909887320227848) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798679) (lf 8560226107782356140102) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1122313) (lf 3490073) (lf 1122313) (lf 1122313)) (node (lf 29140078338083) (lf 7527136356769936703512) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115691372719) (lf 1117021358502264904) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853149) (lf 675621313871790100) (lf 14832853149) (lf 14832853149))) (node (node (lf 5435957257) (lf 3162431) (lf 5435957257) (lf 5435957257)) (node (lf 90067113590792198824411146) (lf 125354795368476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412670172895966150788) (lf 134699570102284) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616103) (lf 855768595756744730) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 47832447049751) (lf 3457381) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452263) (lf 7822338320538517733428) (lf 16040452263) (lf 16040452263)) (node (lf 1679437) (lf 134705744511032) (lf 1679437) (lf 1679437)) (node (lf 15906726117) (lf 855775194571587622) (lf 15906726117) (lf 15906726117))) (node (node (lf 1286173) (lf 864791193073483830) (lf 1286173) (lf 1286173)) (node (lf 135802505322647) (lf 116560715481146) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295916691) (lf 936823495189987336) (lf 14295916691) (lf 14295916691)) (lf 13872496543862660726840)))) (node (node (node (node (lf 548883) (lf 991297) (lf 548883) (lf 548883)) (node (lf 990895282651824268) (lf 14630838362) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 11511308769138242404376) (lf 8634031095177303195712) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 52232775721031) (lf 6124994649384040972300) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 81000833945388945089052676) (lf 3195173) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15369412773) (lf 1053925882802651160) (lf 15369412773) (lf 15369412773)) (node (lf 4362543137) (lf 9150611997831264501844) (lf 4362543137) (lf 4362543137)) (node (lf 14899970256) (lf 7305766418486741418004) (lf 14899970256) (lf 14899970256))) (node (node (lf 10403111059) (lf 3162443) (lf 10403111059) (lf 10403111059)) (node (lf 26941055131661) (lf 94563771940908) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120453701) (lf 134701314785312) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526567) (lf 7305766421785276301338) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 48930482233367) (lf 3342703) (lf 48930482233367) (lf 48930482233367)) (node (lf 3959873587) (lf 102266795671606) (lf 3959873587) (lf 3959873587)) (node (lf 8707854109071898132676) (lf 134705744511064) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911023) (lf 104459510726712) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1409359877) (lf 3260681) (lf 1409359877) (lf 1409359877)) (node (lf 14966579351) (lf 8043483061248158040088) (lf 14966579351) (lf 14966579351)) (node (lf 855787295844221082) (lf 8634112159970596012096) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 48933972287513) (lf 7010501415318493364236) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 253969) (lf 3440941) (lf 253969) (lf 253969)) (node (lf 15503515811) (lf 7084369465202851627036) (lf 15503515811) (lf 15503515811)) (node (lf 13624729795) (lf 128657491050586) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 7010456384819777716246) (lf 15772475619) (lf 15772475619))) (node (node (lf 83418980732527781374738436) (lf 3424597) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 130304007577741) (lf 126455380754476) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333810761) (lf 1103478676869480486) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500738633) (lf 5906038816) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 84122707067016) (lf 3187075) (lf 84122707067016) (lf 84122707067016)) (node (lf 1387137825643986964) (lf 9150503894947532996662) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 7449862223) (lf 8559964864919107715080) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 7674737355146901635140) (lf 1859795) (lf 1859795)))) (node (node (node (lf 13221666949) (lf 3178773) (lf 13221666949) (lf 13221666949)) (node (lf 6644097059) (lf 9150395792063801491480) (lf 6644097059) (lf 6644097059)) (node (lf 35738356244535) (lf 125351037157448) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066955) (lf 1044912086343680012) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1695879) (lf 3408183) (lf 1695879) (lf 1695879)) (node (lf 15637815433) (lf 1116978477548503068) (lf 15637815433) (lf 15637815433)) (node (lf 97926681115943860034904068) (lf 1103478674856214536) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 130307497681093) (lf 891795194289520662) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 117110136348821) (lf 3473755) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 7822284277342989189172) (lf 7449468971) (lf 7449468971)) (node (lf 120410416455883) (lf 1103489672657010736) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407546245323) (lf 765703199876530214) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 102815008792731) (lf 864785690750451719) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638307581975) (lf 136351656640566) (lf 34638307581975) (lf 34638307581975)) (node (lf 1513254010118275088) (lf 891787497708126216) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 16712130791))) (node (node (node (lf 9740205138888510980100) (lf 3244315) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 55528894341157) (lf 8486367048604578218008) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015911309487) (lf 13690912844) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832804045) (lf 7010456383720266088468) (lf 14832804045) (lf 14832804045))) (node (node (lf 9731940489) (lf 3309887) (lf 9731940489) (lf 9731940489)) (node (lf 102816082665643) (lf 128653330300956) (lf 102816082665643) (lf 102816082665643)) (node (lf 47834058006599) (lf 1103509461450686476) (lf 47834058006599) (lf 47834058006599)) (node (lf 65428391780423) (lf 7010501423015074758682) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 84023517546408279848181766) (lf 3408231) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35737416605713) (lf 116560312827956) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535388872717) (lf 1103490773510832196) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 1044926379995103270) (lf 15906676909) (lf 15906676909))) (node (node (lf 18143888187405) (lf 1116992772206690358) (lf 18143888187405) (lf 18143888187405)) (node (lf 1107989974220161174) (lf 125356808634426) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1744981) (lf 5682263784414951669772) (lf 1744981) (lf 1744981)) (lf 2007277)))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 1204357) (lf 1204357)) (node (lf 4228128799) (lf 1117019160485757030) (lf 4228128799) (lf 4228128799)) (node (lf 34638576050203) (lf 1026926274868330560) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232641372183) (lf 6125012663782550487052) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 112710479126669) (lf 3211559) (lf 112710479126669) (lf 112710479126669)) (node (lf 125905692565637) (lf 119856968712216) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953567420) (lf 9150639019429028773972) (lf 12953567420) (lf 12953567420)) (node (lf 1802448) (lf 8560172037099036901396) (lf 1802448) (lf 1802448))) (node (node (lf 14161240211) (lf 3375437) (lf 14161240211) (lf 14161240211)) (node (lf 1351106279510458380) (lf 112161729380396) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 48933703852103) (lf 134702925594656) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143297191) (lf 8560181047596826542106) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 18143619751945) (lf 3424627) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148170899) (lf 7822284278442500816950) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 5460866824533992112136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 936857579513495608) (lf 974899) (lf 974899)))) (node (node (node (lf 2483134469) (lf 3195149) (lf 2483134469) (lf 2483134469)) (node (lf 18143888220177) (lf 774702703623634968) (lf 18143888220177) (lf 18143888220177)) (node (lf 12953559227) (lf 9150639008433912496192) (lf 12953559227) (lf 12953559227)) (node (lf 12691900403601495359512) (lf 747674509863337996) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 647179) (lf 3211569) (lf 647179) (lf 647179)) (node (lf 127005875298467) (lf 100066027552796) (lf 127005875298467) (lf 127005875298467)) (node (lf 15235375299) (lf 128658162139236) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 82467130441750) (lf 15772442787) (lf 15772442787))) (node (node (lf 117108257235091) (lf 3359063) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707709976289488486564) (lf 7084369478396991160372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99135754527527676485877828) (lf 1103496269055787046) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1621361843598295112) (lf 107758045659168) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 10268885128) (lf 83571943604235) (lf 10268885128) (lf 10268885128)) (node (lf 103915996881045) (lf 1026920777310191670) (lf 103915996881045) (lf 103915996881045)) (node (lf 16040730831) (lf 693629113164054536) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 8560199085085080240196) (lf 2040053) (lf 2040053)))) (node (node (node (lf 73735) (lf 3326229) (lf 73735) (lf 73735)) (node (lf 15235063971) (lf 8412535036313332006936) (lf 15235063971) (lf 15235063971)) (node (lf 96111964126363120197550110) (lf 14630469704) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999920078253867210) (lf 882782498684698636) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 927837191354318982) (lf 3277113) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 127554490237064) (lf 8486457122796149047324) (lf 127554490237064) (lf 127554490237064)) (node (lf 125908377247941) (lf 1103490769484300296) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497435301) (lf 1044917583901818902) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7822230220957885309074) (lf 3277151) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879702699) (lf 8486367063997741006900) (lf 11879702699) (lf 11879702699)) (node (lf 129207314784459) (lf 1103509463866605616) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962027) (lf 882796790993584166) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 120409073885339) (lf 11543085067) (lf 120409073885339) (lf 120409073885339)) (node (lf 93696104730989123407855638) (lf 9150449853951027707962) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 1071931485487300616) (lf 1728595) (lf 1728595)) (lf 16577781943))) (node (node (node (lf 10268778629) (lf 3375389) (lf 10268778629) (lf 10268778629)) (node (lf 10773348923200854310916) (lf 918817891968155672) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819325087) (lf 126457528238156) (lf 12819325087) (lf 12819325087)) (node (lf 52232909938767) (lf 81367618813972) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 14026940553) (lf 3195205) (lf 14026940553) (lf 14026940553)) (node (lf 129205167038635) (lf 819749695953223724) (lf 129205167038635) (lf 129205167038635)) (node (lf 56630687948871) (lf 1103489670777962516) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214755541699262988326) (lf 747682204297248794) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 6715326495144419672198) (lf 3309929) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1369129474381414416) (lf 1116991671688151092) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1495239061920055308) (lf 1103509465208782916) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 61030076833871) (lf 93464394399786) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1279039888305586188) (lf 12886007872) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35737953558581) (lf 105558888218688) (lf 35737953558581) (lf 35737953558581)) (node (lf 1531272257522515988) (lf 6272559594774731063308) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1941693))))) (node (node (node (node (node (lf 286725) (lf 16577716415) (lf 286725) (lf 286725)) (node (lf 103914386137229) (lf 1105992) (lf 103914386137229) (lf 103914386137229)) (node (lf 66524279136281) (lf 7822338327135587500096) (lf 66524279136281) (lf 66524279136281)) (node (lf 117112149942421) (lf 7305577262904345001996) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 352267) (lf 3522845) (lf 352267) (lf 352267)) (node (lf 99517413499043) (lf 1116976278525247512) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738356228145) (lf 1026937269984608340) (lf 35738356228145) (lf 35738356228145)) (node (lf 14967070927) (lf 747678905762365460) (lf 14967070927) (lf 14967070927))) (node (node (lf 1812111379) (lf 3211591) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 7822284272944942678060) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 98531217821735768159698950) (lf 134700241190934) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726957799) (lf 8560054946807259938842) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1253401) (lf 3457387) (lf 1253401) (lf 1253401)) (node (lf 11879686289) (lf 9150611980239078457396) (lf 11879686289) (lf 11879686289)) (node (lf 112713566560397) (lf 1103512763877933126) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503516619794991923246) (lf 1044928579018358826) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 4228112407) (lf 16643981323) (lf 4228112407) (lf 4228112407)) (node (lf 1414162721943142426) (lf 8412697187890150195264) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 48934106603593) (lf 7453178237092054122508) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 112711552966797) (lf 3162411) (lf 112711552966797) (lf 112711552966797)) (node (lf 10846928735012479320070) (lf 136349643374616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4765294659) (lf 1117018059967332438) (lf 4765294659) (lf 4765294659)) (node (lf 6778806307) (lf 936830092259754004) (lf 6778806307) (lf 6778806307))) (node (node (lf 29139004497941) (lf 3178833) (lf 29139004497941) (lf 29139004497941)) (node (lf 130304007577771) (lf 1026915279752052780) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259986953) (lf 1103478676735262756) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076843046387410583718) (lf 1071947978161569824) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 31338296188937) (lf 3375481) (lf 31338296188937) (lf 31338296188937)) (node (lf 12550824083) (lf 8633941017687197483062) (lf 12550824083) (lf 12550824083)) (node (lf 6376005711) (lf 7305577260705321746440) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 1044946171204288568) (lf 2023669) (lf 2023669)))) (node (node (node (lf 10000343173) (lf 3162383) (lf 10000343173) (lf 10000343173)) (node (lf 10625612834976808763408) (lf 6715425574329711493144) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12953559213) (lf 116554004594760) (lf 12953559213) (lf 12953559213)) (node (lf 1558297154224275530) (lf 7453277316283856453644) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 81605370723245044590002182) (lf 3375413) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15637733541) (lf 8412580074508629049372) (lf 15637733541) (lf 15637733541)) (node (lf 55530505183301) (lf 136355146301546) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 7010501420816051503126) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 99516339658901) (lf 3227993) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 8412535051706494795828) (lf 1433647) (lf 1433647)) (node (lf 50032947060803) (lf 1103489672254357546) (lf 50032947060803) (lf 50032947060803)) (node (lf 1925227) (lf 765702102512386084) (lf 1925227) (lf 1925227))) (node (node (lf 32437539397651) (lf 83571943997464) (lf 32437539397651) (lf 32437539397651)) (node (lf 1098981675319459988) (lf 9150566945342316298294) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16040714439) (lf 8559982879317617229832) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 8560289157077627813956) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1237127) (lf 3293463) (lf 1237127) (lf 1237127)) (node (lf 15235113123) (lf 102264782405656) (lf 15235113123) (lf 15235113123)) (node (lf 11732412989545260630046) (lf 1053968763756265544) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1810651) (lf 675621310113693716) (lf 1810651) (lf 1810651))) (node (node (lf 5435957261) (lf 3473723) (lf 5435957261) (lf 5435957261)) (node (lf 32438747504683) (lf 1116978477548617756) (lf 32438747504683) (lf 32438747504683)) (node (lf 954875284410613892) (lf 1103512759717183496) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9003074085041038983332) (lf 8560172038198548529174) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 30238650343447) (lf 3375461) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226795) (lf 98961818452020) (lf 12819226795) (lf 12819226795)) (node (lf 1053962173398221003) (lf 134703730999352) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1071986469458493610) (lf 999890383050047526) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 981886983952629915) (lf 12080021511) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 100617327796375) (lf 12482838586) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839151123) (lf 7674737322161552801800) (lf 5839151123) (lf 5839151123)) (lf 8121032761)))) (node (node (node (node (lf 286731) (lf 16510599358) (lf 286731) (lf 286731)) (node (lf 990895282651873428) (lf 14227767307) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 66524816023577) (lf 954868679890862144) (lf 66524816023577) (lf 66524816023577)) (node (lf 1098995421161226388) (lf 8191020978444014092300) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 24740957888517) (lf 3277089) (lf 24740957888517) (lf 24740957888517)) (node (lf 11611185285) (lf 116558433779736) (lf 11611185285) (lf 11611185285)) (node (lf 4362592289) (lf 119860995244116) (lf 4362592289) (lf 4362592289)) (node (lf 14967070927) (lf 7305676346494193844244) (lf 14967070927) (lf 14967070927))) (node (node (lf 10403094675) (lf 3342663) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064422562) (lf 105564659515436) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 126457193447558) (lf 134700509626394) (lf 126457193447558) (lf 126457193447558)) (node (lf 135805324288167) (lf 891797393312776218) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 48929945346069) (lf 3244399) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466419) (lf 9150639001836842729524) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 134704133767248) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943823) (lf 882802289893998640) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 873787397950718084) (lf 3178761) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12819095707) (lf 702645109585575960) (lf 12819095707) (lf 12819095707)) (node (lf 105015911211163) (lf 9150566950839874437184) (lf 105015911211163) (lf 105015911211163)) (node (lf 48934106505241) (lf 855760899175350284) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 918828892453732493) (lf 3309867) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 88859811120685952352403462) (lf 7084360458003596869660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13624713411) (lf 16643981398) (lf 13624713411) (lf 13624713411)) (node (lf 15772459235) (lf 6125012669280108625942) (lf 15772459235) (lf 15772459235))) (node (node (lf 29139004465157) (lf 3342673) (lf 29139004465157) (lf 29139004465157)) (node (lf 130303739125901) (lf 9150566939844758159404) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745221) (lf 1103496268921569316) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755045) (lf 104457765847072) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 84628054252200188107210772) (lf 3473785) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339638464533) (lf 12214403126) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449731147) (lf 675614713043927048) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 1071984262045827128) (lf 2023651) (lf 2023651)))) (node (node (node (lf 11074117765) (lf 3293455) (lf 11074117765) (lf 11074117765)) (node (lf 2885984291) (lf 810731501582188568) (lf 2885984291) (lf 2885984291)) (node (lf 12684992669) (lf 14227767368) (lf 12684992669) (lf 12684992669)) (node (lf 122610379350219) (lf 882782497342423052) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 1695889) (lf 3506485) (lf 1695889) (lf 1695889)) (node (lf 11879620745) (lf 954848888547246108) (lf 11879620745) (lf 11879620745)) (node (lf 97926090784102505085681668) (lf 1103472077786349576) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603338648727093284) (lf 8560036930209727168534) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 117110136316053) (lf 3359067) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 7084387492795500675124) (lf 7449485359) (lf 7449485359)) (node (lf 99740291233317385855918090) (lf 1103509463463952426) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630363545429098538) (lf 8560172045895129923620) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 85231410240267290920763402) (lf 10201653272) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638441930775) (lf 9150620988537844842550) (lf 34638441930775) (lf 34638441930775)) (node (lf 12396576851988690042896) (lf 747672308692598792) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798647) (lf 1044943972181147718) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 40133852209157) (lf 3522841) (lf 40133852209157) (lf 40133852209157)) (node (lf 55528357404707) (lf 7822284261949826400280) (lf 55528357404707) (lf 55528357404707)) (node (lf 12953575607) (lf 16643981384) (lf 12953575607) (lf 12953575607)) (node (lf 1810645) (lf 8191029990041315360788) (lf 1810645) (lf 1810645))) (node (node (lf 3288604689) (lf 3211583) (lf 3288604689) (lf 3288604689)) (node (lf 90068884478223274941366282) (lf 9150611967044938924060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1026937276964839556) (lf 1103490769752735756) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 57731273252903) (lf 909811792090497050) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 84022336846697872777953286) (lf 3506533) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040583343) (lf 112162266251316) (lf 16040583343) (lf 16040583343)) (node (lf 44535388921925) (lf 134706147213368) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726093) (lf 7305793449980110340134) (lf 15906726093) (lf 15906726093))) (node (node (lf 18143888236565) (lf 1035927978913873974) (lf 18143888236565) (lf 18143888236565)) (node (lf 135801968320663) (lf 12482953274) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698569923) (lf 8560226073697495678984) (lf 14698569923) (lf 14698569923)) (lf 16712122612)))) (node (node (node (node (lf 548899) (lf 3162371) (lf 548899) (lf 548899)) (node (lf 1302559) (lf 14630469643) (lf 1302559) (lf 1302559)) (node (lf 11511308769138242387992) (lf 116561118134336) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 52232775720983) (lf 675616913677795340) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 81000834017446539126980612) (lf 3227941) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15369281669) (lf 10201251864) (lf 15369281669) (lf 15369281669)) (node (lf 4362477601) (lf 126458065109076) (lf 4362477601) (lf 4362477601)) (node (lf 1818844) (lf 855765298966937620) (lf 1818844) (lf 1818844))) (node (node (lf 12013723795) (lf 3195211) (lf 12013723795) (lf 12013723795)) (node (lf 24741897609229) (lf 1035922479140896812) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166964805) (lf 134701583253536) (lf 48933166964805) (lf 48933166964805)) (node (lf 127008828350631) (lf 855768597501820954) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 31337759301641) (lf 3482023) (lf 31337759301641) (lf 31337759301641)) (node (lf 12282405043) (lf 9150422830154240180278) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 134706147213400) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1076488969238724782) (lf 891820483057057848) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 2483101701) (lf 3293449) (lf 2483101701) (lf 2483101701)) (node (lf 14966841503) (lf 8412417942723020161048) (lf 14966841503) (lf 14966841503)) (node (lf 855787295844155546) (lf 126456722931776) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66526426865689) (lf 738667310608580620) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 385041) (lf 3457325) (lf 385041) (lf 385041)) (node (lf 12282355879) (lf 7822239228152575868956) (lf 12282355879) (lf 12282355879)) (node (lf 14161600707) (lf 9150639022727563657306) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 7305604289999667413014) (lf 15504007363) (lf 15504007363))) (node (node (lf 83418980840614172431630340) (lf 3473749) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915460010125) (lf 128654404042796) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933703852041) (lf 134701314932774) (lf 48933703852041) (lf 48933703852041)) (node (lf 1621353597059760200) (lf 127550328602656) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 84122707067016) (lf 3219847) (lf 84122707067016) (lf 84122707067016)) (node (lf 1387139475112755220) (lf 8486457137089800208438) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14027448523) (lf 6051225685288554807304) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 891820484265033796) (lf 1859763) (lf 1859763)))) (node (node (node (lf 13221798021) (lf 3195157) (lf 13221798021) (lf 13221798021)) (node (lf 11208532131) (lf 7084369463003828371480) (lf 11208532131) (lf 11208532131)) (node (lf 35738356244527) (lf 128649974693960) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245066907) (lf 1071933684510556172) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1433759) (lf 3506487) (lf 1433759) (lf 1433759)) (node (lf 96768164659336) (lf 112160655638556) (lf 96768164659336) (lf 96768164659336)) (node (lf 117111747289283) (lf 134699301666824) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 909809593067438102) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 117110136283269) (lf 3490139) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228243495) (lf 864790090273521716) (lf 4228243495) (lf 4228243495)) (node (lf 129206509478091) (lf 1103490772168654896) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407546245291) (lf 792724797640802342) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 120407194837147) (lf 94567060275244) (lf 120407194837147) (lf 120407194837147)) (node (lf 65425170161703) (lf 7822284280641524072506) (lf 65425170161703) (lf 65425170161703)) (node (lf 14027448525) (lf 936823494652919816) (lf 14027448525) (lf 14027448525)) (lf 16712130743))) (node (node (node (lf 9740205143286557491204) (lf 3277083) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 55528357404677) (lf 8633941001194523066392) (lf 55528357404677) (lf 55528357404677)) (node (lf 105015911309471) (lf 1117004865827684428) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832803997) (lf 7305604288900155785236) (lf 14832803997) (lf 14832803997))) (node (node (lf 11879456909) (lf 3350935) (lf 11879456909) (lf 11879456909)) (node (lf 129204361732267) (lf 136349911810076) (lf 129204361732267) (lf 129204361732267)) (node (lf 56630151028807) (lf 134700106776596) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808136231) (lf 7305649328194964455450) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 84023517546408279781031942) (lf 3457383) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11215908654132681342992) (lf 9150539922645040398388) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1495239061920104516) (lf 1103492972534120516) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906480301) (lf 7453277332776530870314) (lf 15906480301) (lf 15906480301))) (node (node (lf 1279039888305635348) (lf 12482723851) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1107986125593821334) (lf 126456320278586) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 46734814781461) (lf 666609712812425228) (lf 46734814781461) (lf 46734814781461)) (lf 2007261)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 6375612447) (lf 15704580202) (lf 6375612447) (lf 6375612447)) (node (lf 32439015923739) (lf 1035933474257289280) (lf 32439015923739) (lf 32439015923739)) (node (lf 103367511432038939215151174) (lf 693631312187310092) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 112711552868493) (lf 3227943) (lf 112711552868493) (lf 112711552868493)) (node (lf 125906229436549) (lf 125354526933016) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115624304816) (lf 136353669906516) (lf 106115624304816) (lf 106115624304816)) (node (lf 1859683) (lf 7453376399873705295892) (lf 1859683) (lf 1859683))) (node (node (lf 7748434236364146507923) (lf 3391821) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1351104630041640972) (lf 9150503889449974857772) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 57729796874311) (lf 134703328296992) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805189808295) (lf 909811793030365210) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 31338296188949) (lf 3473779) (lf 31338296188949) (lf 31338296188949)) (node (lf 12550856883) (lf 864791189785149494) (lf 12550856883) (lf 12550856883)) (node (lf 8707854109071898083468) (lf 5534689829625983565832) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 108857557303352) (lf 811091) (lf 811091)))) (node (node (node (lf 4630618117) (lf 3244301) (lf 4630618117) (lf 4630618117)) (node (lf 35736342732825) (lf 7822194189957278826520) (lf 35736342732825) (lf 35736342732825)) (node (lf 12685107381) (lf 136352327729216) (lf 12685107381) (lf 12685107381)) (node (lf 12691900403601361141784) (lf 765688906225369100) (lf 12691900403601361141784) (lf 12691900403601361141784))) (node (node (lf 385031) (lf 3244337) (lf 385031) (lf 385031)) (node (lf 127005875364007) (lf 9150404801462079504412) (lf 127005875364007) (lf 127005875364007)) (node (lf 8338874188302428700867) (lf 9150639028225121796196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8634112179769926238370) (lf 82469277925398) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 99516339626131) (lf 3408215) (lf 99516339626131) (lf 99516339626131)) (node (lf 8707655931444491223180) (lf 7527091336166825705524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 99135754527523827993837576) (lf 134701315194918) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257893) (lf 1044942872669356064) (lf 15638257893) (lf 15638257893))) (node (node (lf 10268868744) (lf 702645113813434392) (lf 10268868744) (lf 10268868744)) (node (lf 1098981675319574692) (lf 1035927976699150390) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 13893198023) (lf 7010456377123196321800) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 936856480538820676) (lf 2007269) (lf 2007269)))) (node (node (node (lf 188423) (lf 3162391) (lf 188423) (lf 188423)) (node (lf 11476983971) (lf 100065759117336) (lf 11476983971) (lf 11476983971)) (node (lf 11732417495893935570990) (lf 1117012562409111624) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 999920078253867162) (lf 8560172032700990390284) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 1187857) (lf 3309881) (lf 1187857) (lf 1187857)) (node (lf 127555161342088) (lf 116558702215196) (lf 127555161342088) (lf 127555161342088)) (node (lf 117111747289221) (lf 1103492968507588616) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041039229124) (lf 7305766419586253045782) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7822230218758660702340) (lf 3318163) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702695) (lf 8633941016587685855284) (lf 11879702695) (lf 11879702695)) (node (lf 129206509461699) (lf 1103512762401538096) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411765419) (lf 891803990382542886) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 120409073901723) (lf 1116987274648551468) (lf 120409073901723) (lf 120409073901723)) (node (lf 93696104703966975552176150) (lf 954865381221662778) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839167571) (lf 7305793433487435923464) (lf 5839167571) (lf 5839167571)) (lf 2039929))) (node (node (node (lf 10268844169) (lf 3391773) (lf 10268844169) (lf 10268844169)) (node (lf 10773348927598900822020) (lf 954846689523990552) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819292335) (lf 128656551526476) (lf 12819292335) (lf 12819292335)) (node (lf 12913148743045081579550) (lf 855765297221861396) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 14027202705) (lf 3227973) (lf 14027202705) (lf 14027202705)) (node (lf 102816082649251) (lf 8412535047308448284716) (lf 102816082649251) (lf 102816082649251)) (node (lf 98530627489893313900199942) (lf 1103490770289606676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118569510) (lf 765696602806763546) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 711652314142883974) (lf 3342697) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702701) (lf 8634058110177997701172) (lf 11879702701) (lf 11879702701)) (node (lf 114912724082885) (lf 1103512763743715396) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648378493627318318) (lf 882798991359115306) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 86322065875085) (lf 12885426187) (lf 86322065875085) (lf 86322065875085)) (node (lf 31339772813337) (lf 1035933474257174592) (lf 31339772813337) (lf 31339772813337)) (node (lf 12544182333624451366932) (lf 6493920523659648335884) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1810621))))))
set_option maxRecDepth 524288 in
private def p45691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x457604390f2a2b72414417515990e6241a8abc6fb133625d28aad10b048d454e2559134a197432c063509d86a242728a8c0ff2199453e4838917936e245a866c35d01b9211e02e80c7108e26d44178075000e4282484c0c7219a05c2425c0c7108e212c4da89a5105e2424039800909fd451e0638847109626d44d2882f1212451c27f514d80d20d7c06e514b8a5a173203cc07921ee091a8a4c05d228f002403a514587aa42ba8a1c3d521e545060198096a26303ac2d59130a27b168c02e84ab227944fe02e913d8a42140289dc9270b9d214642880c6a273031c42389b5105e01d289bc05d032205c289ac7490aa144ce419892aa263149c40fc05d103d44be1898376a21b0644886512d908e031a84ad09506f5428685082a8933726e44cd87a4a2430174890512b883a1172894c833117d449e8498078a24b03a4891c05d00f1448601b8070a23f0644074834b215d4476245837aa15f017486d895f11460a9c0098007215d436e02e883710ce436a865d0cb055923ce4c888f2a16f006406390b7103522be4af88ae91ff269447f490f91ee243a88dc95f10f144668439100a18f431c06348499092031a85cc41d018e42e40e75007818e174c8038846a22f43dc120511580ba03840498073222720cc41f5111821205ba176c41d05d9443e04382ec919326e446448e39372238a886c05d01d2086c120816f2217433c44648ad932222b2884c92f11ee2112883c8af12be210a875c0f7066243aa412c825125d20a6414893892a326e44a849ab935a26aa427c84f018d24ce4dc8932a20b0e4c1d9502d8726108a453c8a7205a0dda881c9a5113e4272880c3930761215e42b89b7106143fe2de80dc904f03d441350f183960e4c87850fd818e42dc45450fb936a229a87cc9a5113d43de4468833934a20ca876c06121d943d60c88240a1e7017c06390cd02ed43c61d8907b084523864dd88e0a1df22a486a8378a1db00d403848c991920ec241ec9b71079425e84b8378a14b1e948528966a1d7013c05450e9936e22a2865d0cb113d437e03090dea1cf031c04a90c7908e26d441d489b81ca0c641bc4827808a02a2412c0c7104e214240cc89b11462064412882f121a431a872c84b018d207e06388471096206440f882f1212431e8638074a1c7269448450e19146257c48650df84a20aa286ec4ab0c3a141a431c05f01d6065c06388471096206440f882f10c6436e038800502dd4366049837721af20f486ac9b71179434e2db80dca1a3433406350c9a192031a867c9a510c5426607784912131433643190cb934a212a864c84d0e1a05ba461c8251185431e004850090bf26d442f50c580be00dc0748191218701c4849c0c7212620ba860c99110ed42ae855889aa17f08840b750bd89220dda85dc9b5113521ce4db8872920b26d448250b990e642de4db8848a16b222412150b380c212441538241113626d444450b1818e424c444486590ca264445050af82de01c4856c85f215726d441750a99116429e4db8856a14b26ec4cc50a3904a228a4c1c9b91305428645180c7104a213a84fc3670615427612882a6a13704540f5509986ee425e06390959176424e4da8846a1230134054508f852a40da46cc5c50d2920ae41588d8a0f741ec470426184c2098c3dd49b188924152414c8291361423603f81bca11702742cf5089839607da843c9a9210b26e446450818f864202841c7cd09f2187a840c397078141fe3eb87eea0fb407401748d39376234a83dc9bb118d41e63e08399029e0f0283bc5e10bf941d60b483dc8fdf1ef43f7499d933a1e92839c881126b26b449a494f929e26ec43e50718fa62032436c82910d920b6416894f0c8d41be324842320db255c4b188e8a0d724c4834c9bb129d419e0e58426a0cb19243d28953135a2672831c61f20c324c449ec9bb1279417e21a8437074a0c2282ec3b31102232e4d688caa0b7178c3245059805200ac35f50558cf2415282bc26706d20c2282ac09d0421414e2248800a0a30d9c183504f86ca0c22826c6750ee613742ca504b8ede19ac2ae8594a0931efc36f87fb0c15411e31390458bbe17ea821c01d0056139a820c4350872096481fc367061140f612c8329060d40ee2358434a00712d480150398b7e12d42b550378f8611141df5035821a0562819d0331bda147c6f45033a04a37bc2918de6a0630de4817c89b205b26d445d502b888210e2814c9b511d9409e2238800a04b14d428e8dea8a1701ac285502392161c364c888648a1b1434381c7030e1a1eea810c43f07320efa80fc0d5005d407612d825d0f75406e03585bf0a1540662e0856aa02f2cec2208bf8a02b172406e5013822617ca808c6710b351f563ea87f0a01f168c2e8500d821a056a805c6710b3d1fce3de87f2a0131ef43e987eea00f26d4493428782760a1c01750058fa61f643a250038b7e158a800c69310013ffe3e182950dcd3fd62578ff49ffb16e47fdc06b095a14327fcc0650b7214327fbc06501fa02027fac57f0b6e158a7f9c5b90a153fc614f828b005d3fbe33c844f10013fb633c88009fd70da41854fe984be0c1a7f3c5490ea13f964d48969937225a27f1c67110013f862a4864c9fbf1c747ea4fdd822604741074fdb823a07927ecc5eb0bda00ba7ebc39508aa10827eac25f06ca0b027e9c4f90a79) (q (ReplayFast.packedGroup 6 0x465a904c98712a6191a903c5e10c8d481603580dca407122488b5201849a448485582a6a3ff0e5c1df51fd8b8a144a8fdc067046603728fcc07323ef444c04a51f5907224bc2e951f3846a05f28f8c76f0ed147be3c7880aa16b217c85a51ed8d5e1b7a8d2c35104a2021c03090e5109e43e445791a4a3d70f3484e51e9879a440a8f3c0e1006601c28f2c35521c9478e32081d2a3c308dc24151df81ee0cc41c651dd86c208dc8b35015846e4052455c24f05de22ac13e51db82b6058c08883bea3b3129c27f51d7821a06128c2c23300ce46128eac243012a474e41e888aa3a344c427551cf87a242fa8e6c3c9055940561b79014a39717142884133812604cc8e4c859107d471e1e890bf10ca0ab28e2c5372246470e87b8242a38317142855193a326427289bc83310b2433c89b8072a27f03bc0fa803b227d46fe1c98420a37b15d404a513f862a44fa410c1710e1a20828ddc02d09d146e63de8800a217185c121910b02e146de1a586ed20620aa28dac61d02ed46ce4b190b4a363258c89d51af91d61e928d6c029054146ae09f8283005d46a62fc8134a333466424151a784a242ec87d91a5854e0bc41e484190905468e3748512a34319d4400519f906601d28cec5c71ff5466e41188c6a3330dbc40551978b1e02b28cac10d02f9464e45088dd082146462058a52a31f0dbc19fc5c701b90cee19f87fd067543be1a490ef05dd46364a18964a317217c85f5171906601c28b5c82b0f49454e07c858d0159452e25684eaa2831dc41a0513f8126441c17748a7810e0c4c12788a6a26f04d43138170a26b42b40385131896612c43dd512d80e242b485f511f91a6231a455c8971155432e072803d0632432a88ec5e1222b13142fd50dd8d6200ba1fcc191217d0fc61f887b307f14366870850091db23b445d44158fd61052859c0ef216501e602e8078914f0d2445350cb81064362863c083218d428603090a0a18b0184865450d80d61432819c089226120660318818a04b086c862428782960a1a176c08705d926ee076914a9373169c2e949b7869a44724dac089226926b604491528d0b16d434249a58b5a43724d1c083222926863969032933f086c8b8499d80d645aa4ccc21b226d265e10d911e932b169489f4993810645024c6c537204901d602e807480e30174038407780ba01da039c05d00e5073e04281ce854f018415340978106025a177c08705dd074604281d083a702140e9450380c6140a280c0630a01024e04180928a9b02242a644ff80c613fa283c0630a0d141603185048557018415542af80c20aba156c061055905de02f817682e3017c0b8417380be05ca0bac05f02e905be02f816e8a9702242a5454f8112153a04ac08301290bc604382f08aa302242a84987935a26724a0c9ad128125ae4d6896a923f26e448f48b3937222ca43fc9b910fd20764d2881c92f726944bd4947934a251a46dc9a511b5225e4d2889690b3269442c4963936a44b240bc9b5102d24564da898c91f326d448a410b91f2042a475c8f911d5234647c88d0917323e445c488791f2221a437c8f910dd255e4b189569287258c4a1493992c624e2491c963124522164b188849303265c4c34977932e25da490c9971241244e4cb891292db265c4b648239376208a4bfc9bb130125ce4dd897291ef23dc4ca496191ee25fa4afc8f712c1253647b894c925f23dc497490391ee240a355c95f0d5526464af899292fb257c4be48df92be237a44cc95f113125764c8895c929326444a448dd93222372447c991111d206e4db881a91fb26dc47e4895936e22523d2c9a30f4925964d087a490a7267c3d2482393321e92355c9650d55042e429810a8033208c00c48219042006240ec81d0031206e40d8018902f205c00c511781d2017488b5189883a088c1a9845ca13b018484e50bf8212017c85f51818432460283cc43f20f11f563de87d49fe701ac7f946e18f7e1b821e1c7c307850f163e183c49fbf01a47ef42c180d20b02306c7c10c1905f6033817c8307019c0c1418580ce0612040c06501010606033818082ff019c0bf46df8f7e1b7a373c7bf0dcd1b8e3df86e28dcb1efc37246138f82184a307c7c10c1d182e3e0860a8c231f0430843c18f860f021e3c7c3078d0efe3e183be8fe31ef43f8450f80d6143a288c06b0a2140863e19020a30f12d480d4fd580d23f528c2c36f21fd229e45382eea1db086424b90eca30706a41215117a22e01c28c0c085020e07bc0e740798a6e01e28bfc6bb005d45f62c685daa1db03ac0ce81ef222e43b2476c9b511da11928bdc76f100145e646688b7932e22da8bbc0eb21d944ae3578768841b1dcc400420b841a1ffc105511b8eee0cf286ac34d01de122c1bb48a9a1aa22a2888c7770b2923c6111806107aa444243bc08510ed144e0358512915b433c478487783a60bc4456887691eb257c47a510386ae018411191032255228e88d88a2a15f0f44857489f88ce227c4d288f0923723dc48d4871936a21c28bac5bd0b3545ce04180e5063200f40495171820a06240b7516f82f2047a87ed0fd05e142560258ff6818f425406342a980c20aa2426c84d018d45b603083d5219545ae07f91698b7203728b3c0ff22cb16ec06e50c7a18e025a8b1c38301b9440e88188f090b7264442d5161891609028afc0f90429) (ReplayFast.packedGroup 6 0x1f143cd8799102a4b844c489571782308c5088ca9273211bc33d86890d1a1a2c4068ca10f2a1e24324864701ba32ac0e085410a9231d49c38ae503962fbc1cf843d08694b865e08c23142232a49cc846f0d121a34345880d19421dec3ca878901ba32ac3a6874f0a920b8c63a92e116520bac5f792cf887a4b3a9d5c8c711a2208c4d986c30fd941961ca81cb20c94ea6324894f03f14e160489384a74f10f440053a58fb2202a9d1c5eb09d14e86264939f8d461b229cec79b0f3a4d1a9cdc6730d314e663ed846f101d4e5e26387350d914e563fe849ea727132495153918ffa1fec108820f009a02b295dc6af22564aec3b1538f8aba16729c6c92312dd4abe37086df00ae4aba277c6a309de1d329c5c39d02860f129c4c44f0eee029c1a053878ce2176404e90550ffa166a9c2c1fd20e618029c1c05101614e067aa8f610e923daa9bfc6a30d964aae9558970a6fb04a49a7537b8d6a1e243b5537988a620329bbc96b11c94dd625590b6a6e71ec43f753718ef620429b7c96526db24e42fd536b85d63df29b4c93912c94d9e33c859aa6cb39f473981f11c014d8e4b688cca6c30e4409383b2a6bf0e441d9535d8b5e1e144c8884ea6b7150c2a390b6a6b31a8c36553578a921d329aac6a305d61d3a9a9c5490c8d4d467328df303e2399a83ac7d120e94d3e2ef862b0bf94d363e881690c5604a43109061a0c217f29a5c6a305d64d262a48752a68f17f49a2c3b32687234449d53418bc63f8299fc67b101d4cf633d86488e031c043dd533b85d6109c3a7898111cd49164b686c89e0f0bac0e58f069e5f00cc73fc5ab2489393699d84109c5f1ffc24e4e219c9a3c32355ce2f1c41006635580189c5f3cbc73f81f31c5d3bb647188d49c433884776533b91be20da99cc2cf09454a663e19298a66f091c8b8d17111194cd63e5839508020ecc88f83dca667112424e4e758ffe128a710ce7503ea3882797c1ef03e2380a719c1f31c65393672681f11e5d4cc67488f1303e6394a997d0ad02dd4cb602880ac8f3f1e643cf861ea657099413387baa653021c1a4884ea64f4acc22780aaa64b16ac2558507229e154240bc061049a205a991c5af09561bdc28353218212242298fc0890b5a258a98ec3570456439298dc24d04f54c660a583c6a62f03dc19280aca62b08bc21781e2a627171c28853118b72176a987c35d06424c3612c8306a617012404053098e6a31a2983c7330e5e318a982c6a30d994c0e2b8856f1c0948be91784fea60338340cc8df287c3169429092410a090f661ec879d07c14bfe3a490eea5fb00cc2b88094a20f0c5488352fb80a6057a883c093220e443a97cc71d05814bde3a4854ca5eb088408481cea5e70d8424152f1a226024a8d4c04123511e0e3a48782a5df0d9c06e52eda072400c975c76f0ec9215e29885f910ae01ca974c105021237d242bc85702694b9e08d81ea9213017c48452e580ae00ba971c6b70fba1eea970c389088e1ddc04f834091530d241bb88a9221d4b7e37287730eea02c296ec349049e0c4c17752db8b661bac28052d9845a04540c252b98b7e4ae2868c21b21a205d296bc397089a0f0296ac42f20a14b4e19a92d181ee02b2967c469073e10ca966c679014e0852965d2cb09454ade33792b6a597477434e52c99eca0f3c76652c78d421b2a4b9c97312cd4b160a383c0a58719bc40052c18cde182a0b1c10f03c505760b1801d02b94afe3da86dea57b17a430552bb86d240f295cc4b50a254ade34e86970946477424e52b58e861fc2277c6c912d62612272c4e5004213ba959c0f901594ac60288587255f12bc27352ad8f5e1b82955c8d107614aa63db86e4a54f24842bd52a58cd217a430652a3926625a4364879f0bf54a862f48610a53f0a6c1e2529d852a0f0a94dc445052a0f1a94cc44510014a5e1cb83c2a52b11141e0529389ba1b92948d07b22094a3e17e902aa51b24d4472528b8d5e1d8a944c66b0aba1972943c66d25054a162ac865ca507077432f52818d6600ba93fc953126a17f293ec1530c21437635990dca4f717a432e52798882200293bc155078949d60a4860ca4e703e434c5271826207ea937c8b9063d49b6470887ca4d70bf43b2526986ce40f2933c2fd086549964908954a4c70e4c213526184b20c2292fc089010e496292ec3850935496e4038434a4b31a8c3a952578b861e5a92ac5e10c99494e030890d21c6428c8729251801e0aa2927c0890b5e258a4d8c9b101b949363fe87ff0b29492e3358662a49301440554467883a119a923c5670ad612bc8054e4981da03840758e48a48b12ac29392438a0249068ad8074a47f017c30e89a5204605da91ec1f5012548ee1a6848b08b948e601c80eb0a6601d291bc6b50ec548d61a6848b109e23d422e52338ce60852918c0390a361404917d15b00e53e3e28d85251f1d48b6333867103ca0074055522b808a02aa914c363244f16f43cb5225845a04540f152238eee1672910c6571fb5487e1e7816ea3a7024c8e98242a43b06fc0be521b895a4702895c76d225548660f181e7023a1972877c313049e43ba90bc82f00e945fe35e917e8e271c4c38c87baa42b19dc400521386c20e32908c7db101512e625c84b70f7542e604383532171483e22683bea1fb021c1a9841d21f9483689884e6a41716e42895197866a))) (q (ReplayFast.packedGroup 6 0x20bc42f883101a200d47988525024201a4033806500b606d44de84f51e6a3b6c7b2801b133e086c0828fa50b5612ac15244f580ca03440908067036a26f4417885f10623cc4290803500d2016c7998ed91ec6267c10d810502e213cc27a82a5854a206aa30c22928bf18740b842a5854a258aa2ecf310a3614947cc401b804e006ca2dc57f1fea516695284e6a8af0c640495455a8aa14b42998fcca8ab3ed429c8fb8a8a714cc6ba545181d201c2a27c23b06ed5136335859aa8971ffc34e4fc381d23f0aa21c1f52885511604382511035510e0718094a88300ec0f98134a87f216443a51c98076038c8e4543d8dbe50ce3da8610a857147ca1953f787aa265a7e1c191238601c27ddc82f00e1209618c80968ba320942e84fa9849a0a9a7cbc2eb1fad3e3e22181e49eff24ec46883b69ba7374c6ea85311f2d374e29285171ba53dc628d8f98905320a42fd4f3d81d60d2c4b18909105e001403849cb8a4614bc6ef40d181a201ac0338065287e01ac03380651e7a3e7c76a8617033206f44e54f3d80ce01942928edb0c3a06f4a1589ca9dcb01aca21944b1f3a3e7a74dce9b1f6e14ec7dc4e9b8a6214cc7e74e978a36149c2928fc49ccf36042968d74877b149429085271fa1034606894411e62148428d85251cce0ef47d485210a3614947338e9701a6032403380650046006c7cc8e99100206f474d838d089211140ac4e9b8046006c225844f02b1399ea228fc30d263efa1ded4411e6214942908fa928823cc4292851b077a3e624e6c25121410ef6a208f31139a510479885251f125104798943d077a16341888e9a877b5104798943d0a4a03449fb8ee51cce0ef472983191e990ef600d8025077a0a82733c0d100ce019426e81bd1ccd3b9606a80c90bb63a6e292856d1ca603ac29280670066025c41f8833285601c24e6c51b0a4a3a5c4e6944a9d2f3a6c6bd49cd8a4a146c06a80d3019201a4033805b004a200474c8ee51ee23e3c4e680eb06963cf42ed8fbb043615b43bb876f0b1e16ac1848e5d1d2e3dfaa25c525289314847d44f9d8a6e3e72798c06b1e623e7a86fc35121bd3cc60338065037a3cc44e5862d2012274274cc0d501923a6274bc0331d2d511e3c49236a88b009c00d86090ce2139aa21c06b00ca37546ec851d1bad5106035806700ca50fe6ea8db11bb237240de9436a87b032406a85daa8770c6484b54299bd6145c6f253f9802a141a9fbc0c9003650a27f6cce30a463372754c8c306ed3a9e0ca821b048d3a863c4880c9d37009c00d87c10f7e13aa74cc58b0bb53a5e18a90c69d031f6c9fc49cd81aa03242c085da9393470c89049bf8f7e1dcc7f641b7836e14dc29c8fce836f3f2c29d8fcc81a3273403580651b4e034475085371d450346032806b139a369c0338e6b01aa032475181b7033214c474c89cb0c4e272495280d122fa01ac73b8e81041626fc70349cda876149c2928eab2876146c29285211d523a9c035806900ce01943498e9b1d1239b474181b703222734a1e860d0f621ed43dc872b10123a5c1fd93f681a3035406880c9004607ac0f2844322fa48caa1ec02700361cfc27549bf83e226faa1dc0651b49094e12a8253104550e63f68823134d50de0ca8619139550d648590e30e1a43940068170a86714646f054318d5a1b82394c35722891c9639487af0e4950be3bb9026a85b14947d0542b9db6064479a5429840e02a28e4c1f52391509e2c3820aa84b1e8c3ce861ea847217c0b75421832239b2a0fc777014e167aa0ec24d27d1506e255854aa6430884990541984ea1b3a8e4c095239204d2921c017000e490aa01c4432805505e35086c89cd3019c0328e689da30bac76854158eea409aa09c775100148c62539230a823466c1d8540fa5564b1aa06d12906f150266d7819b1b9139a60d18e692812502e6d281931b3d50260338065033e39f60c48db09cd3019c0d180651b5e368c0c68dc89ccf008c00d815b089a057a0d1c1a3034e06440ce8e688347068c73e81971ccd068e0c581a31d79501e157886502ed50163eb87f0a59b113c96654038cda07741075401a10a0eca7f6c44d1fd94ffe235843d093d235e4a188d6a7fb04b488288cf12724d3a9fdd34322094fe6034806708f20e7c1fd53f787aa2702798c06b00ce019476a8dd503223cc24e6c9cd138e13e44e553f58eea0a6c9f9d2a9077d4fc63568726a31b1f348c69082a7df01a4033846f07e14fb641a890b0a4213fc0048072a7d71d7c3b08720a477087491d53e986964282857c197215d206640c82a8a7cf0c3c184839f27cb110421a53e3894e145c27f53e1849a4f7e1ac82a8a7bb19dc30553db8b9a4f668cf892aa7af011407a80808c1f0084013802d1fb2183a9eac5c70a2528a651d8a2d081628a29e9c78b0d6a1c829e8c587279f12bc2b153cd8fb62032883c34f01ca439243cc65703d50bb620e831505da073c0028013220d0bb643c90c1115e2104176800701254f2e243837aa793110c7f653c78c86074a883c349220d4f16110810902ed4f0e02f8229109d4f0625e87baa77f196480153bd86a20aba9ddc35f064a097c18453b9844e05da9dbc5d90d314ed622793b3842248cc08781eaa76330dc3c48c3aa75f170c3ad84bd0ac94eb60e085410cc13f9e7f3938793022552970c97f118d1e6e3e387c90f96) (q (ReplayFast.packedGroup 6 0x1e8c2fe54c989821b92a20c46b2881531e1c2829106890ef680987ba836f06dc1de506b8bc2495483585faa36303cc8d854c59196254a4a7c94f24e1530ea4081bca983498ca5fd07b220152f61c99368a977261c4c28752a9731f3485254b78992411aa5ac3fd26bd52a6200935ea9231384a47c29d0dc951e657b8131193d51a6270859ea1a3017c8684fd791c63f5aa2bc401174d51167bf8602a887097c1b2830ea883204440787d9248550de0878160a857100400d53db81da4f6a9dac67327690bb61a682eca3a7038c8e9521d846a48728d5c2932355442e10f910aa173088c85c51c581da471287ec22321f901e60768078826f010409b4ef18f923bc2a0fc0ed28f1480e0d392029f4b03bc7d253ed81da4fb29e5c34d2795441e0419106a78f03cc1bd531d80c24c728c1c0e923054e3e2d3868287c303b41f050bd81de42f291fc229247d119e1a98466a27f0d2489f534d8f6e523a719c7c91c6526862e589a0a64f1dc4a2b531b820e5102412c03d10494c2603094449d37149ca154e979d2e3a6a95dc7fd25754be611293c6a58b19ac9c7528b806e4c6a937c72f261146f607391bca4bf03fc988523d8bbe4d32916c6732459487e01d923ca32f089c90f49b981e226e24dbc0ef136d26d62d789b4935b16ac4d6468584561a124d2c0631349268e01989a2a0af19b492f503b8b4651a27f4c2311c753dde22692c49c8f03dca1b4e438076510a715c679283d38a61b692f89c4f03e49934e1b81f2465a4cfc05f133d264e0708992942710f481d49d9873252424c5c76d251521e61188878924b0d9c7144923828e4b5a473c2312441220e3ae905689eb0d947f440b3924a02ca193c04f054102ce4f4898b0ada02140448083010e27645108f771106390c71380b3209e27743bc84f51426239ca5589f7085e396c40787db13e64b641ea8e1a8167020c04380891c86262c05980bd01760c443ba83271432248c7234e1d8f62203a441cf7713d22764510898b0ada1fec0428089295227743bc8a131106239c4aa94ab13ee38ac4e98e1d295e285c2b49255095e12ec3058a0e9c57021404181fb026204845078e250b6e1a62712c5670aca17a425786109c3b0214041904f2506036c2e185bf06120c2c01682670ad2077432f8e1d1c5638943d8926ea507159c2b2802d09764a0c18654b38b861fec40588110f6210bc32f54b186d22042939c6f710313dde4f489d90ff652c49398a211eee262c2b687fb010a022499680af015a01344ee87791426239c4aa94ab13ee497c50b864d24aa17743088a0ea4bf07743304f77931602cc05e80bb0112020c04383110eea0cd41978a191eee248e92f898906f2248c462857b0af224bc26385d2a96327a44ec87fb24e628844c5856d010a021ca5480af015a007c01085690aca036c18494af13ba1de44fb8a130726239c21354af8ffa1fec0ee94ad8cbe1ee421c54a99442262c04480830eea286492f8989124615e42e594a8a95702140439262a9531fec34a49d9944227644f454a38b920da406e526f8dee1cac50d49d9931619ec4ec856d010a02244ee8779142625543258689142d284e0448083010e22dc4908981063e15ec3a9826b09821a7c35486e30e7e286a4ecc7fb010a022404187751432497c4c4892312ae15ec32584c10996285c95e8a0e924b528c33d8085011224943258955124249ba492c76d0ee2528c4f48083010e49bc49288b90d12284ca5089d8a4df1fec4f4898b0106022493754a78ff61a72a52c7b30865528e3fd8696a94309d418f526f8af2282e2e5869c9317262c3b98a0a9317262c50c4a138d12284a4c5c083010e5284505876f1442277492f827524de262aa50c7771415527e1cf83f2a93b04b49a753738ff64dcc305549b89824b02a4cc7410fa9525e235880ca92b11bc9e6549388a64f32a48c43f086504de2fc81369097212c0018011245d523e21a843b0882415aa46c7b70e4d522e357876d0dc152260c88728a90f03ac40c54858f720fdaa41c399087e10d2a40c18323ae06faa3fc0f9015d51f618990d4a487170c1b4875f0f2d20669218818a77b09449de506180a60582778c5df1c6618a48304e338c52177c311405b80b638cc77853078cde18324d0c52128a906de0db89a0931b10e41909040877b06dc6f7898d1be106de1de81b698c331949838c60a8f7397c6f292f180664bc243cc11d10f151e629b85d2a8ef031406182a710ca05d2a3ac24d06ae0a9a915c0f5245551ce023810d0366056aa38c5e90cbd51be1188162a8db1ae4017546b895a3fcaa34c4a90ade152aa33c70927a9413e12f904ea8cb0d5c1e690c4a5e303849788070a8a3069ca285211a422120a9fac44b27e9518e3b786bb0ab61d8a901c21d2405517612b82c0a8af0bf419e5437864a014405453df80960202887c6f727bd40f633c82149f4b07d4a2b4f33907e225c13e4f318cea1842772c5e10bf53b6644e82a89c7719640f24e29885240f24dec21b01de2422414d10f115e4ca227ac083011238ea152c5e1105103462f987ba80b707d40f78e2880370344032801b00b6062c0c78dd880b73cc403380651b62149476d401b80ca019c00d8db11e62034409081b51b9250dc6ec401b80360384798851b0a4a03540648ee50bb6394c2c68f988037034401a807128ba) (ReplayFast.packedGroup 6 0x593e7bb8aa6ac9b0a4c1e2496b92d6586a414c3491051592e1c8840110464dbc9d589a707621b1c3f6541187221004a0856498fb654d2b0ec9a912d224cc9ac961d0bf955063e89540ac8f10142018a90ac8b4d0c30055f1abe2231aaa0c1692a8125963e8839112c9590e26584c9188559062ef86a326dd54ce1c883ff2a65447e88f83b2ac7f178caa0563d92723b92b1dd363260958e613a9554aa835504324555587221a8c2ef87d110a625b4aaa9358ac6f535c982482d905a259ab1ac779100156161d995850c4158ce260869f0d994da69b48600aa6b0e7ca9a55c1888600a4ae0563184ea0e442f187d1233654a2b17c82312ce4d62b16c7d12c570e448cd5629814640f2b13c39107fe04b41d956258bc6588e1c887d1130d58860e0820eac3f20742d789190a955876090826b0789586e351874eac3309d418f9179076d585e50484d72b79585613a937e90d74214435468f8d1e15543305541aa821882b09d3870e990cfe035833eac2300b42f949d988f641c41b489d8ac1f09d4a9c55438a92132c772906b126e07044c095430871582e81f84390052582ab06c4b90a25582e01685f3265558262658ee52c0f535c3675347872217849a35605841e0844026815eab3b00b4ace56038f9a177c9b7560189f23f3aaffc9532bb957f63ec880c940f006c50355fb8b82159aafcc2950dc557de2db8566abeb429c48355f3a0820efaaf8d0690c9157be3d987f0aa6704b4a9947d788f21f5aaf6c5c10ac957ae2629046abd31ccc61b55ab8ef6202aa7fd4ff2b55579e13586e2abcb1ab437155b78c8e56dc32655e388d64ccaaf0c67b0c8d577e4908936abbb17847f055db803e00b427355d980960b6aaebc4d90dc957562058b9c976f1f2c3e38bb6aba71acc14286e4a8d319e43b980a328d1574633c87730042028c270927cab9f0e443e583da948f56c45238a49080a29525a0cb7716aa10145a049e580362792acec0290be65672ae6d5bd0865034e06995c2ab67142c39255b1ab5e56ccad855cb873257260aa83c0aa5717042e1952aab6f0704adb55c78f961f245a140d381a60c22ae2d5bd086956de33d95b6ab87110cade802f2b83076481f5573888656240ec84432b1255cc0ea817eab7f11e43ed9534ab7b0e941d3802eab771acc13455b98f961f245cf55b7a9fe5682ad9c40b2b6556d6235849cab670ff42048a60ab632eac1ff8a7aab5f1004206840b14ad49f693e859cab5b0d7418455ab88d6417c21b95a986d22032ab9c39f08f21f6cab983faab4f172440655a58866220c3dd55a3826a42a412155a188d6203aacfc4af0ac956763df83a50d661eeaacdd029111156661c783b0ab0319dcac055978fba0aec356873f0e4553862ee87a329c21842a96c7dd2a59565615e95938e4e1c8cac8c5c70a15563e3df877327911f5e3eb839f088654d6a9a8432ab1b022c18e558b8e821fc2ac4c39f08f210d2ac3c39f08f210caac2d085127d560e2578568aa8325044a95441997a1cd463552ab887a5104aa0479d8f3a4aaaac0c1490c2555fe09394a8a57b19a495e557d8cd217a4abdc4dd0c1555e65978c2f2a4e2f1aabbc6b90f7555d602680f7015155ce8278432a07f10e481f843494bb10042068a5caae314d429785231f6955be3db8432a0bb0e4409383ff20ba07ea7f2cfe50fd955b633485e90c164a94257956b80aa13a2ab4c12126bd559e35982850dc155961cf84750865558e077941caac3205460a555f873e10eaaadd55b273d55762ef93a189924e84aadd36d12dd55662f095578bbe328aaaac72d0fe5554e2048a44a11719e48455551899641aaaa7c2c105ad55364c8890caa97015c275554989964a8aa89c2bb2a25551e09083b6aa8b00a418454b38f4e1ea439054af8c3a383a941c7fb295e52cc941554385c64962aa0c46b29494d169a28602aa7f25f4486550baa1625ba0efc1df08fa387432f54b58722466ca5a553d87221f3c411553b8f8e2d22940c6e70dc21384940553987220ec2a9bc7dd07ed547622181dd2a3954d6827949eaa674d14a4e55318fce1b2aa97c735274154b615d83f2aa571f4c405552987220ff41d8552787220ff413a83b0aa4b013c0585523872210041d855218bbe17f29e0c4bb2781547e048857aaa3b197ca8dc7ab1001546613a8091063d545e1c883b4aa2b10f41cf84690869544e3ee949eaa23013c055550d92de25c446889392a1a0ed2a2bc40b28ad543e148833caa1b1e8c300550b9272180aa84c4bd0d7d541e3bd84531021541613583b0aa070b849158344aa0317c40f0865ea9ff1ecc50954fd88f253ee3ed880ea9f3132c82254f7873e4b8aa7ac42b0f7553ce25a85bf0ac95296a52880ea9e340ac219822f03c9253e4a79254a9df19d42bf85b70c1617ac2f4856a972744141d983911725537622394dca9db1cd45b4542b8e6a2b4a93ec56b0b6e167a504c67509be49f24fcc401179125ae4c2896b273d27d650489f507fa006a4f6ca0113da50ac4fc54eba0da109aa74c6a929752e3e5c7881516bd539e015802102bd53964c09258a9c74d0c2fd54e182420ecaa6fc815187553761c28344a9b712f42b554d9a0f646faa6bc93912dd53560e58f12a9a71f6439554938ef6524aa68c6ad0e7e1c82a67c3f5299b08b408a81e4a99726a484289330766)))) (q (q (ReplayFast.packedGroup 6 0x10cc33d836905fe192440689d70f621e9c3d787d91002472c2c585810b1e12fc10a81452b85275e4a988cb13ae2954530952714f512f621a903f2b7e10e2051c67301461ee430589eb2c2d034e05187b92c2e182a051d37301a5009e33987c3088620041cc952b00361a742c78211042a051c4f084bd0fa6028c01387ba93c3327c4eb8a870c4e2a624ebcc9f0c5632ba25ec1df2b82110c3d895a92c15006e3398443097a1f044008779097a006c33987c10886200434e858b0c161ee423580d2803712f4abc89d70ce61ee4305860d02922784aa1839f074a054c15095af1e9a09d400d84430f8219ccb1a401b873e56bc00d961693c312f4aa1957913ae19cc3dc860b13c21f04221963493c30e7c4f09616967b2e9c53b8169184127b6351939693af12f459e89d693cb4b6410749d793ca55e43ef84bd0f8219cc22188010ef2275c4f6840b140d279625e8b3d13c93a063978b88967b1f0433984431d02275cb1a49e5897a1f0433984432c6a55e4aa184bd13c2275e58f80d308f6597a00dc01b13ad278e3ef8a47081e101c59e49e193c2279420289e2abe7077433155cb86324bc2adfc02525dd562e61f8409154d55e633984bd0f82110c40087792af2034c3dc860b1413162c34e40d38ce6110c58f8433142a0bfc1b4880d0f62182c50484d701a5285650a965eaaf319cc25e87c1088620043bc954326e51fbe3d987eea6e711f423d84790ce61f0422188012cbe1a742c5937313d555ce256850e969b56c45a6555b8d461d32aaac2df26160b625a6ca4716c6100c5a65543aa5612f2aa0c731198954ae22195caa75726a43f644bdabc612f2586c5e10bbe328250ac025061112f625e8a150f720e641cf93ab102a30549418b0ca75728541cf83990f7212f49d5881517522d849418c1b2a55515e0b48edaa7572ce425e4b5f8cf64e6a586cb5f18562c345d3827528ae0e442f087cb0762233c9d5963caa571a8cb254ca38722585250ac1df194612f440a879b16c2305c6168c3b161e09d42f086a3282228545d44ca3897a077c65154b1aca60efa651c815194630ea99ec815161d328e40a879b2ae62ce42218c2d17521784651933d2c3a1fb299ec4071eee29e2651c7351805306e2f085df18352ce640a8c1693b3132c99e44bd897a4024af1839f07321ee49418cc7172252c435189d92cca2ce24eccca30bbe2762a58cc8d164a32745dd8c191922178ca9552838d124a1a5e3cb3b04ea2e424fad6371dc927ae4fa89ea965f2cbc5c18bc718be09d4b2a8391099258ea82ad2b30d39320633d869698831a8c13a83912c5d2f4e22181dd207e415401280dd0aaa1a1c82b40a388861ef43e9966108f6028c3dd44bd963e110c33984bd08d6127c219835d06120094b2f92830f4e58d24edc68b273512f63398443097a1e9c40089db0ef12e3e33d869893b71f6c3e981df197259944ed8b39987e0eaca5849db8fa6077c65c87d3163e276c5c84b1f888611f40ea843493b71f4c3ed8bd5144a32bcb3289db03822c7c33d95412c9d2c7e339844314021a3c34a49db888657ca25ec443097a31044ed9665171e327c58f84792a692c7e58f8b39187a32045e984cb29c6549a58fc6a32a86303458f8c77143e2ed25c7c4bd1882276c2218673193e2e3c3e19634a67b13246224b8f96e2550c5c74c41888619cc3bc91b8942341a499e47d78996310225ec7d713b6599425e87c31722284450a94b0aa571a8c50f54b1998e2cec657965117aa1a8cb164a1f8fa258aca934a1193b6599425e87c31722306461e8c250d4628545088baa942b110cadf4a118fa20e449b784c9180912f64ed966503be5704221960b2b5259843dd84790d3e12f4506c3ab187e2cec5ea8caf2c5a594225ec4432b82077cb0595a92cc211ec23c87bb03aa07044ed8a25172212f4347964d2b8640741e28147273619ecb3149db83be32e24eccbc72c5a55e23ebc1df2b82110c3de87d72c1656a4b3087bb08f6285450689d90146276c5088a1f2c7227c2051c1d50f7a077c25e80a30d7e007c275952a93b317843de87bb004e27645c684430f7a598423d87bb03aa077c4ec84bd01462e245b484c90e62556a013c025004e562c35f4a0d942a110c0ef87bd2c161f5c5068b23088657040ef960b2b521eec34f8c17177258c46454a0d96ea28344ec4a158886077c3de960b0fae323c50a8cb5296209d459654b1994255545e24a1583be28544ec8b80a50711ac219849f06ba56848b3869c988313246204a0188f652c421949f593ea2802051c1d50d1e110c35c95c301464e6c34594db207a015494156658bc2178c6465663993e2f545538caf0bc2550225ed131097a4a0ab26c1512c995986ad2880caae7248cab949d983aa2764b2f552ba50654ac2b5565f8d1e5976339869cab53075422187b10be6009c89884bb2506547623d95a908654a0e339868f0b2e02749cd868b01b91a3e2ec85d701b9077e221867303ba1a2421a903f03be415ca8e847b004a4a0c82a868f01b9585e3dc9616a70f19dc3064b47a70e3f8252eca5d168e101c528563bac760ec2325c74d270e192a3cec79d0d9551b635b946cac971f2cb25565b89ae1842b2bc1212cad59664978892ab5719ecad556578982184ab24c4792c91595661783fd178d594e1418293005d59465c8952717a9) (q (ReplayFast.packedGroup 6 0x1cab85c3d1213959a611486172cd15c262d893e2ae0f169430c93e2ae0b03f4032823722c95c0e1b280dcae0316ac25584feadff041c10c81d0a3f314c42b991f884cf0c2c18382670ec5460e10f9182adfb04547f44857806a215ab7dc22102e146d611491b4adf3129c28b85f9099d5bde3578764a8e319a4a3856f592662442b79c3d51f294cfe229933eade303ac03a56ef8d6a49aab76c1c120594a1e3d987b103ba4a1c221925aadd70774b74c443086943662d9824d21b15b9e07482412dcb43dc03956e38a363f026e6c67720a5062e0c581891b995b861c98822a42f373c37b8dd4902f00dc40b9216a23f0e4488f83deadbf187491756dd81560d12933c44124cd5b6e93582fd2add49ae3b8926aadb30da499593e6adaf112c84054c7888e531a7d2c03b1f494f1e1a793c688cf088c23356d183125b42642c0a7190952b622694acabe719b4af952758cee49d2a48c77729214a4e3b99292a64f1104993482581ca2092962c76f2589487e071921e965f19b4597566d887e59b29adc08926b544de0c79136a6bb02249ae50c980be432291ac21d246950d61b1838ca34f0d448d350b3869642ca4e4c0e91391166602f94348b2f16643fd8596adab0f34a3a56d3869a213c9e5c8c32795436637b90d9221d5b4610d9668a7db14b401c8072a45f06449f685210e1a266400a8005245d4c860429320ad9f012483e438187120e0406e56cd8cde1a72b57c6672d5d5b2e02a904302b55b260238080ad8f25a436756c588960a341df56c38fb21e5440656c182624412b5fc44b10015af602a84e6ad771a3434c56b9901a0da4a8e843702360792b5bc5e1025217f48399088ad6b1274b59c47308e20372b58c471101a0d8c9ca56af8d121a62b56c5bd101556d621e95b4974f20545d356ab8cde1a7434b85bb0d1a06140de807f01ba11c4b54c38309415a9e3b284f50e5558c674b8de32c6237c25d0d2b9241616525a2cb4517422d62b52c17907ed2e862008ba0968b102c2028b44ad471ec43d9811ead431ab4b4fc7dd0576564a7c5c0f501593ce635884db0dbd39f673e8c189e5b3cb47c584911e713ca624a8f2885db039417655b18dce1b8435884e6969b2d34ad889e2947f28fc5a0569da5b206d2b4dc7b70f5e0fd2b4cc6b3050a5a5e1598268ad2b21cc41856938e361eeab48c44924655a3e2f08600ad1b0d4440c568b8fba1c9aadfc4e32b7d5a262f485ed03d55a1e1d181eaad0b00bc0ec95c4ad07052434b820b10f2183273ecc050c4e30924efc9df0d293726175831a81a7034c5fec6290c662ff26d2c1a31b9239f46d25681a15204d2b3fc443151959f60a492a4acf723447bcc9b30fd93d262e58fd29e8f136c2f586109c97051402c4e45846e10d271bce371ef2392c18b8f489c6f38dc18983191c8938de71b83151e8d2cbe0ed8b2eacf30d741b18764acef0d74183567585d61082b39c22d02fd59c602b86de97332e642038a6aa37b00fc8de566f84b20c32b36c399078159ae11781eaaccf12bc01745698ad21ac425786e4a843599c74194211b5159a60828170accf599c6d9819d1d7d599e0c4818b1b95598e1b3830eacc31d24177565f8976158ab28c2332c9f04640c2564d87ee0fcc119817eac8f1ed437250eda1da377ab1ec1ff037d58e630e9320ac6f0bac18f563582fe0fc2b18c5191bd1555eb329557192158be0eb865eac5b1f74ae087baac5712b4ae4561d87ee585e08c87baac171b843db83beabab04fc01755c987360e7401755bf889a136cadf55c1874257028a9c05122a5570e11a81bcab830e8c0174f3d80c23cf2adfc1552b5147160d491c4ab534e2c1e2839b005d55e60aa83c69483291c52055438cee3f6401781410c194d9e0539366a95b051c1e353978f720fca796c48709123cb2425c06310954dce02a84e702be0e5c8985223ac8e2eea87ec11102261eea82bc771100132261d183f2990b19e49114c5784a243f2626c0dd01364ed2597c5f10cbd2c8622786af0ee20bf43b28b2103ba19b4a568809086d2c86ac786af0ee20bf43b287690b86158c25782910dc92c563df8a998ee22a562278a8d8ce62002530d0fb111129065208c18948f291c3148a470c6e29c252dd28720ae293e2f78564804f578c0134a1596f618b45b44027942a009a523cc0f0c6229ba2a9c55320212906612862b14f52856221839f2b0e11e49e68b1f06d228524efc59b0aa7491c2a99018804f006c4ef8026947f57543ef84011681280631986391519277e339844313be077c3e08801140228fc5238b150c722902523c62d0c6228f251fca3f148e315c31c8a94948f1f7c53087350c72293c5238ca314b5298640a8bfc947f18b4504c6311509280633981491412184a4f5c9eb0c5218dc52049eb964218c451f49df88860e64ae481de93af275c31986291629275e590862d162512f625e86330c52315a25ecc4d0c5a32220efc8151806308c3138c1681a72fec3168c0e8147028c319862918a5028e642862d1891009e013801b0ce6028c80489df01a62c9459586271635028e013801b2012331c051965d193e19cc22181df0f720e3c3d692831722200459782750b1e599434b8211042a19ec0e081210c9253141da41df814659744f585d70bb2327c339844303be2c7c25e868f165e070423d8a012cca) (ReplayFast.packedGroup 6 0x4cac8284eb7846e0fb4a614a6583e2038c0198a650a4a3c240388835106e223c461824701820ddc18a83191e06249477b4a65806607c40718f0b00e220d441b888f1186091c0608377062a0c6478289251df128f60f6946f0b7601540f880e3037a28f40ac80290222414475b803314ca3c2c7828315069201c4753d12906ed29960158a3d0a763a9c532850d1d753a9e01980e322e23a9a75bc0e31b5a37146dd8db91d4e49a41a48ea9112139ce33786970f825b3435585bb1b7e128a51eca3d1b8a064475c4dbf8932292a355c08f2d9a038c70a84850cde12742508445087a1aac34b81ed28de16ec02a80ff03e2038ca358e7302b2061c0de8067046a520486683c91d6e371c1658ef51b7e149478b4ef5843a3bd4acd82469deb11941ab83531df53ade0718f0f1b823c54019821d048e223441994509ce707b4a3781f101c6022c081810d14ca086c75b82471ce622347878f15219e465a75bc1ed032a064c7894e73843607c40f680e30116091c44690cf02e2186478991971e2d1aae0fa81f101c638540458485037e39cc75b8da10d5600cc10e93369d6f07b475ac66f0d2e239c3064e999cee36842928e789b8f3a6429285231b8d3a666e285271e4129966d68eb90a4a3ada525c8010b162992047c08f0ffa292c24e4a7d911e091a525d6cd011e19bc5254a6581fe176a525ce990ffa1a5c8ee84a29297186431d408f8cde4d4434b805503da038c70a84850f824e9ca379299011e07c40f6818702b2043451e959e811f023c33780e31c2a07c49a8869703da1f049d3946f2532409c40096cd0b7607d4242894b150620c441a883d111e091c10b821d043629945258f0d1d6a12843f5806701fe433478c8f010bb615b44c9831705a23bd2525ca4b037a11bc8eb4a6583e25a02525ca7d138e2994525868f266a11b452c494b811e19bc0718e1503e24d4434b81ed0f824e9ca37894aadcb12ac2d58500ad570e0c8b3494b9b8a1fa46de408f8cde038c70a81f126a21a5c0f687c1274e51bc94c9027100212142fa808f030e5a0431f894b128e2524461888d106a091c060821d150636fc24c8dbb06ee49a618a83191b7249a46db568181c612146e2803300e620d441b888f1186091c060821d1e2e12647858377062a0c6478292691df12a0e0198072811f01540f881ed01c60564014810d2b3e023c51ec1a9032a36b2047c5f514fa28f4525863f09ba023c4a495ef150620d413a80731b6d567e0718dc51d7200cc10d81912dca091a9a8d351260d502e06580d90bb529f653e809114794d460718e15037e07d40f881ed0116121433785ed0d2e239c6d08e79006606a40398835111e3a9c1239351042e05fa8aac5b72b3d3b0e00e8ec29e8b0e542114ed98802294a739cf451db259cc7394f45834e3b64b398da09dc708c40f14edf846a060a0cfc19f1db3068ca054ecf87d2128270ac66f1c2a03f434e4ecd90e6222a764c6d72bdd031e1a780c69153093c18988a89d8f0d4476c4ec59bfe37e44538dfc9d6704147594ec3805613a2757c02d00563aba759c21b031207d401d9681048d3abe1d491309d17086c8aa816e9d13062471ec1931c013856032866f2ea61a5c70a92b7089210f4912946f037138661a4837a9c2f1ba412682a89c2b19bcba981872d561a7434b85bb00ca121474582c905aa0e141c182cf1c7a176c8a9856d09ae15fc74481b32eaa037410b8247111620f470c8e151c2e3b2475983cd1d5d385e76283cd1d85385670a83cd1c2d386675a8e191d8e3b260f8803d012938f63379753030e5aac34e86970b76019424282d51c7a176c12384d70afe087410c8e8903665d5475a4e8b80ca5d542504e3d911a43e433797530d3a1a5c2dd804b00ca121416a8385059e176c8a9856d09ae15fc7f98e3d1d1206cc09e97551d1600bc12582ab054e1bbc1ab8ede9d173b24a3a8ee29d1319bc34e86970b7606e430682350f621ed408c90cd23e2564c0c29229292938f6445883d111a236c0c39757082238f420a8ecf1e8a06cc1d78e8a9c7b3b3471e81b31c863a22babce391d96390c0d98e86ad5719bcba981650d3a06e409e869700ca5d5425082c907e25aaabaac5bb2d655d4e84a869caea3240c422574f81e2090ab39c1152ce540d60239034ae9b011c0af574b83060604065801d01015d2692985012e8f004400b90a0ae8b14742e65743895e57b2aa6d54d0f015bde3b696f6ae3f1ab4b8f57418b6a1e1a984c05f00c20f7a76cd3091db15cfe223925cae7b1574925573b8cce1a2432f5739821a0602a00c23303052e6e0969400967f5ce45cd840b167d5ce6202840116a53c4e7298f3503ea07c4748946f1e255cde098935eae6b053c1e3479d8f321e72a06c0eb281a01d2b99c36d28b95cc62d185ceabdf015c15052ad852a57bc1df87fd25595cbeae4802f02760f02b96c43f07895cae14a86ad2e530efc3fe86e0ae4f1114b92c46f09395c8e0aa92d692b717042b1467f8cfe0744439895aa55b4ab43f85721888a47fab8fc73f0dc15c76222971b852a47fab8cc5610cb95c5e02b9666a0db41b432455c580ce571408a802ea90f1bdc3768fa0979f0d2ca434b8b979e30e41fe8b8aae2b03cc2e7571383fe079289cc05d22715c463888ffaae1f03cc1bc85cf125e2312b86c035020e07bc07481d12d2a))) (q (q (ReplayFast.packedGroup 6 0x18a42fe57918bc204a42fe4da98cde4a6202dc05b1b51531e3ba94c6ac271524b0986469fdf1ddc7f7578f8f661edc390545583e60c7a2bec0910af94dd62f1953ca16f1cb42939454838f16ac9ba41c38386071c85b548d8f665232bc6cdf90d8e3812bc5c4792abd5e260f88242af0f0aec39387b707e55e1621e8436a2b326948ac92f89e271f6435a8f12a5031dcc94057298f5e1eccb945783a572482c2cd43a9805a00ac1d457818ee61b7abbfc28d2959588e2f185492c4626143a65577888a4e2aa19c67509ba50cc949524b8fb255da771c02b0bde492c771865caefb1554343865caef71abc01582fd074e49ac895902b0b8607842b1548f8eea138ca47532785fa11049939779868603dc05557778d660a24949577588960a3419e5773858a06d2bb8c7f70d395dbe3df87a90f4e1ef43a282cb0e555d8e67297631b215db619288269a3312242438d18a227087c1234993a226264ab54c5210a5a5aa2bb5c5211a595da62078b5aaecf155c3b157658e561d12b54d6a91b095d8e2908d849d033a045c2576185aa333abafc0ed01d63562baec24d05555d6e40a8c1ca71b15f49c686ceaeb31e841d848c991922352babc90512895d568ad9700adf3160c07c85b70bb55bd635090a5a14a1b22b55c7bf0f7a1d12b54cd7d00ae4cdab40c5310a6e35e26afc3590696357aad1c24d2b3f0d2c154559b8b1a1392abdd15b00ed544e48288faa843161c27653ed8b1a49225ddc13116e12d0607693ec947f28fc5a08bbb07fa30629cbc13115a94de615b83f2a6ef1fdc11b8696a6a71efc3e08d7919c236049a8c04b22954cde3df87c122954c6e3de87c1193d4bd6570812d156549ce0be8029058149a63df87c119261cbc64b521580825be2562cb5702622b12063c0f3018d192e2a4864aa3770e4c8cfc2eb084d45c63b886b50ec944a621888e72b49438635a90cb8f121d92831c10f1fd140c63e0844f242912ee25d86550ad53f0e87e802e9f171f047acc3f307ee08ccb0e817e9e67111c237925c9e3311e4a894f17a49651bc32e4f158ef64de2789c7890e413c3600f91ba9e1701340584f098f125252782c2910eea1b82781c6752af53c062e485c1246d39161188e449df71f643c487228a7b14f4b7a8ee49df30d541a883491eb13bde02e80eb0692213277ac48b069a432a775c7fb0ffa0842753cea722413aee082821b2b453ade333867303c93ad60228f8a9d67013c959482d8bc21a8c26586c90a9220b2756c0550c153a8e82285df20c53a7e2f193529cf31dc417e843708661edc08d8fe90ed1369e73c8da703e63baa74cc31901ca40c2747c7730dcd3a0e33b86109cf70f347364e7983ea369a739ca2d147610145154e6f8f861eea736c357055939ae3d893969ccb1bbcba44e2da1c2437a70fc5b324e5385630c96d09b8f087407888509b8b1e5c2e4880e9b870da41874dc18b7214426dfc2bb05b136eeb59880e9b7319d430947a38f46188a6dbc6ef0dee3ab26d9c2c91d9d36c607e80dd1b5b11b4b544da99c1a39e40f88e829b4f38b40f78e1e9b4300f418c8f33104928be01b8072811f038c70a8a2f0492023a532c88f118109261248a65032a064c6ec4a65849236c40d58db2849306a40d381911db5023e0718e15011e28bc1248a6489ef018c27b89629b3f00a40ac4a65837a28e2525c0330125092633782490d3a1a5c2dd808b0f82050422488a71002292c9ca82310d1211ac0f54a3d821205c2519d0fd02b128be12480e31c2a19bc34e8697145e28ca51ac36322cd28ce250823500ce5aaa517c66f0d2e08d4086806700aa28bc224844502b21a5c11a846f298528be337869d0d2e128c1b09166914f11241084261a6560c1a124c0e31c2a19bc0df82610492068434b8897284120762e08659279d1d2e117842f243109260718e15011e022cb4882610bea1214759874b037e09244468859263619bc34b8eb5112e36b23a5c48501c6098401d808f033a151e8b8824884c319bc130869c85cb17049e7426181c638540df808b2d22023c13082e50066151c40e8219043e1d2cb398e7a903b038c70a808f01165a440df826105ca00cc2428245233e22322a3c4850a8e225c75a8e6d1cca06a410c96e68a8f086c0c896e685cb1aac44b8da91b3e0654517426181165a4475a946b01c638540df808b2d22023c04184850cde098410c8245111a222c4448873107a229c6d38033012a024c34b83110ada017410c866f0b76225c30692a51d4639acb2f81a925ea042474f8a350832151c2a1881d12c6092c1728347060e3a3a453c0e3011e38540df808b2d2228cc3558897114d28ce071866f1c2a098410c869701c6023c01985251c2a06fc44b8fc31cd9229e6d48d9f032a186451948978cde08d430685ed02fd1aae337869684c351ac74c408f83da07c40fa96cd011e0984a3586ab1d6a39e42928e768e97087c10d8e6e8d5709840718e1503da07c40fa8eb51b4109ee32081e484c31aac23587c10cde5b3404780e31c2a07b40f886ab0d2e16ec6df860700aa114c24284c128de39cc2228447147a019c90d810d02b2061c5328dc51b7637049348dc70a463adc75c8db904c2599c6e1874b04f636da3a5c6db2bdd09ee1a48377117e225c01e88a7049e22a413d827d0e9640b49bb86c884c3098480e82d69d73) (ReplayFast.packedGroup 6 0x5f1e6fb80fb1b3a064410d808700ba03fc70580df0a4248bc30e8a2f1c1e20bc4198963303e0d54be38e02b09300b40678512b08f168c2d298459c124ae47035843810e064410d8351204a1ca42d385a91c065f1c7075841830e0644c1fc17d1be560f630e90d0b077149c7085839835237da803c5a7200d60de0d49122a15f42bc70058358e8e0c3ac19c3d11c01005e00a801702e2219415458319216243438690a302e2004c154582f80ca03ec06e582d87920fa46f98e89217d60ae1e4841908f2380c2448460b0535bf432c92330886426ab73c0850176000c6fa845d2dce609e20c982583da078ac11c21d069a258ac10c06d037d456e293850122b6448ac0fc08706a64392c0dce7d037d45461a583511bfe45446fe4e7d99d2606c7058e7d1c060f941f6981d1c0e16cc0ba836f1c25607625c8ff2b03716942d18e072207461c7044e7d9cfa03f40df4e7d837e37dc0bc817b00ce061c1e480c30b42383470084891b62381c2d585b10b6638247078e1301ba0db41b483631bf637f46ff82512166440c0f68fe91be936c66d88ff328d6370430780d3293239f2c0cc4b51fe54b9689892e4b02f06b47065815890e38024c7d7cf01e20b546ff898f1256604ebdc8e0cb0230fa46fd580f846a05fa4c7d0e32e02600c4c782d31bf1263e25590f9059a263c7008dfb1c265b54c06c8091c05601e1a59806afb30d2c2d2806301e617242e18e0f1c1202246fb821f21ca438cbe797d8b017124412357e7af9e37fc079803700ea20bc48297d51c2617242e18e0f1c125f66bfe9700a95f0c4c6fe53f9806e39fa868c1851be5066e80a94ae82eb16c4bf38e0e82e74fe46fd819b21a205cc1a380b7018203141a4834d069e05d46fe8e031c261c3412f8835224236749f18e0b0a3a5c042828e090dd21d7c160847928854346485870d2f7637da0b9d3f91bf6066c8688d9d01d61494890882f10be05cc0ba8015018613fa868c19b2fb2169428e80f309fe00448688df6afb3066c70593e3018616cc2d881751c26383c433836d2fce23d47019477890e11929f1d3e31c0a012c1668e110a465c0427f8e09094a516a9fcc19b06960f449fc824d1f52384ca3b88a1114a42ec386890f105e05cc0ba8015000a02d4113822909fe01c47018e0f2f9e36741b797d8a7f30d3c2d986f707a20ab445088a50e1a243c9fc8172b0130b546ff5807859a37eac02c6191c19600ebfe8e0eb00303b403a57d181e6174a4c7d7d1131d54fe18983788e6f1bac702978d0a324b6ca9f8736afff1bac3a493252ffb185470644bb8b8212eabfdc2cf1bf15fde16a8724939b021c4e657e992c64284417800728a125e61698e112fd20b4c70886f70b66383470087eb0e7625e448290bb2fed5fe637b85b321c643e4bfbc5012feb005c88757f391763844bf797f185a63672bf7c0f306b25fb62908e1eafd738148aac57f22a95fa62918e0cafcf1694becd7051c151dfe37690df114a23dc3bf87470e923824bec90388eff1bb41a5877eafcb1bb41a597e1010e02140078dfd1bea46dc154842f06ce0c44452830b11ee5f8e3a38780afc30d2c03090a1109e507484b824b04a226446fc83111bfa1e0449292d520a21d1c215903eafbf08ac1118e0f0cb237d2becd7d92fbb37d4bedc2191bed5f6632c8e0f2faf087c6fb57d38112168c42351459be64c048a2498fafa6367245dc8bb278e0d3c37585a52fae263c3c257d78dd6147c4bd88150e7522ee375834f0b4a22ec48a8784afab37fc1a785a501e61484be98e112faa4526486883722924b6abeac6eb13221e12be9c34f01e6148470f8dfb0b4a0b1c6fc803723eb47d403a57d1859a0b4c6fd8df921b25f3e28e8e0caf9b12446fb44f7810a08cc0338e012f9236747068df70a3a148c10c8e0b1c2203f416985bb05aa4bbc6fc82cd1bfe37f41898dfb069603bc85e90df09ee22eabe5cd9d2f93149470657c79012384a45ec251117a5f168878e06917b09441ac82d31bf20c4c15486e9257238243a482ef21d222f46fb90bd1c015f0e37b84a70b66141a948d29120595f06214844f20a15efe2d480ed23ea448abd2c3e91faa3c4ca2147078662454a380c7070e015026227809b04294d96306927502c53afe75f8de30a423efa75fc5150a3637b25a9c3bf2102014c0ad4a4d949a2d4c206840918192d4e5a9840f16e13af66d393649b97517417041998332372c79a81971d7d0666a048199035a3af287ac0e921e95cc622097a4ac5f3064566813116c5584e336962e9517178cb094a6d8cf21652526ca8b149a102c5364ea5ae623a942b98e0aae6315d42b78e08a7b303b49ec9730af7b06440ba57bb843618640ba57b98b4a14742e957b7a24242ac9f057b580ae13b2bd9c04d02c1508602887bf0f825082bd8c05502c150862579420ae6315bcb9857af81da14dc2e9913300e5173e88485ce9997058466557ad80a24cdabd5c3550f055ea648485992f4f005427f57a5a05608bc21957a3846219440f3527f8bc249fc32357a18236078a6d7c0fd2d9136963638c4a9b4713e42f1861e8347072c837419faca60f0a0c6c1a31b4a067c6d1818d1b5d5e7e01b912caf3b148428a8de4af3714ac7e5464f8b0a193c1725799850a522abcbc549012239829abc6a926ad50463e59410af2b0aec16f57938bbe)) (q (ReplayFast.packedGroup 6 0x70e8978e00833761d442f81c3042e08cc117945f1be64ba470388ed02e2384c0cd8e28a25f5f3410b912f1182223c1238df6a25f0dc40e198832796381ca2e8df905c21c447ea8dfd069244baa2ec2571c52292470953cbb106367427d883300ba61d442f81c3042e035ca2f8e03069a0ddcc4282c728ba384437493cb1c1e16c4872801122b56216188834d1b3a0dc4c3a89152052070c10b80d71bf20b844e18313079e37f46f9825f1faa0c2411a86e90e161d1c70797411c25620ec3a885f0386035c1628df71bf2292470994771bfa097c7ef8e0700c6517c70190d506220c243af8e09011216acc11545f842e08cc11782371be64ba4a2f8e0eb0eb085c417888909f636741648df71c0237fc24880ef048d51de1a48313217929261a7837a89f713ec70882cb058e37fc6fc8a2d81d6448227dc4fb1bfe0b0c6fc8e01006e2716a288df689f703acc35912283870aec0e18d9d09f60b0c1638dff1c2203ac4e2882f2472448c70285390a4e292470549c5838613ec6ce82c31bfe38041e482172052217c4e28e03069a51da27dc1c31b3a0aec1e48df9006e28b46ff82cb1c2261d4417885f138a13eac3ac07100ee03b429985271c1642667028a499ffa381a27dce03038637e45168dff059638447008d9d006e0f246fb848928a220d446e84fa945b070c6ce80370792085c0758071105e40a442f89c51c06270c70049c5846608bc6fb98751be5270e0758487069a3a9c22e8311062627120e1c3c9059a0b240e18df30372270a4e2cdfd083213d24e1ce111c0237dc6ff849111be37d411782310942383cc348a7091bf37dc24890bf10ce237c27dc4151c19070e162929705760f247008df7059237fc24880ef1bf2085c06c8ce9046608b476783e707de05ec7018df50416270c5248a71145a58344e28a75069a381c27e84fb213248d41368273038562061638df8b0ff00dc6fc587d8462203a9e5c235046e37cc9e58df6b0f738346fb81ab1c0161c64ae890ab07360e470657bd8c3a1412476c8ed045e08dc6fb8df51c1e5ef4042819127863672476c2171c060d6cc3882c91bee37fc700848b01de0f3c476837ab0f320bc42f91971c0161c66ce987130ef065c7005871b0e237dac35c53b1c195ef611782371bea383c04297bd278716d41648dff1c020d3c07784912786230c1bd57bd846e383c2da822f1bea3674074986b26414f2e701985b1b3a03a410b93cb1bf200dc89680711bea20bc118885f1c1e61a4bde587587f237d2c39cd9d1c06122c1a680e930da37e401b8ea706220c4c6fe825f1fbe3f541848e070dd21d7c73f8e08b0e33674c358e0330b6380c074821721b623d4232986f891238029e5d86d079236740748e03042e0b0c6ff8e012796436ac36c1651c060b0c6ff84a11c0206d424583cf14ad61ae6ce80b706b60d3c7018dff046608bc11b8df71be64ba47078191058637e401b8071105e217c4ccd86913314c8699098698c2e38323bfc06b01ba4bbc1b583611bfa37ec6ff808704a2463c075877f27d15f9e1ac85a10f0955ee37585272af614120cdc25f1bfa095c6fc80252fce1c74c09819b1c0d5f9e01693d5300a381abd2c3551c260d246ff98132f8d53d629380c5016e0d1c03484ab29ea1ba47ea82c128ba37f40148df9069200dc6ff8075105e241427f96511be61874be390151c1d59461198184a9eb02dca7a97e71bfd53d629384ab018a1404487883909e202dc3968ce90692448c6fe8fd50e361c5470081971be65e94b2894f4b0c702dc1a380ff229a26742de85b71c0e384c70486eb05923674bf3c2c327f237e2889c2c31bf139262d280370a72600441c892f01da174a22fc0ed034e444a0b9c5cb059a0b2c163870b1b3a38046ff8df9006e618c7038521300220bc41b90fb2052230cbf38d9d1c9237fc1b687970e8e4b746fe8fd5079205cc6f983e91c06121c1a6845f06ee106418884f482e737fc0b98e0cb0c700dc38585cb0b8e3fecc318e050e8e14b4c00882f21f623e496e8dfd2486382475285a330cf12a42a65865859637fac31c36d0b8e1e5a39bce05094e1cdac30c2c9059a37fc45d8e10b0bf37fc16a8e1088c307ec43e88e124c61182c2ec3cf049a0d5c15388a121f21c34872800d02dd05ce30c8172b0b70f3c70058598a5e1fac39c58578a66615628984ad1c09463e37786ed1c0e463c709553f883a074aa03c22700be0f54a0390e521e643e400982aea80f00340079406a05f03cc1a3836b06ce37ec6fe97f31bf2437c817953ea78b0d1c1af83611bf6380c12883d5055e21949e2585384360874c24cdf307d2380ac09c71d1c0e037c06780cb019a61246ce80fd305e382c6ff834906260de4462892f3025612638e8e070e16384406f80370a4e01d441788373092230c6ff984d869254fac24c0ff1c1661242d285a91c0e1c7470958499bee03fc70580df019600dc374808719d2612470383e1309a0d4c1aa8e031c261c5438d984f1be61874c28c8091c1d613e1f481852c2f045cb0b584d80ba40944b18df3043208746fa8e0307d24b62c24c0ff1c1600dc3888e11283f14e4c008839125e507c7065847849e0d441545843a15601d2be3c0ff1c16611c06f80fb1b3a03fc7058df7308637ec04380cf019a33a4be38e0730920b0481283531c06612e1f183eb2c19) (ReplayFast.packedGroup 6 0x2ec06e8e071bee45348ee83631bf6380c6db8725070661bc5ff4e3db0120b4c6fc80fd0b76280c7038df701de0b346fd8e01092238f470988091c060874b6a8a7d94fa228271ecdf70922093407780650176443c45090f9111e22fca3b8dfd25de380c10e82468b33166427f4a039bee019405d85c5238200ac0108e3d1c220b546ff8a031fee38040dc8e0d092236c40c24a0385aa37fcc038df701de12d47048089095a381425b802b017633a470585971d4a168c70685290b9a280c4948927122e258cc11903b0436086470186411be637d48e5818529ee59aa71ed1c1096a12b47028e3d0b2e3a94705852b188538f68e084b7005617146fb8065017633a47068e3d1be6472c0c28e011b624b8c24483e51c0538f68e080fd004202040b281b8882b02ec1a3834f305e37fa0cdd0a3277902ee0cd8dfb082a382c8978df70176383c11a8237046237cc70192e907aa61ec74548f19c7a37da05dd4751b3a3fe420a8e0b225e23c4703819b1bf6085c06c80cb0b4e45b40c3930b010237e4010804b0a263814374852b01765074c2f516d882a382c6fb85a7225e066c6fd8061042e45b46f98233045a380c6fa8357010a2134447986f048d45b620a8e0b0b4e23c470380d9264208bc701978d22d94c86700819b1bf651d46ce9321069637fc1678df9049a37d44788e0701b20f448e7886721460aacbc6c6e90a214c866fa84151c16169c8979320a8eb3fe420a8e0b28bf14dc7064ff99c1a066c6fd84151c163fe42d38e0f046e380c11a8df307aa37dc11892e9225e0654745d86f1d153fe620a8e0b042e37dc7fc8e03046608bc11b8df325d2383c71e8e0d0c2e05c4434938f925e26e27fcc4151c1644bc7fc80bb1bee066c6fd8061042e0d5c426888f30de61ec123516d833637ec20a8e0b225e02ec10b835722d902ee20a8e0b225e066c6fd8085017637d4116822f046237cc7018e0f30d2501a897c0f11bed3fe637488f11c0e03642884f3d8a2a4762478c4151c1616944788df3045a37d40428217033637ec0308df701e208cc7018357109a257411a8e0f1c1a18549c748f19c1a37dc20a8e0b01e223c44348999925e5ee2478c195033637ecbdd945f225d105620a8f3d1bfe26646ce819b1bf638044788df30466380cb6a97fa91e326646ce8e01082a3cf46ff88f11c22066c6fd80cb02ca0f440dc82cf1bf209341558ff90042020220acdf7033637ec10b88a10e1a23cc20a8df31c023a248e783d11bea08bc701835727971224232441591e238440cd8dfb01b208cc7018e0d082a1ba437785111c0d105645088dd114a23c470889991b3a37dc0cd8dfb279642540c38e01079a122420a53cb9332367479e8dff059e25844788e111c0a5e34c2c8e00a40312447004ff98dd21bbc7fc8e069e7b066c4cc8d9d11e23cf41b882d89e7b37dc077819b1bf60d2c10b80cb261638040c3849106f6230653e88c091e326646ce8df7033637ec16a8dff069603bc4cc8d9d05a637e46fb819b1bf623c47448df3046608b411a93cb1c0637d470790f9010a5bec98e48f1833637ec4788e0f2df64804042800d1bea08b41178df31c063cf41ea947491e323c411a8df291e308c46fa82371c06066c6fd83d511e251d64329474adf716c4c3a8e06a8eb380c0cd8dfb1332367416994751bf148064cc8d9d05a637e40cd8dfb00c2085c426884f0e1a428c9e592011be54f2e0cd8dfb0466380c70083cd1f5148064cc8d9d05a637e40cd8dfb00c2085c79e92e9045e380cc2e8e009e7b066c6fd8217306605ba4ccc19b1bf648047018233045e5bec6f98df513321c348e78e009333266470892011c0608dc70796fb045e37dc0748f3d1c0e61d46fa8085033637ec0308217106a44846fc93cb109961d62da85ad1c2661d470453cb833637ec1a593ca9e7b4804701822f1bea02146fb80e9046e383c1198df325d25bec4cc8e11033637ec10b85b10c3a518479e870d1bfe20d498fd121310548064cc8e11033637ec10b8357240237cc11682351bea383c6fb808501d260e4c37931f1112091a98fc19b1bf6018410b931f12c638242da85b11c26381cc3ac4b528cd4806c1c819b1bf60f541ab89991c2237dc07493f7240261d2c41c2d11bf161d66fc93cb85a237fa4ccc999215b03a46fb49999332066c6fd82172796381c37785272e920d5c70196fb28be42b489153cbb0724f2ab7dc23326014f2e8c38e0901122664706819b1bf64f2c707853b224620bc419885f263a380c119822f1be637d430b92e92df55f36995830e9333036406580b92796383c2d68e09133214cc70291458afe176a4ccd1451c2602e49e58e0f0b62381c4cc882f291360e489153cb833637ec10b8235046e37cca2e8e02a28b02e4062819b1bf6085c2da8e0f046a08dc8a28e02a25f0f547014999a17621c442f80c5033637ec89786e921be0aa41568dfd0496004c9e58df307aa380c11b8df71332383a9e5c21701b2035c11682351bea383c2d68e09096a1d7c8f1c30f0ad610648f1512f8172066c6fd82172796380c8978e0f046a37cca2ed4891bed4f2e11b8e0f225f16b495c8e088337066c6fb44fb8a66149c7028e070e3a3ff20cdc19b1c02070e0d58e0c8337085c0e18dff059236740cd8e0109f6380c41a888f1bee03a424482468387070c476c0ef1bed))))) (q (q (q (ReplayFast.packedGroup 6 0x10547038389018a02dc1a380290ef60d6c1a78e031bfe2d3470484ab1c520fa46f98e0105920b2c6ce8e11032e1bac8ad4e299c0e0b0416186e921620b2c6fc8d9d27f238425a6c34f1bfe10543808389068e00a45a682c105963c4a5a6c70106aa37f43b0834f1bfe0d6c7018389016e33a41e483a307d20fac3dd8df31c0204746fa82c3059237e46ce8037032e44b220ac3892d26384c1ad8e03068e008c05d8e291c1216fc06e8701071200a46748355069e10546fe8dff0ec2456416087110e3e0e1c1c58e01060e59b43f9984f036a2d328acce291c1216fc1c48ce907460fac15d960c9c530e2406080b7020638a41e496d91c060fa48ac8df31c025a4c7098355069e37f46ff930f1bf20b246ce8197226b00dc89a816ead2700acb4956d9871200ac1ad96d8a2b3106471483c90712030408183e91be645646ce8df71d1205bc43088732dbe171c2e28e131c1e0d5497c8dfd085e37d2b6fc38900561054709871d0a25456601591591fe6382a8acc0c11c520e241f48df30792040c700819702de1c3441a966d0a8200ac8ac96d99c265a4e38e93d4a2b31c041c4801d00521dec1aa834f131637f46ff82fd30060a84c3f4e298a821c041c48347005600740118029017633a41608e290d6a48dc388871f1c26262c3b5876f0ee238441a783071bfe56f44ce82c305921eec7058df91b3a3f6429c803727b213b4702470187120d1c081802301761c04709835b06aa0d3c7018dfd1bfe510c827842f08320c846fa8df905960e1c1648e1101ba3674c3180371c1614e472498011c0e20bc2e285bf10e2383c97c8e08a047408c0bb470187120d1c08180290e0216f42e385c90b86382c7038e0f1c12456416083c92f9e5a4c6f9861d236a408e8119700ad2700a41c4834722b20b04674811502320fbc1f48e032db261728acc7930e030e241a38023005202ec06e8701061e37f41a48dff0f2e604c8894701868e008c1c4802b003a33a4ade87010f2e1c5638a96928e0300ac011801d2b7a10641c48347020600a408c85f1023a37cc2b58df51c121c04374871d1c0e4f6c8ac9850a7b74f94827843a8e030b0423c93e72abd0e2605b8347020600ac00e8023017637ec1ac835706960d447098e031bfe37f48a88e0b304a60bc6fb8d9d07121064ade842f085237d4b6f898d1bf220243cb80371c1e201438081190be237cc2b581911c124484b4a92f88e031ba406280b719d21eec38987011c0e38442908e7f27b638242b693aeadbf37ec1ab8e0306b2384cc288dfb06a237f41ac8e130ebe38243a383571c060e242178df508320314081802b0c864be443d891b0aa212acac88e06871337ec1a58dff01760d1cc12982f1b3a0d5c70180231bee03748a88e0b06a237f41ac8e13018a02dc015802919d20c3c828838909060e8c40498110f12383c08c93d51be65b7c70358259bf60d6470985c31c12172470783511bfa0d5c70180c501820d1c08180290f1e0c3c20c842f1bea190c97c887b12be1a028a8c3591c2602ec2de9150b02320143ae87baafcf490c6fe531f8dda0d6415488a511ee5f9a157c77b049600b401480bb0dd21ae4c0883c90fba0af43918dfb02fe0b541ac82af030e367485d882f1fe6382c897931eb02300a405d8184a1a300a405d90d10dd2604415a8dfab023445c897824b01760d64c088087011237f4704835d04b216fc6fc982f1b3a37dc1548191217620bc890581186b216a4897824b2141445e10d8df6a1b7017c03098111be526562d485b31c1613ee4ce8e0684c737dc06f8dff00da0404700819104360f2405d849121b623d4c15826302de1c3441a9123224213ec230cdf9058e3842131c1910436040c00292e9304a445a03cc36d006e3804897806d01760b2c708853908c201d48a6882f070e0e2c814890510be37dc0d380791be6086cc2c8015132a5f1c6fe84f530563f5203cce011bee069c1318e03043a122403c8e0cb0bb0d4c6fe426386da02ec67483e9100a613c1318715058161666fb8e010176059410d919702de06d470183c9090659b43f98b4ca407089c419805f225e607c6fe882f120a003400a80050212258c1ab834d1bf637fc1648d9d132a3f5470083c9082237da230c5c71c92381a208c83511ba20bc814822703221224901846108212656374871d132a381ac01d12f00e614e4bfdc2cb1c215eee01b9112af1b16a41ad90e4acc337f4701882f217647ae8f58e00a9ef171c05d947786c660baa3acdfb049a381c88788a521f2243ca3a9803030e29f44ccce0b1c1a44bc6fd8e07049a443c4cc88a4a8eb16cc1ac86f7030e01842838505002251d47078a7d2f9e382aa3acdf7043e43940778dff1c1a0b542918e10a83b0d8c87f532181d206a4039516d914a42ec487882f0a02002403b50b185aa0b243924ff9890a44bc6fb8e01043e42c422f4ff786aa5982745ce8b1d4b0b2c6fd4e8b85aa367489780bb0dee384c2e483631012380c06e8e3d86ae019c6dbcdf3044e42ba53eca7d1c192c5e0438313212d29f607e85bb1406381c6fb8065017638f4708852301ba36dc6ff80ef162e20241b683691c0637ec6fe821d09161bbc53e90de962f38447038e130dd637fc03280fd017603747459703058a0ae46fe833b1bf20c4c58b4e8b9c0e384c6fd897905b136de03285bb01fa) (q (ReplayFast.packedGroup 6 0x1a1612885a1022a37d41c4910f0dee22944e6890f044a1a1470784ab0b8238223aec64507ae37f42d080cf07a6380c1f78dfb022a37d41c485b9230a16ec7038e131c1e1bdc11289cc8c8b0fbc08a8119225e1c5c70585bb0b6e199432290ad1b3919166fa912f1c1616dc70485bb1c1e190c2dc8e131bee082c0778dff2fee37dc0778dff1bf644bc70585b91c0e1bdc574823d059e2a6ca3a8df887af04546fa97db0b420fbc6fd8061022a37d40428389109a213c87288512182428c871891b07ae384c32285bf0b6e381c70586f72fea1a162d097cf0a01191608a8df5010a0e242d083ef1bf6018442690c110a2246c1eb8e1321ca438c42790a307a6380c08180291c12119c187841925f2383c2e28e070dee12ac27b850088cf382470985a1010a0e2403088511236213c4c887471316118c3218e0f0b8a381c37b878088c71684015801d0aa2153c254856d09d238121ebc5a1020600a42e385c90b86381c7078e090c864be425588de87a70fbc6fd8061022a37d404281170712040c014845304461a1438b8b4d21820f4c2d085c70b92170c4288e071c1e382448d864325f212ac20e88130aa10f4e5a690c10d0a1c5c08a8df508a60fbc6fd8119022e00a467483d30dd21c4c703841507ae37f220ac2230712040c0158251083a273486f81d30b5622743208e0921d215ac3a382f087af1e2420a43d3969a43043428717022a37d4111845307de37ec08c8117020600ac0148e29224e0f4c70490bd082a40646fe86412a7d0f4e0158685224e1c5c08a8df50712088c1f78dfb00c2045c08c8e29169a23cc8608453020600a4674875d082a37f4401841d2172119c3dd81d308c60f5c1e9869f0c8a261c440848f03f91d760308ce90e8e200c3dd875d18ad449e3428717022a37d4042838904460fbc6fd80610056045c08c8e2910a2246c5a690c108a6040c0148e0f224e382432192f9083a37f420a87472313154425590b0a24f37d485e865f8ad61594335865ea17b01843a3875f18af315c6fe4e299c52383c2d890b1a7aa381a714cce927aa381c85885ab1c112d36015811702321a1408a8df5044602141c483ef1bf6018438b884d0b4238a470788a108a600a46748b4d1c0e16ac70490b10dd2437c6fe875f082942c63cb8ecf8eb6200c3dd4b4d99d22d32714cce90b62381c5a6c71327a91c5e01180bb01be44bc06e85bd1c151a1608a8df507de37ec01180bb1c261c5c06f912f01ba382c2dc85bb0b6e381c7078e090c865ff434248138e8e10546fe4685a64661c434247179c26204c08a8df5010a0e2411183ef1bf601845a6884f132200ac7148e0f0e2e1bdc2878e068e2f0e24ba087470e2d38a61f78dfb022a37d40428223169a00ac8fe8e070dee51947004b4d8b6616bcc2248138fb2204a38bc1151bea088c22983ef1bf6045c1c480290e2d204e3748e13022a37d4111845307de37ec08c8117071200a467487bb0d6a1c5e20a8dfd139a13f6015845d8b5216cc7058ff31c0d105618793e506110fbe20a82bb082a0fa41f780230176117406f912f01ba382c2de85bb1025117638b8e0700c604546fa841507d2380c1118e01022e046467483ef0f760f240428389169a384c27e8e0b0b4a213c47a845d090e37fc16182c92f9e37e46ce80372271117611183890052462422e8dfd08321d746e144fd822a37d420a83c907d2380c70087171c0e2d347098063044605e40428389004602ec2de8df701ba122407f80fd1d9e36740d38a7514e213f427c9126969b018c11180850712008c01480bb0b66213c42688f51186257440f8e0b169a037407f8df71bfe42f4244923b0622462420c83071bf92d3670585b3044616dc2dd8e091c1e190c340481f8b6661846ce97d50a420b2c40f86eb1c211c5e20a83e9022e046467483ef0f7600ac38b93d50a26171440944158232045c0148ce90582105470384618e2e1c7c3dd441599d2046408b802905821c5470986e9022a37d41c484f108c214146ce8b4d082a089470785c10b7638247058e292fa92d362d98103005244bc0758e0b1bfe16dc2dd82cb1c12383c70884ab0c86149c28097ff120e37f4439891725f2237e2a88701883260d220acce90e2a14146ce8e130b66018c374808530721052282ce130b66018c2788085216237dc6ff8e0104321244077884f11862922230cce90232045c01482c10e2a384c01180bb01ba11846ce986101fa382a230c0230176037406f8ce90232045c01482c10e2a384c2d980630dd204546fa8085071260e4bed8415903e430c293803708c10e260148ce9068e0e245a68e1311be0b0420a8df3022e046438a4415868e008c05d8701169a384c014838911be0b043c580dd0e16384420a8e070182040c28293f91b3a61dcb49d80502e14fe607e807f1bee382c744851f1509456ec0281768a0b0d1c01180bb0e022d3470980290712237c160878b01ba1c2c70886e9082a381c06280b710d21c34487883522b2147cc028504a2b3382c07e8df71b3a0644293912291bf0e8c1e48b4d1c26105470387010712030405b810319d245646ff8349069a37f4701875d07d20fac3dd8df31c0204746fa915b1b3a0b346fb8e111d12237a8adc19702de44b43868037106a37e489182c73075456605d82c305920b2c6fc8d9d1c2201e4c318e0a969b) (ReplayFast.packedGroup 6 0x74c47685051bf621943808e0707a637cc01180bb0b42169406e8e0b01fa36749fb8df683a723b43c08e130a0a37ec1e98df304421c047038389020600ac06d836f06d2380c6fe83d5083a105443281d30b56190470487910ad51e062828dfb07a637cc11087011c0e0e2437b85b30f0a21346ff88ed0f020f544238e02909b1e143808e070a0a37ec37b83d31be60d746fe980527891e163808e070a0a37ec37b83d31be61e1440fd8330e251e161e98df30a0a37ecc1987818e02381c2d983d31be608841c480850a0a37ec37b90c48e271c0470383d31be6040c01180bb01be44bc06e8e0b0b7616dc707923f1c1114163808e0707a637cc0818023005202ec282871301be44bc4768e0b1bfe0d7c8a6941d22ce0b042db8e131c1e0f241658e091c221bac91f47138a0a1c4c1e98df30f020dac701985b10c91e0604283d31be608841c485050e261c04703810300520b041e487848e271c0470383d31be6008c01480bb0b4216cc2d885a51c26383c705836d22ce0b0406e80fd04c63672282c1c10f020dac42683d31be6088404287011c0e017c1c4881f1c261c4c28285b3058e36744b18e011bf220bc0cb9120903f207c70581c10f020dac42683d31be608843808e070206008c05d870b0b7a384406e8df722b203f44178d9d10be0644b49481f83821e041b5884d0dd20f4c6f98221010a1c04703805f0712169440f88511c26243c3858e110a3e5ef4c28484d8e020f4c47687171bfe0b2c38947818f02384442688ed30c921361e98df31c061e04708870b1c2613dc3808e070b662132432c7011c0e0f4c6f9884d810a088408183890f0b601487947819c0607043808e0707a637cc01180bb0e5a1c4c1b687170f0216842d280dd1c16456407f80fd1bee20bc6ff8d9d10be0fe40c883c930e51e061e9870103821cb4389836d0e2e37cc11080851c0e017c1c48103109a1c3427b915a8e275a8cbc787210f6a047a380c3d31be6017c3c08ce90e261c046fd88651bea08841c480850e3a384c15c871f0dd2008c05d878490ef16e4705478590161e142e288f701ba037c428486582360474230484786c20d9c6ff8dfd11da2732380c3d31be660cc3804813b0b6380a3c3c3d530191e0601585a10a151dfe70192ef1bf91d761e98df3004602ec3ae471380561c4c289475da3ba03fc701914d07aa37ea389c3d31be60e2408185a10b8a16fc2dc8e0f1c12382c1148089225e1c4c48488f11be51c4e1e98df30b8a61a4707470187a637cc1c481030d0a16842e285bf0b72383c7048e0b04520224897986921e51a16015850a8c8b191403a4681ade2191600382a689fb21949de44f787a6616c6f94463a602448a20ac87521f209441ebc3d5054d0f4e01583d71c26105485883d307ae384c1b68dfb06de380c1b48dfd08c647aa233c3cd1c01118e1e983d71c260db46fd8061022a37d41b78e0306d237f420e825106c637fc476846301b602141c481030056227487c90e910e6439417881d30b561d1c233441587a60f5c709836d1bf60da46fe825106c637fc476836f1c06036c08a8df50232045c1c48ce90dd21c4c703841511460aa21ebc3d307ae37fc1ae835f1bfa37ec27b889d09fa1ba486f44fd89ee22741e983d71bfe0d7c6fd835d1bfa0944be283d301b600ac28944f7822a37d41e983d71bfe0d84701835d1bfa10741af8dfb04a2118c06d8389020600ac874887305e2074c3a3874908cf19042b58e0887af119c70383d71bf60f4c06d802b0572144a233c3d71bf6119c6ce805d022a37d41e9836b1c0623b42318085071216cc42788c3302a23b45244467822a37d41e983d71bf60dac70183651bfa10747018df7091623b445482c51bf1117642391390dd200e4c2a43d78056117403088ed08c60f4c08a8df5010a046408b83890056213c46190a307ae380c4db8df687af23b406d80cd06ce5f946fe8e1104a222f48878d9d07ae381a231c1152fb90fbebe48e1e87af02ec674877f0a1a38421e9cdf708c6384c27e81151bea08641e984f71c12118c709802301760f5c06e80df07de37ec03080850712040c0158029109a213c8608991139a1e1c6fe874723c50f4e1e98e0707ae00ac8d143d389ee38242318e13004602ec1eb80dd01be0f4c70183ef1bf6018408a8df5010a04641c4802b0dee16cc6fb8219109e119c4c897e30cbd13de2318e13004602ec1eb80dd01be0f4c70183ef1bf6018408a8df5010a0e2408180290b5e13dc70386f71bee0864426884f08ce273486089911c1e37f497c87010f0d13de2318e13004602ec1eb80dd01be0fbc6fd8061022a37d41c4802b0a261ba4bed935c88cf0184042884f2e92428c27b4463804602ec1eb80dd01be0f4c70183ef1bf6018408a8df5010a046408b8389020600ac0148ce9100a20243dd8e0f044a118c70485ad0c86213442890c112364be420c8467061e37f44e686e90f2d119e3a386b52311118e3ad865e87af0fbc6fd864507ae37f412885a107a6380c03081151bea021408c81650712040c05d86811c0e17142df85c71c1e19947048e13044a190c3a4884f10a242842338877234a428c48d86ed213a118c708929b0e862dfc99a8cb68d031d7470583ef1bf619141eb8dfd0b42018408a8df5010a0e243428e130b92170c7078e09044a190c426895d0d01))) (q (q (ReplayFast.packedGroup 6 0x74a382c06700da23b46ff912f1c1602e405b80df0176104ca0e899d22ce1c047098e071c1e243437590a32ffa55ec0038037055237e41618dfa802f23b46ff912f1c1602ec0368413133a381c6f99805260237cc4768dff225e382c05d806d082626747038527017202d405b87051c1e459c0348dfb0dde005cc1885008e0b4c046f988ed1bfe44bc70580bb00da104c4ce8e070a4e02e438287012f7a01a43778dfa8e0b149c485890f0e1a20e4a30800500ed104e6ce88ed1bfe02e40ba80bb06c60d7c1ae8e131bf637f437690df0826381c293916d030e05fc98044139b3a23b46ff83611c06104c1578e008a0f05d405d817e882737cc98088ed1bfe0d7c6fd83611c060f541b18e130dda0d746fe90df217620bc450870d225e382c05a816f000a01dc299946b1c090abe6ce872d0a0e0b746fd83cd11da37fc8978e0b0172037c05d8067283a384c3768e7b1142229485d88dd121e2584417870106fe38340d687eb0a7601dc209873922da00c401c83ab0d82381c70282a1055e3ff2380c0bb01be44bc70588ed1bfe5074709899d01ba381c2db841509563822283c8ed1bfe44bc70580df017601a41af82c305924534a0e899d1bf236742db8e131c0e00dc7048527095610544878839302e01da282c487149113de87d850509ee37f2282c5af30ca097c1b5808902ea0dc44768505058e3f541f490db1be6258c1108df5262a10bc96a97c1061e1dc41a24505811202ec67487110e0a1c3c703806312c6613c88b8df289ef1d2427b986489fb07ac6fa44f7a5ba620220ac52725b50f4e05d80692e0637f4417891501ba0db470985af2f550e26245824683a703fca0e41779bee36740c88177301a02e4061806903371ca46fd4177817628d46fb8d9d1bfe05dc2d080bb01ba066c6fd880904c6380c2458d9d02ee064405c80c530e661b47088df90e163a9c7ea94ae83374fdcc06417786da0dbc6fd93f71c0505d6674802b0e02381c0ba8df5023604740bb85a10b6616c42d58e131c1e382432c8ecf0ad505de0bb84f71c1e066c709841509fa1c4c1e98df30712040c6fb821b0f0d066e3808e070a0a37ec37b84f71c1e05dc27e871307a637cc1c4911703a505de38985051bf61c0470383d31be60e2428381770e2e384c37b94071c060d841b38dff1bfa40bc86f8e0b114a243c99197c31c123fd4702417781b61c4c2828dfb09ee383c3808e0707a637cc08180b5225e23b47058dff0eba0d8c1ae81771c2637f443386f703351c5e38985051bf60f4c6f9838902060dbc1b48e031bfa089c1ea915c8a0f1c4c2828dfb09ee383c0ba8df507a637cc1c481030cb2382404485070e2e384c1b78e03044e450a38bc50702ea37d427b8e0f0cb2382432087130a0a37ec3808e0707a637cc1c486f7280e4c94701874906ce37f2283c0db0e2613dc70783d31be6040c05a912f11da382c6ff875d06c60d740bb8e131bfa218448b85068a0b14141b28dfd010e0e241af8dff11da0f4c6f9805f06d6380c11389631112213c47a81031bee122c3c38227048e05a4232450782ea37d43808e070c8219644d68e088a0b13dc70781751bea047408d83d31be60e24081802919d213f438985051c261c5420a82c1079243cc113980c8a0b1c4c28284f71c1e13f43808e0707a637cc2838d9d245e37da389c7011c0e0f4cc028df28a0f1c04c308e068a0b13dc70784fd0e02381c1e98df3004602ec70585bb1bee037410d80fd1b3a0644c0284f71c1e05d46fa87011c0e0f4c6f983890206242442580890a36382470286591fe913f601180bb01be44bc06e85bb1c1513de0ba8df50cf613dc28283c9005213f46fd836b058233a408e811b0e2a4e92282c4fd1bf613dc1b583d31be608a43808e070c3a05d46fa811d02360e24081802919d246d4434890f0a0a43cc0438089002237f47048507085e1ba4a2182c10ec20fac3dd45058e02381c47687170e2637fc3c28e1289ef13f46fd87011c0e008c05d8e0309ee141406f912f11da382c6ff941d06be384c38987858dd65fea282ce030e02381c08183d31be613dc8da8869121e433c27e8dfb045218740ba8df50236017c1c4802921e6607c0088dfd0a0e0d9437482c10fb60fd227ec5051bfe1c0470387851c261bdc40f87011c0e0f4c6f9810306ba0d846fe8e0307aa13f48da481f87a637cc40f87011c0e1e1470986f707a637cc114861d0712074a3c2c5051bfe0d8c20a87851bed10560ba8df5005600a404380891bfa105470447858a0a37fc1b1871707a637cc11487011c0e18741c481030f0d14161e98df304521c04703861d0712040c4768df70f0a384c28287879d122422282c029010e02246fe8e090a0a1d7c6e1478591da0f4c6f982290e02381c30e83890f031bdc0e9450582ea37d43808e0707a637cc0818419085e380c1ea91b5115a48ea20ac5c30ebe0c3c0f0856a83a7494cba3850682eb05d43c08e130a0a37ec1e98df3044202143808e070712040c01180bb06c61c5c0e980dd305e03fc6ce8df71c1606442d2963921921e1c70741d38f02384c1e98df3044202143808e0700be0e242d085c30b9216f44288e091c1e382c48784ab0c3a5f3c27f417587a637cc2828dfb306637fc0e985051bf61c0470383d31be61054701878502ea36744cb8df68f0b37fc4768864882b) (ReplayFast.packedGroup 6 0x1404485890d12ba428c15583c9307a1a0a1bdc1ab1c2202ec05e8dff038660bc2d082c91bf637dc032837b1c26074ca7b85c91c16381c707851f0dde087cba4437b8356384405d80bd1bfe070cc1785a1059237ec03082cf1bf237dc37693e121f20dec872821f1c1e16ec2e2899886f738446fd86ed0ef6022450d8e090b7e1c920e1c0bd1bfe0b246fd8e01035638446fb834706c60d841ae8e131c0637f4376821d139a16a42da81c31c1502f60d58e111bee019405d88ed017a382c07e837b0b7203741a3837d1c26105c1628dfb1c020184376849110ca280c5248e0f117e230c2da90f924a2213a20bc37d1c26019405e8e0b01fa02ec1bd85b901ba0d1c47683711bee37e420b8dfb2e060dac15c8e01094237f419d849110ca021c18990ef13aa425c3be8b0a882f06ac708834711da37dc376824d055246dc87c8313117e37f44db83671c050df60d58065017a382c07e80bb06f616e406e837106da0b646fb8065017a382c07e80bb06f616e406e836f1c060874245836d1bf60da46fe8251068e05d49858e01030e0f348f482a7216637d445081ed11e6069e0d381e286f702f470580fd11da37dc03281750176381c1be837b1c2616f406e836d06d20dbc6fd8dfd1c06021c12890df091608749f488a10b5616c44478e091c1e09140f68fe91bea47a4700437b9c0e02f470581ab1c2237dc1a784170e6e42540c38a7d1c1e380410f837b14ca228a20bc2c512f237ea1bec0fd0356384403280bb0dde1bac6fd8e1306da43fa05ecdf7017a37ec7008491082e37cc10d8e8906fa1664703437d91da37dc123888d1122433c4618e19136e0df45248dfd1c060c44709825f1fbe4b54c168df48b3337dc20b8df31d12086c700849111da06ac708851f0b4a091c283d6592fa1105e2838df7017a37ec7008491058a37e40d58e1111da061c70685350fd6166470397b9125624b446d897b1186105c39e827506f916662e5884c817b06ac708817501760d2c05e8df306f623144978e0d0a6a5f440c28e7d02fd0dee4768df724020dea05ec34b11da06ac7088df7043602f470385a50a3e399205ece0d017a37dc10d834b00c206ac70888ed0a6a401c5018e0e817b0d2c0d58e11011202f40078e09096a16fc70685352fa224ac87c91a3055106ae6fb81ab1be6086c16a82cd05a637fc6fd8df91c023a24c0383d11f52228444788a28023169410d81950a3a18642cc80112f5116660ca851d0b31228e476980a90cb37dc10f81c39c1e070c53e48518b8651da0d5cdf702ea02ec0bf8e0110a221947038e0b131e38240d58df70176087c10c8e0f305237d2432c8511c0e05d405d81851cfa38340c3872d1bee0b4c0d68df91c2629f4707821f0c2a0b546ff88ed0922091ca3a888d21c64f8a428c175017606147068df700ca280c707821f0356382c2dc8db1092260220d5d8090b9606ac703884d94061a6a0d5c1ab1c01212e0c3817e835737dc248898f1c1205d40d58e0500ca012cb33824b300e02ec42590f9030a0f2416682a71bf5212e897888d0386091a0d5c5151bee263c70485a500c6601c8978e0d1c0206ac24882cd048e37ec44688892ff2258cba48e13010e1ba4bf34599843618642cc46459c0e37ec3228df9049a5f64709910f21f222fc6fb9201278d19161a58063225e16840ba80bb2fe6384c2e185c91c12383c04484ab2f9e5f5cba4884f12c6439437790a3105e438c70884ff307a0f2432297f0908f384c2e48e0f00c644bc2d0825704be37e46fe83492fae2c5a063cdff11da171c2df8e131c12031c12b825f1bf24bfc6fe40c78b7e382404485c51c1e171c70985a111da05d4160881f0f0e36746fb8e01278612446f980c71b6627ea3c3c5390f0d207e114822b30911e1e02e8089069e16848d89139260600c4256901e8f0b122470785a7225e0b0c6fc80370596384429c91f48913171428984ad1c0a00e425a8e091c1a14dc9ec4411817601e48a641a7883248ea03ccdf700f2069c7004079858637e401b8df701fe382c03680df02ea01e47ea82cb1bfa01c470897c7107214e46f9892f137248747074079aff603fc7058df71c02614c1e482c31bf2017406f8175017614e4891882f106640a42088df307d2380c24496e72f1a01e4709441181be03fc7058539058637e4891882f10be37dc70083c9006e5f1c85f8dfd1bea104412f8e03070e4b523aec5250a62426239ccffd1c091c3e35786e48713490c7044263843a0e220d6c70f1c2216f4700873901fa36741318dfb1bfe37dc2488175017638340df875d1bfa06b484e970b079260fa3aec73901fa06fc70685bd1c0236741318dfb1bfe37dc0d38491019a1d7437487091c0e14945e78a6b2df66144250475d837e38347008d9d1bee069c6ff849120121d1416b828505221b6c1838e052b6a14c453542639bfe37dc0d38491019a23b438582c70f2e37e43a391211d8a20bc7ea90290792614c13189c330911ce67008dff0b7a02ec706873901ba3834032806700d636740dd93011c0e14944e341ad869623b40d6473991da0d1c1b7836906da380c6fe8dfb079a121c84e81ada1f242ec45f882f06ee0c4c6fc82d31b3a06b489185310a4a38147038717895a519a387c70f1c011c4e33885da8e1f3834804870f00ca019c6ce81bb26021fa44e8470f8176)) (q (ReplayFast.packedGroup 6 0x5b4c70140d58c3a408cb808005121e20e40d54025816a3674708801711da05d405d80d51c0e1c742e285bf1c26383c70482bb056a0614012878681ab1ba405a8d9d0a72005c45d8e130b92170c7078e09227a438c49589b91bed01de03b8e07002e0dc405a8d9d2faa05cc7094077802e23b405a8d9d0e220b1c2448df91c1e00dc2d3837c804b08a46f9401781aa382c6ff802500d601dc00b8e1101760b441658df91bf6042c41790bb308e4f846fe8e130b8e4332085c0b51b3a00dca2f980081ab37fc012806b00ee005c70880b51b3a02ec0d685b91c2643346fe8355059637ec12882d1055238046fc90bb006e20bc4e24025802e3844752802501aa381c05a8d9d021638248a28e050a36381c00b8e1101aa00940858e09228a381425381ad04fa384a085ce07002e00940d68e131c2212ac085827da1b2620a085c0b52f9502f6be48818804b035470380770176382c0128e09017a37f486680b51b3a44f448788390a4244bc7349122817b00947048e071c16005c7088ea500ee02d46ce8e2d227900967038e0b0b4a02d46ce8521225e035403b80bb229a37ec01280bd2d1a37f205ec077016a367405d835d219a0e3403383211be638046fc83d10179009606a80bb229a37ec703912f00ee02d46ce810b1c260d8c06e802504fa37f43af830f08d638f4701427d8b4a02d46ce8521225e5a32085c359021503567038077002e0352085c0b51b3a44bcbf640d581b6035470880b51b3a02ec16882cb1bf237ec01b810b1c264f8445290bb121e20bc0d58e0b22ce16dc7078e092ffa4c8a0d5c5213001042e05a8d9d006e05d405d81ad0b92382c707912f07c21484c1e83c9017901de00b8e11016a36740ba80bb00ee37ec1688e011bf200dc0d582af1c0e1bdc37c86f306f6384c0d694351c160c4489785210b4a3a2c13e98011c1e20bc4188905217623e444a96d52516380c1d684170b86382404484ab2e02205c30d861d307a214c3d283c91302042c84e8410882f1bdc70983630dd202ec67487970e8e1dc48d38801064637f2157c6e9055e370470542af816a367400b8e1105a237e401b86e9055e16fc70484132ae63812209c52d27b10abe05a8d9d002e38441688df9006e01dc6fd8e010dd202ec7fd8e050a5a600441790bb2daa380c1b092048357005c03b8dfb01760abc1c181ab1c160dec7039205016a367402e85a10b8a16fc2e38e0f1c12384c04483591ff10dee00b80771bf60e0c0d58e0b090a02d46ce8e1105a237e401b8e010a423a2cc008e0f106a223c22f8df6855f005c70882d11bf201dc6fd837b01b606ac1574411ac36190c2a842af9c1644bc2d080b51b3a383401b82ae86fb0abc706437b8e26382c3ff87fb016a367400b8e1105a237e401b80771bf61ba405d837b1c0e01ac7fd90cd1c0a0d0c296838d30020d84b30437b8e26382c3ff87fb016a367400b8e1105a237e401b80771bf61ba405d86f70a423a2c70998011c1e50d44178343120a433492180671c1237cc30e9700867f61046fb42af8a6e47d213ec24d006e600413e82ab913220da0d5c0bb035a384c37b84fa80ef5fec00bc0b51b3a02ec00b86e900ee37ec0348411058637e40d58e070dd6384c0e9837a835702d46ce878510ed01de00b80bb0dda1bbc7098e0706c60cfa00bc01700ce01a46f98dfb00ee06acc1989ee8357005c03b872d280a287470087eb1c1901de00b806b00d2019c396948d2a6e01da05ed75d006e610a03bc01700d202d46ce8dfb00ce37cc700819707a206ec4e04017817a384c05a8d9d0176005c6fd81ab219a03746fe841321be42ec4179489016a61ac6ce4017855602f470980b51b3a05d405d914d055e381c29384171c1616dc70484ab082a243c41c82bb058637e401b837d00ee005c280c18702f9105e897837d22250abe2d0835f02ea02ec4ce85091c160abc018901f057a4342157c0b51b3a0d7c05d899d283e382a155c0b51b3a02ec1558dfb08220d7c1618df9055e0df4703899d0f0a382a157c0b51b3a02ec00b8705030e380493983e9055e380a1bec0b51b3a00dc73f8e090b6e0dee7248e0a855702f470980b51b3a02ec1ac81ab219a03746fe841321be42ec41782ab1c0e16cc0e142ab816a3674c2b80b5291236720d5c359016a367405d80db0b4206ac0e18e07133a17142df8e0b1c1e382429c97d3263e089411582511bea380c6fe842f261e09346fc41c38a4e20620d5c0b51b3a05d405d80170e021c144868187214647340be40bd816a367405d81d306c6382c06e912f0b42171c2e185c91c0e3824707913d0112243487190a31cfe00dc6fc82c31bf64c7486f8e031bfa1e3c9878925085e10ac4c640b5835638446fb8065017602f46ff82cf059237e47008dfb038602dc05a912f1c16074c70986ed27c2228447982ab06f62672155c0bd1bfe0b3c6fc82c91bf602ec0d58e1100ca070c8978e0b03a6384c37693e1114223cc05a80b71c0237dc155982f06f70d8470183cd27950aae70380bd1bfe0b3c6fc82c91bf602ec0d58e1100ca070c8978e0b03a6384c37693e1114a243c0ba85b70b76382470789a51be651d40bf41c3817a37fc1678df9059237ec12680fb0356384403281750176070cc1785a106f603048a8835906ae382c7098e0329ee21442e4918f1c0e3824707851f0956) (ReplayFast.packedGroup 6 0x380203bc077001d01e600b8df31c06089c00780df016a51746ce4077816a367415d8078804b383429b9836802f02d46ce8175017660840bf400f816a367403b8e070216382c00785c71c2661ec70685372f7d003e03b8e07004a37ec00780171be6089c70180bb00d64bbc6fe8167105e42ecb858e00802f042c70580771c0e005c0128dfb069602d46ce8175017606141e48167105e42ec15382ad000e1ba495c8ffb1c12104c70241678216382c03b8e07016a36740b38e05017b12b4285400f8216382c05e80771c0e01ac00b80251bf60d2c05a8d9d11da02ec0b98dfd0386381401c852d02ce44e44178089001e42ec70482a70b7e4bbc2338e02838701dc70384ad00ee381c28580bd00ee381c00b80251bf623b42e385bf1c263824044850f0dd2070cbf08e0282e7042c70580bd00ee381c00b80251bf60d2c05a8d9d11da017404389cd2652439437489911066059c70284ad25724f5470487831c25059e01c852d3001042e05e80771c0e01ac00b80251bf60d2c05a8d9d11da017405d85b9021606b406e83691bfa021c0b390e5139a20cc37492390e71059e08580771c0e01ac2dc80bb01ba0dbc0b9410b80ee381c2dc806b016a367400b80251bf623b405d827d02e64bbc6fe82af0dd23ff470280390216246441990f900e2059c84e410b80ee381c2dc82af0dd2144c252810b1c12384c05d806b04fa05cc9778dfd0e9202f42a682f18ada176a157c10b1c12384c03b8e070b7202ec035827d02e64bbc6fe8749004a37ec12880bd002e0d2c0ba90df113a43a448b82f10832176c2b6854f0c82073427e427d8216382404480771c0e16e405e806b002e00946fd834b11da02ec13e89cd03861dfa13ec017004a37ec1a588ed0216382404480b51b3a02f403b8e070b721174374875d1c19070e05e8017004a37ec1a580b51b3a23b402e817501764284862800707920f5486185011be505ce0b98e02821701dc063d1871c0d02f603b8e07017a384c2d79102817b031c7078017004a37ec1a588ed016a367405e8db71c0601dc703806b2029031e00b80251bf60d2c47680b51b3a02f46db8e0300ee381c03580bb0b4e16d42d68e0b1c2638241b790d2817b05d405d80bc80ef05d405d80770186031c05ec17f3036061203bc0251bf601dc705810b002e0d2c05a8d9d11da02f20b3c3c902ea02ec0c38167307d042e37b86ef035a384a063c0771c16005c0128dfb069602d46ce88ed1be6031c374810b1c2606b429381c30b62383cc02980d07aa39b445090bb0e1a20bc9dc80052de1042e05a8d9d002e00946fd834b11da0fba063cdf3002e00946fd834b016a3674476805d018e384c37b85b30f02286c85090c512c6001c0b48fba818f01dc7058017004a37ec1a580b51b3a23b40d686ef0a4e40cc70492431bfa437c85d882f08c501de2788017004a37ec1a580b51b3a23b405d97ef0c8a14842d28e1310321ba403b8dfd06d203740338df3018e042c0448388821701744b190e52272451c41790f9000e448c0b482a6818f089c0858e0280ef00946fd80b51b3a005cbf78e1309e2191403b8e0306de031c08591fb1be5042e114985081ab19440f240c7804a37ec12880870b4a02d46ce8521002e0d2c476805d02ea02ec4b190e5228e20bc87c9123054e061c0b480c680ef00946fd8251010e169405a8d9d0a42005c1a588ed00ba05d405d807712c6439441790f922460a9c0c383d5018f05fc6f94077816a36742908017004a37ec1a588ed02ea02ec1138df300ee0a9c85d882f1096448a03bc02508ce37ea012c01706e202d46ce802506da384c0638e0b00ee5f547034077818e382c012836b1c060d946fe834701b6005c05a8d9d01aa5c4470280390a5a01da06ac025002e031c70583651bfa23b405a8d9d1c2214e408582b91bf24ae406a4173843a37da085c03700ea20dc461984c818f00941b28dfd06da384c00b88ed016a36740638e11021637e4877984d0e8e1d2445f8e091066455491c8e048217005c01280c71c22035405a8d9d06d6380c1b68e1311da0ae495c8e011c0e141429388c32291035612b8017016a367401283651bfa0db470980db00d205d4704874907a648e47028057005e12b42598e070ed6149c37582b918cd031e01283651bfa0dac701836d1c26005c0638e070e224ae406a8e08818f00941b28dfd010e0dac701836d1c260d1c00b88ed016a367402e85b3018e042c7049155095e15fc7fa87472dee13a4bef8057109e37e445792dc821700941b58e0306ca37f41b68e13002e035647683710e920b1c70084871d89031e012836b1c060d946fe8347002e02d46ce8e050072146c03bc8ed016a367416380751c0237e441b848706263aa2012c0690176009470590d31c12031c03b8e06818f00947058069017645a203bc0251c1601a405d807722ca383a03bc0b51b3a5f242d58089004a382c034801711da02d46ce80771c2206b4709834f018e44e401b9880818f02d46ce81750176207c11582291c0637cc27b817d105e061c89140778956005c47680b51b3a02ec06e85bd1c261bac8a48415118625f44878a490e7620e4700840f22450096034801711da0dc405a8d9d00ba02ec03b8e110a7203742d08025018e381c45d8e13108e17242e182c11c1e38241e4881f011203546f983e91c02)))) (q (q (ReplayFast.packedGroup 6 0x266a448c03f099e5d4404a487784ea21ae4b4908510cf5d643654865818e1c8a431d643189e131c63848578716128a429c5a5245d214610d8242909b0684ba7484b834246a2423c19d2e19207e35087cd0f49059e35781730ee61c3c9628259009e0cac0b348198fb21a2c3c9880a902f1cbca0743ef8b820fba035c06b2c55204e0f181e904621972037c5af00dd1e1e25c850a8f0b007c014815a8f070dac8f04781805200b4aed928109d51dfe0a8813f28d91df60989444817318ec4a28947120a223427f80c30172090a3aec5b10c2a13fcbab863a8e7b1f64407473ba332203a39cc23306d6120a39bc531230643dc990472983425d3c85491a88e4b041c42b471b842201341074705a4825c020e3c089038d067e337814f0c1a1ee42f585ed033d1c0622082fd2ef62c84a7846ffa1ba0a6c0d646f9821e0792364c04d01551a0609383ff035e21ac9af46518972143a12fc29b0ff61ffc12f92a9078919163b483430b864f42018c0310c8a1cd43998cba8c8b5504660461b8f4e50ba2ccc02d060e0c341b494628aa31dc417e84410685153e75b88008a131e6c3f6450588d2545408a83f48a0317acb4f44fd889657241e244fb8dc61b9c3db87fd078913de26586c889131ff4372446789be3cc2231c445078d117e1cb814b078511761718420882f113c10744158dc21ff48ff441388964a7a208c44b051a47fa1fcc59f0b360fbe257856a87c33e3c21943d3805600840ac4389871204a40968ab087132b7c0938b7486fb16dc2c1856686f72bdc0938b9086e310f424e433f873e5a1a190c7bf28250abe27c86fe855b3afc2968de8854f1ad4357874485331ddc2ed424986a227320ccc249033109f609893fb0c05097e26d84e30c1256a20e1c7c32d7d06b63ba86e48357113493b41a78c5253e20cdc1c124c505de4f281b482eb1dc417e876882e715748f8416f8532055c1e241678152033407c904b0611042e07c80a881931ddc9b340c78f6e1ebc1f940c58eea0a44b8f40bb821e5c4a05ac1f51de901de224849e80df12a497b403198c249bc63740178ede48da007c5872659003600b8df3018e204c0378dfb002e37cc05a8d9d1bee0644006800f01be03340ba80bb00620b0c6fc80372f4a01c46fe882f04be217c03b82cb07164ba4c2c4031818e0f240378dfb002e37cc05a8d9d1bee064400680c5001e037c6ff8101069e0d240188e131bfa381c0d68fd529ea1cb4374871b1c1248c49f597ea818f01bc6fd80171be602d46ce8df70322003400780df02ea02ec0638dff02020d3c1a4834d0062384c6fe8e031c0e06b412f8527224601dc417918b1be9031e0378dfb001a005c6f9800f018e37f4bd29112818f031c701806f1bf6005c6f980b51b3a37dc0c8800f01be05d405d825f00ee37d4bdd912c818f003c07f8e0b00de37ec00b8df3016a36746fb8191001a031406080df06b65eec7098071105e480ca114077885e4c5496a81eb0cda5022037c0171be602d46ce8df703220034060817506960d5c1a88dff1c0637f40378df5085e4c5498781ed139237e2037c0171be638041e8800d001e03248a88e0b069637fc05a8d9d1bee064406f91cf225a1c3401b88351bf2448c16885391c2100c6006834d1c060d246fe834f1c260d2c6fd800f019e33a438e984b1fbd003600680b500ee003c08080311c1201bc0634031802e37cc05a85af0b5a00c203bc00d0186005c6f9800f01be033405a8d9d017603fc4ca8e0b1bee384c2d380770322383c6fd88090e52380a03cc71d262501de0378e07016a36742d385a91c1e384c38e848880df005c6f980b50b4a16cc2d88e0b0063384c0bb8e0e804b0e64b96400db0f6005c6f99117001a01bc6fd8077004a37fc00b8df3001e037c05a8d9d00ba430c0188005007200dc8648e051bf20f240b94077801e05d405d8087011202146fe8e091bea097c217931525aa07ac329940880df005c6f9800f01be02d46ce8df7043642ba012c0171be6003c6fb821b01fe382c06f80b51b3a01744b1882f0049003600b8df3001e037c05a8d9d1c06089c6fb81910336005c6f980b51b3a003c0378dff1bee064470180df058637e401b902500e20034c3c406f801e037c05a8d9d00ba005c6f98e03044e059c87290f9219e258c444882f00ee033c03c8e0502de37ec1ea8729218a1a0408586e900de06ac7fd8e0682df01dc00b8df31c06089c05a8d9d00ba003c06f816712c620bc03c8e0502de00c401b8df902e7095c00780cd019202d46ce817505821ba40179667095a38241638e07206638420b7c0171be6380c11380b51b3a017400780df02ce61dc8614079816a367401c807882cf01dc70180171be602d46ce8003001a01e4417885f1c02065c8cb4079801e037c05a8d9d02ea02ec19f807080ef380c03c8dfb00ee059c7028175010e37f412f80891c12003c06497171bf200341e480171be6089c06f80b51b3a4c0489a416780ee003400183c9002e37cc113800f01be02d46ce81671bfe03fc7058df70a5a0644997807282cf01dc0428df5001a0f2400b8df3044e02d46ce8175017637dc0c8848b02de443443381ed11ea069a085c0171be6089c00780df016a367402e81750176382c07f8df71bfe0fe424592351bea609c87a4077802e37cc11380b51b3a0f2403b8dff10c6) (q (ReplayFast.packedGroup 6 0x452610f8242a28f05542268e830f720f028a2c26b2041450e26589cca2831ad43c494d2a27b048430951378c52411289ac7b90be244be1828438a25b17a47ed51278f7610c413051218fb20a9c3c493a523821caa88ec7fb1c2544662f181a2934326846f796e31f99118e0a78463088a4ce40df4e49858e5d92709c7630ed20da41304deb86ce39224d0c9a11c2637aa88bc16905460f7a889c77309ba19d4a1e510f8cee184a886c1292f25442e3e090fd0c0e29f2011c02b00464b5c8d591fea213510466351038ff2128a87fc091001943de27584e721eb1dcca1850f38a325e6a877cfc51f9e14547e84919923204c473450db9806205463750d981a630943138c188cab19542e0965ea1af245c03750d18a925542864c5a30ae217348848096a18b29e460b8c3b185a302c56581290a9249fa861d35912da26bc28450c19fb21842608c5e31821134e2fc804109a542fe3dd85f18be242fa20bc673082d42fe2f7802e88ab2f5461f845517f142f640a8c0a8ba716a42e950b9888e128a859d0612f621b92858c1750b8649aa857c0d90ac5401e3579006820301fc0804c338c7218b454b4aa1995e13e46624a519bd25a54836440994a230cc5508409170d42b63b886bd05f61d92854c44105fa45021f0c3e10875428e27a909f07e542762f8811ea13708bc21697a0a13344643f650978f824682844c46b087a10ca7e1c065008e3f0a83ec13904153ebe7d794871ed139961c48a390262294a528ce652ed22942099c03b01ca0c5408381f3026541b601a80e9033a01c2825c44b051a0f1a81ace05229e5c02819c46b00ed40be3dc85eb0bda594c0d550298996542c27b502590f251bcbd1860ca04704c42ef84cb26d138961e98e24a00f0a440d64ffb85ca3fd434a4ff985f61af4b4b4fdf8fb61a244074fcb80fe0b5a7ddc44f15ed3ed623f96c29f531e1c3954f8f9e061ed494948858396441446388cf11c22214816848f21113cf69a1907687f31ffc3fe83f8866f4a34300432da922113c196833725be4ac48f84efbacf6441244dc82521ae226a22ec789279a11748b84ef795962d840938a789deb00ac01081608f1b1e3491b4ee3839617847674ec59d8a2232767d06d1e893b260988a54957f015c36d914a955b2ab42058abe9d8f0a04147802e85db07cc17648c181de23041bb4ec5a19e28f2548d0432f6129569fd9076947728ec97a8129024e2dda51dca91147604c452a437b86f62a9a760c8e3084d3afe22a8f449d0b53b45c84ab39d0a062c7604aaf8aba5132514ca291d7e2acc2078aae9d7f28a4206840915993aa65f68ac102622d42752c80f1d1708bc39d4e899d8618425b8c2d71faa0cea59fcb3f16e230341fe8bb49cfb0d5c1a98f549cf748ac16b4e799faa0b041b696f69cdb4ebc32e46038c064d0c4624e69a6860ed2732c40b081a29ca724c7b30f5a1ee4be64e3da8562bb2716c1172ca138a640986629c3f04f40a6802e94d7086453548f58d6a23d2282c3a30a09211e10c88468e6f00e439b43d786ae0f5a008c0f10021386607897b89c27147cbce4e118ab23b8a707c4411cf138360438ef69c1703ac8914e098e7e5caa703c5a92e29009e360802680371b0400d42ed84460bb2702c5ab283527be3d489ee8c3719c430d4e038b4a3cf239cc3e90e7105be225816e9c0303fca1a4dff8cea596a6fec6672ef937ee0d990349bf31ad477d4df784ba3b226fad26926352a0e0708a82831f063cb344df38c2a5c226f4c1ef2dfd01a603497029b6f19c49db4db38cd249ea6d8c76d23d93676116909a99d31d0c9564cb781f24fb2633c66f0c253186821937298af11ecb5c4c4780ca5b3a5e7c105226d2e0e221968496ff0e8cb0e4b4d8ce65a0a5a2c8df13c1278ead789e2962f10f4a7f4b0b8802573a574c4ad096e184254dd18728d6166a540cb452caa2e0a53ec05320f929ae0719788947b088451e4a658ce21a72525c315149529262db9144946b0394a1d4203845e4bba06ac231021e080c06a4a1d89322002501c659203128060ca910a93f71ec4a4242ad855a3afc292851d0a2e3782156c2ad13f614c42948de693f73ed429b8dde855b0ab47db49ef8f5e1edc32849cd8d421cbc31489cc93cb100c22a89c893ab1ddc9e449d18892215a4e6c979208927261ca9074938f25e4a5b49c5ac9e475c30649c38ce611249659332938305240df49b7856e0aec3cb49ad8fb656241cf8479299d26963bb903093330484b1049978d5a4a4a4cac2bb07e126463398696931f18cc88e498d8eee49e24bec63128ad25ee3e092c292f3491449b49618d421cc437d495d8996177c0949384855b0ab47e5492d8eea111c1c2950e923304c4301491589ca13ac0289010921b1b2c9b188c491ef23dc5b08b91080a2d2a47bc8f71752102c5ea48f787fa100461f48f58f1248dc3b5877109e923ce3ed964c91e3157478b85f102b6015402692c491bf237c476c62d1401237e46f86310c6e311a46fca7f0c522a0246ec6750c15236e0b483de918b0e4c1da48bd8e86501245dcf231d9606446e748af9eaa10747ad48ad85ae22a61b582c0905720ac40f425184a23b1a3f7c4450fdd22960e5823f08aa42249368f448fdf1fbc1df48a38a922d1c3a648a183963d1244cc76f27911c3e3b6870e88bb114c22e4895872a) (ReplayFast.packedGroup 6 0x8a25f4d54927552f8e47196ed041d2f8603287d9103236ea5d8c66723992e3e35094b9258d2c6e13a813120ee24dc49d896d11a20ed41db87a12a6127d620393aa93630c3c6e18367101920b635a96a68d8b1dbc86546c383965e4420fd28d1e8908a68048c4f21b608a4362872d00621f6420f8c5f17d231942f086c31d0a314c5d8882d163609d44d8844915aa48bc5f081cb118a114c4638a11101d26c624e8c6500621b0c74282750bc22f8a416cbe9088e2e3a361c5e10fb21114b928c491762127458d839508a61b0c56a81cb1dc619ec40591b10ef631b4351933a8d871114b9289b11761107e018872d17ce318c62e85e1083e3a144168b1904ea314c5d784012822583c4fa86c329c5314e03287d908de4e64a4a97252f0e2654b6187892072486c11a868f249920b662e8f33175e100441689f51d922b4a20fc5e1088a5c945d7849d08a6314c56981cb1dc63d1433d88e52362107c3518c6a98a71114b9289b1175d31262228be5870a128a362c6c518dd2f8e2298be11363019423884730d1e26c25f0cad5245e072c462907b1e8926c6032847108e6114c9cd867b0d163b3c0e089b0971f257c2238c5f105a2b5424e80650fee114c23984711dc61a3c5c7495f8eee3f8a362c22921b6318c5f3895f18ba2da42f086c5175e11bc9cc867b093a111c2248b1915a609d40e581310c92531446246c58bc21f2c20089f52c961fb484c89a90d8a4a8a4fac62918b120b630d80a71059257e5f387c3088a31742f09725175e0e547f1876f0eee31ac58c86a305d6107c47284270842072c229933315a520b603293b5019603643468dba8d071ddc053834289df0aec6fc441f872a1f2c4c342658d4615242f084cb21a253e49b78937083e5392114d0091886313c11482650fb22f9c63184cb18ba31ac63785e10d46205460184ef0fca1f844fa936f04d60e3c1c9903716d113be2a484cb105a56ac277426598c6132c6378be118d108a6804826504521e2435a87d91016203411b88792cd64b9c01587bb12b61fd43b142299886313c1328745006236740e084e518c6132c77384cb18ba31a4a0b896f1272259c83485e124aa3b9432486010a86185c114818f10d2257c3414265a012099220dc0292c21099613287b90f6a1ec43d5841b0f122f7c5f188f50e5612e48904be38f6219544054bdf9e2637e480188f48837310c20d8c4e8faf1ec4b2f865523dd106e13280310e8a1f5c2ee84e518c6132c78d90db18de31a420d87c70d423ec4852846f072a2eba3ebcbe30fae2f7a132d00904ca1fdc3fd8be50fb21ad43c494470f7620343b290032f1e3ae4a6982bb059631225f2cc4304ca313c3a2803109ca318c2658f1b18ba2f9c0e5867315a50996804826520062f9462980650d6a400c3c494d305761f648d887650b821ff4406878310ae5aca629c6b50f12534c78982cb057613d4624c7d9274a203485c878297cb313c6378c6918c6218c5f0c9cd18b1099680482648deb01943fe88572d6909961328c4326f6139462e80310e8a318c62787470bc2132c7c08c491e363ef42a187d7083a107c7d888090ed63f2434f86bb06aa42948fe8fb90dea5534b7247d789962fa45f289cd17c109961328c5b0fae1ef43e9907126561e443ab83071002070c2278c4318a62b4a3ebcc4304ca31743eb8c5b8fb23a823ebc4e500621d146318c4f0bc2132c7d88f1b08372f9c6378c6908361f1cb7a42658fae09943de87d31d721dc40e194471886314e6318c4f17ce31a45b48c590f9a1a841c9902284cb1f5c1b38c4318b60c1c1328d1318a63172689d24b0fea511a629c367060e1af413284e500621d1468987630fea09844038c529a272024c088d131b1a190c6cc4c5b98861dc4a238c5d09ca313c3a2803118c6132c78d81cb17cd1f5e1b387d70fea1dc413087d90fa640144038c4318ba00c42728c539892313c2658c6298933f1c7de86431e352b0e3218c528faf0d9c2728ac3060e099c13288090f1260443de87d695870bec56187bd10025f045694ac389ca2b0c3d4876310121e243ebc0310e8a36346898d991afa190c62d87d718912b0e17d902710025f047dd8815158548fe17e956f02e948ee0589383009e1c3a91cc76f0aba20243b3474b8cd615740b9874b0cc1276662889d918c948d603285f12e3200ba3adc6670d121ed43d7865d0eb648028bfc06522fd48c633491cca45f4e5c6285205827647d2901c7892ddd4806344880aa3eb0194a5851ed80ca0a0cb2986bb217d47ae23d91e98f2220328f1d5a10f62199c955865ca39f11bc99951cd8d121a5a8dbc14f254946d63ec873d1016114c3bd84210f421d3a8d8c789274946ae26b88dc8a271f7428951a780ca0544aea4a5994b22a1c2018bb094b310142078a58a34b03fc8a651a3821a05fa8d0d61702fd466625384cea32f0a6c3ba960a944b111424e4a0785360d124fec76f0ce24a624f8c449094506ae0aa81ab0f7218324e7c637025240a2032c065140e27f451289cf27de101c4f84ed385d63b4a4e3c4c90d42271a033c16907225612032c06700ca06f28c7c7bf0eda20028c5c7b9260d462633492a0a2db1ec498351698b4a13fa8b2c6410ac5457632081d0a2b71ee430851598eea40c28a8c20f1c4e082a8a7c44f014e1ddc1a249fd93fa2054512d0091449))) (q (q (ReplayFast.packedGroup 6 0x4f6a625cc550c52312aa1dc14503693ab6756860ca85729f4308542380ae57629a6d6732699507e11b80dca83b205461b541b85761f7423793992e4a2654063868d0ff24682a09c10f03d111b623694118e6a019aa07c8151845501e3ef90daa80b4e642e49494a7f711bc9fcd399292a12849f385c906c603729fbc81516c146468c88a79081a2d828c8c40f23214fbe40a8acaa7db2dd42058c1688db11b49f5c7df00614e1e9c391048eab050c017446d8e5a4f64236881908de4e64250868d0ea94f9e1c584a090cb0e7c23c94fd07f61a34b39817f087600a49f3437188d20dc2236c46d057e12843ee836106c621929f1c3a32d494f6640a8c30a13b0e7c221958908f259cc1fd41db83b64272942c7950f260372602c7db08f230144d645ef8bde4a129e9c10d07ed4f2e0bc802e9cd3177c0988e690bf9117e149845e850f112c1cb96d7050e0efa9e3c4412db54f163fd860aa7870e6421e903705264104b36810f02b53aee7ec91aa8313062475d53bd91a62c2a817d02f0c194ee6a5f91bea66b1784b22910497c70e540b49075266a23540908be2a76f19a42f486ab204a1a74331956d0aba53ba9d7c6711f61270e4e18990a75719cc1078d9d03712b465688ace8f171e2c9e985bf246d344e68992369c4b3894af65397872a4e561758b46a6574cac186535d873e08d411892cfa7b60fea894d4cd07f53b0e76190c0a0cb11ac21e87db2732525489492ce9d133f6c0f286f91d11408e17594ba8347072c2f181a29e8b0e4440b4dcd8f8237325a3c5490bc6072ca75864c95ab1a3434b459388864be2114c397252e09ac14982831fb24304b198e6e83472d1c9a54067a012318c81185930452019c2318b6918de2b4c3cd866f0d56316434e867b0d1a1a2c344850518ba2ebc2f1839103462b545f390650d461a846358c5b18d12b5621e849f01fe41c48668ad518ad068e229846b03462f9a282c46f292a074c2504067a046164c1148c6f150a2b4c3cd8c590c624d745b4840d024e14145d794a91e8a23444d987ed00621cf433d868900ce178c62e4505950a2b4c0938c592732141433d868917ce317488285e3270f072caf8535d950a31bc114859315a6408c2229725175e101c24e8f4598b2114c2358be7139223544718f450382072c9ae8c5ca6e73714406536990ae49ea84bc76f212d4d9e7ec860c980b47b4a9a4b99a3420fc252cca59173230129aec5e92e754cee08f8467005d4cbe1bf838701b94ca6a058698a64b03341b6808105b5164e81195b50b254c8e93f880c870307541c0531f8cee085298dd17f0ed51d561c580dc8b2708a481187550b03164c0a08580a54320341b1849e8b03112433b87c110021dbc95088a70b0259ac0f5931b263b1a3439e45818d125abc2c08db2a63759ac0f580d701b24c0e34693018f2e2042962d66b03d64ade346880ea54302742c7939b0d161a3406e925307064e522c9c4490cee1f0440082150b26443a629c0510429065e6f881971dd11d568118449045219dc3e0880125421d543d88c530282054c5d892b727361a3440381eb272a229c07b9390a56f502c959905583d6229a629c4492d223a0c99680cb25891d5622486770f8220043bc8c530282054c3aa92b70d1a07ac82a88a68eab1a2490087551b654ade9cd880f256659ac4534c53889219dc3e088012d624c044058c530f1e4ada980c68d25894bfe40c86f4a543408c22492a11762264424f868b0d1a11c4626515f81ba457cb2e52f9829219dc10a869d22a6443a941c5e92505019e3e88066a5ef1e247f54683889e1a0a97ac0310e8a3eb2974c2dd25d20b62977c2dd05b2012c974c0fb01014b9e1698176a5cb1c9cac992df87521e1a280c7b50a014b5616c982f05b94b2e3da87b91f514b1633b93872d12083a95bd39b01ba03e49194b4d8cee2d3493a8149221e1a7434b80510b1a21e48a852b18f0a0f12282d1e30fb654549cc8505255b1a340f252a38716458a56ac7b321112b4656a862915a14a86339899125021a7434580cd0bb54a7e347869ca517239c0f283a72b494976235843d24b94a064c8965d0d1a41c2114c2292b6a408a8f1c68923c544d607b80ae80cb019489a510b80ca442a860c065218149fe03294a2a4f70194b5a50bf80ca42fa2f8c0650be129f60328a7ca05f01948174ec780ca3b1a70fc0651c3d080e0328202938701944e1419f80ca067a12fc06504bd13f603284fc8dff019437f478180ca1e0293bc06528d91dfe032877ea1a70194869527380ca4b92937c0652e2d074e03281d2a4db0194b1650dd80ca43728b1c06522c536ee0328dbaa4d30194ae6438180ca0e02929c0652d654946032972e970701945c1524580ca599a920c0652a8548be03295c8a4330194adf468f80ca1a3a8f7c0652b51477603295c0989b0194626516780ca594a890c0652b7943460329280a19b019486650cb80ca4bba85cc065256d40560329014a0f701948ee507180ca459a143c065050d3fc60328ff081bb019406e402f80ca00ba7ecc0651fb1408e80490da9f8f59cc1fa4fbd87325b127d8c77703853e068bf926a9dcf1a249444ecf931a22640134ec99806102c5b44a4f8d125cec52786609d0b24e4bc94d9992620e544114d13a30e1caa632c38f0785317e90c866098a7502c9cd42299762) (ReplayFast.packedGroup 6 0x1004643867304d654e446688c7116e238474295e317cd3a1617591bb063e070404588a69ba32fdc0638dd116d1393e6db8be09ba32ebc569840102625cdc46789392f2631625fbc9b70f7e2fdc22488190ce636b637a8800990f1f643df95e528621dcc64395e31d5d321e87b96bd00a25a425fbc7d9136e1efc06387e7190e2ac457c8bf7052e36b45b780b1098a0244ada8e4f1d5e139a6d6c28510322be45c687d90d5a1efc39687732f0243147f1843d16a20c34175850b2ade0b146e885271ef5321e39680c7136e1f9c3568bf704d6321ca9c88cf127236b43be904515c936b640c86ad0e5a130437a86de990f2af43be84c1098a5e045d94bf78e5a4bfca1849f981b656ca4dbc0670e6a4f6403387351926329439a95b517ea1cd4063881913f22fdc4db8b8497ef2b44576844926d12b46b6081311d0a233a4fcc46d136f11149b447eb8d1246d236ac62d0c66321a32ec0cd05725552236c9f91709046693b8722818f1cb423687bf0fb6031c08c86af0eda36c479c84e323ba1eecab38fd88be30434c0741198be2506c2f881190fb61cb49b9880d019a0adc1b195548be3031c23685f1050a0a5c7ec872d0d5a52c482445f188da031ca5c81190e5a506c568433f97ee1ccc5f3411988da031c396833f052e0a147ec81190d6253fa08cc297050a3f643ed87bf29d6477408c433f818e1f6c23687bf2a16138c26d91dd067e1dd436a87bb1fb20acc13483f308f2428a19fc46d018e1cb4a8584db2ace387c27181bb9fb24c1a08cce1f02f21eec1fa811f0dae120423c918927ba079a063c7db08da1efc39680c70d5e1db4a458db11e0a559c14a833f07461eec0dd8119264a0fd20ddc6af0f7e1f6c0dd833e882b05e4bb993e2867f1db435787bf24dd031e23680c70fb60e5c14a83c329f2483c396971b0ffa3ffc02a815b021a0fd4240847f0ffe4a7ca4641db8e662c62063c41508da076c95b80c725aa0cfa1fdc6892402199c2f892570cb90cfe95b81db082a1f6c407880d26e61a241b482b7067e557c0ed92b708da10540638dac867f59cc19f83fa818f1f6c3df940508de52543f589b7018d39b63da86891cda4802992c46f25ab11e46d64321889e0c826d6d191102a305c6118a7916c24ff45ed4ad18fb6203c406937306c60adc992801d2846603cab640c7818e46823f5c7db2a860fc21f1ceb50429076e23683e303b60a5c14884150fb61efcaa09043241a0e7ca0d8415256e1f6c396880f26e64b5434482b71b5a3ad40f583f10366082cade87eb1d7a2b42adec20b102a016c565554188da0f8c20a829703b6506c3ed880f26e61a248e595fb056e0fcc0638e6b097e47720edc29705221f6c3df81db0dae13640dd94ea83b719c43df87731fc64adc3ed872d0dbe1edc35890dd02f24f8c1fa82b708de11e434784510b2a1a6c09c81db2031219634580dc87c711b420a87db07c6219415b9373283711bc9fdc7df102a57a486d52d58fb64dcc40682b706c60b7a8efc81517b5431626c978090cb1cb49f182dd00fa4372371c38707d301fc17043e38fb61efc3968f050dc21b8c3fe87732e4a0f8c16e82d900fe0e341b1847f10190f8e3ed82b726e60fa41f191312a8106ee1d181ba882b11b439686ad10ca0a5420a486588da1ab43ed87bf23be0aecacb879510ca506c3c9872d27e21f7c3c3850b2ade2d141d194e70dbe5e045d887fb0ffa4b1410786970cf643128efc46d2b2e1e543c992b701ba1cb43ed82bb27e21ab43df8f1900fe4b545bf979527f653ac8ef899d095a5abc36f92c51dd641843f38ebd27dd56beb7b912b2b531e3c2b15595a1fa056a862c815218956160278053042955ee3458696aadf1ab49f884ad2b2555b637187b72aa31f6c1fd9543856e4dcaaa0c4e72d7a012c0da50d18ee64342a58c4db296154fe26e9780aa6b2da43998b8889f70a5427d54c58e5a5314a98860aa2273f643054add8cee1cb43b991131d1e050456e55318bd6543e2f694eaaa171cb437186e70f6a1ac435987fb1c3e1842a7fc4db209153e622f872d052a4a5c20a94f7827643729d6c2eb23764eb43a854f58ce6414aa78c38513e153be5b78b8d0a922e02937d4eb24de49cc258839f1c2553ae14b8285005d53967ec9488a9c7128ca67c49d0d2e41ec34e4a078eea281aa62c6e30dce1ed49e244fb8e5a1b8c27d94bf8d621acc3aa54b98d5a1f7439695e509c6136caca945ea9631ab4271945ea913387c983542b803a138c56e9488a59f043408792ce95bb1cb479c87bf0dbe1ed43d7942a95a31f7c56887330c662b72a57c17b08ee0fc2a51c17b07e106ee0bc83f7058a43f40dd548d8e5a559c1cb82951ffe1b841e186b10eaa5af2a44c72d0dce1b8427190dc9e6b3764748819d1e694afe26e92bf1e05434639686e709b2434295bc7db09024adaa43c6671001521600e80ac8ecf51c42e094768e371c6c05688a684cf099c3b354778bd219a4714ce29021e198aa3ad44507ed51b67ec87baa8cf1f042f487baa8cb011c308545f8f823f64936545d90f21eeaa2bc47f01b911d623a847701b951361f983f708ea47eaa22c39702fe04341e0475582ae1d52a21c6752882183430584d71c3d510633a85eb1fb2387c26f8612a87b1ae43da86b71c3e18329edc66f0f6a1adc75684e9258131561cf949f1f8e)) (q (ReplayFast.packedGroup 6 0x31c5e68cc3136e31f46548b3501220e4439a8cbb067e43dc1758aa3168e417465981c10cc526de3998735197613ee3968773257d0c2e14f87df0e5a0c2c54b80672a6a313c3ba82910dce13044db8ad309f60e1486d44fb889e1dd427d49b78fc20e4420087e5136d299e3338a66952f0c2c14f80c70e5a1cd43998cbb17122f3464b87bf0eea0a4420083910c661b9c26089b715e219cc829941c936f04c49a244fba29e0d1405095b086170a7ca9a84fb06160a7c62789b70fc210043ef806715a65cdc86d88c718d610f48f18b17264a41a45868c5d03823f8462144fb8fca0a7ca9a830b053e13ec4dbd5e327f513ee0638733179a0e442008c970e6a32ec578813127f64d1421e84c5264a31f2185c7e5053e54d418584fb189e0a7c19f87df00ce436c14f87e10722100433980c70e5a112463481db18d64c9454b8121025a5a4410789b715092a5e22493250ce64d141d98a55098223344638c5d116e238453395e71d09299e3d78e6c89f70c2c627829f067e1f842008ad315a23162185c7e506160a7ca9a430b8e661cd414f80c709f619cc1858401072232ec64b8815186e11249928c7d098a4d14090812d2d22083c55189b79d6a5a72185c733053e0c2a27dc733053e13ec2008af1067e325c5688ca889f71ccc185c0c717990a7e14f80c509f50a7e18587df053e436a36ec4e309b600ba14fc30b018e019c4db87c114ce19dc22487e710024be45f18155152e0a7c14586dd21812f8e5b493b7150a31645d7844917ce2a765f1845326652a5e39692192bc906ae33b81551e8e06ac3068a898bda3fc2533c9b70616019c7128a890e5a26dc1858067216e1ab43e08b6918d62c646218ad307221f6440c928b14ce31645f3939518b92a2618587e1818e2eba2c0d477254913ee033830b8616031418589b70e6a4f6422390b886171f941858581136e031c39684fb216e1f8454489f9102a1f9c61d8c0b14f2308c40c928302d2159c61685491dae060c0c08117163d2a26356866f0e5a1fac93a8f39286250ac3d8924104ae564a533c66f222d28e6344909a93f320545d447e18e5a26dc27d90b70b0219bc40a933d1876302c5658819246253140488567185a4e0c2a48e6089f7160439a93d886171f942c089b70e6a1f0406387df0e5a4f64356830b11ee205499e8c3b17b61f6440c82eb25ca413c7be430b8d5a1cb414a84fb2862138c26d87fd23de48bc3aa82b504d23fac4fc830a8b031f942c093b70fc11fae0a48bf7221d1f864db87c1251616064db87c10cde16042248dac8b0326dc71e8e25136e160471e90f70d5a1f04063872d0fc21f9c3f58a39171a2be45b78b5114a62ac41ca82eb0fb220649728b7b054605a45a383df1702235434488e3130646d251cc7eb0f820e445338af515522b5c51c8ac105d61f6440c92e515ca0a8c0b483df11aa238c4a88983236a19ec3448e9f15d5299e3e08a671486049c3ec881925ca2ca41518169223d299e54483910f820244533812720ba070433187d910324b94151911f02d22fbc0e58ca094cf19bc5528a6705d61f6440c8a97168e2a7488bc689149e519c84dd09b101d2a261c887c115124d843ec8819118e4b9463a88d3222d1fae5e88b011696297c5d98b95157a0e4c175812707662f0446688c7168e260447087eb178943de337872d2d9a1aac2dd85db01fe03f40df813d298a136ca7582e09c7b43dc71e45818b024ab49dbc819162e40cc0ea92a2a55b26dc2c087c1251710f43ec846b162e478cad0880d04624a2a2c0c72d136e42dc87b85811c7943de4db866f0f8211146d6c8191b5942de356953e9c7b1cd44db80c71c7a11b45fa86ab276e4094a6a8cb09d370a54a564e8d9696103452f4e2589f64a6c8478de789b60e6c3aa4ddfa16e3a6c6ef852b1bcd321e7cf85271bb129ce0e591ba942310142038a728cc719bc2f494710cc61a1c71249b7936e031450889b70e5a321c14a9431102a206437a8c16990f284459c8a1116462dd40638bb90802326c4db872d1d1a321c1359539119a231c45b88e10ce63a14af18bec9d1b28445918b75018e2ee42008c9b136e2b7c87b826b2a72233445b87d91d1a31c4048831f05c60bac5f68b172112478cad083a725593a363ec8b2316ea2ee41359539118e238446688b70722326c35687bf0e5a1dcc8628671274e53ac5f6966f21fa0bac21394551d1943de0638bb916ea100456f872d2bca50c43fe877315224e0c25188571d7a12741b0822f10320372508ca110fbe43dc86d536b82520032992c7bf24df1dcc7f14a11942226dc14a90f7142218cc40a87e724de4cf296ad2c503ae1a2439d526f987626dc39695e528621dccaed9021061a4dac5ed4e3f85d638fa87bca11136e0a544db8a110e5a579422286ad077e0f1cb94805500d6289487ac4a30e420e2c4048be09ef70b240db4dd1852a43d25fbc7fd294e454c9194a1197ee501c5fb89b7018e1f7c39688f71ef628445fb93f6942318cc4db86ad018e1cb440a8ba9072228441359539119e24e46e89049a08a308a508c6732bca50c426087fd0ee64d14090820f038248cc61180512566177c82296af0d3624c45088c2c9ef74fdc3ef88f70c661ab440a8ba915960e4409893451ba31304262978118152fde3f28bf716d237445fb89b7018e1cb46358baf1632) (ReplayFast.packedGroup 6 0x25a403d89a51f5a205439f8b611def205461888772679269606288150fbe2694a6f90db186227b460548ed8e7e42da03dc17f00f6278c0ed8fad0e7e23b203dc07b0e7e05fc4f181db102a2ea477b8c2314f23a4c0b497391db901eea6f807b02fe278c0ed8815267a2d845d48ca3186101ee062807b0fb2423a03dc441018a0c443e0817f13c619bc033886f0fb2473440088190eee1a5c9ed868d18ae01ec30686130bd6239c274804b00a206346ec8e5326624bc203dc3d321fa142c06e81591f3e01ec02a8f711bb1453e02a91da83035ce40c0839d2529451639f95e4946b18e451a4dd18e7e37425f2c7730dc11e4e3d892ca82ff1f0c0bf844b12be05fc2258be502fe1e4cbbf844b051a5cd4b6280c50f663ef451c81df102a1e6c6168bdb181630ec6188c1704ca308a3c9c17f051a40843c948ed91da019a3c9c17f18921e4a868c0a5068a0d0c187c37f061d1e4e868817f018a1e4a868c17f2d8a1ecc0628411211f103c8a74767a8ee159406c81630ecd3ec61bf82d894731ee451c973a93eb44c4276c05509d91e4e208806703b623b236ec7d913e90ae633a8fb082ff05fc39f86ad052a57e4a1887fd0ee65c6c36e97352e520f1cb5e84ad0e7e4fc415c94d128621fec3c98ad501ba01fca6146dd82fe1cfc14a94310ffa1ab4afc86dd2536423c02a806b21a11b760bf873f052a50c43fe971b0d5a57e40ed87df1c120e6c36e8b45081e3eb236ed4310ffa1b72736c7bb2262181cb5e46dda7161b725a4c7b90bda17ac8b383c2946b18b45384229810628d20bfcb4902fe076c0cf8815186230ec0d7cc17184618a42ef93a100cd05fe0d7822902fd1096347869884530e5c3ee82bb08de0fca0bfc1af072e1f7415d83f307ee08cc3e181db045251140bf8f59089a043434f929704d620546188a79182e308c56586cb29ae4432114c1af072e1f7415d83f307ee08cc22997231f161ed4a22967302fe1ffc21f810d102a4cf46188c3b17b62b2c11482eb12ce2384212973b039630b2207c40f080a101c53c41af835e2d2622283d8835f451446f8b49035e006c9ec41afa28a2d2421f88df0dd220547368c31175230ec53c8c231596101c0d74b4991be2d240ed93d9167220545d48c3b14f2308c5ed84070d46177c1ca9438a28b1f640ed881518622ea461d8a791846101c318914f228a430a8a7cb4903b63a9440a8c31175230ec53c8bdb184630b435183950c62178ca1c49f5a4ee51b2476c79b11da2ce440a8c31175229e49c989f494bf1134abc440f9752103c52f51178f7237fc23350f7867e135c8a34ea58bd21a24752973aa05f0554817446787361d54233922ea1eb3e1c7d691931ee904ce0998f90a1a31f6487a849c8f4705a43d19074a17311ec06e4c1188fa391439e4c0f9822303a742d22f1d09426e22287b90bda17ac8fa505d870a0b82829c46b26e540ae3399691021e229a17cc2b505f1296e60e9793182505de224817683af20643ec868914b6293c0eb873aa0470a2c14f4ff1872a467a778c819149d3a16928802923e939b61ec8b389cc31de494c4e4186624b4271fcc310e5e30da4bec40712f921be0c097390bda4c1a1ecc81926d106be3ec8129269e05a491e8937126224ec778867b0b622604469886f274a203c0d7877b08a6087c11e961b04920f6271ec43f240a59b2717ca251c4b530c11981bc9b971a246d94dad8a92482217cc2f904d12c5e0df8b1702c132ee31485df2c9532ce235873c994338bc56a4c698d5619ec74f4bf782625e4a5f1cb7b0c62294a5dfc44717c92ef62dd96ac946f3af451b4b5d8f921f2c5de4b498f921f2c5e04b47a25a40aa58bc1bf021a06f256ec391172929463218a5095a3007c14096dc956b372c16f4aa38d52152454b4a9d8f9654ea3f0c7c70fc11cce3998401080a2d72399cba508162d2219fc73305260a0c19f4733889a483c1e38151245d0cfe22691a7245e0f02185c407081e2ad214fc39b2561076e3ef872d053e0c2c0188a9d0e66076c40a89c31805076e399829f0fbe00c418587c30e5a2b4c56881db18d62b7462180910fce436c84787b90f661edc1cc932b2bf22a8c19f4add8fbe00c414a90d1073a423c86d4ad1853e31a4399c29f0fbe00c4185872d0e662a7622591968e670a7c3998a9d102a270c61b4a9d8e660a7c59a8af106161f7c0188cc3153a31f4048872d102a30dc84787b707320e6cafc833f061a1f9c551d3831c7d2a76399829521a20e74847941c952f0e5481147e18f921f2c5df466381224daa27dc405080e29d2185c30b0cc61f7c03384fb0eea1f04337902721b513ee18586630fbe019c27d8a97053e1f84a9a8c6918d6310c35490db18b22a7458b846b23c640cc0ea92a318ba1a2c9b89622953b0a7c33187e1061654d427d867718b21f7c86d844925f22a142008a9d067d13ee18586630fbe436c27d87fd217113ee3318aa306160a7ca9a87e103b619bc6358c590fbe436c56984fb1886024420087cb00ce1f043968f392ace50ac9d3850f01620cfc87b830d05d62a14720812702d21bbc88f4aa38cc60a7c63444fb8cc6019c27d830a8cc70a7ca9a830b0cc60a7c9fd844921712a5e26e8adc8cc70a7c399873519760c2c3e086630eea19bc813941c8cc70a7c18593fb0cc626de21e90b88cc71ccc14f830b15e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c86097770152033c07c856b209918e631c862d1525304e95b87db0cce303c344920118be170c2b28a4f0056078a607c4791fbd30263ed9200969f05245a74bffa56e3ed434796ae97fb4b8c5fdd27724d92f5e3e387c9183d006e00d89f8974f02a42ec869c973f0db44064b9da8664a4c09e814d21b90f1614a92a92539075e22583c505364fd41df814b03ad2dce35496e096cf102c5cf425f829e097a5b2c6750f8226325adc62917d1006e00d94de89fb1a7c37243c585361ddc1e284fd0f6e575a27ec29b078a13f43db9490931f1efc54646d5982e300c605898f1859006e40a801a8ad31364270802e88b71ecc6e18deb10190c2e18586330c5a2dca185cb670c522d920d7cc8b0c5a313a0b7c10704a105b636a8c4a80f7116c0b683dc80370c2c3e5801b035e15a403d81db0fbe05fc06990db182e308c61b85df02de1aa427c893f12ea2a2637e83d10c450c2e3e5801b035e15a403d81db182e308c18589a902df05fc14a8c370d522a2203dc07b0fbe46dc337814f02de184c26e93832b06308c99e90db159630b4605862d2f2d15a600d87cb03b61f7c2b488f716c2305c565830b210e5cda5acc7d9161328e43dd45698cde01ec0d7801b0f96076c3ef856914b6308c99e90db176223dc5b08acb181630b431680910a921fb44d49085123e4d7cb2b857a94b71dcc26e8f032ba651022b4c07b003606bc33787bf0fbe1dd41488f8f1846436c93c8bb11596302c6168ad50c5a2f6c2b481cb0a9242dc78f41af9862296c0ed81ae951324cc2ef9793133604846324a759836303a52dca5b033e01ea52dc7df11ee29d400d8b0916b62b1c6098a890262233c49c8a5a961329d45b086a3182e32ec6114a8996b62b1cb9b8c1294eb1f7c47b866f0f96076c53a93070c2617742608a8918622a3e35190a495130e445b04a7582422a2461886a3273e130453a4a8992e223449af8b6094eb0484337860b0bba2d841c8919b26bd104e26e918884bf137437f8dff15123cc20b7c25f053605bc2098f4709c648ba00dc07b0ce6006c0a3844d151d006e53a801a960f18b4aae4a7588022d823d1c7df11ed075e26c922e803701ec00d8e9b03b601ec00d8a7514e21f2c06987ed13522c1c58481d70ee6563c3d18b9d126642143e58c1b13361a7c3548b591dca1304372950516c12d665ac8c2907622e96135971e973b1e8c0ed87cb0fda26a44c188e30ce61a2499e8b6117b64eb4175950708412cf6a75971e83af01ec53881db14ea1f2c06987ed13522c1c4998b9d28061e8c61186730f96075c59e4b9d81a61f7c60d85fb21b613146054b0994e2034c3398417089e2c2410a4b3d9266177c4cd86a917fe57ac6044b078f961fb409089a9210a24cc9af979316ad29d660b8a71960e25f62218b4c80371f2c0ed801b0bea034c3f689a912d2019ca978c3086172ff43f6401b8ce601ec3e581db167a0c2c226820f038229d40cf8c1301a6006c3f68bd712fa26a41ca8ec08617076c03d8b3d0f9629d4538830b16ab18b4033430b8f962cf453a87ed135225a4842830b221e13049cf8ef716b529d69668b4f01a63f9453a4b4f8ce6113c10a80a1259a49d49d1910e94eb29d46094b3d8292305a584c7cb0eea02841488c231266177c82294c90d3e43744cd81d90f452c1e3398149151f083c53bd2d9037129d660389ed17f529c65ab8b091946307203dca57102a01ea537c677205d01ee03d8a638c62308a3d1c3910f4529663ba8a8c94af205453c4a11982e2fa460549e389b648ba4d2c15302824372064ce2b248a03221c4ce6507122a3a4becbd705d62c1a3d1c395169d0c2e6098b072c1e2d5203dc30b174e0c2c4d287a303b605fc3f0830b12fa1fb44d3893d00f6558440a817f167a30d471984f91801269640a8c2092fb10142038a768f470c2c03d8ba7171a278c0ed87cb07221fb44d4881513490c2e40a830a8c4b3f5416b435f86be0b0227dc0f103110c2e5d495b900f6076c3ef84fb13c60c2c2038a5902fe24fc4ba8a6f14ea29c435484f90dfa0f4471944fb984629e4312974b12f90c2e49989692b72076c4f1817f09f62e7452b8b9f174a177c88686a913360c2c1c7920f04d60a549638ba289f725a427d84070d5229bc53885df112a298c810826b052a4b1c508462592fa5ce479a407ba9be103c40a8ba903b601ec3f087ed134e24f446989af12ee20543ef90db186e29e4611816909f21aa431286fb0f4639ce33d950686171f7c1858e729f0713e47c146ffa52652fca19416f88964e2c37f81ad0f6e05ba88fc7cb223d2f3e0708bce88cf1ee42334e3d873238f223bc47726b93b3e33c8ece8047113401145d381e6174a525c0e114952e6e0788b9a971703c45c5485381d2214a51cc7b31471467e1ff9360a32f110491f4e11806e5142335c66b1c21431635890c49bd710ac6f54e2d87ca38b26ffc5eb1bfd018603097e89d330d2c74c46458c8a1d92478c66b11e1071e03181c696a70e5c5a951938466613a2a3c0e90a8d447e200911e98af035c62b4bcf807e47e233fc2250cfd1e0601a8bce8e4b007c3c041a5834a1c928b3c0ef304542deb449364a11f14e4b544f718ee24c9a78bc66b1e2d3a9e0758ea697371694ba24b8b843e0912399c7331715269660a8b9b14ed01ee0bf89e303b62054adc87ed1352) (q (ReplayFast.packedGroup 6 0x38ae98291089bdf0a4c98c435f85c20d7c16e4ded8ede47c478f876298f713142648c7a9bd7131c2648c729bcf1c3c3b692451c25379633395009bc7488c60c4c4b81ae032c6254de181fa5b326ebcbd502d232ba6dac7492211327606b8c9d0e8a2ad2542ca8517550aae3db87b91bce0aaa65dc0cd058123d63e189a127ae03ec06688f495670e6491785991565327606b80cb0719312e1c6954e98931e3c4084c1f977a1a2c34d495d967625745534ab38f6e27ac9174a45993e2a9c57b8cb92d6e2fe24aecc83193e2bdc660895d195d27ae2ad91f09397132c64f49a1a616020402383c691eb0cec1a287712f992376170871105ad0a7e14f8066915b43743dd471f8d3a1a5c07f84bf8b76176a230cab3033a0644738429f88c20a7c29d852f0a6a378224dd6311d2e272c71542ed9f223c847c38fb31d560bb47314463a5724f544c54461853e118429885291bdd11866f285371f8111164f58b250c6a29121f5c595257226821a5c02b09d50aae30587fb0dc90aa60dc93d6854f472c989880a80d7270c035429f9bc60a7c295852d1be10a7e6f685331fa1062e0c58db485171be4a05869c82674f84154834b1f2501ae0998463088a01ac42b88dc80d70a2c0998445054e0aac2308e65053e55dc81b902129160b841cd806b245e019cb3b83830716135c24d429f854e11140998461050612fc16f8e6505160a7c25683eb1e263a6232ecdeb1f590fae01584450f860e5c1f59272897f56d414a813305160a9c2308383071611141418e65053e12b426b802b00ce4c3c24dc1b72816453a230c2a705560a2c09984451b62126cb909037078e0b8416e87b90736019c0ab838307160a7c1608461230e157c2ad85db1341126e1538445050622b425f97271d310fae1f5849a897f0a9c45682df05060a4c14582ab0266118c222865d21360a7c23091871e25118635a87c3097e118438f8079073209843b548ad85060a4c153828b1b6204cc222838b115a461c14f855f0ab6176c76d48ad85060a4c15382ab051604cc222909b053e1aec25f88f5115a56d4b3b48f58d7612fc9e287c3246e1da464e83992ced0aae146905c854f0a2c09984450556399480482a72aee40dc81083c70736379c9228745183e312447a82d698931d14b3b937a983f1dc41c292370e160b5a153c13305160aac80482a7088a39943e1828d05060a7c84d84af183e59b41e0860d0f66447260fc445055639940999009052a0a0c14f802b0e8a1f0c1dd86dc93fb375c87a48ada30e44323f7d1872626262a145c133088a3124337828b206e0f1c1cd815725320a7c15584d71bce1de2233d04d1b9d0a2e09984450556015c1458c49026619bc2338e60855704cc84d92c085170a2c26d829fa45e32ea0c9c6750b3906063379026826711143e181330302064c81b9021078e1ee43d987b707363f0c6258c49053e384c2af927a853f1feca7141938556060622284a3115a04cc222838507060604b90829f183e40dc81083c70e1e1ecc3db967723b600840c989fd05820b743f7874493fb52645a280672c620ab41658f9d13fa502a0c9d1872b221daa0c0c8ad030212141d5829521d60b0c1688fa3168a466c01892f503263ba47ba8fe507a239328cdc2d1058637e40994fa385a21fca377d19b0dda1bbc7d1519b9ebe1bac7b5518d8e1e4914895514f8bb616f4869931aa21b4c4c3b550f59f3e51246ec504d9ebe14847b14c9d993a4c4a7b6d1870e12262a78fc369060d3b868bf87649db726840334de39f8a3efc29c8de29d830154aca4e2f80aa13aa64ed5910e3212e2636cf431c720c5c7aa4a85950a31b4b798eda98db0f441e68ee0950b4b247b64a25a62612fa456d7271c5d12f625e8cad193a189c636419987b21d120cbc7751d81064e0c081971f5904ce22287c303321f7c0ed8a25168a04cc0c08193206e0f1c3d987b7008e56520c9c48507560b141698283051a3d047748fad27860c340c98f1e826706643ef8a25168a076c2228485075622b40bf81811f5a065c54295731cca307c14a8283051a139427593c300ce19ac015830d036e056c0f48f871e3e16347558f21058604cc7314a858fbe2d145428fc51be258c42968dc11fa1408e015802102b540368ed83c6915b06645128445201a408c0bf829525365c748ed805527e61feca6788ac9e3f3c7c7d642ab888a4ce213fc2ab04fd40be3e18399217d40363ef817f0e890666222900903320f1c51291db0302011c7cc4f1f9dd23dd41e890f49897111478f4199888a4ce48048a25154e06640c0c44503020e5c6254fe59be2479c7314f9d83a63fcc3954f9983322a9a798c3970fba51d278fc0fb09453b061e3814b20421f0c0eb8a07067a02ac06697cc9d330b7c454849a9bbf03a412349a19bbe2682456c8ad0935399602a8057078d38ae74b94289bd750b46ed48dda61602040ab83c688cf19d4222909b11ba183426b814308ce47d26ebcdeb1bae14746ea4deb8a4a3e726e1c24d1d32567a65dc7550781328ea008edf101d30a66148f98944b11142518a2506c25c9c2398e2f059e40dc3d983d9305e1a2c34d9229101531968c695ab22ad312e1df83c100a6403261ac3630f2d30a66ec851b1f3d30862649607296d0a6e9fa829b183f453c1e34c1d8d4240a2549d43309ba19d43b98f4724fa) (ReplayFast.packedGroup 6 0xb5c39d967920e25abc4ad4ebb82ae3aec3aa4f178fb623cc82c8f58948f126c03343bd8d7e0ef22ccd17f0b3200ba0d1ca47034601ac5314c1d8286055c3e1802f22623eda523ca47183a053c84087ff1f8506be0d78e6f8c5218cc62c4415872e04ec20a83c29c531f6c23f9378983b01ac0ef81a298070fdca3982d687f745fc01793c10ec61da43c883068347291c1cb87c307f6068c3ee82bb02fe1ad43dd8f8b029e2d225a9cdaf1eea0b820d1c3fb148e0e5c0d1843f20f22d4a0d1ca470fb60fec063839700d61f0c60190a303460a0c1498c1d1fb21eec82c86bf09724cf440a91df1846537c47982eb186e0b1c7c180669bd72d248608e6f20b23f02334c6690bd2519c6f595091c513076b9187db072e1f0c0a790810ffe30746f5d4672312416493941a39806291c1cb83fb2e464a5c0a1814f1bd601ac3ef8f1727b24cf440a91df1846537c6168acb0346302a78bd297029e055c8ff87db2e460e5c3e18f170eaa0acc7e3c74525d13c5e3fe84d72782064c085924c9bd71f6ca33947711e60acca844c05ae4617a42ae8f172549300e52387db07f65c8c06383970fbe01ac3e18c05102a477c61192b7180630b461b8acb09f2079c3a2865118a7072c78e4c1d8fb63f64860927302f245bc1fa848103cd30166028293148e0fecb91875a980b291c1fd83970f864a5c0ab8143029e25e63ed917f0f763e2c1598fd887f7291c1cb8979124611341fd87dd057654dc1f9823328890fee523839712f2113449183fb16a71f6cac484791f8d0fee1fd8a47072e25e4907826b25ae0484063806b16a637ac40a93d929be2ce4616935929ae41da5a9c81527b229e659c8c2d2c12302a1fdca470fb60e5c4bc920f05064b5c0a8813f124629e447982b707f529e690787c323d923c61cb87c311e215741e182831bda1ed43d7973d25124894629969a92f325e452383970f861f6c53c82bb2a6e05fc1f982330d6a468253cca4712f229e421f89ad2b1207845a94a7992f2291c063806b180a20549ec8b39185a29e45658c372f2224dc4b6904d282d30160358979148e031c40a93d91d721d2c59c8a79159630dc6058129183925e6523845f12f259b409d9021087e0e5c3e18c0492f3291c22f83970f861f6c4bc82bb02fe1e2435a872b1a2612e43fe8e849c3b042c2ca49799c3a291c063806b102a4f646168c17186e1a8482689791dc941362648c028eb71d6c75c4a11902a1e6c50893d89c3b291c70e8eb99fbe4adc3448c090cce11fc92b8c5e9c3b291c22f875a98a73ae491c475b8fb60e5c3e192b70d1230243ad866718be42fc92182832d2d291e0358a4718a654ac0ef806b148e0e646298f77081e01ac00d87c3148e0e64629833f204240dca9590f520b9314e523806b18a6387483c8067102a28d270ecc5300d6077a629ca4707324084141806b052659b43ef87c318a641e40a186dd081e4bd2629ca4720420a0c035801b05263794b3690f507321f0c62990232136103c82e4c5380d6291c87a902100360e643e18e3d206e20549ec8c23182e30dc8a18c0a948f01ac00d87c321de43ac2268673209a25cc65d8c53148e3872629c44d02aa451c62983c09c3b103c70e4cbb8ce61a24597833f005a008491a4973889a051ca5689731bde32ea875c06b21d6444c0cf840ea22701ac9ec806b003643bc40a8c371846305c4e684c900cd43ae035801b21de43ac889819f14c5444e035801b21de077c87550ef8fb21e2435a93a52bfa1e0c346872b0906461c1b3937aa1d701ac8778e1d00361d2c40a90eb27b1387600d8e1d27b144360e5864c8f071e243ec91b10f062032884ceb91019298e40a8a6314f143be91893d9003643bc3ec87890d6a46c4afe868d09061e0c1b3872b25da4dea87ac06b00361f0c879c43f209943be40a90eb97b61f845d48c2d186e38fc61183950bc61a84a1c40178ede1f643c480171dcf461c4164e1d8f362054508872d1c7e2f7c34491b08e971a243ad8ee70e9638726f2c6890cce379491a505d902a41746184a47902a291a84dc7d90d6a0ef282ec79b1c7e2842826c76f1fc540de35d87d90f1212e4a6982c70e41019694381dd00ca1eea0fbc23f03ed3f4681f901f0df110e621c8fd10df1407e06b83091fa13f9635c82f89fa310cc11784389f9b4ae48ce87629baf1dc4bba4dab81b60b02361cbf915ee2f545538c9f0d8632e2230cdd7154d062e230818b1b55314e2268c5315653f0e5a4860c9f831f0c93983c287d7402c41383ea9f7f59e41c64fb782ae444a7d9d5c32985278e27189e29f4745541f786989d2f1ffc0a78e969f3b456c1e14f93852a1cfca45478d8d6a1e3498687689c5738ac3674daf904e36bc2cf4f75aaea0e3407f859e9dd339e46f38eab80fa0b5a738c4b9203e5832720c147275532ee9198e41015a3ad47384ab3873a0854559820f015a032c0f549a186be4ba465d89a09d2f36bc34e49738ce6051c97394ac8df71a8437d89730d9539c60668ab49ccb0a543874e61896a0cfa726c7c322f537ae19f89eb8d7616662cc89ea841301fc0df41c3868608240e1430f855a0b4c0ebc30f2ae2075c7e0851d1f710c3e87790f31f7e147c7db41d78a52145c7e641979bde0a340eb8775192a5b141cd87b30f720c3c0cb4c95aef20cf263dcdeb18f63252312d22b0c49))) (q (ReplayFast.packedGroup 6 0x2ec41dd904b02fe30721ddc7c320960eec3ed908105361ff494b828308be0e5c20a83fa877b13940338745006231ec1e18e9d1e3607cc72f43bb877640241de904b02fe019c63d84e50e8a00c40578e9d1cbe0f0c0fa8f3e87872bcc5738ae1138e2bba1dec3bb20960a6c3e182950d5e3994a45929d2bb6410c3dc87b31dd20b540df43bb833e0a6a1dcc7690ec61e44986429b976240241dc829b07761f0c1e183970fb63c5c159866320460ef2331c3c3053610441dc817f00d64a5ca928662878701ac0bf86c30773402414d83b9051a112cb628ec120950ee61dd829b201219bc0bf87c30ef20f0c96183b9183a1f6c4ae8f16983b402473143c38cde0a6c1dd83c3072e4a5c3ed8283052637aa1e1c17f0776398a155c66f07863e743d9839b05821d14977429b85563074225829a983b0eec1558c1d0f0a3c2c1868f87072e1f6c95b91a307ee5c6c3fe829519d205fc3e18b4518c23ffc1658e3716753e1e0bf8ce91cc530760bf8ce9052a4a5c73142ab8cde0a541558397252e1f6c0a188f312bb0acc60e42ab852a2574b9c82ab02fe33a414a83bf1d2e3e624aec29523160f0a1ddc95d14720eea7a9d0091d09375e7328c03ab5e12bc89543bb92ba0e5c7a99009180625741cd83bb1bae0ee4760c15713430e5c1cd87451341300e8c5895da012300c760895c9d0b1d147424ec1852a3994b6583c2980748c47608f872046300c804895dad8a01ac0bf895c9f0f3b043e1814302ae25e48048ec100d605fc7a0c12111493b0ead487689d8301acb62817f07860a54a928ec11d8641fc3314ec39d825b141e18283052a0a4c1e087fd0fb61f0c73d83fa9d833b043f98f4122da1e2c6518ec29ea740247a0c06b02fe1b0a760c3c3052a3b02761c3c10ffa0f0c14982832d8a1f0c5a4811f07f53b0680487449d731e147e84b9f85d61524a7448a9984a4d3c60c42c1858222a45cf4e858062019c2728b4518f63f1273dc66f1d8530368d78f9692bb2a9c4ae8c3e8cc72a9c331895d95ee08fc4ae466396222b346068663183139e634b828b24b5398e6638c8317aa32bc59d8af719724e5c5fc40afaa4a44d441380af01620b6c066801f058139867eb88d49bdb37b40f24e479fd6427c4064df18ffe079c6f6c2312651375e7328fc12d95300eb5e8e6497bf0c1c82891e8914b2bdc5fc8aa7114a30fa361c45513c21b0a557c757221122965ea88a51971281e010801f0f221e3c18385630ed11e2e0f3822f30f9103e8288367090600b4857417f80d61f0c0bf84110896006c3b88fe302fe112c146806b0822006c3b8840f288e1f643c49203140e37e4789878b17be3984a818387155e4532503c17f00d6104400d8771081e1ad43ec8789140e0b2c6894a0782fe0a34035841100361dc4207844b20961e248b882f724060d1450386c90196120cafe4a0782fe01ac208801b0ee2112c5034aaf8d224e92207c7c302fe01ac208801b0ee2112c7f1817f082201ac00d87710896103c503c7c31519103e0bf8a07070e112c14683bf0f6e412c035841100361dc4207814b1d0a157c997868d0bb61a6a207c7c302fe01ac208801b0ee2112c961828d077e28e48258a07070e1b241a182e307364084806804706be1cb40ef840f1f6d281e0bf806b0822006c3b8844b051a0d143128dd68abf157c3c7876293c73dc40268550915b205471f45998d1a1a6a13fcf8b251a068a134c44b051a39ec50341a3902a1b520bfc1a304d23e4c0bf426983460a542cc826913c65c6c3ff87fd072e483c810929704fe1b943588eb924fa013408580a90b2a033ca6d427f83460a544f192970fbe031c134859920420e5c3ed90a304fe04ec26c805521ba5a5c017427f852a4a5c02a83970fb61bfc90787c31d821b4497482950dfe15b43608b451ea63e1c127827f05924f5c7c88da11cc509fe7d682951ea61b041d58df104fe3d022ccc1a3052a278c94b971b0ffa166437288ad08be53da456c26903460a544f190210b325c6c94b87db072e38a49b984810ffa574c3728fff2146483c03588ad1e161f7c8d18b4507ee0b2c71b933c915b1ac43aa459993c60e5c0d187c30fb644c414a929700aa139c3e180550286181c456426983460a544f192972e361ff41cb920f204201ac3e18e650d5e37b437f84d90fb601543dd90fd0b320acc60182690be63efc72380ff155d37b63e18397052a4a5c73286af0fb639b24f1c1a3052a40840d189e3137e01ac00d81a31cca278c2708ded09b248bc94e813b1d0a1ffc357876d1cf21d8c2bf869c9f873ecc4084e7980361e3c3c88e79019601fc0c281bc9cf32b5406e427f9c2200dc13f4ded80d6068c00d8e6513c61364270922f052a1bfc35787c3201a0f0c3ff87851d8239e46f6857f1f864bacb3b830705ae03349ef4fc390061a524f1c1a3052a40844f14fc189b61d527dbc5091352238c7c5c81513f2477c6168acb072a419a709c22f1021034689880d098971ee43d98e13095e28e42b182e501b21cea4f1c1a3052a01ac00d86af0eda39943e18c4b13c6136c1e186070c121eec5d88f838d2e3dd6401895b0ec531262b182e51891312e0d1829500d6006c73295db2086312c1e18055231a379e92283070f22262a625c06b0036068c14a8e652bb639e482186af0eda1f0c3dc87b31c26379c257804b1896) (q (ReplayFast.packedGroup 6 0xcfc01592c5029e2c4453d8bab184a30bc61e8a7514820bac3e881690d462a5c44a8eb1127e190c310414f877e118459d8ed1198d052e0a38025275e05fc0358dd102962ec400b8bf919822f546578cc7193e08fc1ca85df0fa21a8c8d7414b833e00940a387d900d63a943c58ca302fe01ac7a080250f8637fc5a4911724964cea0a3c06b004a05fc0a3828d018a06ac0a5977f14be070a0a5c025028e5b14035904b024203140bf8a39029e33046578c9f0cc6177c0a541ab8f1245c48d895fd05ee47820a7c17f028e5b1451c806b209604840a788a4828f01ac01287d902fe1f0c8778e47028e0a6c2268a8d0ef23a6c0d58ca317f22d1419a414790321f640a3429b82fe01ac01290ef1cc507de8b589e4838733045fc8bd5195e27846638c9f0cc60e543e89640836f1e0c6fc41478d12199c5278e8b0e7904ee5e48a9f02d23292094c7cd05350096804802481ab1a3c808402581aa1f0c0128fef027600940a3817f036e03540138cc0804b04ec01287c3087e257c06a4025836e04ec1cc843f01aa19c40128e3d078200b47e886890bdd009606a8671038606dc09d8399087e00948e68eb8804b070c035817f036e04ec61f843f0732009482081c115ee2a9c6578c9f025207dc839937c838706dc09d8399087e03540e1828305561d547e885591b950aaeb36813a838704ec06a8675239a009406a8399087e10e47e882ff038611f4149c68f14c9070e1cc843f29061be406c8e45260106de3e180d521e604ea0a3c13b087e4c9406a413b8556035409d844d0f86051c1cb87db1c52248c96b971b23fe3c5c0a8813f05060b1c1628e71256e49cc3478eda828f05fc06a813b052601ac1cd8121028e0e746608337036e378c1de9559077e070c53d43bf97aa100c5534337877a327c5538cc12ab20cdc5fc41c39756070c61c43bd8cf247321cec13b137e03521cdc0d5027601ac22683c1073a1ecc33c92d5041d0cde662845517aa32bc4e4839510550cd659d84611da6331a155c0d5027619e42268e4c8527035487b813b81aa1f0c09d844b12bd06de5ee8b97080629a20a5cc9f066e08fa09dc1b702fe01ac3e1814b072e1f6c22f92b70eb6079c0cf90db0ca20cd409d829300621d141554335833e4adc22f83971c521f6c06a87c321024a743fe86710d1e019c3a291d107d50a4e22f839701aa1f0c14a877321ba097e06886e482972ec40a5423f95ee2fe422a8bd5114232e20a5c17f047e052c0358067193e33042648292847f067c0db414b976206dc06a825f0ee601ac14a817f047e052c09d833521ba1b9219ac4c105272bdc6578bf908aa327c5ea8cb918de411c0e5841e847f03543b9929d078a0e6c1ce8568836f06dc3ed839700d603540bf87c3047e0a0c14a8293066a0784478866b0d7e42fa19ac23f052a0a0c0db87db072e03543e18335180a19a219ac17f047e0a540db83970fb61f0c3c5806700621d1432882ab95ee2fe465c8aa118a508fe0db83971c5203548ff87ff256e4a7a0f0cc3f15ee2784553823f148906de035817f03c248c40db828301aa0cd403583bd1d762d2488b82aa877b032c9858c9c855737fc0c181e7267506de19a82ab02ae019c0db89a1077d06de0ab8fc70e8a0354338806b0ffa0ef4ab98e971d76327417081b7056241c434b43bd9b5e2d4c158835e87771384372433581aa0a5437f817f00d607865d886c2838722a43e786a11b31065e909880c81ab402406a819707323ddc810817f052a54ac7424197832e0354226806b03c2104414696c520965dfc3dc87b3073623d422d82c105ae070c19a837f26e6120c1178eea83c3065c06a844d0f862a340f0971b0ef107863e180d5089a2a340cb81e1052a1de20f0c06b01aa11341df86730f661f0c1e38151027e4b541cd82c110020ef4108419781aa19cc22687c3032e05fc65d8a8d0ee21db40f0813f0776051c1cb88f323fe0b1c3f98e84877703543e1844d151a1dc43b6819707750ef675a92d305ad0eee06a897302fe3d4a0f0c44d07820f1c1498ab2832f29bc06ac0d5032e0e64b629021052a0a0c21f87c30776410480f81e10ef2153a1ddc19701aa408414982831bc9035680483bb077a065c81083992d8a59b4a92829502fe3a1409d84e507f6079406a940b0d350ef633783bb82fe065c8108295077609a427283992d8a59b4a9280671d0a0f0c09d8dec87771f0c0cb839920420a4c1418fd92d8a59b421f8fd1028645fc73c87ba853713e437d426998f627620cbd00904d20a6c1dd814f02fe0ef4208828d08965b140cb839b1472504c2af43bd87763c2c134829b077a304ca0987db072e04ec0a7814b02fe1f0c90683fb052a5c6c86e8488877b09a40bf8bb11cc509a680483bb077a5b1451c941307360a34208829b029e05fc134855f89ca1d141fd922b06bd09a63e183bd0ee2112c40096c505360eec3db839b0276052c017855f08220a3464a8fd504d20e1c99787130b310ef68048bb107790fee1fd80668cc7272c641441599722bdc6418b3b17f202440e58e22877b05fc14d83bb0296053c09d83bd28263c2c03384e507f731ec1e1c0310e8a397c1e18f1b03e23cfa1dece651bae576c6f343bb87760fec609829b07760fec1cb87db08be4a5c14190810ffe10543c5904b01624a740bf90090779105694e8dea87f7) (ReplayFast.packedGroup 6 0x55c3ba94dd125a03141c2862487971dd43df818082af055c1e581ae82af050c1e5843f00460f0c22d848908c22ec40ab446198e22ecc2308ad689132ebc6278ad308c31004b9b90870a11055e0ab8bd117722af45808bc5098a152477295df2a3d055e200850913524214471893326be56d4754846115be055c88a44618262323c64d8a731645116e5ba8ab116de2da42628bb108b5117e2e5857c88b72dbc5c084892bbe3b920a7c78b05d6053a1e5c143087e0f2c337845b089a009435596cd138a1a2c84685da879710fc0a180230786116c91883ca88b7050c97f971e87971e6c22f83cb18fe31d463c8b6f18fa2ecc2f184010d5254f422d445f957a2bac5728af115622bd41c885e30d521004a1c445b934e14221e5c79b0796130422f850908c2156449f89750abe10045e28bc1175e2f342f1845a8abf2e245c08b7b16d22d2c35485e309f22a222acc4610f36254424d8559178a31a45e0445f8f3626a44a8845f093615645e28bc10a92178c7f095b703962e522acd0850aa319bc89e94a8893725445c48b8116f62d2ca7786a90bc656dc44a8b5088bf269c49e89a9210a19bc5c68cc318d632ac23094e108b7116c84143cb8f36117c48889751352142423083cb08022f045d78bcd1e925b321e5cb8917022dec5b48b4b09121aa42f184f9123a1bf41e5882288c32e342008bd088bf247c4a8846108be2cb46348b2889132be4a77951e88c3247c59b845f8afa172cb66445b8cf61aaa226cc331412316221fcbb1087d112e16a807f24a6128221fc143087e56d4209443f8eda1efc96181430e1e522c39f8c031faa1ffc38784db0eda1efc13f8471143a0b5c34e97050d5509fe6018c4913161e3c250838b219a176cb5d414380361c3c13f84dd03be008c3d181428823110417e86448287006c387827f09ba15b40a1831129161abc01186c108960cb421f8f951e9a394c2088dd91c4a10e40ae8f348897006c3b6827f0f7e3f8a21fc01b0eda5c7c387827f09ba15b40a1831129161abc3a386c1065a3d34729803d08222dc416583231cfa22ac7be44399326479a20ac34d091623021fdcf7100a2154213fcbb10286006c3878c0305fa006c3878c0307f60b8c13f43fb8286006c387923109b6006c357948f0eda1efcad782fb1fb200bc33793071f0643f20d1c23101b9050e1fd802300361c3c3b687bf02861364270912108a23f8a0a1c14303be008c3ef88f702860fec1e18509135224cc51c81a282871efc00d83fb0d5e1c3c27184db22424a4c0a143fb87f6077c20a440f8eda1abc3df866f25862ec42078450884f3d347298da11f11107e64b8c8b09f2313a20ac02300360fec38783c30fbe23dc2608509135224cc40a8c23226e305a209c76d0e1e1abcaed9043077e1e4450383072319104616682d51eca3e241268da087f70fec00d870f09c6136c35792930eda1efc3378bb1081f56bc1828fd91f061eea201caf915522c04abf8a4287f7008c3df845100361db496143eba4c6109c1ca8b4a878f44a49f243c5939e18dc3cc8be887871cb4a4581da878331cc0488b24877f5bdc4c5830701b64f3a12fc77304bd0ef63b686af04bd0a6e35a86c50535075e52380fd03ad0e6e28489a91266068a14dc39b05350c365ef830c873b1f6c06b848126e5075e0eb8066873746c432a937a87331e24b7b433f88fe203a19bd33d16750cd6a3f869c853f019c24d920b053d0bfe2de85bb10210aae35a8d1285371ad43c48df90e06534a14ad73103c90a363c8878f01b90a0e23896c2847f109c92a81e185c6070e2a0912a833f17a45338b5882af055c56c85e315b505fe0d5801a82af17842ef8ae282ab1fb44d48bed2a922faa0a8c61707bd053e0e58efe8297104c54941478cde3d1a0a1c7b70eda312c387413f9656024463b406b881e3122032c72d1b62076a012c0d701b211cc981402380ca00943ec8023073210fc3e18fbd1c7a3ddc6f790212cda00b435b9037205e3f42032c0250fb2008c1cc843f0f8601ac0a1877f02a22c7c09f96eb03ba19b403290bf08f60a0c7f28bd31de104fe3e18023004a1f641cc806b02861dfc3dd813f02aa03442f996c50f86008c1cc80250fb24f040168b1f087e2a34a8e814b052a40dc0a3414ba042008a0a3d03f0ef207fc347859682872ec40118399087e01ac0a18785004a1f0c3ec902320261eec35a96c51fa1050e3e18025004610fc1cc806b02ae050c36e802d05063f9421c830505fe492c3038605228a2064961856b18221de43478ba70b2d01aeb368023804a52640128147004601ac49180b198122ffc3c48c1280d7008c01281470fba0e5c15d95370f863d64b3987b52e75008e0a38411004a1f741cb87c3057654dc1f9814b00464f8c714845f12463674704817f00d619c4119929e80d702c45fe85f3096209a420a4023829601ac01281470fba0e5c15d817f2c9a008c0f0414b828e0e5c01282bb2a6e1f741f982332e4648940a591b728e2468c44b414b833e05fc3378147004a1f741cb82bb07e654dc1198e0908221f0c7ac964d1e62468c3da869f0d721ad400e87fd252e184473d826b09823e8c3ee82bb07e654dc1198e2901aa022c5fc8cc10d9a25c445c8cc72c6e2cea0a3cbb1029611347208025028e37440a590f702fe4ebc00b87d91c8e01ac6518bf91982)))) (q (q (ReplayFast.packedGroup 6 0x20ac0ebd6cd0d56075c25f482b90563b64746482b880e3a32057c08f00461bec3ef8745015e2ec4ada882b03ce37c4239849c90571bec272846d1056397c79f8f4f1e3607c45548275156120ae431846c83af01fc1c582e0811f20ac37d866f066a1f7c3a28e552d9a1aac79b85bb1b82023c0eb85da90571bec41587df0e8a019c2728f9b0a2e14a42988fa11f56376c2dc889781fa176a415c6fb0fbe4bd237fc87716a22dec5a589c914a51ae636086fe85f31ae417c47cf8bd646aa3ccc67322bd1b763e086dc865b1abc19642f9874a0be23c2c3a7259d1e0e83295148eff1f6c84e4767a88e4dec3fa8aae8eb718cc244475585fa383ca52473983962d4238dc2751e890a5617e8f7107f6278c00e802123121c6c3db8295251d1c6e0ba90b10ac51c4e31b84888e071f04381438185fa465cbc293c70b860e02381c77103011bfe26380668dfb0dbc24f43a987524f0237dc06b018a00620a1c7df102a308c31690da803301ac0a1839b00311b5640a9049167115a622195868827172c34d439b8e7e15a415d959705ba03eca1a406b80d6104c8ac839b0286008c8c884130b2601aa209c06b08261b3622785598eea263a209c0230286104c03580190d8a19ac40a855912621b52362c4432c91104e209806b0d871efc3b6967e8cd302847254559a9be20543cd91df14ea2d84207cb73186d0e6e0358019081e0e6c2ac86730fb619ac19087bf256e164c33484e309b649048ee80290d6639b40f586bfa2a21a722acc67306421f6c3df92b70b2619a4723910f0c16054c3dc85591fb11ade40592272735164e2c98b4c87370064207814307860e6c335cc091fbe5abc23f9226823f110c1cf81d9027205e47ee811e8ca3039c864440f80d600643df876d081e2a34221844f0ca2104e5d88412881f1c3c3b6806b0ce6050c00c87bf151a4adc221844f169a104caed904318123f7c34496af051a48d407e81d328761ce416b406b8286008c207806b232119463ed87bf0e1e1abc27184db23ba25e42f687ba8b030ef42c0866f29be2054335440f8ca2050c531806b8032103c60992b700d619bc0a1802307c2537c40a879b0cd7477c34b8c2318162d8461b8c2d072619ec2f186a91b5919a63ed839f08f24f34aa8934d2341194600c840f182601ac0a183c30a12269c49e866f0fbe20543cd90db0d2e308c61b8c2d0cf6368a1f0c7db073e11e49e6955126e605e41b483e08a7f591c960440f80321f6c035814300461efc38786af09c6136c8ee87bb28ce3f6460182fb081d01ae0a18019004601ac334853f077a1944a6f93ef102a477c6098b61181630dc61683930d52072c59c8b0d130e57fa328c441182626b229fc6690286008c06981431672008c0a186690fbe006403587750ca21c3c26086af07920f0c9f788152322477c95b8c2316c230dc0c38393208a04c448c89371262244c49e8fcd20862a4486d81e309f23f4c719853f1cee03b4bcf46698286008c1e186048ca30fec38746458bbe5b82312c5e32dc118160ef93ef102a305c2448b6080d701ac0a1801918261f7c99e90db29be4fbc40a86d5182e302c6168937098a02442a492a68737077c1cd43bd8f921f1c5eb840b16f1034e069840b061501ae0a1802300d60ef43b687bf08a2521c20943bd88f20062035c01900d6006438790430f7e0e7c3ed8fdf077916663da89a51d0516062c092a5257a12bc3b341779d6a06fa0a1c143003205dc23787db292a0d8c2cc8dc48bef19dc0a982148be7521427945ef8ce6112438d45998fba1cfc15d956f228915f687e90b28ad31cfc6df4559856656ea234c4692cc513ce339902b20a9117e3d787b708de0f2e714937284ff1ff42514177803211bc25041438032050c5d8870f09b619bc237827e82872efc00c837108de01ae7ef84128033006424d81428033050c00c80230f7e1db4a7a87a28033117c0bb801b0796117c1e18023028600640bb801b14e201ac5e88b4b0f362e5422685091df626a40908bb109e501ae0a1817700d6006a22fc14302ee006c3df8673282a00645d8814302ee006c01183c32bc62f4400d8b4b0f362e5422f8efb0a12048427989a882ef1db400c81430f7e53d44fc401982861efc33980190eea05dc813801a82ef05dc00cc1430032126e4e1801a80332ec400c81430f7e1db4a7a8a8d0886104c5388a628033050c3df8019089e29620bbcb15028501ae339871f206500665d8814300d6006c1e187cb0fda269c49e88d31352254449988e3210a008c24d8391261205dc53880192ad213ce224895111c619cc10781c10ad213cc8dd8bf317d64d045f744f3963a2cb49a08b2880330e4484286c1166e288465a8aa519564d7c091812b02d2178ca9c8c6b0c46266c13684f909e600620bbc4490ce615649af81212d22083c75a81c102ee46ec2b48bf30abe2fac5f685f71fc115a62248673041e11ac81981d525461a2c17f939a82ef04843398c9b025a05dc552449b88922e341ec849a80d7050c33987bf0eda1c3ca7a8bb1151a300c22184f5082629c426d806b13161a74a05909503a60b5a2afcbf31dca2fb22accb37163a2c8c59695dd133241da244c131273a532c3f6445f977218cc5d7415191aa0542152c2a50fd9116e09896452e6d10fe40c87890fb2511c90093ce82af130422f41438286) (q (ReplayFast.packedGroup 6 0xfae3c487d91dce511a0ebc7c102d619d43b793a70e96571c28489a911c625445588b5116962dec5c085e30396225432683eb0d3e075a23bc2750f390c2e185847713ae2c8c2448aa888ef21dc4d4879b035e1fb2185c30b0d8214245ba89a92726019a230c8f9227505ae360802302d5099601581e482d750440b590bd04ca05ac2308477011e09ac5d9839126fe31fa230c26502d6118423b808f04d62b5c3c487d918b64804229846b18f243c45f5446184ca05ac230847788022eca230c08f04d62ecc1c8881718f909965b7816b902a05aa0b6c1db0e5a2ea471f95391bf2316c46382a308a64ef20b5d41102da1e8c0b6826508c2023c135801b13f21e6c1c89539102e23244668c3712da22dc0d58c5b0d9e2c3c2298c23099a130ca8c83db07ba05ac128446196c205b6132816d08ee2efc200882b0dfe118223bc4770dfe20aa23bc08f177e09ac3f48b7515f2132cb048091271a2e042e596ae852b014c8d6815882db05b414a43c587262b720b6c3c5011e09ac23b816d179a15441c8870326fe330a0b6c16d10321aac24f96cc8aa332a459a887713522d542844477902e0e4c1c889b71729100e78695ee878b023c13587132a7223344b686b90d9d0a5614a83c5080605b45c442958f8e023c13592c712da26bc3f683c508062f8a132d4111562099414a8401081a1bfc515429595620994047826b157a0e441d8808f0cde09ac466896d0d9e130496086130bda014c37f815884cb023c13582950802099214ac08f04d60994a9c88cd12da1b3c2658ade84cb2adc26586cf12de24e40d38ab883af15041718768811f023c37d93d9011e42f414a826508ee1fa43f1808f03ae503c3ed8551102a19bc06386fb0fbe019c45088ab9f6a206495b88151e32477c34b93ef185a072c33d80dd2c7e059484648a18cde1a5c61b874523965802436c47f056e4f341b182d684cb2054011829503ae023c3f487e310da3c6405891df185a4fbc59c8c2316c2099458d94df161e1dc422e486d8046075c063808f0f4b2ce461b84cb0d422734562902889ef4adc3ed828d10164f34345945688ef0a540478023232111763ed878905760aaa14ac295011e42f214ac02308ba13dc14a81d70fb6154433794fd08ee11e49e6877b018e023c37d80671d12131caaf82e312d6537a14ac81503ae031c0478295267a2d8443b89a90c3f050c284445d8f4a187c22e808f03ae537c35180c70cde477c436939f12ce25c4468910502421e6cb7085dd0c1921b62608c67258204842ee9105118e1e6cb704631824e18c43e48efa8f4b205430f845d03ae031c04791df0f4a4fbc436939f12e22344b608b3890db132c59c47a5982a2b2460984cb02624cd4615461f902a023c5b0445d902a11722a8c7c10bd2299c584445f8d6a49b222ec1d7011e1bec22f91df16c20e4c3ef879b018e050c3f689a911c6117497a44f78df6023c0eb80c716722844319806688bf023c0eb80c723be4cf43cd8b6104ea050c84c41aba40606aa0ebc023011e1f7c47b81d6880b10142008b66880b2d5c2028b4283af023c85e81d70dd2008c047801b0e8e20544fc93b116c21f2c62d93a50fb24804229867b184630b42f1845f0e5a1f946fc8f13054613c458588d70c3d117e04788151846008c5b089f90f962d6c59c845f267a21dc4d481430fd9117e047801b052a05fa0ebc08f217a023c37d88ad011e5074011808f0f8e1a8440a89f927de2d841c881d71672503c9188c2d0bc61e9485288d1098215420ebd73726c613da047c1b1011d04ee23792b7280a4f9cb9280dd0ff204ea0d8c46f256e4fe20aac4a127ce458a09dc46f0fb64e6405794950f220adc22f8b98815f0aec4ca8c89301d023e011808f0e5a05540eb882b0df6023ca0886fb0e5a2a7c5c28aed1792329409d80af024e18c488f88cf054621b40d8806d05b9055604786fb02aa019c39a846c82ab1bec04781db0fbe0554455803082ab023c0ae83890fca3a42047c155011e1bfeb6686ab0b76127e44b8fb288075b3435585bb177e19bc19a802315622dbc57c80911caa112c0cfcad52985023e37d8023011e29745ae8a9f015e329446886311ef1023e047815502db008c0b68447070a1c0c201882b0f3619bc3e0819f089a127c3f68473135242144508aa515ea467c5e84403804620ac3cd8a5316962f8c3f689a711a6127c5bd845308d627245a8416d90561e6c0b68403135211343f644039056421443b840282db20ac3cd87c114a62be45a58be30fda26a44d3819f11a624f45bd8b8102d2178c310867b0e7a32cc22986fe82ab008c0b686fb08da05b40aa84010e272efc230cbb917662af458084cb026209d4a86941882ab008c0b686fb08da1bec0aa8023011e2dd4455806716f62c1c5c6416d8df61c4c2308c9315da05b424444618df61c4c5df86fb09ca1e6c43181af1e96118413a8be9164522ae5df87d910321e2462d847308d6494c95186f500fe2374416471380462e141e2c79b16ea2dbc5ad8b7a82ab008c41580230df61e6c1c483c50e2656d446f8efb02a922a622383d88e27324c54f871315d922962358c5a878b2e145ba8ab116de0f1452948a18d4625a4842939f09825384309860b13361be43dc83930722284c5ca40af953e2bb45c2919f1791023e5df80af011e008c37d87df0e8a) (ReplayFast.packedGroup 6 0xa7e44b869c85371b040dd8209027a0534090907f014a008c95b866f0d2e1a2c9978fb501ba01fcbca82d70e5a09ac1408fd90dba4b041c784c10d9e25c446883b51721082695b866f0d2e1a2c997907f260e1ee42f685eb1c52082476380dd05761d1437142098cde4c1c30985eb1d8e3aac27441bb85b208240a6829b20fe19bc01186c1256e1a5c34581bb00ce1d148e585e5053e0acc15b82a107d2037214fc023053e0b7c2018897061d179601180670e8a472c2f2829f234a3dea2f2c02308060b3c52341bb8cde1a5c34592b720fe008c15d8fb51e320374228807f03761c7c16b42098cde4c1c3dc92b70d2e38a4345820901b90a6e4be829b0231156e1cf847924cd132e1408ff8832719d470e819289030aeca9b40a58362029220fc46f1fbd0f8e02982a082f7155c13340a5804602948c840b18fb611e462a40a580461b0403383e30fd202c405280c702f50f8e05893ec85171dec4b0417b89920a2a058c6c100ce1fa440a80b1018e1f7c0bd874a85b3510c1d092b71c520a4a14fc2d905ba37ec03f921307e105eea2182b307421f3c33a87dd0f3a50f4a9b872b02f60a4a14dc14924ea2704b3e897d2886443c3da807f275648cc0078027060a47c2058c0230162029406387e9167242f4265828ba7ee4cf436a94d7283102c601186c10fbe02940588119011e06ee08c866f08064b0430985eb1c3e095c12c89fb1bf64b042f587b9053e1f044bd829b0ef10466337814907c62702058c0a512fa023c33786c108064b0430985eb1c3e09644be86c1014a023c20192bd0cde184c228828b2f1502960118f33232206ec3ee82bb27c6029436080b1089e2d3c08c85e524ee5a2c8c3914b1909046605886c1169e139408c828f00fa19a208cc1bb01621f7415d93e3014a046436081bb169e13940f68187014a0c4406392b7250a120403f88ac816306ec44a855b016106ee0dd841f0bef4b3409c844f0ce6029c10881010fb64adc45584f71c5219ac9b983e12cd5107e05281bb0d822d3c06384e510c635f422786730fb64adc54690570cd60f849da83390bee1adc3458c4c837706ec33880a5256e107c2fb957b10ed107e135841e8203176404f83870201107e3608067256e06ec3d280d30ce202940638d950d2e263434591cb10ee3f3c066841f0b0213dc58387a28f4b0294194458196f6102c61143298f9e19c495b86970d1621dc71485f7051e47720ddc08f05020a3c0dd80c701a620543d290bc837719bc7ec81bb29ca182c09e9245096619bc3e0808f0fb639b41cf85810ee2415c1948768915b026ca3d48ab8f5a3fba240c6c100ce1ae424047a3971a102c5ec8ac9182a30041c984c9123117de15b8fb0898f02842fb405980fa0162240c4c709921202052c7a329e2008c0529190914f22543a2448188162db2052c7a3014a0aec78c848110323ed45d88c4c898f13242638c068f473ccc3d148a1806650323d1c02323221e8c05280b1112b0aec24088191f6a21de34780dd265e027c08040b1811e09ac01180d3018e02c440a8a788fcf05ec0da47e382f606e23d1c55b01491cae06d836f0a161caa3cec2bb2a5a39ac1d094888ab702c433787e30fd222aca0740a58fbe1b043a24059814a053426f805889af135ca31855b1449120624094a28e972284a07472f88f2527a389c40b1596308c5fb8c168e0700a41d082b32c9918c60a4931e8be717cc2f781428be717bc3ef8d6b02fe006c2f9876f279243ba2f9c6c125e915463b786790886546c2a845ef938605fa2f3c679089240f445381392cd50a7e3a2829e87030e0485445e5828a58a22a8c55d2be513366db85d71b75130e2608c6684df09bc5c144778bde17cc0f5417f82da1f9c0bf430b80464fda0bfc16d02fe008c185840127ed0c2e4fc817f804656d40bf830b02d505fe0b6817f080211dc5c6816d02fe10043608b7500ce2c1c5bd4477977e05ac0b6817f08021b040338b7516f6132400b89cd171110a63b7828d2ecd05fe0b687e902d605fc185c6ab2d9a16ec2ec868d0303494c0aa417f82fe2efc5e28abd16022ee458d8b4a82ff05fc0b586892d5e36dc2eb8be124a600940aa417f8e9605aa0b6c0230302006c360817f0e5e20549fb8c37035605b413a933c82ff0c2c23b839102d6060400d876f0e8e05fc9f788150ce213343e0909724f24cf413a8817186e4ec487084292bf905fe185847707221f2c0c0801b02d6130c40a874b185a1334a0790970bc611440bf8c370d42207c85288d109824d7c0908db8899b205460b81df0911130e0c093ee88ef06049fb430b830227e2137c30524d106060c0873503af1b040334181804605ac18587c103ae1ddc0c041d7861609bc23b89b703ad11de3e487cb08ee2bf20ebc6c10616075c0b5806704de19d41e2961515522ca458286310c5a3bec521812115aa09de4e281b884df0c2c4db816b03ae2d2cae386a30ada27a457c8b7b142a279c5a8850921860bac1ca89a904ee09bc4cd89830bca179c2f1874f2c3e4962185cbbf06150fae6db8dba83af2efc18586c103ae0fac0338b3710ee26a4655862d0a110fae0b586750f821f7c360876f274e1d2c2618b0515522ca459681cb0d56019c81283eb0c5a1d1479044c382d61dbc360887704ea26a41e28509102e0fac5aa8ca883af0c2c5c68a1503ad))) (q (q (ReplayFast.packedGroup 6 0x15562d1856f1375153e01a8e7e8a7f217c482861d0b625e9ca30453d807201cc5a080e91e4911a620d901c88171e1cc0e88d888131e24155434b803a0d2a1fbcdd3185104a6094850e87cf36f478885211e1d0f861e9815923ba4f4a1decde1261501ae03583ad89ba3a3a1cdd43300d50cd63d883e6865b00a400e82a085773d7c2d88f66856702049ef94648033008c00c42a398ee189c622420d8f7e083212fc4f90a7906ee3ba86af21ba1b4c868413b8f6a523c7ec40b189c63f62052c291264a1bea00cc01902762efc2c08019014a0a4406280b1177e04ec37d8b9d03760ef49f685df041217dc40a8c3727ee537c8ef872f0e2506ee0588019014a0a4409d81bb0df504ee058801920fe02940628caf1722331463787cd0276327c2ef862704be331c354820917f20e4cb70830f126213142fe8c830bee51e212fd07f195e31bc64f8627018a331427c87cd0522401ca4584c10e5a1f6c27b8101070e01fc64182d72bd60a8c75189370cf625dc405877b055d082695b8c0f07c106ee08084f682771dd4148853f09c6136c24a91dd05665a64179866f0fb625ec34b83f307ee0c8c3458fcb23f5034e27c84c12ae60c3c1d68f50814b0064052907f177e03463718cc08163006406887bf0eea2a5400c80d1016222f408f8775088e0e1449694c72e7e215c5689249200e11a2058c0d100321dd43df8a9501a222f400c867101a60a4451484ef168a05743ed92b701622ec434b870303ce1a2c997813b13620cec04f93d710da037209dd325065a016a08fd1910375034e3ba87bf204d034606880a520fe1022068cf3300330e6c12f80d100320a1414b82090ce606c4069868918125abc59792351c0216f444b866b0e7e5e52069d2b70fb60e6c12f80d100320a5c09d820901a60aec39f95970d5a3c649f1956f250a4b1403f86df1dd64b4cbca40d381a206c412f813b0736082419a87db00320a1413580d3018e047c59c93f70a9e13dc357876d0fde2f7c1dc807f1806150495782c705a21f7c20590db217a477c2c08c2d186e131427c8f8d0c063dbc79d90ed20d503460d8825f02760e6c104833501a6031c2f287db1762034408f8b3927ee153e1de840b183616047648c3718762f6c27c86a90726319219ac335023108261cd81b10276097c104808f052e0a1424a8b3901a6023ca9287df27ee4cf49f790db217a04c42628091001a2a4472e44958cde53947ec84db0c1508261cd81b1027617942778208873706c412f80a527b104ee12f813b23210cd6339814909ba184a15bd12d0df24c1a145c2d30dc9097e19a879d117a06c43df825f0fba0aec39f959707361ab49f88297050a171c5bf802f218a12b436f87fb0ffa4adc942828b00fe1c7cbca428b9f6a4adc1458799056d097e12f879d117a2e4212fc7a3066a1e7445e81b10fb64adc6578c6f198a327c61f85df0f9a189c27c825f023e2fe41c9854f19061314751936f0cf6125424986a910161a6c6639313051a03fc795454f97f233146378caf09f22cec3ed877301a214047238cc705d63ca212fc8bd195e327c2ef8c3f16762bdca3c82091906131424a9384823f19cc95b87bf073e11e42aa96e9023e110c3b6854e81a32ec4ac787730fb61efc27b86af13d602742ec94692116477406887bb023a41f2104c7db0f7e4c94228839f08f2303c104855507ea1abc0bc825f01a20b1c6d842b7949a0adc514815d14761d9a280d2b91b8255cc53643358f3a0cd43ee82bb0e7e55bc28092c0866b06c483f866f0f3a1e8c2c984ef0d2e0cd48e58c3f167632bc57b8c6f198a320c04884f9092a38c23d1d07f036206ea08cc97d02311e76052907f19811d9e048800d104e44d4a9282e08e971db4a7a472f8d5252f22aac7db0aa91b8e5c286d5881630c235bc73f2d4119a635784dd0cea2e74ae982971fb2430426b8e1e8bcb1cfc35690c52d3d15561cf8479079513be3e78f8f2a1e3c0a274c9ef2ae61b7a265c6d10b31083633c820c896749142cd448190323132201c789105902c62ad80b08283050410a412987a62ba2052c12902760292145c2bb00460a2c97d974d05b90e861d084ca87d31a1c2aa8c5e87cf1ed43dc8f58814b41fc05243a38e620b62194c81908ba1fd419440a5814a008c09481ba86530aec3ed845d22821e243b891870f261d9a15bcb112aa62bea145c3a3021a12020ddd58b172104a683f81bb0046029415b839f1e3238a4360806708f24f343bd87db006237142ad828b19322ddc592812919190c3e3139602856f0adc83f81bb014a1b043ed8067193e0a2e2648caf198a189c14542b785760adc83f81bb014a1b0495b889500ce20647da8269265e037403f979505ae1cb413586cf12de24e464f94b7195d0b662ef862727410ade83f8023014a1b0415b8031172206ec83f80a500460b646628bc717f20e4c65785df171d0b6683f8c9e856f41fc05281bb193e1b0403384c920fe008c5e38caf296e308449b872d12da13bc715412984ea04a214fd3e725090a2e27c87cd208a3a8c49b867b12ee0a2c405429ba30e2a6c2ce42098fb61cba0ddc1b120fe1b040dd8209114e0ca2104c66f0fb61a5c34592b703761f043608209029a0a6c15982b71c3e3f6406e92c1211a12cc1f38e6c853719bc34b868b0d8206ec14f92b7265e41fc14d874505bd) (ReplayFast.packedGroup 6 0x32c06685b30b5e3d7c7b0868f277d08ee41b88c3106220f44198f57069e373c02e8f431f4a20948b983191d0e15cc0f681f106ee3d8477e823b021e441c7f485b51ecd097607f8f57069e03f46e7805d01f238e401980831e46037c69b946b1ebe16cc7b28525264220bc418883722ce258c41e88c31eb6087c10c821b1ece3bf4765825d1e8645cc18c944e84bb03f412e81bf2ce5097608a80fd0196520471683ed24e644c412e901d2216195c20d42139e46373c45d819d232a3a1a0ddcd031001066e96393632201040610982e30335034e15882c080d30a440348e8f264a1efc3ba81011e0a1ebc3f8829129160eb40628e8f1e0a1a7c06981df064632bc3138c9e81a755cc22084c10046034c7e781bb0036331486d8fbb09f20bca069c4c10622076c6628fbb0646405c64f8b91195e034c13e41bb80323eb2080c447070a0dfa034c0c500d21ebc3578101125a0fdc17a9052820303143a183cb198a01a436886b10d661abc3d782910eea0c443df8427173a11fc338926f17423eec0dd880d10164804199867b020106ee1e587430f7e49bc7dd80c50522109c5ce847f00d21abc35987af13621edc18881bb101e4dcc33d868906da0fcc08041bb8da21abc062836f0f2e03642e185bd249a06ea199c1870ada0c4400c839d05aa0b2c199887683771acc3d782910376446c16593e325e511fe2209324884f008c3a1811f07960a441068f8f0046057451d83f9968a3a421fbc6b30d5e24b4b31973e8797031403486b10a1e1b4435986af0f5e1edc14883f1003600641e582d507d30fdc0b343cb80360f2c1cec39d08f211fc1f496632422446c3cb85c30b7a49321f8c44726490fa611b847908fe598c19d911b013e1e8c06e85c124990da61fb90da835b189c2024069852206b4034858d14c90bce20282f28647111c86d42f3991a2fc413e8b7c8203405c22a8c9f19723b8c5ea4069818a0a44191833b00d23f543df8775035a0dfc3ff82d702025d4a12fd0cb2645040608080c505220c8c19d806907d21efc3ba81ad06fe4a4c3a1872d041a008c179833b0882111c3ff84c115aa037417b8369003620447dd868907f2079c2e583f102ce28fc202862704bd0fc600d84551c41097e3998167147e101412f8a8085e71ffc56a90ca80d30a44191833b07d21efc0d684d9252652443a1820d0046109c5a2810100d25ec43ed90fc80d301a416687e3219603741f882f3279501a616b87e700d1109e148833b035a0314ab986c1003215b42138e531e9a3e24003824d104a03947b2883f06ca0b344198dd900ea27f495b868e87d31efc3ba8291035a0c8c1bf84410ffe08342c8865f01b2036c34783e913bd197e2ab91751315164614881ad0b1a1efc3ba832328960dfa1f7d47917210dfe400859106890c8e1bf83ef0cbe4cbc346869106462042348c691046e19c434b4691a65e0fbc1bf865f8eea1efc06c865e86470fbc1bf87750f7e0c8c32fc67110020ccc06a432387de0dfc06280d90f2e44ac191932487df0e1c14881ad0eea1efc2c2857f10020c8c1f787652d760a321f7c0c507de170c61a43ef8f7e0a440d68585131a136444a837f070a197c40883ef0b821a44997465f8f62201c90880d9045e197a44ac37f018a4dcc40585c1046e4cba43bc8771bba10e472b4877a42e10e472886f71c710836227820c90db08744b141e1ad82231c83488e124aa07849314863a32e383c955474b8f7e1d2a0e1c2e30386193242bc0e9236520b600c8a3e880b00642028b7d17860ff461247e5a12a06e409cc051212a163465b91530272052427290dd1e091e9632c895a8f4716eca0f479d803e367a334c08723c9138600c846d19811376321867e88231d140188e9287f71a2c34c42b7889208320b3c7a321b6059c4e18ad283af138438795d082cf1e740eb866f0f82059c62187a300ce316486d82b7118e41a45d886ab18ba19ec74f85e30c9231ac0e5876d07f50ade3d187a518de07b40b390db03ae023c1359523076244045d7838f17ce4adc20f82b71425075e62787a318de07b40b3808f04d61e9409883b7119e24e45fb8c5882cf059c42b87a318de059c62781d718c61cb406383c30fca076a0b3c1d718c61e8c63784dd00ca075c631816708a607b433a87730f7e1e943d18c6f0f36436c20893a702962f9c0908efb14b61132208c4dd0e1e09ac33a87730f7e1e943d18c6f0f36436c9d38be718b64264334844c82cf075c63187730f7e1e940f687a3105a1abc431867509ba4a4c0b3826b18ba436c9d3841090c720b40eb8c630f4631bc62788570e5a031c1e187e59b622ebc13584c107221f9448c48578f4a1e8c42b8c6e905b1e943d18c6f03b620b442bcc4f035e1222416c7a318d6075c63187730f7e1e940f686750296048486d9027274e2c645f382eb0fd3536488247a58f4631bc00c8401175d10468788be687f74e9c5f341738eea1abc59082fd0e1e10440b983fa8f471f4c95a80668f3b008c5b447998d5a1cfc3c3cbe50df51cae1b5872a8ecf206495b8fb501b91cbe890843a8e271ba46e1470397be4382369c233234519ae2f7801a8c07006439945fd84b2008c1504381888211ac1c087548bef461c6e095730b29177e96f850a8b6305244be92328673013c7138eb306724002241c0cd0196120a2c0c7092625)) (q (ReplayFast.packedGroup 6 0x2247b041a98b2e444441341a18c2a18647b385f11d9506560d9909481ef149407b415f9e463b2c10d80e3001204f40a481bd05a60b547a18f57007a209418c883f1076431c8679167069228f47ad83231ea9045e51e8efc81ef5d54541400980123c8a07ac15d02b2044c30540bb81ce173c04a40979b9e14dc7b240938aea2242004c0091d0e06847b24009812e373c0c380012d91001e011815c8007008c0af40018196000c3d98f23066638e407a8dcf000e07b40008187033a084c7438397009a0f82000c3331c7203d46e780011ece3c8c0498f63079644949c78838800f0ccc71c80f71eae00047b380931ec6169c1e58507066638e400380f71eae03d40008f671e46087c0498f630006037c0658b8b0486122c0c38f5b07ca084a003cf2301ea037c76588bb10a2223441980ba8003000c1e5809301be3c8c18380011eba00246e782630a7a20d4447824300023d741e580930012098c6e7853d107224bc41a888f00063c8c1838f6301be001c71c80f71eae174c12382f51ed5001e0008f5d0796024c00482631b9e14f441788f9000e3c8c0018f63019607c41798efd1ec2046c0f286412075001e0008f5d00063c8c18383cb01263d8c06f81ed000e07b40008f5d00063c8c18383cb0126037c6e78263238614f2088c1091d95001e07d80f51eae38e42ba91bd10822114447892f1c0e3dac4048f5b09160912000cf65022e373c07a8e3901f63d5c0018f23060e0f2c0498f6301be032c08881ed03e20bcc77e8f6103525e842d18651083210c4000800710523d52088c195022e373c07a8e3900063c8c18380931ec65d3c449892f04b6044425684af1ebe3d842b88b9a84b7024c7b181951e46000c183974f111620f408b8dcf01ea38e407d8f5701be474c04a825b0ae212bc7b04307843a086c7ad8e2d1d95044607a8e3900061ecc3dc8d37007a00ec7a18e870222311a0cacf2300061edc3d980cb1a6e061c0ca91a11d95045e79180931ec6033c08b8ecb1eca0c1c05e8f5e85e707d417943078c32214a08bc06d0006045cc078307037d0eb67b0808922cd0c1e00180cb022e06141cb8e2d1eb63c8c1e5805523ba3d9418381ed2f62136c0334307843a024c8e28f6284c7000c3db87b3019634dc0c391a11175096e00180cd06220c6418a8f431eaa096c02b9121060d06a600187b70f661ee40668d3706220c548938f548177373c1e591248023008c0b0400388363d747b284611b9e0ccc71c8f230352024c7b180f71eae01741f983cb01be032c69b83ad1ebe16941318f6b069e174c00897af124e3b2c0018035006e459c4b194811d0e3d0c7ad8219021a0fb477e913114fa195c05d42639eca11846e78f2303520f2c89283331c723d942308dcf1e4606a407b8f5707e6037c41a888f1012098c7ad43ad875a106e7b284611b9e0ccc71c8f230352024c7b180f71eae0fcc1e5853d106a20e4447892f0ba63dac20d80c31bbe0bd624582f486ff168c7b043339e4611846e780331eca0fcc1e580931ec64c840d48831106a20e441e888f125e29ac77e837f1eba0ccc2b685710a190cce1e580931ec6037c0658e43012a173474385a306650dfe2308dcf1eca00cc1e59321107224bc418883d01263d8c1f980cb0aea46f42aa8e4306fd0bce1798e8688c30fcc004c3cb01263d8c06f80cb01ea38e479180091eba15d426c81ed03ea07c47438efd05e61be47b086410b46118481d44d981ea38e40498f6300123d742ba83cb01be46f4422892f0ba90e762c08f68801300241ce8f5e801303d471c8f231eca0fcc0498f630b6a3d74004856d0ae23d8425782e50f4a190477e81f1043213646f481d11d0e040c0848ecb0366603a26cc87b125e3862004c0931ec6169479180f51c723d941f983cb01962e6c495892921c6245c41e8e431d0e136400484ff0c323b2c0d991a289b303d471c8f231c863a1c06f80cb012a13640f685fd83e2190437c8efc8b6b3c8c07a8e390796024c7b180df0aea00fc5cd892b1252438c47f883d2e0e466490a80951d9617d474381ed28e5164677e850d903a3d8226cc0df0196390c04a8e0506fd11fe4048f6a885719049e744278c2a3d9220dc3cb01265f447b143f7a30e3d821f9c0930d350f2e0498f631eca14747af8529075b3d741cec0cf01790dfe743833385e63d8211dc1f5216a5b42049c0f901fa38e46e7823b0126479a191d3151df90ac62fe8f5484bb14c429d85251eba3da438b8f5e8127024c7b58f230562087c10e825c85eb20247ad42f383da07c477e810f1c750ac607f8f5701fa373c11d8835111e3c8c24b8dde84fb3fa477e425d9eb620247b3423b81fa373c791809783523d92049cf6504ba3d7407f8f57069e03f46e7805d01f238e401980831e46037c2989321105e024c7b385b5043e258a049c0df01fe03f407c8e391e4609747ae8dcf006614c4990823b106a223c418883d106606a402e8f57019e033469b80971dfa07c410c8bcf149602540498241034a441c7b08f550ada0c442458e870b66195498692611eb6014c7af842b0ec21d642fe84b50a1a1b7a04bc831107a20bc12e8f5d01fe3d5c1a780fd1b9e017407c8e390066020c79180df04fa459c4b18f5b04363b2c08a80970ae63d8432c96fd1b3a07b4525842f1ea9025e04b8095062a07b498a8f5484fb) (ReplayFast.packedGroup 6 0x2400094cd1e463bf43ae8f67301e06cc6e7803901d201cc418883511fa223c8cc8a6b0ada096a003c0030002001c01f8e39212203cc765810d275e5eca079cf6500aa3d7428b815e807f3d9402a8f5d0a2e05c40038055011619c47b28f5d0a2e04442ce877300cd001e7b280551eba145c001800900021b2471c80f31ec215cc0038ecb28e6373c5e78a8301ee20bc30a88f91ece381479182350bf9001e0798f610b56000400186c91c7201547ae8573007e129c7b28517001218648ec9035120e242c32088fd0e1a252400384d1147a18f477e817f021e1be4a5781e881e7000400186c91c7213c47b2800902223b2c30c80f305763c8c0b190631df9058e7628a6a82233d9402a8f5d0a2e000c00494731b9e2a0c41789051be63d9cb7e83e081e7000c7b280551eba145c004861923b2242c3868949147a18f477e808f021e0c1a02ac0550ce218240018023152101567b28003001200040798f5f00c6282c7b18cb71c72020c0888f610b5601540ca8dcf1506038407b882f106a185430c81a1111e3d9c76585bb046a3c8c7d98a6b1dfa058c06e8475068e21b47ad419580aa03cc7af8a0b1ec63d940ca81719d96057e30c8c5880ab03cc7af81111ec216ac0018a0b1ec632dc71c808300c601547b280090a4a148c6e78f69032a425416982d51d96008c7918f431eae186410d803d063210548e98f5b03e23bf4a1b822f0df2057c6d986870ada225a088c001141629247b1410980463bd2079c0551eca000c00084ad021204446e78081048a06cc765821328d63d8c0798c5882230444a358f628223044471c8109095a04e42b8901b1ec104e60048f650a6e2a0c41c892f106a223c07080030b9a169c2d18f671ec23fa41e58efc8223000c65b869c821312b402a8f65000600240008029020604340878ecb1dfa08840848e3921221b2465b821302e221a449781111b9e0204a21869b09d603148fe4111800632dc7b180010d923d94076853702910426256810d1d96043c77e822102063d94004821302e2433c44683ca800b000c0048263168244cc4dd4003acba04e47ae80051c723c8c0ff8efd043207b400480031b9e00e40748243111a20cc03985311ec9000e0028e3903fe3bf4103804d03da00047b280030b7202040d98ecb0bb6042469b85830b1e3d848008f670c86185c2d6867e80073d9409c8f5d000a38e40ff8efd040e19cc69b8f5f0a2e000c2c1858f1ec240047b386610c2a2b0a001c1391eba129c7b2851700c6001471c8f2303fe3bf410c8085040e01340f68009000234dc05682011c360cc498b90011e863d547b38043049e37cc3ae89070bea206c0018110840300240008f5701de090c44690e31be612fc7b34139800a38e479181ff1dfa08640f680012cba163498882011b9e04e416a81951eca3d5c2ed8ecb01de16ec0848a011ecd08067af800901d2090c446888f106608047a18a2f0a4a3d92100d1530b1a34dc383832b06723d5c7aa82bb1c1905262b6858706fe1732002c0052cb90516070800915060acc41a8f67111e4522002c1491dfa080479180051b9e05147ae8f6501c207b4004800104524c447af8525150620c441a883d111e090c8c1821d1ece3d6c2dd820320f63d545258f56845300cc0708d370ada162c04a900110823d9c447918282933c8c0028dcf0066038433981ed00120004535888b107a02542b6965d097e1a5a04bc0971ec50016002965c822f086c428861905e62222002c1451eba0ccc7b281ed0012065484a8ecb02923c8c428888d219e00147af84ad0452084c08b4005828a3d740ca8ecb03da00241998f2310a2222c41e888d219e222410d805f212a052400089c31eca020c30c8171000a474c04a83110ada5af42578f610bb616ac06d85bd12c60e347b5834f1ead05161998f65098219cc69b83971d9605141f08dcf000606cc43783350c150f8677e80090a622a0c41a888f079729ac7914145872e3b2c08681ed000208b41008f23028a3d7c28b84a7079615b42ba85731ec63d8486983e11b9e1cdc7b3865903d657dc181956523ad0f860d99672879700fc00483231122373c2fa8002828b3c8c1cb8ecb021a00fc0f68009000234dc1e5856d012a21044478243043e08747b38f5b0b8a4b643698e2d07da11d40a2960d097221e45fd43cb9e4600fc0f6800900020f2c04a883b108223e444782430186087c10e8f671eb617149df8203202a3d849c09866879715d41f28f62872f0e5c30c8f5f007e07b400483e1012a0f2c42043e18ae60fda1cbc9c3007e07b41f0890b10820e5c8de80951ebe3d8c2b683e58b7200042ed43e183da00241e5c88f10a23c8a1cbc4a70a2e00fc00497070a0613fcb808f630dd2030c2d98f611ed63c8c8e983111c023d5c18a92431ea90cce0718f2286472a0c07091f6860f008c83042f5868e0372179c90510be13fc00a8170856703c40048033150620c441a883d111e025497e8a6b0ada1642001c10d008e06cc0014263800215b42ba825b8d9238e2122c0232f6108a602a914b021e437425684e70ee608a433c81ff167a5e0a114c055229612b42738773004642ca109c6170a1617147b340f380be000429485350a6e3d747b48dcf0c0e182416982d50e2e0acc7a18f571ed6052479180f30b520d3c10d82291c7249242b685870ba2))))) (q (q (q (ReplayFast.packedGroup 6 0x3d8c7b28045017215b42c480c114060c0c13790151dc1030629480031d0e17e402084a5096a133c7af88ff12562e6a05cc03b1c72011404b8f670cb2367408a85c10462000475a8567015b0a347c0409781263d8c7b28009012e3c8c10f80f10486224c49781a51371025e01d8e390a82024c7b18071008a3d942d380031d0e002400081ed245615b42c38f5d008217e429480970b9a24ac87190cf11fe251c6f9818f099e135431f8f5f1d9612940bf85bf244a144c8ee944c812f024c7b180f11e4501c66e780ed00e1024e01d8e390a8200042c180931ece025c0f6922b1b9e01c40748f22812f025c32d8001007638e40498f670b063d940569613245632dc7918dcf0e6e3d72056c0970ca6000c9528001007638e42c185b71eca3a1c86980ad015651fc65b9511003a00847ae808f03c615942fc8ae108821dc48dc40ad812e000401d8e3901263d9c2c185b71eca15045978f23043e02b42b280b91b9e03a403840b98e8e0d1c0228eb5005e0c4417b824b215a3d541778a6102b102b60018e870012129425784b51eba3d7c2fc85170c2a02e204bc001007638e40498f670b0616dc7b280031d0e00249e890030ac63d747af84a50bf2145c3ae40938b06196411887a506fa00ac01086bb03d602b4146926a80773d940018e87011600ec79180e303ea024c00a8f67012e3bf432c8ff51eba17e406081891d95030632c96fd1b3a110c91940979e46024c7b380031d0e07d400a8f65020e08640848235012a216442581111eba222c7fa887322b90256446815a8127150404a80031d0e00ec7b280090002038c10f81f523aa0054121856d027222347ae90e31be6024c7af40959b9e038403840938b7e176a038cf651ec2000c7438dcf006a00240388f630b4e5eba038cf6500063a1c6e78035001201c4417890501263d746f980f681270004524407380063a1c01a80090b6e16e47b08f5f0a4a1854baa8072802b025406082df01823d5c04a8dcf0126005402b80090db6025c4d18311062a0ac2060c0951b9e00547b180c10a720b447b440c1812a373c0498f63028a3c8a04ac0151ec60b4c04a8f68802b00547b48f63012b3d9429a8166802b00547a180031d0e3d8c073803b00120b547ab831922e63c8c42191d3118603041bc4015802a373c00492f0802b05c46e780031d0e02540828ecb020e3bf4116801501263d8c073803b011600240008c6d219a01c44178831120a20f497e8f61032a16fc2e08f5f1ece109c8b4409581263d8c0018e87007600247b281a1095e069404a8dcf06462a0c2b68831214e04d42fa81f105ba139437d8743037e2a1a0f8c05709cd02560d09187012906f62579459200502567b180931eca06840d280031d0e00ec0048f5f012a15b40de813510aa2174438894d03e23d9c30a863a83e312bc0018e870f4a0b9477e86411bd23c8a0dec0950ada024c02581a1095e17d427340959ec63d7c7b280e700063a1c01d8095108a24bc5cd8f22834b14748c38f5e83433d8c07380031d0e00ec7b08571012a2114497900e81273d8c7ae80930a523d92049cf631eba00240018e871eca46f441f885901ce17e48d480150125065600091871492119a0b8cdcf1e860024ae58f56828b000c74381f50289058e10d80031d0e038c004823a82bf000c8368e868223000c74381ef020e00247b281112352373c09c8f5c82b7000486985b700063a1c43a918102b63d5c8668361115d056e10c800901de090a0acc00906c60dbc7ab80f31eb504e6257804b28b504460018e87043221347b180e9230606947b38f5d24363fd47af86410a4a211a084c21900063a1c0838ecb0212373c0748781034a21d47ae81d1021f19047fa4109800606e47658e87020e002484a8f5d2352215442f8e1501ef60647af40f381de458202acdf32bea46a2008c001202a3d9c0018e87001216f4791820301de087c77e81ef0c86090c7668de8801f000c7438009000202d424584151c72091c188800f075a2222002c005095a142c2e2869a800f000c7438009046a08c47658f231dfa07bc428400580063a1c7ae8f6300023d940028ecb020a3c8c34d821b0e5207d40f78e391dfa08c4916869c800b597434d8f231eba3d8c7b2852900063a1c2fc8005037e2b3c11a80031d0e00040fa81ef1c723bf402280ab245a5bf40d4400580063a1c0049673146207bc77e40038002000c02a8f5d000e3d7c0088ecb021a03cc7b182632d9a51cc6e78139000a38e42d385a3009a4244bd98f671ec2056c25a82871f6503ce0038f5f0b72142c0038f5f00aa000c25b92c10211011e75b86968023004402380071ebe1a6c2e28684808f004401580071fe63d7a008c0071ebe01547ae8f650006004429485311ec6373c023802302c219bc30585eb1fe500460b280071ebe01540018d3700223bf40798dcf008e008c0b0866f0c161ec43dc981d2d9903ce79180551eba3d940018009000201b401f81bd106a223c5358e39009a4244364815b05720562008c0111ece3d9430b8c588023059402a800311ce51bc96080f3037a011c00840f382ba056c0299020807f00e4990400780aa3d747b280030012145c00385f50cde182c089803f1d9618644a58945120a217c29f9701147a3d9c13e8f60807f001c33780550c16044c95e85f51eba129c7b285170006) (q (ReplayFast.packedGroup 6 0x150c71c88471dfa08c493f80dd03a63d540ac8f5703da4b74a888f42802b3d9c0028f61000e16ac7af85a31ec616bc7b5800b1eca000c743921b1eba17e4009823523963fcc2c087d50056183c7b48c51018e0612009c0031d0e3d942fc80051ec2002476581b9020a4f5c0608e3880173d9490d8f5d0a5e0e72003cf67000e002c0388f628017004c7b58f65000e09746e780e701263d6c10e8f67000a3d8404480030002002c7ae9095037208d490d927f1ebe3d5473e80630a46213c7b488c305a60b547a1947d1ead002e0098f6b1eca001c28b852f073a3d7a003c0131ed6024c7ad821d1eca3d9c0028f610112000c74380010016373c01a80e9264202e441a8e7d111e001c93f400b80263dac0498f5b1eca3d9c0028f6100063a1c00080e7001600541a68e7d1eae49fc1678231046a3d0c77e81b9020e07bc02782d5212a3da47ae86c70952212c269890310b9013e0018e871ece004c7b5800101263d6c073800b002a39f493f82311dfa07bc08382351d9608747b280091ec61ca408b804e80173d947b380051ec2000c743805f0016018c7658f5f01e23d8c90d8f5d0bf215bc07040f180c63d7c7b280031d0e486c7f98f5d0c1e17e450240e79ece000c07880e301de3d8c71c8f5703a608d415440159ece004c7b585c901263d6c10e80051ec202240018e87000221244278963107a230c44480151c72011407381ed03de02a477e8311046203741b190d51ead039e10e80051ec2022400491b2802b08740018e87001207d400a921f01e609041888f57090a380205cc05d01ed004e05c8e3900063a1c0fa80e300263d740498f5b06b608747b380051ec20224004921b1ebe018c8d940b980263d747b380011a6e02e403880e681ef424c99040b980263d740498f5b06b63d9c0008d3724363d7c03180b901cf3d8c2dd9153196e113c14c9000817308740028f610112002400080f11b8e46cc49781ed02924922009c0931eb60d6c10e8f65000a3d8404480031d0e002426085f90156373c009805f0016018c7658f5f018238e405c80e10ada48ac8878a0481c300147b084a900063a1c0208009099e23ec48088f910b6152c09a864103da07bca668efc817313047b285290a5e02e47b140c18ae64722009c0051ec202247b280931eb608741ad80ab1b9e130400985290a2e14bc7b18f5f01733da47ad8f651ece000c34982d50c263d5c25091cb09161d0486c4013800a3d840448f6501263d6c10e835b0156373c0018e870bf213047b3801301e2038c0778f631c723d5c02282d51c363da416786931e861b9c3098da4802700147b08089043a0d6c0558dcf0952000c74385f9008200248728849249e216447f90e91112133c2b685731c7201149158eb503da0c4407991a91eae004c98b8ff71ea902ae02e853101d2424c01f40939eca3d9c0028f610006000411b80930b76432c7aa80ab1eba12a405c8dcf037e017429880e9007e20bc41988f9202a3dac33489b50432086c3208efd1d96367408a847523e502e67b38001017240547b540b981563d9c11b8001012616ec865907b000a3d847aa87491eba00047ab80b905a63d0c96e88b112360bc403740b99eca3d747b4852f02cd02ae7b382370002024c2dd90cb1eaa3d940028f610156373c90d8f5f095602e47b48523202a41ec7b593811df21bbcaa692da817308dc00085bb21963d5416982d51e863d5c23f824f000a3d840018e8700021d2489f917d1c7102ae0498f6502ce149404ad46b1ebd024e7b38f6302ce01c67b285290a3a013e7ae921b1ebd00560018e8703ea005201dc6410ad50016001803b1c7201c40228095000a3d742c381bc800b00140f68095096a16fc0498efd009e3d9c11280031d0e041c01d8e391eca002402085f92352215442e8871120625340e881cf0c8210642b190390ada160c7b1852909aa18fc2f983292571001604a803b1c7201c40228003000202ac2c185871b72001204ac03b1c7201c4022804f1ece3d940018e8700023d7c30a8095015615b42c185871ec63d747019513242902560278f671eca3d7c30a807100063a1c0498efd020e00240f680551eba04e47b181a518b101c60278f67007638e42a080712df23d8a027c0b9007638e402780a700063a1c7b285871eba17e42c18f630a5236e40498efd159e000c74381ef1e45013e0018e87007638e405c85871eba160c7b18db90ada024c77e81070002013c04a80a8809f000c7438f650bf201042948009008a013c6e78f43168220c447e90a709aa04dc13a8b128173000c74380b91eba17040498efd007638e47b280c1004201142b18dcf0c8214c44238f22818302e47ae803b1c720004055809583da3c8c0018e871eca024c77e8107001246a442c82190e523d8c04a8235021102e601d8e39000234dc996864f2e86492404bc44f20ad024e01d8e391eca00040498f63012e3d9c2e08659046203749e883471eba14a405c81ed1fd2079c00e802b023602ac0548a0324ce15b4188901506c23dac7ab85a92e1d02e60498f631eca00ec71c80971ece170432c93d11eba000c74385f9008202e476584fb1e4502e604b8f67046219642e0803b1c72000c00096fd022a367405c921d2c7a11d4b1a40b9807638e404b8f672dfa3c8c10286591b3a04542e093d11eba08c400080dd0126) (ReplayFast.packedGroup 6 0x53e00c846c829304c42f081cb270e4cfc94841458522083437d4069852201a437d40118f121f64a4b8010827f11e41cf95a524425622020c2750d460e4c1759101298258ec46688c7008222dc4c088e1294237243a78753237e03940f9857306b616bc11190e682733f9c74f4137a6aa3c54b3a406580ca05ca09ad09923bd047e5818afb164a116c5554117827e2b9a088cce51b0a146c6be4109902a2e42082cf7f0bfd04060bf93d881ef00cc01c8e5e81e70edc4628019172d03c694986fa81df3c7c1df405580aa13da073c3710bdd038e04a803481c30f040488bba81870e4418740c1ace21b8205fc39f078d02e60e581e0816f1bbc7d740ab8dd21d12051d2531941025600c85ef14b901ce02280730fe62a9a022c023008901ce011801910561fcc00c8bd507fe101c3f9804f80462e4201ac023023d00569fb804f002a1db45d88b810f7e00d45ba80a3126a53d4558807314a618dcbc840738146250449a804f002a01cc04a8011171200d45ba8b6916f62854bc9904509f238cc09084c102ca36c438780a585a606d2051c07316a2013c00a81b116960e545d88b81006a2dd404c81cb0e962ac204cc95311ca08fa008c7bf0f120a0c8d887d9002102560278447014900563ef8095003223dc5df807316a22ec45c080991562072c04a801916960e543e587df11ee2e3401a8b750bc22be47f888e511d2261c4ab86a92bba00545c48e4f16dd02565c6807316a22ec45c0804f006a2dd49fb80951696026455881cb014623944a98ff12bba2be41f88b6e8147076c01a8b75135639bc2844099a7ee076c5c6807316a22ec402787bf29ea0adc3ba86fb29de2be4b3786d905d63e14afd95f7273502569fb81db00e62d4401a8b7517622e042f0804f273219ec5bd86290a1226a44a886490c8e072ca7782b71561024e148817280e756d49fb40658d5e05d4144829d2ef61584017405f89820192027cb85008e2dec01a8b750c52013c4d48933296e059a027c7c929da1fb201aca15006a2ec45c040478fbe00642f788f6806b4fdc023805f011e2ac45bd85e30cde1f040398b85009e254c4d580350a1201141428297092900d6023872d03b600d4a9a404f96de19040278b8d29de3f84adb8738809f1db440093a7009d01ce047826b02d600640638509218626a45c689691e124b1c5c4405fa7ee017c5c28071a39e17ba02fc66f27ee37342248b7b0bc6011c5b7874b06422e340ed8593008a14244d489511fc23a7c0e0867b2722084407c939a808f017c023876f1b9a4fda02fc4ef170a011c33591cf27ed011e2778b850cea1f04558817f0032011c5c0805f171a20543ed8b61285e1e0c57c8e47029e2d4202fc0710f9e017a038c4ef170a05fc26f8071171201cc04c876680e71dbc80585d90ecd01c62778b850d4205fc00c804717022dec2f1879b018e01c202fc4ef170a05fc00c804717022dec2f1879b018e017c5c486a100e32da450a84f90fda26a44d3899b127a509433d939927ed017e2778b8502fe1dbc35a945f0fba0af420440558bb2422a027d2bb16a215048864047902a2d84abe8b85083e05b2022c019105500d63b6843f1b61005633d86890c922e02009c01911ed00463b683991e0213d43c98260801f1ed436b8610801719e422780a702021a0a004c02d00420a82003ce81172100164f28eed1f2d000e19f873a80033c8c00080070cf61a6a000cf6500163d740028f6100063a1c00380091dfa02242d6821f000202ac6e78013045a0454003867b008d002608381ef0c86212ca1f8de88003002c7ae80070cf600147b080031d0e00041a3800f0012373c0088f5f0b723fcc28884b701ba3d94009860f293217e41168efd0cca190c0518c908023109c0034009801601b4004400f8016003c004cdcf1eba000c74380091eca06fc2fc853118ce29fa007c00f1d9600547ab834700163d740018e870022041c77e822d133a3d7c62c85171ec900460078ecb000200d47aa8e7d06aa004201ac00f1d9600547ab834700163d7400380031d0e002401a8f6b06b63d6c119899d1ebe011402a8f64808b000c74381ed03ea5db471c4035800a3d8400385ad00063a1c0e9822d1dfa07bc26e401580020d3401a4011802a3d6a007c0bf068e00147b0800b1eba12a40018e870082001c2d6821f0112002408296d11042218448b800f1b9e058c71c804500223d5a022c045049600147b082cf1e86093c7aa8325262e0c242b687470a9900460028f61069a0d241a78f5b1eaa00447b5400f8e1a20d40af400b801e3b2c0018e87000e013cb6890cf111a002c004805f016e214202fc007001e3b2c02780031d0e04140028f610b5a087c0448009121226f407180e91eae38e46e782d50fc9013e30e8094801f002c0078dcf009e3bf41168f6501d201740028f61000e16b410f80890012000403982f510ad013e6e780031d0e00147b08a51000d003e04a80071eca059c00580051ec216b410f80890012000403185231ed20b4c16a8f431eae03bc00791b3006b3d6c1a78015a30a3daa005c0031d0e07b40fa8cb71c71001e0028f611ece001c2d58f5f0016486c7ae400b9ece00147b080070b563d7c2d18f630b5e3dac0058f6500063a1c00a8dcf006a4c8441a888f106223f441790fb0186168400085f90952133c2b685730a8a))) (q (q (ReplayFast.packedGroup 6 0x1b7a100c01d031a1bec0fac2d1094239d440386968317008c0ae801d031a1bec13587db0fb21f143b686d903b600940a1807303061fb44d49085040207d40c5420194a60e241db41f5859e09fa0c6c67115aa06320f7c01508022af20c6c18d14ca0bfc0aa418d8ce211c42398807084905f63b6828b1b610566ad3880e812b0564408401d803a53c400e809501ae11cc9408076812b00745d8809502fa11ac279847701f259720bec67300ee0a1c3458200812b00745d8809502fa2044345828682fb11c4235868f09e64e6c04e8864812b112404a868f27361a2c40481ef01b902561b186fc803b02540d885ef003a019c65287df0c5a4bd204ac1b10bde008c0a7401d836222a41418bb102fa1e2404a843d08d632cc82f868d003902565d885ef02fa1e240ed88a90fb202543c592f715da32c45fa8cbd1e0e2cca0bec5ef0fb22ec401193a5101a19ec229846b002a0f145768cb117ea446465240af80461f7c28489a9210a07d204ac29d0fb20aa404a846f015e4e6204ac5ef00460aa404a829d17620ac404788a905a60b44a92832d2b6a07a4250847302fa0a540c68a3685630a7433888190bde008c15480950e5a019c15086392d76142495189a927fe421400a8b9315da049c54f42a9853a56d40d887d91762008c5df881908960f6437a87f90ffe177c20182990552023c37f82d1065a1284b28906103690aa63ec82a12d9a16540118eaf12290a8640c82830fb21764347868d1b750a763ef87448533008c1d4856a85134a8c4f84287a54601da0fac1f500290a0616884a084fb1f34322426f86a20d5479342658976202a131c131268d01ae03584cb01e1098659c90091831097679c8e1f0d661b7c88586e084b70eec37d413b9352021e77b93f6810b09843ee813b04b60c443df86ad073e1eec23c8085010e2ec4ace825d06110986356813b0f7e1f741cf87bb0bd61ada12ec7dd08f23a8212dc0c502760dc499e413b8bca091c0f289a9210a006409d86fb04d644045f5413b848e00640f289a9210a1bec1359101027624cc5f68bef029757ac0b3413b848e1ab43ee81e51352421400c80f104d6096c09d83b1076e0e3c090946704c209740a5426183ca26a4842826b00320edc88087dd2a4a2b043c58da68277091c00c81e51352421435680f104d61efc3ee8289027656643dd425d8d5a03c43ee876d0f1a461c201425b83ca26a484282470d5a03c400c826b2a8e19dc3568f470e7e5a7a125d10123bd091e011801483cb06c406380190c3d00760f29545003909163df857c81071ea43df97648083020c02042438106558a030c08300c109060419138847f020c9f4423b8106206a11ac08321c908ce04190a084531a2c12f41c391c241a40e581c324c5089e0988f3d0769089600c84011789088e40a8c2c816711ac0598862844311043aa421f850a125210cd60502b90816384874483eb0f140fa42019022074c34c41a381a2132441641738b76068a073ccb91dca24c483492070cf624dc49084130aed00760f381e5003a080204cc1cb2d1e24d404c40b388d611241c082fd294a4f1c04d843704620a32044d10125c24d2a005c1210015020e1028815010501960328700810f0e7c2b4843b11ce1cf2042c6ad0f7e1f6c06d8795057e3ea2041c08304d60222041c20513fe020c50c85ef004627a400c8085010e53041b889f6811308144ff8083143217bc01189e90fb600645d880851e66473cada89dd0f1609d477940838112081407380830a1202cc135817302ce18cc50740b3804627a44ff80e71762285c3df8085010e53044fb843d0165020e01189e9040a031c1e189f304d60a4404189dc816727a4059897b151a283c10c89d281cf081401180190fbe27cc2008132810708140418087063e45e4a91408993fe26a44718089040a1f7c50c80e713ee52ac10dc02302650226011821b1352260c4999085116621fc0d88205010a020c4f489f30802087c4ee935f01120484a918a2104d61e6438786fb0736059c2608a0f0c663b949388a170aa2274a10fc20508020214041952326be09ac09086fb041a50cc4e99271141d022610280890106021c3a9831f0d5209ac3cc8a1a843727dc01189a911c652ac00a8204843302140448083129d084e94782fd074e10dc23e80ac840b4024513416d8bda17a42f581ff02da00ba027c20507fe101c804804e840b40241028019081a2f52102d0090265080e1c28034840349a4132843683ff00b43b886bd05f607ca0fac3b1026507ce761876483e31dc4818413f827e20320f7c38b00ed07ae67d880083c72cac2f78b2683c3461c7f9859683a3189ca9041cf8a1e14440168daa837b0d5c11383d5113e0f5a0d2c14303b61f7c0c0c509135242141db8132828706bc22681430d565b342dd81a5037a530c07e8180837b06bc3378ad4834b06bc0a196cd256e14120d0c5d92d9903d60b9866f0fbe068401a80730db21b6c6d480f518cd068600c849a832b0e14598418f998a00642f7860283132bfc2f78b02830b2e340ed935882eb00b4a3195ac81eb014c07a861282e73e3c37d417180322ab20b6c44f098d05ae8ef8bf882c72ec4962415f80322cfa071c7df01c500fe298803e82b70a0417c4133802a2e42074c24d026501360268ba680c303a403041598f5e3dd203dc7d100f5) (ReplayFast.packedGroup 6 0x26602f8077801a004401187db0fb201969ec8815267a27e4023871b186d017e0068011004a01cc5d880230fa61f6c3e287a70eda1bec13580672cfe01dc8ef8065161a004c2fd805f213101de0d7800c80cf003400880731762008c3e987db27de20540ef89f90262004c9a38c2c80cb24ec468952313f100360128bb100ce01dc04c870f1806576c00695b5177e03ba006c067004a026438784c10fa62ec403b955700e61ecc00686cd00ca2bdc0988601126232e40e1816a801b1f6c3ec8077004a019c5d880990e1e300c7ea948b0e5a576cab9904309821f4c3b6955700e6008c3d380ef083259fc548923b15ee04c4300800d126e24c408b8977014a262c17293cf248a2044067804b24260b5a052c7d30fb233143e2877b100a24f486d862709f20abc74a862304a606f204cc02500ce1f4c3ec87ef01320b4c36d80a5050a0a44ada818b05010296011801306d1026603380770fa60a441358bb1004a1db4aab807300461f6c3d787a71b624abc26083b92cfe56d4548923b15ee04c40068013023e1df404882a280ef019c01287d31762555c03987db0fb21ebc01187ef00ee2a9c5a2804f025a026438784c10bfe24ec468962717a902661358105098205f41f440778ce201dc40186990ce2009403b879115aa1a3a03bc067264a00943b68bb10fb61ebc975898b14ca3fd4372817d124a3f0a033c0770fa61f6466280730fb6019c802803109f2026413484e5208e3ee449b9313039e25b47e48f73282e1bc4057409980ee1f4c3ec8cc500ce00c4802802500e619c43b785f70181025649e88d307224dd40b483df0de6188a03bc7d3195d009604c80950fa61f6c04087d9198a01dc5d8955700e61f1403390050062009430d80a51b8203045e18cad194e310459540c18c4e5802052ca65004b1f6c040807700ce02643e987d9198a00945d8955700e61f1413480a5015f2f2c0618ca68133008c3e987db010201dc5c3807316fa1f646628b8d07462daa04ac7d30fb602043ec8cc500ee00945d8955700e61f143d38099043602543bb8fe31f7604c45ea94b5187d02563e987d90fb62ec4040955700ee086c66280250129029639890a507222f4416c8bc281331f4c01181330fb602043e98bb10fb2331403b80252aae01cc01187c5198e33045ea8caf1972004c641866307221524b1180e7151e266c90486ed02a102565068cc08103004400d407780e62ec401187d30fb61f646629557198e04cc5ea8caf0d5254f449880770296320a03bc7d3176232bc011813300e61f6466295570fb62f54a9e8931293a2a9c4b2894307221f143d7877302ce189c27c830f03a2188c260812102ca5e0405286e480e71f4c02dcc9f008b004459c40258d421aa465f401d86023b82008c01d00d200740d880730d5a1ac4008805b0ee60adc5d893250ce20094022847109321a3c34c85532032209c92686d11569011600e81b100e61ab40088025008a05640aa4073803a016c3b98011056e01143df802309de091433880730f321e1c12d802500ee02042eb83fa8103112c95182d7036a464c2504077803a016c0088799004a19c402286970d160a4c95180cd01a6020416b407380b6007415b8773002256d402284ef0ce2008c12281431c8e2ec43c581db0f7e0a5c34b868b0d1a0a6414992a3019a11c4054859d0db60bb2008c1b12b6a004400e80730e1e130435780f100b60adc0118bb1002a10040f78225078a2ee45ca81310131004600e86af00b61dcc039870f002201dc3b140118046007402d82b7002201cc1e186af01e2025438784c113d6118c3b9825b0f0e00540b383c5035e007401180150f1e1abc02d82b7008a1dcc1228bb10f161fb44d4908512660ecc2af8389089603046478adf039602bc75e40c189123b9457540af82160f9a04ac7cb0f8e2edc54e8abb0eb62eb2039c01d050a007402d80450d5e1dcc1dc830d2dee01cc404809505025e0204ac05b00ef15fc2c2869c80e7011400e805b0d5e1dcc1dc855707d5016e022801d0f7e2ec401186fb2b6a06c402d876d0d5e0ee43eb83a9203a0c34ad7405b80b619bc02295b50362007437d86970d1a538c4e287fd00e63ecc0dc82d304b901ce0a181db0df609ac07a80ae80b7011460f801d2b6a06c402d92530df609ac5d889d100461e6c039405b803a56d40d886fb04d601145d88023101e2034346829f0fc230d403b8072808b56d402d8045003a063437d826b0fb61f143d88bb10046030400f8021012a5224ad78072818303045d887b1031a007437d876d0f5e0ee40c092af05020a140c5c80520a25bda0c0c66f1ff64b02060c05b00461f6c022801d031a1bec13587c51762087c039c143002a0f1403981ef044a10041138bb880e700540a181db0fbe060484c8ea880b700740c686fb0fb21efc5d884490e9619cc54695e32b0a00949d992b325a64e6c4038076808b00740c686fb04d61f143d78bb10fbe008ca92807300560f4cada814703d2062c5a2805b008a0ee40fa92ae808b076c00a804521322b02039c01d031a1bec13587db0fb21ec45d88023018219bcada80952b5e009403986db0c22048402281a480e7079c0c1814303b61bec13587df00e6060409096a329d5025600e818d0df62ec4986966f04b23c7c238876d0129030600e818d0f5e062c10080c109ce)) (q (ReplayFast.packedGroup 6 0x1f042728167015e497cb40852d1b1d03b66bc8d2b1a7235fc07697b6820b1efc3e084e50286059a057c07d0f7e1ef43e1810b05a20b2c0578d2d1aca34ec02781050e8a5dbc37481d3281615b469084391c22045c677882f064a42ecc238d48820b02bc0828166815f059c29085251b1e059c28d810b00da01f43de87c32ede074ca05856d015e10e408b8385002605966b1858d19d905463de82031ad502be3e18187009e02ba085c16702163614088c5251b29042e0b3853b0a4e360a03ec1670f7e1ea43d387c10f860c4403e8009059e552c16882c32b26143c088407d862201f4bb8810b022e3fcc8c3946b1b82008437480f51992333c66d8cdf256615b40a882cb0b023344673817527c2334c86b889c82a3059c672814b8a5e338a07ac11728d6059c01c80f5028703fc09fc53b0a6235f207fcd7b0a66365207acdc10dd23fcc01085b901fe1fdc3de87c10fea1f0c165858124be05d414d80a9027e061c02780f4827f07b407f814302960e0c99992a323f608bc09f414b81fe1e9c0cb414381fe1e9c2a38485032d00e601c80371a5504fe68d8d171a2a09bc68291c71a19045e08581670fee1fe408b976f29c6380208bc11722a604460888135826a514c66e41358a32149c66d411799ea33bc2938cc882170b54164810d0f4e1ea439387bf0f7a00c40b38cf51b0a454c085410d85920b543d487a70ff2370439183d91c0103563df87a90f4e1ef406a41019b0214946c740f5968a35aa077c4f90c0502b6299852b19c101f63df87c10fee1fd4045831100fa03bc08080ad01ea0a6c2728167021a14bc2958d8e821b35e429a8d7a81eb1cb40b387f70f7e1f043fa8d810a5614e46ba80f519b902b63968167022e02b46ba852f1b050406080810c822f0d743fb87f50536502c4ce410d81de022c0b387f70f7e1f043fa810d1b22361414d84e51afa14a46ca410d81de059c16a810d022e338466d811f8a52338a08bc1670f521e9c3fa8e67230e16043b195ad005a4704405410d8116059c3fb87bf0f821fd4272829b19ba04166c085371b0503be0b380ef0a4214946c7810186ba1fdc3fc80ff29c60e32077c08b02ce03bc0808105015a042e6be85171b29041607f835d0f7e1fe43de819907190406278835d02ce1fdc3df87c10fea040416a8ce10a2a336c272859b095e13ac00f83090ebe5dba080c1670fee1efc3e087f51b22339428a80f51af903be04581670fee1efc3e087f50e5a146428f80ef1af2338407ac4e506961c9402584b281df059c29185190e5a35ec056c0ff06ba1efc3d487a70f5a1fe43e087f509ca1c942bf967706121d8c05681d31c0239146dd40d58e4e00c203ec08b01aa01f408040e7835a20b203ec7bd003203043e180130f7e1f041a584e50fee1e9c3d687f90fea1f0c3d5838b24f6422424e8dfd2ca2179c5de97b10b3606d4257807d09d5035604581670fee1fd406a80e7053603bc28c80f481cf1efc3de87c101cd040669483171a8903d606a81670a3603d418b8d4f05aa334a07ad7611a6503be69683171a91039e00a826881ab34ac18b8d46815f035466b8d1b0fee1fe43e087f50f8602bc0ce822d03d6043410c40d59a361fdc3fc87f519ae02bc0ce91a303d502b606c80cf01b61ea43fa81d30159034e1e78baa8187185c1ee40c18f86013c3df87bd01c62a9a057cd0719ae064468d40ada1a61d8a052c7c1002902866688cdd0dee339a04fc47929fa4adc3ed813e80ef039418c837680cb0a5c12d405f874a44ba022c2fd08861dc402f834321520e1c147804480bf110c04d80a1008b084c0ec81d5015900963b7878f02f5005602f8015004a050c06380190fbe0112012c01100be005401180650ce6020404b81ab06421f7c3a28d6d008e0092032c673010200440d5832127d501167d692b70ce60c845d887451f6a3c642404015813e01dc0408bb10022003401180af0f360054022806501821efc3b680c304d611a40d787030149030e00880230fbe004c3cd870f035e130415240c1808a004403b80c127b101960088023002a01dc040872d036e019403b808100221cb40db8023002a1e6c1e1826b035e0292057c077008a02bc060c0110fbe008c00a8013281e17cc40a933d13f2302cb079343034d02be02f807701021b0c04c407780be07944d4895100ee53f422195890cf6070404f864920b61784645409f97620216008822280ef004401193f7002201dc042809d83ca26a484280190df609ac125408580221f7c0b58077010a2ec43cd801103ca26a484289a70032017c00691052202048413581d7013a2054a6f8a75081d02763df84f70d5e27ac2ec809d23ba4e6ca2e820a80ef004401181e51352031c00c808680bf017c03b802300222ec43ef90db102a4fdc4fc93ef167230b40988633268d01de00887df00e7008c009406790323ed43bb92b717621d9c347809f248e035202fc0c7003200440118604804b01a4371400d80461f4c099802500e62ec43ed87d90fa61f143d38023001a004402f807700ce226473780a504d60f0c38784c1015e26a44998ee5044502be00987ec814b4fec4fc8401026901de3d3805f001a00440398bb10fb601dc7f7817f0daa02943148815184e2e8c1318ac6814b05fcbad4099902a0044618405f80be003400880250fb61e9c04c8a990201) (ReplayFast.packedGroup 6 0x50843b18d89209e12ac2a687491a9501be3df87bd0f8614840378d6480eb00fc3df87bd0f8633941638cd7199e01be2708047178d0176bb18166808700fc01980211aba356466a87111aae14840b3403f804200fc3de87c31aa2440c009403f807e00cc3df87c102ce02b429385391b0235e48a5871d09ca5eb402b8d930ada33c401c8d2e807f00cc3df87c119c2059c056851f19b6337427297ad22961c742b68cc900ae339c6678039869e226a019c0390e5a00cc01ec02105c100e601c803300421fdc3df87bd02ce00f43a286e9007e33546718ccf0086336c28b8cdd0b721c243888ce719a2568c6e1889d1992245c07c96f90bb6337c2b6806f19a60d9c3d186968087333c0108cd50f7e1f04272858d0ada332441285d70bb220fc9bb90f901ba568c1b58cd0807f00cc0b3803f0b72010c6988531017a34aa021c033007e16e405e816700721efc3de8033007a1d14374803f0e121c4402e85310f82010c69c95a3217620bc51680150c6a18bc646405d8b7201740108d5b1b2e34fc075834f01d2370c44e90f919e6245c07c96f92f5a176c6c58d7b0ada01bc2d78d4d046a085c865403f82ce00843df87c10f8601d403b8078807b33946998d95007e01da01cc039006600843df87c10f86059c03a803d19c601e66ad8d830a3635ec272858d0ada33cc18c8439009e35aa01ec167006600843df87c100ee335466c8cdd069a018c28b8cdb09ca15fc2c6856d19be33242d5803d01ca0c64863821d199901de0b380210f7e1fe43de87c10fea14c42928d751aae13942c6856d068a33bc18c8439030e111203acccf1a5a14946984043804233542988d54807300e402187a70e122032021cce51b2a00fe2dc8167017a04fa01cc7a7101e0084b558d5d19ca00cc69980eb00f235f401c8d23007e20dc461804305b500fe03a803f01fd010e0108d5d1ae6122c1a687ad0ff251f486a80771a9e0c4467a836509ea03e40b98434807300e466d8043199d01e63df87bd1ffa1d140198d331ae636146728037004235741a687f70f7e1fe43e087f51a46087403c85ab1b1a5084257857f19ea13b405a81ba80f333940108d5d01d6044412040338066030400c87f7033d00ce03c80210f7e1fe43fa87c319ae358c02b807d058e095c6b695ef266e359429380ab0dd21bac6fa8d6f0b7a0db4b998797018e00cca109243068100ce6b5831119ae00846a880eb0f521ef43e087f50f86359c3b4832b19da00cc382862b154e268c0f68b168157358c02b93371aca149c0108d5101d61fdc3df87f90f821fd43e180ab2f6a12bc6b3854f2dca07ac48794e71072061c70540ab804235440758d630afe05947978d6680fb01e46b18cd700421f0416f8abf02ce35942928d6a80f31efc3de87c10f86018403c807c81431e9c160407d99ae059c2988d6a80f30344416806d8992059a030c021220500ae3df87bd04090086030802102ce01f4050806d0b8e02f40a58cda804301b40509591094a008401585c7017a4c4c374918700f20d8c3fb87a70f5a1fe43e087f50f860b3cc1780af021a225c642829b02c20c94b988bb10f1602ac6b180011a8a34a468781eb008605ba055c0a1015e04341c280aa815f0b3c050806d0b8e02f48c384f100fa01843fb87bf0f7a1f043fa87c30b2a02bc9a98d2f1ad21b1c0a78268815f01b405085c7017a01f40b385350a5635ea050c07900fa1cb406a407980fa01b4030816700f20b247f6407d80fa0b2c03e80610592339203ec06d00fa059c3df87bd0f86028498996ab1b0a35b400c80af070a078c27c818f166102be0b387bd0f8603bc20240a180c201f43df87bd01420b5466b8cd100320304055838503120f347128cd881571ef43e180128143059c3df87a90f4e1ef43e087c30e4e564c6a0802b095a35f46b680a1070a068a050cd6d0032018467280fb00da01f43df87f90f7a50d40c483d1093a5944685406d815e01840b387c101420b2c16182c900da339466b813500321c941af40a1815e1e9c15380af0f7e1ef401880a105aa02bc03e87bf0f7a1f0c6c28d9b1a8235b437b8603031e0652050c0a5015e01843fb87bd0fea331405585f7014102be030807d0fee1e9c3de87f50dd202bc16882cb05aa020c6738ccf19a2461c12693e119be22748748ff719a60294055829b2f5a0c942ca81751fe502be3d487a70e4601b4a5940ab80c21efc3de87c1015501b63fa87a9230e1d8c03087f70f7e1ef43e082c90586339c6728ccf03b601b414d80ab89ca09a466d406d83b601848c38cdf0f7e1ef4bd693bb19b6334c3638749197d01860b380610a6202bc3fb87f501560a6cbd6918701da32143e185951fe61f04010806d162e0542030c0af0fea461c3fb80ab05365eb42ca8ff300561eac0768c850b724cbc3d683252e62204c19880390f8200843e18161094a17dc37480611a8e33f4688871d020e094469c40ed815e1fd48c387f701560a6cbd685951fe6022c3df87c3001203d2030c0af0fee1fd4055829b2f5a461c6bb87bf0f521ef43b18d7f00c20b2c9dd8d7d1b6a351a030c0af0fee1fd4055829b2f5a461c6bb8d7f0b5e16542dc85f70dd2022c3d487a70e4634e4168835901ea358c997821700c2347a055c0af0f7e1ef43e087c309ca041416882cb0b02497c0858d63009e02ac076410b8f7e)))) (q (q (ReplayFast.packedGroup 6 0x2a04fcbb100110006000809e8157000454c40a580020ea204bc001012d0286000840a813300042ef40858002117a041c00120ad020600089f480ff0004736407d80022a3203cc00117f901de0008fe280eb000444c406f80022632032c00113a90186000871480bb0004b3f405780025832028c0012261012e0009026809300043dd40438fa2236a01ec0e3007900fe0008800807b013c55340398046013a01bc00124f100ae01c801b050a006c01c802b0092125401583bd007100ae00d8023007a00fc01b8039052e00aa01bc3d3028d00ae00d803900960204357876d005600dc95281f2806f19bc12c93668057000401e8039007e006c01180810d5e00dc3ce8a331fb24b043b681670db600ac02184e8809713bc00d40438a161c642df898a807f006c01c821f00720a5c00d403d8036020401e84db09c6490400d80390db65e6201ec01b007254c496040398036020435780f1002900de040801b0d5e1db401b86fb002a0a1403287df092a004401a4037803600ce27780148037205400a802302ce004404c80012b7205fc39a801b0fbe2a642c98035146a04ec3f6402d80023fba015c65d190e148c29d8dd480430004767401d865243ba004d009010a32e2003d4430d7a00a400f86710ede2b540d08429051a007406e40018002059c00487bd0f821f0c03080e68003059c00480011aca148c0198d6c8003001c01b8d6901fa00ac6b7816700121e9c3de87c10fea00b42dc8d630a5e35b416982cd1a5200046e0918705561ba46b384bd0b5e1d246a280211aa21fdc3d38d1b0d2e090c10b825e806f059c004851d0a5235940168d62801300ac00387bf0f521e9c3de87c30012365401887210e4600b41628d7b1a6235ac36384e08013059c019802d1ad635ec0308008806700ac00387a70f7a0b34041402b8f82005401580c1000e1f0c3de87f90042128c03f87c1105a059c00480190fee00dc01c81b30d3a1a5c80a8033007a084420281730c4e0db47968a84807b1efc3e0959a807300ac06080370fee1fe4107801914ed00de3e08007005603043e187bd0ff20084251807f0fee00e4b178d190d2e405401b8d5280731f043e187bf00720d2cbd8802119f200ac67b84910f7a1fe425181670f82436468040398f7a1f0c01587c10ff2008406084a3000e01fc0b380090fee355468f84912c5e33f40d98697202a00ca01bc48709223472019c01900421ef46aa8d1f1a1235c424880d2805b001c3df87c126a100aebb885bd000e03f40108d510f7e1ef40b385db005a0b4c01587451a52359416686e90002370c0b285171ad500b600381671ada00b46b1804b266e35942918d6a805b35b40b3852f1ad500263df87bd0f821f0c0d1400782ce00dc003803300421efc3de800919c233440168cdb007a0b6c66787450dd2370c66497ad007100f63df87c1001200b466d803319c2552c256803999ba1474671402d8066002408f8ce0801300cc004802d2d02363a016c033001204043df87c109ca00cc0038d3d006e1fdc3fa84ad2f5a552cbc18cf10e2634ba004c037000e1efc3e0852d0a4214e40048d411a7234ec27297ad157e1c5c2b68ceb1a4a00e46a140098a4214dc296803700661efc3de803d211e1d143748d7b0fee1efc3e087f50f8613941a5954b00ae2afc01684af001235942cd80c90656013c77a8d4919fe437c8559176807b00dc29b800700421efc3de82db0e8a34c437485210a6e14b4ad1889d107a35ec3df87c109ca15b44128d832f5a33ca01bc007006600843df87bd0f82356466a8d352ebe00dc41790bb02ce14b429085391aaa355c6ae8abf0e2e1d146938d5f1c2d00de01087c3006e448c0278d50806f008429b8d5a800f00cc01b80072d5600841708d69003200fa003c021000e00dcb5582e0800f00f401b8033004200fc00c8d51058e00646b680a5211e095c02883110086001c1958d6119da0d3445040518f7a1efc66087f70f821fd43e195ef064e358c2cf8662800f0b8c3e187bd0f7e001c00c826b08a611e49dc8bf880870b1c00c8d6d0f7a02946628df50f861efc003826b0f7a1efc66086a100321fe4ac38bf92202231c13e8cae807f095c01b80a0807b00dc01087f90f7a1f0c01f803d04ae335c00c8e99002500f601e803f8042335401b87f90fea0b1c66b8ccf00323f54669833d06261ef40528b3a806f00cc01087bf0ff21ef43e087f50f8600fc037803719ca338438882c719ba059c66b8345199e145466d813300260d2c02883af13e2332a01bc06f0622010c01987c3006e1c4438582c702ce01dc02e8d931ad20d3c02784931d4d01763de87c30a42361c6b2834f009e3a9c2428012806f0084019975f00de0c44021803f1b2200dc6cd871d00b900de3d487a70f861dec1a7872106f200dc45f8d331066423c891804f1ad901be15a8043007e00cc3fb87bf0ff21ef43e087f50f8601d403787110e3a36446cd834f0b5200dc699908f2bde0c9c1f18d6d01ee35f467a859f03761384a0685750176011c0704037869e1efc3e080370a5a35f427297ad0ada226c67a4037806e5bc441c892f0ba501be0198075008600fc02e870b058e059c03b806f1b0e14846c94077aed634ba037c1670f7e1ea43e087f50f8601bc6c08d690b66146c0278d79145a139441788310ada23e441e882519e2) (q (ReplayFast.packedGroup 6 0x1362b48479009901c64528082805f00bc1828ee10ed2170c8b24065808a1dbc00d405180a6011603280510886562407b81c10fb611e408680e9008a1a8c08b94fc80a300b405b8991100e11f423d810d088619cc345805101ba026ca04821103b210bc21680810d16037404d8673100e202434e871f01425c1419d8a472b0a1d1493b8e4880a302dc086847b08fa26445a78edf01ce008c099800b0d1619cc403844301ba026ca0481410422054c216805100e2056c36e407181d200c43a28edd1f361ae403c816900e102de0328111004604cc08680db102257f400580e11faa203480291cb016d036e08882e3021a03a402286a3004604cc3bd874f130a036c0e080f7023e228c2f18084823f01e4b12807081b70434074804502221dec22184350f66203c33d811f01b600fc1978eea823f1a8c0358a8b0109044608680e9008a1a8c22184370866070407b87b302224e244078117901a19ec3bd864b00d5044622184330f6610dc0ea8159265d0116022801081fb170c07e410d88861562072c1c10219020e011813301d203845df8031010609d402940838d420414963890d12ce25c4468809f2b6a020c9ba80e4812b178c04a40b5835202d2027c0e7009e05741fc410dabba03da082d009004604144e180e281b30034345925325420372051c0d90196028a085c00d0ce2133434a41078b8203f2082c6ab0d1a1a2c144868d024206c4082866f04ed041680480230159040e40786ab001902960529164820318bc0b340ff89f2059a07ec6410acd03ee32081e68013157400440f783ba002206dc66d0011035e3338008802b156c00a402581b6009205ec4b10179000e06b800281eb1f6420140f3888225ea078c27522022334463898111c20e4c09b40ef87260e4401940ed8fa207da075d3fd02d501de3bb807680432ec400485e1004604cc00980e300d24cd422d816b08f200aa005c00b004103a60058cc081cf002c55340e5801603ca071c00b07dd03860058cc481ab002c5e340d3801651e2063c00b0cc503060058454817f002c7dd40ad80160dea04ec00b2cc9023e0059016810f002c5114085801632ba041c00b17e101f60058c3e80f3002c5da4071801631da035c00b190501a60058af680c7002c5b1406180162eaa029c00b167500de0058bf88067002c5cb402b80162f52013c00b1599006e00580272b1e330200ac479279a4adc5d8839f0fb64f9405680bf1fb601849b940118016331a007d58d0415002e01b8033001600dc008839f003600540478285052e11e43ed8fd907ea012435786b121ba57143c287ff001d004601580148017005401580370016006c008805300461144992400b8022002c9ec80110046018a029c069006d006e00d8036808f17a4004401b802a13bc00a802b0022008c01b801b050a0a5c7ec804700a60164031c09d27ed01661cf804880a700543ed802a808f005400d8145004637dc2cc40378022002c9ec401b8df6265c035400b808e002c00c80370cd5002e023800b002a006c03c80c703ca26a44b48059011e09ac36784c100e2018c7ec805318cd01c603c80c703ca26a44b4800b00b2023c13586cb0f42421401183b103090166038807d00f207944d4896900b227b40b3407d80360054023800b02da537a03cc0150036002c023866b02da05fa031d2bd03fd006e005804700c6023c00d94f100f1006e360801a80f300540058063011e19dc023844f018e07944d4896901060054a6f949b273d018e1358063008e00540f8826b002a05fc06381e5135225a4a4d86ce80c7008c0ed866b03ca26a44b4908501c1016640a800b0022302a01bc0ab02fd002e00a804716ca2ec401b82470be607944d4895111c642144d383c90ada011c00480590016018c04385e30d461a9440a80790396416c931902d0c9a19f4115835308ca153448b88ee80f300445644063848e17cc0f289a9210a016447180470016002457285f3048e07944d488e3039640b422980472e7e503a02cc0470182477a01bc5f303ca26a40638247006e09ac4354037808e1ddc00a8675006e091c00a85f3008e07944d49085018e1f7c1d0807d00b2018c090813d07660e3c017917f1fb201e426b406380b2061c1d086750bea0f243bb86c11bfe00bc7ec90c1020605e404284c10e8a17dcb638fa11dba09e41388f370822018c2b691c9133e39544308587047612ac7d3407d80221f7c0b585f303ca26a48428247220a01f400893ef024e295a03ec02d008f0044023881500f9011e011804680ab1dbc02a407d86164cf403e827517b60e4c880881711a230dc4d981e5003a19aa043c7c90c4901f6043844301aa1b0403e80d30035021e3ef80d5006a1b040bf80c703ca26a4011808681ab008c06a817f03ca26a406380190d82021a070c8670309035606a8443102a19cc13087eb007d03562fa801481a7561c23c877f209e01363ab93cc807b13140b340218756008401e80190ce600b4069402187560084224801280430eac01e80190ce63304026802101a71a5c34e957b093d01363398ad5075600f400c867317624ecc34e93ab2986013475a40d18c4e059a064c77900f903063bb8671009502f63038e2e817709d41db404d8ce2163c03b8207009902d61568166815f1a3411440ad8882315a028c0512ad5002e880910504d6) (ReplayFast.packedGroup 6 0x14403580ff007a016c08c803e807b00f499a403f8002008c0998013220a231c49e867301ce0404640879e803b1db47b680f4801702140288053013e178c000802302660e4c03580e90016035405d8089119a23440088981103e038401f801c80a3027c2f18001004604cc1c9806b177e004c02680ab0d9a004407485490d46014488288cd118e260483488232ab63a7c3e295aa80a32efc02680ab00221b3407486a30ce601f404f85e30002008c099839300d60484024940901ce04b4076805b00561d9c07080310f9a130c852404d8046004c03e809f0bc601ac0008133072610640438069039622140978121015a038c09293070cde2b5485b86970cf6195482d906f12a62564247845908ae232c44388eb03f24404931808d049e4d6c777403f820a027c20c80230fb21e2440c8c5b0d6a3c2422987e905c602943b5402f8eda1abc04f948b1b620ee4215810f13b5005603c918e8003027c01b800100d2013400a95b5010a01ac011801301021b14015802f00b654cc073804901a24d1a017c037000201a402680150d8a00acada806b0022152402e8051010a008c009859301ce060c0b48ed701fa53cc0838ed5274a022a000c015006e07b401f802f00321f6c1cf847900a601ac042807d0122178c00093cd29f605643fe877b0cf6018c03f81c1038a072421d82e3110604e402c80110caa117402b801500a601f41b9837500d60244011813303da123424b809303fa586444080e9119648ec1db826b0129024e011813303da024c05640959cb638d472c827304da071a03fc4972751018e01b802f08f253ec95b87db03da018caaf827b11ce0454b4d805880c700dc017847929f619ec9e6877b002a0214011813300d6014c1cf87db003207b417188830272018c02c801104d609d418280e90e1e48ec03f80b10141020601f809a80c7024418e88b511960edc093809301cd00be01f802300c600bc015405fa6b61932017c023007e004c01740458fb2206494280dd08f62032017c03f00d6005401b804301ce024c19b80850fa2178c1c8804526be233446388cf124241a441189391d3e416c34f8011038200bc040805a805f5b340ab8c672582044c0a685eb1fb200bc3fe805e81270484098809700b5011633d804502621aac02d404587224d7c46388cf11a624e433d87d10d56040c02d8453018641da021c3910072467c463808511a624f42f187d120ea05a4021882306ae095408086810c42025411c823d0cfa08ca01fd5b5006d005601f80b924ba01140088093013a005401181330882021404f897b0bc61dd407486a3016700ac03e87d129690276049802302661104022801102420274035809f12f615243ba80e90d4602142f1802b07221f44a5d82e30cde4c1c56a87b9168d027602280148127027c022801100d6152402d809d01662624062877b0126254c49a8080818b1524aad935701d2031407040b3808a0274035805b1272020204ec02301c5024e006880b013a578201fc31100461dc405c8133088202cc0648093007d03263b880f281732efc0b540978cde5b34abd8897037d022e07f80e080e303a406a81332a2e00aa024c09f0ada04843398071002201242a4897d0b6249d4ac0820f0116177426081c10af6499432640718ada0484339804d00e2016c4be85b124ea5604107816d10f2454c34d40718ce6178403880ab012e070405c40c78f9a03fc75140b98ada04840bb820a812f1784640864880e3013401b867312a6232c49a8097004602e40998085220209ac06a80e90e1e130406885fa80930484035805b0ce600442a480490886031c10a8955011624842bc85cb2cb9012603580110a92016c2f08105024200dc06488c7004600340998013010a0e4c88080710382058c08e811b2bba01244aa895912ae1a7c4c088eb12ca1d342119493005501c61358133072619cc20b820f00a603543fe82eb01d200a403840c980d61524339906912fe481caee867b0382105c105820f00a61ff49a582eb273603a49a491531d6613f2063c04d08860044072820e8173008c4e1801280531f34a74401f813e0c441c983ab0ada10643fe87ff08a25c7c07087cd003e2e7c008401f8fb6027c27b86af0e1e0334067842b04ce1da478f801f0052058c35f40998172027ca4a8105010a00ac2f187d10132038455180110e9601a40e58091038621f40fd40998832026205cc56d07265254082809f00461064074808304ea1f64afe8819076a114c46688c7130223849a5842100220b8c052937a813320643ec949500460264a68401d8832027c00e934b002102de04182a114c90136361804c800300540004093801a008c03c80e90ce601a402d801300a6031c06b814902d60084110407980f202dc049816a816f026c3fd80230d5e19cc337800d048a48ec050c06b00d2034c87f80528137008c0314079804601e4031c10900c501e601186730cde035c03c882d02be178403d8131038624c4040c03d2d1d01ee01383fd02e101e606b866f0ce601a405c805a80e35c7c0704051819607549c8404d80460174032805101d20114221809f019201c4026802b00d604cc009807d01aa54e41c888cd118e234445b906911a6021403d85e30fa2287c40f86a701c246c43ec8c5b103219ec11b91eb08a6037432383db01be150c11f82490635))) (q (q (ReplayFast.packedGroup 5 0x23b405b80048013001400084ef0105000600280010ce2042c051868b02aa11c494f400184360004188805b000a00343bb800e80030004034807d00b601cc10d80d300320044002800b013e17844428085001200dc00a80b28033014c039805b0002034c00c80e90176233c49c801a80330004069807300320edc46789390002034c02d801b813e41dc068808480331db4357800100b609ac38786e109821cfc0708021001a203c042867b01a2031a00acf19041100263d086a30d5203a4070877301a22e947344001800a000c01b802d0001000e032805c8003014c011813300b6001403e800100320e4c0019101119a231c46788b711c224e404280d1208a130402a80111b921234b3a40038046016c002800104d6035407487732e3e038400287730032021428080d101fe3e7a000c003083201740328000800705ac04d8005001a002c02d800301d200b4015807d00a6549c04f8085119e1784068806d26d9000e060802b00fa0eac009800501de0834029809f0bc2021406887d114aa0484004826b2202231c467906911c25b8449c96750d3e3b9400884c1000636c2004c5e10ee600244988ee509821b94387869f181a0042004c77311c25b84b3a91bf1d7e1a7c00882e303821b94a13912a800700943b783b905a6150400492070cf6203c001848323f606d2007c0230ce2012c03b809f002602fc0a4808e80170214011800b000a29942ec86710d2e1a34073800f08920362007c005005a003c01c80eb00b5003e03a801a80170e24027400580d6027c000802302660e4c04285e300a2014c0028069009a02440e59395013204140fd80110f1221f40e18082800b02140288053013e008c099806b0002002c0908105009201f400980e7024604ac0028011001e0b8c00a802b13ca2354842960f2a5203a4135870f2dee44ac3c7842a802b0004028805305d20b9c03e809f0bc601ac0118133010e13dc06f8015118e41a4470801d205a07040e6820b26b603e45af8646803b116420e805e801f01f40288053004604cc000801d0056005446688c7116e238493191bf0382123400740158046004c0288053013e178c099806b0002440413580d501d2007c00a401d9cc22792002c12d00b6041403e8121010a178c1c980870a920bac0208005005203a401580e1028e1ada005c08500a2014c04f8023026601ac000800b003a02643a589910ef6004433d82eb02710076042805100a6027c000802302660e4c0358013220a2334463898120d2238400e80110a920bac74f96751ce61d4200ec00b010a01440008419005e00740708023026600040099105118e027c2f187cd2dc2) (ReplayFast.packedGroup 4 0x404f85e3110a429409084c280131f341c986a10012009c04f85e30396455c78e877b01f608c4709400f8002001433a87770bee03840118009006a101407f800f026601ec04f8ad5039642dc78e400f814e113c318400d800600da005c009000605ac10d80070062038401180e900120354009819a800f001c00280010cea06843e7881915aa1f64942943d01ba1cacafe40078046002400180e9000e002c00880350fb205ac09980f100a5002e0118133000e002401a80e7000a027c03b80bf024e010c0338033110a0182003c00500120ca40d58016800700240038035000a000c00086750046002c0708745006204a404280ff1f41002e005847d2639002e0028045019a0a4a003c005000219d403780050002001c074800b0fb2000400280310fb61ec4011867500221834305812109824e7c4b888d100e1002e0008005000e00040058005000619d40078db909be068434b80af0019003e000800b0f7200140018675029a02f400a8ad5225a10d4007847b0031003e2f58675019e02a40f0800f177a02d200cc001000a068406e40158bd6011c3fe81930076003e2e18264801b17ac33a81a115aa1a5c896868b21721cba005c0050006000433a860d0f9e3ab409e809f03422b5434b912104f602bc34590b9087500260008009000a)) (q (ReplayFast.packedGroup 1 0x13bc00380e1000603fc0424003800a002c0168085001a03a40118005001604cc001800700021d14018800f0cea1ddc2fb80e10d421f3400480690726) (ReplayFast.packedGroup 0 0x80480050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45691 : (runProg 6 (evenMask 217) (s45691,get4 s45691 0) p45691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h56 h64 h69 h80 h84 h92 h100 h107 h108 h112 h120 h127
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s45691 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z684,Z4462,Z684,Z684⟩,⟨Z1398,(R Z5594 u100 100),Z1398,Z1398⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6891 u92 92),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩⟩,⟨⟨(R Z189 u100 100),Z3454,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z891 84),(R (R Z4840 u100 100) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u127 Z1598 127),Z5748,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z7075 u80 80),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩⟩,⟨⟨(R Z386 u80 80),Z3637,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1062,(R (R Z5219 u56 56) u120 120),Z1062,Z1062⟩,⟨Z1788,(R Z6154 u108 108),Z1788,Z1788⟩,⟨Z2640,Z7334,Z2640,Z2640⟩⟩,⟨⟨(R Z543 u107 107),Z3801,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1210,(R (R Z5394 u56 56) u120 120),Z1210,Z1210⟩,⟨Z1953,Z6634,Z1953,Z1953⟩,⟨(R Z2848 u56 56),Z7665,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3323,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z716 7),(R (R Z4711 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5621 u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2212,Z6923,Z2212,Z2212⟩⟩,⟨⟨Z290,Z3503,Z290,Z290⟩,⟨Z915,Z4892,Z915,Z915⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z5793 u56 56) u107 107) u120 120),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨(R u57 Z2509 57),Z7153,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z440,Z3675,Z440,Z440⟩,⟨Z1103,(R Z5268 u107 107),Z1103,Z1103⟩,⟨Z1825,(R Z6322 u80 80),Z1825,Z1825⟩,⟨Z2660,(R Z7393 u108 108),Z2660,Z2660⟩⟩,⟨⟨Z559,Z3840,Z559,Z559⟩,⟨(R u121 Z1276 121),Z5435,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1977,Z6732,Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z7752 u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3376,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z779,(R Z4775 u107 107),Z779,Z779⟩,⟨(R u126 Z1535 126),(R Z5655 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2295,Z6975,Z2295,Z2295⟩⟩,⟨⟨(R u7 Z314 7),Z3548,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z969,(R (R Z4976 u56 56) u120 120),Z969,Z969⟩,⟨Z1712,(R (R Z5860 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2560,(R Z7200 u80 80),Z2560,Z2560⟩⟩,⟨⟨Z473,Z3719,Z473,Z473⟩,⟨Z1126,Z5317,Z1126,Z1126⟩,⟨Z1871,Z6442,Z1871,Z1871⟩,⟨(R u84 Z2701 84),(R (R Z7484 u80 80) u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z599,Z3990,Z599,Z599⟩,⟨(R Z1337 u92 92),(R (R (R Z5478 u56 56) u107 107) u120 120),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u71 Z2018 71),Z6772,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7810,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3424,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z851 65),Z4811,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1576 u63 63),(R Z5693 u100 100),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R Z2345 u125 125),(R Z7023 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z3589,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5019,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1757,Z6010,Z1757,Z1757⟩,⟨Z2608,(R Z7261 u108 108),Z2608,Z2608⟩⟩,⟨⟨Z491,Z3757,Z491,Z491⟩,⟨(R u71 Z1163 71),(R (R Z5349 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1914,(R Z6534 u92 92),Z1914,Z1914⟩,⟨Z2764,(R Z7591 u92 92),Z2764,Z2764⟩⟩,⟨⟨Z644,Z4254,Z644,Z644⟩,⟨Z1366,(R (R Z5523 u100 100) u107 107),Z1366,Z1366⟩,⟨(R u57 Z2089 57),Z6858,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u64 Z3076 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3257 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z696,(R Z4506 u100 100),Z696,Z696⟩,⟨Z1406,Z5603,Z1406,Z1406⟩,⟨Z2180,Z6895,Z2180,Z2180⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3469,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z897,(R (R Z4856 u56 56) u120 120),Z897,Z897⟩,⟨Z1612,(R Z5757 u107 107),Z1612,Z1612⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z7103 u108 108),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩⟩,⟨⟨(R u1 Z398 1),Z3645,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1072 u69 69),(R Z5238 u107 107),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1803,Z6202,Z1803,Z1803⟩,⟨Z2645,Z7346,Z2645,Z2645⟩⟩,⟨⟨Z547,Z3808,Z547,Z547⟩,⟨Z1222,(R (R Z5409 u56 56) u120 120),Z1222,Z1222⟩,⟨Z1960,Z6654,Z1960,Z1960⟩,⟨(R u127 Z2862 127),(R (R Z7693 u92 92) u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3337,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z723 7),Z4735,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1475,Z5627,Z1475,Z1475⟩,⟨Z2245,(R Z6928 u108 108),Z2245,Z2245⟩⟩,⟨⟨(R Z294 u69 69),Z3519,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z940 u20 20),(R (R Z4934 u56 56) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u1 Z1666 1),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),(R Z7167 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z453,Z3690,Z453,Z453⟩,⟨Z1107,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1107,Z1107⟩,⟨Z1829,(R Z6362 u92 92),Z1829,Z1829⟩,⟨Z2664,(R Z7427 u80 80),Z2664,Z2664⟩⟩,⟨⟨Z564,Z3859,Z564,Z564⟩,⟨Z1282,(R (R Z5440 u56 56) u120 120),Z1282,Z1282⟩,⟨(R u7 Z1987 7),(R Z6744 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),(R (R Z7759 u92 92) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3384,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z784 u48 48),Z4786,(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R u126 Z1542 126),(R Z5664 u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6987,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z3564,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1002 84),Z4987,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1726,Z5954,Z1726,Z1726⟩,⟨(R (R Z2581 u54 54) u58 58),Z7213,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z479,Z3729,Z479,Z479⟩,⟨(R u7 Z1132 7),Z5322,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1879,Z6466,Z1879,Z1879⟩,⟨Z2735,(R Z7518 u108 108),Z2735,Z2735⟩⟩,⟨⟨Z606,Z4010,Z606,Z606⟩,⟨Z1341,(R (R Z5496 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u71 Z2023 71),(R (R Z6783 u80 80) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3021 57),Z7817,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3430,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z859,Z4824,Z859,Z859⟩,⟨Z1580,(R (R (R Z5699 u56 56) u100 100) u120 120),Z1580,Z1580⟩,⟨(R u126 Z2380 126),(R Z7043 u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 Z339 7),Z3595,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1028,Z5031,Z1028,Z1028⟩,⟨(R Z1761 u100 100),Z6030,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2613,(R Z7288 u108 108),Z2613,Z2613⟩⟩,⟨⟨Z503,Z3776,Z503,Z503⟩,⟨(R u71 Z1171 71),(R (R (R Z5360 u56 56) u100 100) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1922 u69 69),(R Z6550 u92 92),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2770 u125 125),(R Z7595 u92 92),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4303 u56 56) u120 120),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1384,(R Z5530 u100 100),Z1384,Z1384⟩,⟨(R u121 Z2115 121),(R Z6865 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u64 Z3090 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z702 u80 80),(R (R (R Z4610 u56 56) u107 107) u120 120),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1415 u20 20),Z5609,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2187,Z6899,Z2187,Z2187⟩⟩,⟨⟨Z267,Z3473,Z267,Z267⟩,⟨(R u84 Z903 84),Z4866,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1623,Z5766,Z1623,Z1623⟩,⟨(R u127 Z2443 127),(R (R Z7133 u92 92) u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u65 Z421 65),Z3653,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1076,Z5245,Z1076,Z1076⟩,⟨(R (R Z1816 u100 100) u107 107),Z6262,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2649,(R Z7357 u92 92),Z2649,Z2649⟩⟩,⟨⟨Z551,Z3823,Z551,Z551⟩,⟨(R u57 Z1239 57),(R (R Z5415 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1968,Z6682,Z1968,Z1968⟩,⟨(R u127 Z2866 127),(R Z7728 u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩⟩,⟨⟨⟨Z35,Z3352,Z35,Z35⟩,⟨(R u71 Z746 71),Z4741,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1490,(R (R Z5640 u56 56) u120 120),Z1490,Z1490⟩,⟨Z2252,(R Z6939 u80 80),Z2252,Z2252⟩⟩,⟨⟨(R Z298 u69 69),Z3525,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z944 84),(R (R Z4949 u56 56) u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1694 65),(R (R Z5825 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z7176,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z459,Z3707,Z459,Z459⟩,⟨Z1114,Z5298,Z1114,Z1114⟩,⟨Z1833,(R Z6386 u108 108),Z1833,Z1833⟩,⟨Z2669,(R (R Z7446 u80 80) u92 92),Z2669,Z2669⟩⟩,⟨⟨Z570,Z3863,Z570,Z570⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5452 u100 100),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u7 Z1995 7),(R Z6754 u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z7774,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3390,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z823 1),Z4793,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1547,(R Z5670 u100 100),Z1547,Z1547⟩,⟨Z2325,(R Z6994 u92 92),Z2325,Z2325⟩⟩,⟨⟨(R u71 Z327 71),Z3570,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1009 84),(R (R Z4993 u100 100) u107 107),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1735,Z5978,Z1735,Z1735⟩,⟨Z2589,(R Z7228 u92 92),Z2589,Z2589⟩⟩,⟨⟨Z483,Z3735,Z483,Z483⟩,⟨(R u7 Z1141 7),(R (R Z5337 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1897,(R Z6494 u92 92),Z1897,Z1897⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7548 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z621,Z4042,Z621,Z621⟩,⟨Z1349,(R (R Z5503 u56 56) u120 120),Z1349,Z1349⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6819 u92 92),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z3034 57),(R Z7844 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3441,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z873,(R Z4829 u107 107),Z873,Z873⟩,⟨(R u127 Z1588 127),(R (R Z5714 u56 56) u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z7051,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z3609,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1049,(R (R Z5048 u56 56) u120 120),Z1049,Z1049⟩,⟨Z1765,Z6082,Z1765,Z1765⟩,⟨Z2626,(R (R Z7303 u80 80) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z515,Z3783,Z515,Z515⟩,⟨Z1182,Z5371,Z1182,Z1182⟩,⟨Z1928,Z6570,Z1928,Z1928⟩,⟨(R u126 Z2807 126),(R Z7608 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z654,(R (R Z4358 u56 56) u120 120),Z654,Z654⟩,⟨(R Z1388 u92 92),(R Z5557 u107 107),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u121 Z2128 121),(R Z6879 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3121 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3318,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z707 7),(R (R Z4683 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1447,Z5615,Z1447,Z1447⟩,⟨Z2198,Z6908,Z2198,Z2198⟩⟩,⟨⟨Z286,Z3495,Z286,Z286⟩,⟨Z907,(R Z4874 u107 107),Z907,Z907⟩,⟨Z1634,Z5781,Z1634,Z1634⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z7145,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z3665,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1088,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1088,Z1088⟩,⟨Z1821,(R Z6306 u80 80),Z1821,Z1821⟩,⟨Z2656,Z7368,Z2656,Z2656⟩⟩,⟨⟨Z555,Z3833,Z555,Z555⟩,⟨(R u121 Z1268 121),(R Z5431 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1973,Z6702,Z1973,Z1973⟩,⟨(R u57 Z2939 57),(R (R Z7744 u92 92) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3359,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z759,(R (R Z4748 u56 56) u120 120),Z759,Z759⟩,⟨(R Z1498 u125 125),Z5645,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2262,(R Z6961 u92 92),Z2262,Z2262⟩⟩,⟨⟨(R u7 Z306 7),Z3534,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z950 84),(R Z4957 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1701 65),(R (R Z5835 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),(R Z7184 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z467,Z3713,Z467,Z467⟩,⟨Z1121,Z5308,Z1121,Z1121⟩,⟨Z1837,Z6418,Z1837,Z1837⟩,⟨(R Z2690 u20 20),(R (R Z7457 u80 80) u108 108),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R (R (R Z595 u80 80) u92 92) u108 108),Z3875,(R (R (R Z595 u80 80) u92 92) u108 108),(R (R (R Z595 u80 80) u92 92) u108 108)⟩,⟨Z1320,(R (R Z5470 u56 56) u120 120),Z1320,Z1320⟩,⟨(R u71 Z2010 71),Z6767,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),Z7801,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨Z87,Z3415,Z87,Z87⟩,⟨(R u65 Z843 65),(R Z4801 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1556,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z1556,Z1556⟩,⟨Z2336,Z7002,Z2336,Z2336⟩⟩,⟨⟨(R u71 Z331 71),Z3579,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5012 u107 107),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1744,Z5994,Z1744,Z1744⟩,⟨Z2599,(R Z7252 u92 92),Z2599,Z2599⟩⟩,⟨⟨Z487,Z3741,Z487,Z487⟩,⟨(R u7 Z1148 7),Z5344,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1902,Z6514,Z1902,Z1902⟩,⟨Z2755,Z7587,Z2755,Z2755⟩⟩,⟨⟨Z631,Z4223,Z631,Z631⟩,⟨Z1362,Z5517,Z1362,Z1362⟩,⟨(R u112 Z2071 112),(R (R Z6844 u92 92) u108 108),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3447,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z884,(R (R Z4835 u56 56) u120 120),Z884,Z884⟩,⟨(R u127 Z1592 127),(R (R Z5729 u56 56) u120 120),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2394 126),(R Z7064 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 Z364 71),Z3620,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1054,(R (R Z5205 u56 56) u120 120),Z1054,Z1054⟩,⟨Z1773,Z6126,Z1773,Z1773⟩,⟨Z2633,(R Z7316 u108 108),Z2633,Z2633⟩⟩,⟨⟨Z522,Z3793,Z522,Z522⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5385 u107 107),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6610,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2821 u120 120),(R Z7639 u108 108),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4422 u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1392 u92 92),(R (R Z5584 u56 56) u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2151,Z6887,Z2151,Z2151⟩,(R u126 Z3206 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3254 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z685,(R Z4469 u100 100),Z685,Z685⟩,⟨Z1400,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1400,Z1400⟩,⟨(R (R Z2162 u46 46) u58 58),Z6892,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3455,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z892 84),(R Z4843 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1600,(R (R Z5750 u56 56) u120 120),Z1600,Z1600⟩,⟨(R (R Z2426 u48 48) u63 63),(R (R Z7078 u80 80) u108 108),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩⟩,⟨⟨Z387,Z3641,Z387,Z387⟩,⟨Z1064,Z5220,Z1064,Z1064⟩,⟨Z1789,Z6162,Z1789,Z1789⟩,⟨Z2642,Z7336,Z2642,Z2642⟩⟩,⟨⟨(R Z544 u107 107),Z3803,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u84 Z1213 84),Z5395,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1954,(R Z6638 u108 108),Z1954,Z1954⟩,⟨(R (R Z2849 u56 56) u63 63),Z7671,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3325,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z719 7),(R (R Z4721 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5622 u56 56) u107 107) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2213,Z6924,Z2213,Z2213⟩⟩,⟨⟨Z291,Z3505,Z291,Z291⟩,⟨Z917,(R (R Z4895 u56 56) u120 120),Z917,Z917⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),(R Z5794 u107 107),(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,⟨(R u57 Z2512 57),(R Z7154 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z443,Z3677,Z443,Z443⟩,⟨Z1104,(R (R Z5274 u56 56) u120 120),Z1104,Z1104⟩,⟨Z1826,(R Z6342 u80 80),Z1826,Z1826⟩,⟨Z2661,(R (R Z7413 u80 80) u92 92),Z2661,Z2661⟩⟩,⟨⟨Z560,Z3841,Z560,Z560⟩,⟨(R u121 Z1277 121),Z5437,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1981 7),(R Z6733 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R Z7753 u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3378,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z780 u48 48),(R (R Z4781 u56 56) u120 120),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u126 Z1536 126),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2310,Z6976,Z2310,Z2310⟩⟩,⟨⟨(R u7 Z315 7),Z3550,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z997 84),(R Z4979 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1718,(R (R Z5863 u56 56) u120 120),Z1718,Z1718⟩,⟨Z2563,Z7202,Z2563,Z2563⟩⟩,⟨⟨Z476,Z3722,Z476,Z476⟩,⟨Z1127,(R Z5318 u107 107),Z1127,Z1127⟩,⟨Z1873,Z6446,Z1873,Z1873⟩,⟨(R u84 Z2707 84),(R Z7491 u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z602,Z3997,Z602,Z602⟩,⟨(R Z1338 u92 92),(R Z5479 u107 107),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u71 Z2019 71),Z6773,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7812 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3425,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z853 65),Z4813,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1577 u63 63),(R (R (R Z5695 u56 56) u100 100) u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2346 u125 125),(R Z7032 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z3591,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1023,(R Z5021 u107 107),Z1023,Z1023⟩,⟨Z1758,(R Z6014 u108 108),Z1758,Z1758⟩,⟨Z2610,Z7263,Z2610,Z2610⟩⟩,⟨⟨Z492,Z3763,Z492,Z492⟩,⟨(R u71 Z1165 71),Z5350,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1919 u69 69),(R Z6538 u92 92),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2766 u125 125),(R Z7592 u92 92),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z646 u69 69),Z4262,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1378,(R Z5526 u100 100),Z1378,Z1378⟩,⟨(R u57 Z2095 57),(R Z6859 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u64 Z3078 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z699 u80 80),(R (R Z4543 u56 56) u120 120),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1407,(R (R Z5605 u56 56) u120 120),Z1407,Z1407⟩,⟨(R Z2183 u108 108),Z6896,(R Z2183 u108 108),(R Z2183 u108 108)⟩⟩,⟨⟨Z247,Z3470,Z247,Z247⟩,⟨Z899,Z4857,Z899,Z899⟩,⟨Z1614,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1614,Z1614⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7105,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩⟩,⟨⟨Z410,Z3647,Z410,Z410⟩,⟨(R Z1073 u69 69),Z5242,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6226,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2646,(R Z7349 u108 108),Z2646,Z2646⟩⟩,⟨⟨Z548,Z3809,Z548,Z548⟩,⟨(R u84 Z1225 84),Z5410,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1962,(R Z6658 u108 108),Z1962,Z1962⟩,⟨Z2863,(R Z7701 u108 108),Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3339,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z725 7),Z4736,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1484,Z5628,Z1484,Z1484⟩,⟨Z2246,Z6931,Z2246,Z2246⟩⟩,⟨⟨(R Z295 u69 69),Z3521,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z941 u20 20),Z4935,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u1 Z1672 1),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2530,(R Z7168 u108 108),Z2530,Z2530⟩⟩,⟨⟨Z454,Z3691,Z454,Z454⟩,⟨Z1108,(R Z5283 u107 107),Z1108,Z1108⟩,⟨Z1830,Z6370,Z1830,Z1830⟩,⟨Z2665,(R Z7437 u80 80),Z2665,Z2665⟩⟩,⟨⟨Z565,Z3860,Z565,Z565⟩,⟨Z1288,Z5441,Z1288,Z1288⟩,⟨(R u7 Z1990 7),Z6746,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),(R Z7761 u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3385,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z811,(R Z4787 u100 100),Z811,Z811⟩,⟨(R u126 Z1544 126),(R Z5666 u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6988 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z3566,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1003 84),(R (R Z4988 u56 56) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1729,Z5958,Z1729,Z1729⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7217 u92 92),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z480,Z3730,Z480,Z480⟩,⟨(R u7 Z1135 7),(R (R Z5324 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1893,Z6474,Z1893,Z1893⟩,⟨Z2738,(R Z7523 u92 92),Z2738,Z2738⟩⟩,⟨⟨Z609,(R Z4014 u107 107),Z609,Z609⟩,⟨Z1343,Z5497,Z1343,Z1343⟩,⟨Z2030,(R (R Z6789 u80 80) u108 108),Z2030,Z2030⟩,⟨(R u57 Z3022 57),(R Z7823 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3433,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z864,(R Z4826 u100 100),Z864,Z864⟩,⟨(R u127 Z1583 127),(R (R (R Z5702 u56 56) u100 100) u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2382 126),Z7046,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 Z340 7),Z3596,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1032,(R (R Z5033 u56 56) u120 120),Z1032,Z1032⟩,⟨(R Z1762 u100 100),Z6050,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2619,(R (R Z7297 u80 80) u92 92),Z2619,Z2619⟩⟩,⟨⟨Z509,Z3778,Z509,Z509⟩,⟨(R u71 Z1172 71),(R Z5361 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1923 u69 69),(R (R Z6554 u92 92) u108 108),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2771 u125 125),(R Z7596 u92 92),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z651 u69 69),Z4306,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1385,(R (R Z5539 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u121 Z2117 121),Z6867,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 (R Z3263 u125 125) 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z703,Z4627,Z703,Z703⟩,⟨(R Z1418 u20 20),Z5611,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R Z2188 u108 108),Z6900,(R Z2188 u108 108),(R Z2188 u108 108)⟩⟩,⟨⟨Z268,Z3475,Z268,Z268⟩,⟨(R u84 Z904 84),(R Z4870 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u64 Z1624 64),(R (R Z5776 u56 56) u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u112 Z2482 112),(R Z7135 u92 92),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u65 Z422 65),Z3656,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1077,(R Z5248 u100 100),Z1077,Z1077⟩,⟨(R Z1817 u107 107),Z6286,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2651,(R (R Z7358 u92 92) u108 108),Z2651,Z2651⟩⟩,⟨⟨Z552,Z3824,Z552,Z552⟩,⟨(R u57 Z1242 57),Z5425,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1969,Z6686,Z1969,Z1969⟩,⟨(R u127 Z2868 127),(R Z7729 u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3353,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z748 71),(R Z4742 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1495 u125 125),Z5641,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2256,(R (R Z6942 u80 80) u108 108),Z2256,Z2256⟩⟩,⟨⟨(R u7 Z302 7),Z3528,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z945 84),Z4950,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1695 65),(R (R Z5829 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),(R Z7178 u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z461,Z3708,Z461,Z461⟩,⟨Z1116,(R (R Z5300 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1834,Z6394,Z1834,Z1834⟩,⟨Z2674,(R (R Z7448 u80 80) u92 92),Z2674,Z2674⟩⟩,⟨⟨Z574,Z3864,Z574,Z574⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5461 u56 56) u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u7 Z1996 7),(R Z6760 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R Z7792 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3410,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z825 1),(R (R Z4796 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1553,(R (R Z5672 u100 100) u107 107),Z1553,Z1553⟩,⟨Z2330,(R (R Z6997 u92 92) u108 108),Z2330,Z2330⟩⟩,⟨⟨(R u71 Z328 71),Z3572,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1012 84),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1736,Z5982,Z1736,Z1736⟩,⟨Z2590,(R Z7234 u108 108),Z2590,Z2590⟩⟩,⟨⟨Z484,Z3737,Z484,Z484⟩,⟨(R u7 Z1143 7),Z5341,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1898,Z6498,Z1898,Z1898⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7562 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z625,(R (R Z4111 u56 56) u120 120),Z625,Z625⟩,⟨Z1352,Z5504,Z1352,Z1352⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6840 u92 92),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨⟨Z163,Z3443,Z163,Z163⟩,⟨Z881,Z4832,Z881,Z881⟩,⟨(R u127 Z1589 127),Z5715,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z7058 u92 92),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z3610,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1050,Z5049,Z1050,Z1050⟩,⟨Z1767,(R Z6086 u108 108),Z1767,Z1767⟩,⟨Z2629,(R Z7310 u92 92),Z2629,Z2629⟩⟩,⟨⟨Z517,Z3784,Z517,Z517⟩,⟨Z1184,(R Z5373 u107 107),Z1184,Z1184⟩,⟨Z1931,Z6594,Z1931,Z1931⟩,⟨(R u126 Z2815 126),Z7610,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z657,(R (R Z4359 u56 56) u120 120),Z657,Z657⟩,⟨(R Z1389 u92 92),(R (R Z5563 u56 56) u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2131 u107 107),Z6884,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R (R (R Z3123 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z710 7),(R (R Z4699 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1459,(R Z5617 u107 107),Z1459,Z1459⟩,⟨Z2200,Z6911,Z2200,Z2200⟩⟩,⟨⟨Z287,Z3498,Z287,Z287⟩,⟨Z908,Z4878,Z908,Z908⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z5783 u56 56) u120 120),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128),(R Z7148 u108 108),(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z3670,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5256 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1822,(R (R Z6310 u80 80) u92 92),Z1822,Z1822⟩,⟨Z2657,Z7375,Z2657,Z2657⟩⟩,⟨⟨Z556,Z3835,Z556,Z556⟩,⟨(R u121 Z1270 121),Z5432,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1974,Z6710,Z1974,Z1974⟩,⟨(R u57 Z2940 57),(R Z7746 u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3372,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z761,Z4749,Z761,Z761⟩,⟨(R Z1499 u125 125),(R (R Z5647 u56 56) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2264 u48 48),Z6965,(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨(R u7 Z309 7),Z3545,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z952 84),Z4961,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1703 65),(R (R Z5854 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),Z7186,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z469,Z3715,Z469,Z469⟩,⟨Z1123,(R (R Z5310 u56 56) u120 120),Z1123,Z1123⟩,⟨Z1838,Z6422,Z1838,Z1838⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z7461 u80 80),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z3881,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1322,Z5471,Z1322,Z1322⟩,⟨(R u71 Z2012 71),Z6768,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7804 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨Z88,Z3417,Z88,Z88⟩,⟨(R u65 Z845 65),(R Z4804 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1559,(R Z5681 u100 100),Z1559,Z1559⟩,⟨Z2339,Z7003,Z2339,Z2339⟩⟩,⟨⟨(R u71 Z332 71),Z3583,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1019 84),Z5013,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1746,Z5998,Z1746,Z1746⟩,⟨Z2602,(R (R Z7253 u92 92) u108 108),Z2602,Z2602⟩⟩,⟨⟨Z488,Z3752,Z488,Z488⟩,⟨(R u7 Z1149 7),Z5346,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1903,(R Z6518 u108 108),Z1903,Z1903⟩,⟨Z2757,(R Z7588 u92 92),Z2757,Z2757⟩⟩,⟨⟨Z632,(R (R Z4242 u56 56) u120 120),Z632,Z632⟩,⟨Z1363,(R (R Z5518 u56 56) u120 120),Z1363,Z1363⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6846 u92 92),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3449,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z885 u20 20),Z4836,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u127 Z1594 127),Z5741,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2401,Z7065,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z366 71),Z3632,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1056,Z5206,Z1056,Z1056⟩,⟨Z1779,(R Z6130 u92 92),Z1779,Z1779⟩,⟨Z2634,Z7320,Z2634,Z2634⟩⟩,⟨⟨Z525,Z3795,Z525,Z525⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5387 u56 56) u107 107) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6614 u108 108),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2825,(R Z7645 u92 92),Z2825,Z2825⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4457 u56 56) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1393,(R Z5588 u100 100),Z1393,Z1393⟩,⟨(R (R Z2157 u46 46) u58 58),Z6888,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 Z3207 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3255 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z686,(R Z4473 u100 100),Z686,Z686⟩,⟨Z1401,(R Z5596 u100 100),Z1401,Z1401⟩,⟨Z2169,Z6893,Z2169,Z2169⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3456,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z894 84),(R (R (R Z4846 u56 56) u100 100) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1606,(R Z5753 u107 107),Z1606,Z1606⟩,⟨(R Z2427 u63 63),(R Z7080 u80 80),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u1 Z389 1),Z3642,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1067,(R (R Z5232 u56 56) u120 120),Z1067,Z1067⟩,⟨Z1790,(R Z6174 u80 80),Z1790,Z1790⟩,⟨Z2643,(R Z7339 u108 108),Z2643,Z2643⟩⟩,⟨⟨(R Z545 u107 107),Z3805,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1219 84),(R (R Z5405 u56 56) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1955,Z6646,Z1955,Z1955⟩,⟨(R (R Z2850 u56 56) u63 63),Z7676,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3326,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z720 7),(R (R Z4722 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5623 u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2214,Z6925,Z2214,Z2214⟩⟩,⟨⟨Z292,Z3506,Z292,Z292⟩,⟨Z928,(R (R Z4898 u56 56) u120 120),Z928,Z928⟩,⟨Z1659,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1659,Z1659⟩,⟨(R u57 Z2515 57),Z7158,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z446,Z3679,Z446,Z446⟩,⟨Z1105,Z5275,Z1105,Z1105⟩,⟨Z1827,Z6350,Z1827,Z1827⟩,⟨Z2662,(R Z7418 u80 80),Z2662,Z2662⟩⟩,⟨⟨Z561,Z3854,Z561,Z561⟩,⟨(R u121 Z1279 121),Z5438,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1984 7),(R Z6738 u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7755 u92 92) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3380,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z782 u48 48),Z4782,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u126 Z1539 126),(R Z5661 u100 100),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2313,(R Z6978 u108 108),Z2313,Z2313⟩⟩,⟨⟨(R u7 Z316 7),Z3551,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z999 84),(R Z4982 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1723,(R (R Z5866 u56 56) u120 120),Z1723,Z1723⟩,⟨Z2570,(R Z7205 u92 92),Z2570,Z2570⟩⟩,⟨⟨Z477,Z3725,Z477,Z477⟩,⟨Z1128,Z5319,Z1128,Z1128⟩,⟨Z1874,(R Z6454 u92 92),Z1874,Z1874⟩,⟨(R (R Z2713 u100 100) u120 120),Z7499,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z603,Z3999,Z603,Z603⟩,⟨Z1339,(R (R Z5485 u56 56) u120 120),Z1339,Z1339⟩,⟨(R u71 Z2021 71),(R Z6775 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R Z7813 u108 108),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3427,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z854 65),(R Z4814 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1578 u63 63),(R Z5696 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2347 u125 125),Z7037,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z3593,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1024,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1024,Z1024⟩,⟨(R Z1759 u100 100),Z6022,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2611,(R Z7268 u108 108),Z2611,Z2611⟩⟩,⟨⟨Z493,Z3773,Z493,Z493⟩,⟨(R u71 Z1167 71),(R Z5353 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1920 u69 69),(R Z6542 u92 92),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2767 u125 125),(R (R Z7593 u92 92) u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z647 u69 69),(R Z4266 u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1379,(R Z5527 u100 100),Z1379,Z1379⟩,⟨(R u57 Z2097 57),Z6861,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u64 Z3088 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z700 u80 80),(R (R Z4578 u56 56) u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1410,Z5606,Z1410,Z1410⟩,⟨(R Z2185 u108 108),(R Z6897 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩⟩,⟨⟨Z262,Z3471,Z262,Z262⟩,⟨(R u84 Z901 84),(R Z4859 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u64 Z1615 64),(R Z5759 u107 107),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u127 (R u112 Z2437 112) 127),(R Z7108 u92 92),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩⟩,⟨⟨(R u65 Z415 65),Z3649,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1074 u69 69),Z5243,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z1814 u100 100),(R Z6234 u80 80),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2647,(R Z7353 u92 92),Z2647,Z2647⟩⟩,⟨⟨Z549,Z3818,Z549,Z549⟩,⟨(R Z1232 u120 120),(R (R Z5412 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1963,Z6666,Z1963,Z1963⟩,⟨Z2864,Z7705,Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3341,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z742 71),Z4738,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1485,(R (R Z5629 u56 56) u120 120),Z1485,Z1485⟩,⟨Z2250,(R (R Z6936 u80 80) u92 92),Z2250,Z2250⟩⟩,⟨⟨(R Z296 u69 69),Z3522,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z942 u20 20),Z4937,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1689 65),(R Z5812 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z7172,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z456,Z3694,Z456,Z456⟩,⟨Z1110,(R (R Z5289 u56 56) u120 120),Z1110,Z1110⟩,⟨Z1831,Z6374,Z1831,Z1831⟩,⟨Z2666,(R (R Z7440 u80 80) u108 108),Z2666,Z2666⟩⟩,⟨⟨Z566,Z3861,Z566,Z566⟩,⟨Z1290,(R Z5449 u100 100),Z1290,Z1290⟩,⟨(R u7 Z1992 7),Z6748,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),(R (R Z7764 u92 92) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3386,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z814 1),Z4788,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u126 Z1545 126),(R Z5668 u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6992 u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z3568,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1006 84),Z4989,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1731,(R Z5970 u80 80),Z1731,Z1731⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7223 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z481,Z3732,Z481,Z481⟩,⟨(R u7 Z1137 7),Z5325,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1894,(R Z6478 u108 108),Z1894,Z1894⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7527 u92 92) u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z615,Z4030,Z615,Z615⟩,⟨Z1346,(R (R Z5500 u56 56) u120 120),Z1346,Z1346⟩,⟨(R Z2052 u48 48),(R Z6791 u80 80),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3032 57),Z7825,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨Z141,Z3437,Z141,Z141⟩,⟨Z869,Z4827,Z869,Z869⟩,⟨Z1584,(R Z5703 u100 100),Z1584,Z1584⟩,⟨(R u126 Z2384 126),(R Z7049 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 Z341 7),Z3606,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1044,(R (R Z5044 u56 56) u120 120),Z1044,Z1044⟩,⟨Z1763,(R Z6062 u92 92),Z1763,Z1763⟩,⟨Z2620,(R Z7298 u80 80),Z2620,Z2620⟩⟩,⟨⟨Z512,Z3780,Z512,Z512⟩,⟨(R u71 Z1174 71),Z5363,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1924,(R Z6562 u92 92),Z1924,Z1924⟩,⟨(R u126 Z2803 126),(R Z7601 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z652,Z4318,Z652,Z652⟩,⟨Z1386,(R (R Z5548 u56 56) u120 120),Z1386,Z1386⟩,⟨(R u121 Z2119 121),(R Z6874 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3095 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 (R u62 Z3277 62) 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z704 u80 80),(R (R Z4638 u56 56) u120 120),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1419 u20 20),Z5613,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2194,Z6904,Z2194,Z2194⟩⟩,⟨⟨Z269,Z3489,Z269,Z269⟩,⟨(R u84 Z905 84),(R Z4872 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u64 Z1625 64),Z5777,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R u112 (R Z2501 u108 108) 112) u128 128),Z7138,(R (R u112 (R Z2501 u108 108) 112) u128 128),(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z3661,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1079,(R (R Z5249 u100 100) u107 107),Z1079,Z1079⟩,⟨Z1819,(R Z6298 u80 80),Z1819,Z1819⟩,⟨Z2652,Z7363,Z2652,Z2652⟩⟩,⟨⟨Z553,Z3825,Z553,Z553⟩,⟨(R u57 Z1248 57),(R (R Z5428 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1971,(R Z6694 u108 108),Z1971,Z1971⟩,⟨(R u127 Z2869 127),(R (R Z7737 u92 92) u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3355,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z749 71),Z4743,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1496 u125 125),Z5643,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2257,Z6950,Z2257,Z2257⟩⟩,⟨⟨(R u7 Z304 7),Z3530,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z947 84),Z4953,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1698 65),(R (R Z5832 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),Z7179,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z462,Z3710,Z462,Z462⟩,⟨Z1118,(R (R Z5304 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1835,Z6406,Z1835,Z1835⟩,⟨Z2680,(R (R (R Z7449 u80 80) u92 92) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z3866,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5462,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u7 Z1997 7),Z6762,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7798,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3412,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z827 1),Z4797,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1554,(R (R Z5674 u100 100) u107 107),Z1554,Z1554⟩,⟨Z2332,(R Z6999 u92 92),Z2332,Z2332⟩⟩,⟨⟨(R u71 Z329 71),Z3574,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1015 84),(R Z5000 u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1738,Z5986,Z1738,Z1738⟩,⟨Z2592,(R Z7250 u92 92),Z2592,Z2592⟩⟩,⟨⟨Z485,Z3738,Z485,Z485⟩,⟨(R u7 Z1145 7),Z5342,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1899,Z6502,Z1899,Z1899⟩,⟨Z2748,(R Z7568 u92 92),Z2748,Z2748⟩⟩,⟨⟨Z628,Z4201,Z628,Z628⟩,⟨Z1358,(R (R Z5506 u56 56) u120 120),Z1358,Z1358⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6841 u92 92),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3445,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z882,Z4833,Z882,Z882⟩,⟨Z1590,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1590,Z1590⟩,⟨(R u126 Z2391 126),Z7059,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z361 71),Z3611,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1051,(R (R Z5051 u56 56) u120 120),Z1051,Z1051⟩,⟨Z1770,Z6094,Z1770,Z1770⟩,⟨Z2630,Z7311,Z2630,Z2630⟩⟩,⟨⟨Z518,Z3786,Z518,Z518⟩,⟨Z1196,(R (R Z5379 u56 56) u120 120),Z1196,Z1196⟩,⟨Z1937,Z6602,Z1937,Z1937⟩,⟨(R u126 Z2816 126),(R Z7628 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z663,Z4362,Z663,Z663⟩,⟨(R Z1390 u92 92),(R (R Z5574 u56 56) u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2136,Z6885,Z2136,Z2136⟩,(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z713 7),Z4702,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1461,(R Z5619 u107 107),Z1461,Z1461⟩,⟨Z2207,Z6919,Z2207,Z2207⟩⟩,⟨⟨Z288,Z3500,Z288,Z288⟩,⟨Z909,(R (R Z4880 u56 56) u120 120),Z909,Z909⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),Z5784,(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u108 108) 112) u128 128),Z7150,(R (R u112 (R (R Z2506 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u108 108) 112) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z3671,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5265 u56 56) u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1823,(R Z6314 u80 80),Z1823,Z1823⟩,⟨Z2658,Z7381,Z2658,Z2658⟩⟩,⟨⟨Z557,Z3837,Z557,Z557⟩,⟨(R u121 Z1271 121),Z5433,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1975,Z6713,Z1975,Z1975⟩,⟨(R u57 Z2941 57),(R Z7749 u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3373,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z769,(R Z4772 u100 100),Z769,Z769⟩,⟨(R u126 Z1530 126),Z5648,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2267 u48 48),(R Z6967 u108 108),(R Z2267 u48 48),(R Z2267 u48 48)⟩⟩,⟨⟨(R u7 Z310 7),Z3546,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z958,(R (R Z4963 u56 56) u120 120),Z958,Z958⟩,⟨(R u65 Z1704 65),(R (R Z5857 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),(R (R Z7192 u80 80) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z470,Z3716,Z470,Z470⟩,⟨Z1124,Z5314,Z1124,Z1124⟩,⟨Z1839,Z6430,Z1839,Z1839⟩,⟨(R (R Z2692 u20 20) u56 56),(R (R Z7464 u80 80) u108 108),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R (R (R Z597 u80 80) u92 92) u108 108),Z3895,(R (R (R Z597 u80 80) u92 92) u108 108),(R (R (R Z597 u80 80) u92 92) u108 108)⟩,⟨Z1331,(R Z5475 u107 107),Z1331,Z1331⟩,⟨(R u71 Z2013 71),(R Z6769 u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7806,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3420,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z847 65),Z4807,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1574,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1574,Z1574⟩,⟨(R Z2342 u125 125),(R Z7012 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3585,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5016,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1755,Z6002,Z1755,Z1755⟩,⟨Z2605,(R Z7255 u92 92),Z2605,Z2605⟩⟩,⟨⟨Z489,Z3754,Z489,Z489⟩,⟨(R u71 Z1158 71),Z5347,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1905,Z6526,Z1905,Z1905⟩,⟨Z2758,(R Z7589 u92 92),Z2758,Z2758⟩⟩,⟨⟨Z635,(R (R Z4243 u56 56) u120 120),Z635,Z635⟩,⟨Z1364,Z5519,Z1364,Z1364⟩,⟨Z2083,(R Z6847 u92 92),Z2083,Z2083⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3451,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z887 u20 20),(R Z4838 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u127 Z1595 127),(R (R Z5744 u56 56) u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2412,(R (R Z7072 u80 80) u92 92),Z2412,Z2412⟩⟩,⟨⟨(R u71 Z367 71),Z3633,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1058,(R Z5213 u107 107),Z1058,Z1058⟩,⟨Z1782,Z6138,Z1782,Z1782⟩,⟨Z2637,(R Z7322 u92 92),Z2637,Z2637⟩⟩,⟨⟨Z540,Z3799,Z540,Z540⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5388 u107 107),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6622,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2837,(R (R Z7648 u92 92) u108 108),Z2837,Z2837⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4458 u56 56) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1395,(R (R Z5589 u100 100) u107 107),Z1395,Z1395⟩,⟨(R (R Z2159 u46 46) u58 58),Z6889,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 Z3208 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3256 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z695,(R (R (R Z4502 u56 56) u100 100) u120 120),Z695,Z695⟩,⟨Z1404,Z5598,Z1404,Z1404⟩,⟨Z2171,Z6894,Z2171,Z2171⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3458,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z895,(R Z4847 u100 100),Z895,Z895⟩,⟨Z1611,(R Z5755 u107 107),Z1611,Z1611⟩,⟨(R u112 Z2429 112),(R Z7097 u92 92),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u1 Z392 1),Z3644,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1070 u69 69),Z5237,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1791,(R Z6194 u92 92),Z1791,Z1791⟩,⟨Z2644,Z7341,Z2644,Z2644⟩⟩,⟨⟨Z546,Z3806,Z546,Z546⟩,⟨(R u84 Z1220 84),Z5406,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1957,Z6650,Z1957,Z1957⟩,⟨(R Z2851 u63 63),(R Z7683 u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3328,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z722 7),(R (R Z4723 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5626,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2244,Z6926,Z2244,Z2244⟩⟩,⟨⟨Z293,Z3517,Z293,Z293⟩,⟨(R Z938 u20 20),(R (R Z4901 u56 56) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1663 1),(R Z5805 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2516 57),(R Z7163 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z452,Z3689,Z452,Z452⟩,⟨Z1106,(R Z5279 u107 107),Z1106,Z1106⟩,⟨Z1828,Z6358,Z1828,Z1828⟩,⟨Z2663,(R Z7422 u80 80),Z2663,Z2663⟩⟩,⟨⟨Z563,Z3858,Z563,Z563⟩,⟨(R u121 Z1280 121),Z5439,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1986 7),Z6741,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),(R Z7757 u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3382,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z783 u48 48),Z4784,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u126 Z1541 126),(R (R Z5663 u100 100) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6986,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z3563,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1000 84),Z4985,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1724,(R (R Z5869 u56 56) u120 120),Z1724,Z1724⟩,⟨Z2576,Z7206,Z2576,Z2576⟩⟩,⟨⟨Z478,Z3727,Z478,Z478⟩,⟨Z1129,Z5321,Z1129,Z1129⟩,⟨Z1876,Z6462,Z1876,Z1876⟩,⟨Z2719,(R Z7508 u108 108),Z2719,Z2719⟩⟩,⟨⟨Z605,(R Z4002 u100 100),Z605,Z605⟩,⟨(R Z1340 u92 92),Z5486,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u71 Z2022 71),Z6777,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),Z7815,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3428,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z856 65),(R (R Z4823 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1579 u63 63),(R Z5698 u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z7038 u80 80),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z3594,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1025,(R Z5027 u107 107),Z1025,Z1025⟩,⟨(R Z1760 u100 100),Z6026,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2612,Z7270,Z2612,Z2612⟩⟩,⟨⟨Z499,Z3775,Z499,Z499⟩,⟨(R u71 Z1169 71),(R (R Z5354 u100 100) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1921 u69 69),(R Z6546 u92 92),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R Z2769 u125 125),(R Z7594 u92 92),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z4301 u56 56) u120 120),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1381,(R (R (R Z5529 u56 56) u100 100) u120 120),Z1381,Z1381⟩,⟨(R u57 Z2099 57),Z6864,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u64 Z3089 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z701 u80 80),(R (R Z4579 u56 56) u120 120),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1413,(R Z5608 u107 107),Z1413,Z1413⟩,⟨(R Z2186 u108 108),Z6898,(R Z2186 u108 108),(R Z2186 u108 108)⟩⟩,⟨⟨Z264,Z3472,Z264,Z264⟩,⟨(R u84 Z902 84),(R (R Z4865 u56 56) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u64 Z1616 64),(R (R Z5765 u56 56) u120 120),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u127 Z2441 127),Z7111,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u65 Z418 65),Z3651,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1075 u69 69),(R (R Z5244 u56 56) u120 120),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6254 u92 92),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2648,(R Z7355 u92 92),Z2648,Z2648⟩⟩,⟨⟨Z550,Z3821,Z550,Z550⟩,⟨Z1235,Z5413,Z1235,Z1235⟩,⟨Z1966,(R Z6674 u108 108),Z1966,Z1966⟩,⟨(R u127 Z2865 127),(R Z7708 u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3351,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z745 71),(R Z4739 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1487,Z5630,Z1487,Z1487⟩,⟨Z2251,(R Z6937 u80 80),Z2251,Z2251⟩⟩,⟨⟨(R Z297 u69 69),Z3524,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z943,Z4939,Z943,Z943⟩,⟨(R u65 Z1692 65),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2538 121),Z7175,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z457,Z3696,Z457,Z457⟩,⟨Z1112,Z5290,Z1112,Z1112⟩,⟨Z1832,Z6382,Z1832,Z1832⟩,⟨Z2668,(R (R Z7444 u80 80) u92 92),Z2668,Z2668⟩⟩,⟨⟨Z569,Z3862,Z569,Z569⟩,⟨Z1302,(R (R (R Z5451 u56 56) u100 100) u120 120),Z1302,Z1302⟩,⟨(R u7 Z1993 7),(R Z6749 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z7768 u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3388,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z817 1),(R Z4790 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u126 Z1546 126),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2323,(R Z6993 u92 92),Z2323,Z2323⟩⟩,⟨⟨(R u71 Z322 71),Z3569,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1008 84),(R Z4992 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1734,Z5974,Z1734,Z1734⟩,⟨(R (R Z2586 u54 54) u58 58),Z7225,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z482,Z3733,Z482,Z482⟩,⟨(R u7 Z1139 7),Z5327,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1895,Z6486,Z1895,Z1895⟩,⟨(R (R Z2741 u54 54) u61 61),Z7544,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z620,(R (R Z4038 u56 56) u120 120),Z620,Z620⟩,⟨Z1347,Z5501,Z1347,Z1347⟩,⟨(R Z2053 u56 56),(R Z6808 u92 92),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3033 57),(R Z7828 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨Z156,Z3439,Z156,Z156⟩,⟨Z871,Z4828,Z871,Z871⟩,⟨(R u127 Z1586 127),(R (R (R Z5705 u56 56) u100 100) u120 120),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7050,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z3608,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1046,Z5045,Z1046,Z1046⟩,⟨(R Z1764 u100 100),Z6074,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2623,(R Z7301 u80 80),Z2623,Z2623⟩⟩,⟨⟨Z514,Z3782,Z514,Z514⟩,⟨(R u71 Z1175 71),(R (R Z5370 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1925,(R Z6566 u92 92),Z1925,Z1925⟩,⟨(R u126 Z2806 126),Z7605,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z653,Z4350,Z653,Z653⟩,⟨Z1387,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1387,Z1387⟩,⟨(R u121 Z2126 121),Z6876,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z3120 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3317,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z705,(R (R Z4639 u56 56) u120 120),Z705,Z705⟩,⟨(R Z1420 u20 20),(R (R Z5614 u56 56) u120 120),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2196,(R Z6907 u92 92),Z2196,Z2196⟩⟩,⟨⟨Z270,Z3491,Z270,Z270⟩,⟨(R u84 Z906 84),(R (R (R Z4873 u56 56) u107 107) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u64 Z1626 64),(R (R Z5780 u56 56) u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128),(R Z7141 u108 108),(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z3663,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1082,(R Z5253 u100 100),Z1082,Z1082⟩,⟨Z1820,(R Z6302 u80 80),Z1820,Z1820⟩,⟨Z2655,(R Z7366 u108 108),Z2655,Z2655⟩⟩,⟨⟨Z554,Z3830,Z554,Z554⟩,⟨(R u121 Z1265 121),Z5429,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1972,(R Z6698 u108 108),Z1972,Z1972⟩,⟨(R Z2874 u120 120),(R Z7741 u92 92),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3357,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z751 71),Z4745,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1497 u125 125),(R (R Z5644 u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2258,(R Z6955 u108 108),Z2258,Z2258⟩⟩,⟨⟨(R u7 Z305 7),Z3531,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z948 84),Z4956,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1700 65),Z5833,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z7181,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z464,Z3712,Z464,Z464⟩,⟨Z1119,(R (R Z5307 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1836,(R Z6410 u92 92),Z1836,Z1836⟩,⟨(R (R Z2689 u20 20) u56 56),(R (R Z7451 u80 80) u92 92),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z3868,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5468,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u71 Z2007 71),Z6765,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),(R Z7799 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3413,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z840 65),Z4800,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1555,(R (R Z5676 u100 100) u107 107),Z1555,Z1555⟩,⟨Z2334,(R Z7000 u92 92),Z2334,Z2334⟩⟩,⟨⟨(R u71 Z330 71),Z3578,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5009 u56 56) u120 120),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1743,(R Z5990 u92 92),Z1743,Z1743⟩,⟨Z2596,(R Z7251 u92 92),Z2596,Z2596⟩⟩,⟨⟨Z486,Z3739,Z486,Z486⟩,⟨(R u7 Z1146 7),(R Z5343 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1900,Z6506,Z1900,Z1900⟩,⟨Z2749,(R Z7578 u92 92),Z2749,Z2749⟩⟩,⟨⟨Z629,(R Z4206 u100 100),Z629,Z629⟩,⟨Z1359,Z5511,Z1359,Z1359⟩,⟨(R u112 Z2058 112),(R Z6843 u92 92),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3446,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z883,Z4834,Z883,Z883⟩,⟨Z1591,(R Z5723 u107 107),Z1591,Z1591⟩,⟨(R u126 Z2393 126),Z7061,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z363 71),Z3613,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1053,(R (R Z5054 u56 56) u120 120),Z1053,Z1053⟩,⟨Z1771,(R Z6110 u80 80),Z1771,Z1771⟩,⟨Z2632,Z7313,Z2632,Z2632⟩⟩,⟨⟨Z519,Z3789,Z519,Z519⟩,⟨(R Z1203 u20 20),Z5380,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6606,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),Z7637,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4411 u56 56) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1391 u92 92),(R (R Z5578 u56 56) u120 120),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2145,(R Z6886 u80 80),Z2145,Z2145⟩,(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3322,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z714 7),(R (R Z4710 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1464,(R Z5620 u107 107),Z1464,Z1464⟩,⟨Z2210,(R Z6922 u92 92),Z2210,Z2210⟩⟩,⟨⟨Z289,Z3501,Z289,Z289⟩,⟨Z910,(R (R Z4891 u56 56) u120 120),Z910,Z910⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5786 u56 56) u120 120),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2507,Z7152,Z2507,Z2507⟩⟩,⟨⟨Z436,Z3672,Z436,Z436⟩,⟨(R (R Z1101 u30 30) u54 54),Z5266,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1824,(R Z6318 u80 80),Z1824,Z1824⟩,⟨Z2659,(R Z7384 u108 108),Z2659,Z2659⟩⟩,⟨⟨Z558,Z3839,Z558,Z558⟩,⟨(R u121 Z1274 121),(R Z5434 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1976,Z6731,Z1976,Z1976⟩,⟨(R u57 Z2945 57),(R (R Z7750 u92 92) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3375,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z770,Z4774,Z770,Z770⟩,⟨(R u126 Z1533 126),(R (R Z5650 u56 56) u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2268 u48 48),(R Z6972 u92 92),(R Z2268 u48 48),(R Z2268 u48 48)⟩⟩,⟨⟨(R u7 Z312 7),Z3547,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z961,Z4964,Z961,Z961⟩,⟨Z1706,Z5858,Z1706,Z1706⟩,⟨Z2556,(R (R Z7198 u80 80) u108 108),Z2556,Z2556⟩⟩,⟨⟨Z472,Z3718,Z472,Z472⟩,⟨Z1125,Z5316,Z1125,Z1125⟩,⟨Z1842,(R Z6434 u108 108),Z1842,Z1842⟩,⟨(R u84 Z2696 84),(R Z7466 u80 80),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R (R (R Z598 u80 80) u92 92) u108 108),Z3974,(R (R (R Z598 u80 80) u92 92) u108 108),(R (R (R Z598 u80 80) u92 92) u108 108)⟩,⟨(R Z1336 u92 92),(R Z5476 u107 107),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u71 Z2016 71),Z6770,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7808 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3422,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z849 65),(R (R Z4810 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1575 u63 63),(R Z5685 u100 100),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R Z2344 u125 125),Z7014,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z334,Z3586,Z334,Z334⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z5018 u56 56) u120 120),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1756,Z6006,Z1756,Z1756⟩,⟨Z2607,Z7258,Z2607,Z2607⟩⟩,⟨⟨Z490,Z3756,Z490,Z490⟩,⟨(R u71 Z1161 71),Z5348,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1909,Z6530,Z1909,Z1909⟩,⟨Z2761,(R Z7590 u92 92),Z2761,Z2761⟩⟩,⟨⟨Z641,Z4246,Z641,Z641⟩,⟨Z1365,(R Z5522 u100 100),Z1365,Z1365⟩,⟨(R u57 Z2086 57),Z6856,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3071⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3452,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z888 u20 20),(R Z4839 u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u127 Z1597 127),(R (R Z5747 u56 56) u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2423 u48 48),(R Z7073 u80 80),(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u71 Z370 71),Z3635,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1060,Z5216,Z1060,Z1060⟩,⟨Z1787,Z6142,Z1787,Z1787⟩,⟨Z2638,(R Z7333 u92 92),Z2638,Z2638⟩⟩,⟨⟨(R Z541 u107 107),Z3800,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u84 Z1209 84),Z5393,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1951,Z6626,Z1951,Z1951⟩,⟨(R (R Z2847 u56 56) u63 63),(R Z7663 u108 108),(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨Z683,(R (R Z4459 u56 56) u120 120),Z683,Z683⟩,⟨Z1397,(R Z5593 u100 100),Z1397,Z1397⟩,⟨(R Z2160 u58 58),Z6890,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u126 Z3209 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45691 ok45691)
