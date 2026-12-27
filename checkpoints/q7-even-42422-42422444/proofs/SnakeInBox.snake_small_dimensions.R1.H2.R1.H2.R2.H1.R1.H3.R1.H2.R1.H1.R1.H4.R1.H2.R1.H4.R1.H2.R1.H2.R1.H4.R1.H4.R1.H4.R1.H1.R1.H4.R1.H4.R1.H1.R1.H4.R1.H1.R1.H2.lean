import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s30993 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7895981166252251250712) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 117661435084876) (lf 15369347237) (lf 15369347237)) (node (lf 99739700883462732043010058) (lf 134701986414640) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781975) (lf 828759095439196208) (lf 16577781975) (lf 16577781975))) (node (node (lf 112161729912964) (lf 774704902646890524) (lf 112161729912964) (lf 112161729912964)) (node (lf 103915728511141) (lf 9150548947436481200212) (lf 103915728511141) (lf 103915728511141)) (node (lf 186922681647124) (lf 5903651732698609958920) (lf 186922681647124) (lf 186922681647124)) (lf 3227925)) (node (node (lf 10256777044238889312262) (lf 125355869110316) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1499191) (lf 1130525561656688652) (lf 1499191) (lf 1499191)) (node (lf 1827025) (lf 7010501415318493364236) (lf 1827025) (lf 1827025)) (lf 3350935)) (node (node (lf 1279038238836817932) (lf 136351656640566) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823216705591) (lf 1130494776672829472) (lf 69823216705591) (lf 69823216705591)) (node (lf 1941709) (lf 6789149499130388987926) (lf 1941709) (lf 1941709)) (lf 3391859))) (node (node (node (lf 1597603) (lf 819738699897421848) (lf 1597603) (lf 1597603)) (node (lf 15503646887) (lf 126458199326806) (lf 15503646887) (lf 15503646887)) (node (lf 130306155323595) (lf 1130517868430622782) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007229) (lf 7674737351848366751806) (lf 2007229) (lf 2007229))) (node (node (lf 5435957257) (lf 837755297430192156) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 9371981937213971415130) (lf 3154468903) (lf 3154468903)) (node (lf 16577650839) (lf 7010591485112017682440) (lf 16577650839) (lf 16577650839)) (lf 3490077)) (node (node (lf 18143619751945) (lf 9150611975841031946284) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841239) (lf 1130507970007253012) (lf 105015642841239) (lf 105015642841239)) (node (lf 15504007331) (lf 792710507210866700) (lf 15504007331) (lf 15504007331)) (lf 3375437)) (node (node (lf 8117414155484147122316) (lf 9150566945342316298294) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235342531) (lf 1130496975964553252) (lf 15235342531) (lf 15235342531)) (node (lf 15906513073) (lf 7010483408616565243930) (lf 15906513073) (lf 15906513073)) (lf 837753097467133963))) (node (node (node (lf 10000375941) (lf 136349643374616) (lf 10000375941) (lf 10000375941)) (node (lf 101166882275464) (lf 16643981418) (lf 101166882275464) (lf 101166882275464)) (node (lf 5302214727) (lf 138002266128458) (lf 5302214727) (lf 5302214727)) (lf 3162371)) (node (node (lf 1220629) (lf 954848888547246108) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 1103473177297993736) (lf 3959873587) (lf 3959873587)) (node (lf 1558295504352788506) (lf 8191291192222633558024) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195179)) (node (node (lf 10268876937) (lf 918833285130944564) (lf 10268876937) (lf 10268876937)) (node (lf 1405189058262908952) (lf 1130500273559961622) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 65427989127207) (lf 7010438369321756573716) (lf 65427989127207) (lf 65427989127207)) (lf 3424599)) (node (node (lf 158331889221648) (lf 136351925076026) (lf 158331889221648) (lf 158331889221648)) (node (lf 56630151028807) (lf 1130496976098770982) (lf 56630151028807) (lf 56630151028807)) (node (lf 2007219) (lf 909815092638990368) (lf 2007219) (lf 2007219)) (lf 12214255627))) (node (node (node (lf 10201669764) (lf 8486457120597125791768) (lf 10201669764) (lf 10201669764)) (node (lf 102266125508770) (lf 126450951569480) (lf 102266125508770) (lf 102266125508770)) (node (lf 5839151171) (lf 7453115184498247565320) (lf 5839151171) (lf 5839151171)) (lf 3293449)) (node (node (lf 99516339626117) (lf 7527082324569524437036) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638464533) (lf 1103512759717183496) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832803997) (lf 666609717644263436) (lf 14832803997) (lf 14832803997)) (lf 3522869)) (node (node (lf 12550643867) (lf 102266795671606) (lf 12550643867) (lf 12550643867)) (node (lf 105016045559963) (lf 1130493676758532122) (lf 105016045559963) (lf 105016045559963)) (node (lf 1108016365720617126) (lf 6789167512429386874900) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359079)) (node (node (lf 15235080355) (lf 981886980462428218) (lf 15235080355) (lf 15235080355)) (node (lf 7047028807) (lf 1130500274902138922) (lf 7047028807) (lf 7047028807)) (node (lf 2023543) (lf 8781478932684030279718) (lf 2023543) (lf 2023543)) (lf 112157300195339)))) (node (node (node (node (lf 155659) (lf 9371720692151699734552) (lf 155659) (lf 155659)) (node (lf 125906229436549) (lf 13691076684) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410282221763) (lf 1130507972423172152) (lf 120410282221763) (lf 120410282221763)) (node (lf 2039929) (lf 8191210153817619808312) (lf 2039929) (lf 2039929))) (node (node (lf 385041) (lf 810733699665920028) (lf 385041) (lf 385041)) (node (lf 103915460010125) (lf 9150611997831264501844) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 6789122469836043321352) (lf 1761367) (lf 1761367)) (lf 3277079)) (node (node (lf 12282175639) (lf 139649520484396) (lf 12282175639) (lf 12282175639)) (node (lf 34638441930775) (lf 1130485979774369812) (lf 34638441930775) (lf 34638441930775)) (node (lf 1712289) (lf 6789149493632830849036) (lf 1712289) (lf 1712289)) (lf 3342661)) (node (node (lf 86322065875085) (lf 981884780365283382) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732696719070832541742) (lf 1130504672277626912) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 15906480301) (lf 7453313350578433622038) (lf 15906480301) (lf 15906480301)) (lf 3375481))) (node (node (node (lf 1409359877) (lf 102264782405656) (lf 1409359877) (lf 1409359877)) (node (lf 11208532105) (lf 125358956118106) (lf 11208532105) (lf 11208532105)) (node (lf 121510062301325) (lf 1130534361105285182) (lf 121510062301325) (lf 121510062301325)) (node (lf 1126034063100707004) (lf 936853183077679166) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1204243) (lf 837755299711893532) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 1144039658134257764) (lf 7449468967) (lf 7449468967)) (node (lf 2040023) (lf 828737105206640648) (lf 2040023) (lf 2040023)) (lf 3244321)) (node (node (lf 10330428900450345598984) (lf 9150404814656219037748) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 7010591510958326464662) (lf 1130525562193559572) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6778806309) (lf 7674674273965792755724) (lf 6778806309) (lf 6778806309)) (lf 3211601)) (node (node (lf 1564833) (lf 1035927976967716918) (lf 1564833) (lf 1564833)) (node (lf 6778593347) (lf 1103486373316771876) (lf 6778593347) (lf 6778593347)) (node (lf 15839396016) (lf 7305739400187512029210) (lf 15839396016) (lf 15839396016)) (lf 1116976278524854279))) (node (node (node (lf 73735) (lf 963853888912949272) (lf 73735) (lf 73735)) (node (lf 58827026571307) (lf 963882476215304264) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731143) (lf 138002668781648) (lf 7449731143) (lf 7449731143)) (lf 3252619)) (node (node (lf 46731190542357) (lf 9150503880653881835548) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282405043) (lf 1130500272620437512) (lf 12282405043) (lf 12282405043)) (node (lf 9224371956933029675162) (lf 5682263784414951669772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440941)) (node (node (lf 12416458905) (lf 8412634130898297126964) (lf 12416458905) (lf 12416458905)) (node (lf 16711622839) (lf 1130507970141470742) (lf 16711622839) (lf 16711622839)) (node (lf 108203214782563847118798886) (lf 7305604288900155785236) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440987)) (node (node (lf 1319065) (lf 1026922976333332538) (lf 1319065) (lf 1319065)) (node (lf 98530627489893313900199942) (lf 1103486373450989606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023603) (lf 6789194542823244169252) (lf 2023603) (lf 2023603)) (lf 589835))) (node (node (node (lf 614411) (lf 8412679151501408124952) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 8486457149184428113996) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150867) (lf 5903624711100845686792) (lf 14430150867) (lf 14430150867)) (lf 3244301)) (node (node (lf 6641530511650192507012) (lf 8043600165833586163756) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1387139475112755220) (lf 1130485979237498892) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 69825364451415) (lf 7674521151578461880332) (lf 69825364451415) (lf 69825364451415)) (lf 3227961)) (node (node (lf 12550627475) (lf 8486340043499488362550) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 1130504671874973722) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66527500755017) (lf 7305739396888977145876) (lf 66527500755017) (lf 66527500755017)) (lf 3309929)) (node (node (lf 1351717) (lf 9371981919621785370682) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 1130512369530224682) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121147447) (lf 7674737338654227218470) (lf 8121147447) (lf 8121147447)) (lf 702645109585575960)))) (node (node (node (node (lf 548883) (lf 7896017195049270280216) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 119860995244116) (lf 56628540203047) (lf 56628540203047)) (node (lf 119860459299010) (lf 1103496270263746616) (lf 119860459299010) (lf 119860459299010)) (node (lf 2089211) (lf 891813888269008952) (lf 2089211) (lf 2089211))) (node (node (lf 647215) (lf 9371756723147742019612) (lf 647215) (lf 647215)) (node (lf 8707655931444491223180) (lf 9372062998708729348180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104422856248672278) (lf 6789149491433807593480) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162395)) (node (node (lf 963870386017198226) (lf 918828889097732140) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 93696104730989123407855654) (lf 1130493676355878932) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7181475939) (lf 7453250294686092181516) (lf 7181475939) (lf 7181475939)) (lf 3260743)) (node (node (lf 121506840682645) (lf 9150503894947532996662) (lf 121506840682645) (lf 121506840682645)) (node (lf 17114325175) (lf 1103496268653133856) (lf 17114325175) (lf 17114325175)) (node (lf 69826438324303) (lf 8191210135125922136086) (lf 69826438324303) (lf 69826438324303)) (lf 3473785))) (node (node (node (lf 2483134469) (lf 10201137176) (lf 2483134469) (lf 2483134469)) (node (lf 12416589989) (lf 139652607492186) (lf 12416589989) (lf 12416589989)) (node (lf 1062963875027697804) (lf 1130525565549002822) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523604031) (lf 8191291226307494019142) (lf 8523604031) (lf 8523604031))) (node (node (lf 3422773267) (lf 117658213859356) (lf 3422773267) (lf 3422773267)) (node (lf 167129056133164) (lf 1130484879457419272) (lf 167129056133164) (lf 167129056133164)) (node (lf 1745049) (lf 8781505937789120135176) (lf 1745049) (lf 1745049)) (lf 3195173)) (node (node (lf 88520954929289) (lf 116560312827956) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651826838) (lf 1130488178931875862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1099008066820260004) (lf 855760901994168332) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375445)) (node (node (lf 1826971) (lf 12482838586) (lf 1826971) (lf 1826971)) (node (lf 6778626121) (lf 1130514568150859812) (lf 6778626121) (lf 6778626121)) (node (lf 811091) (lf 6789167519026456641568) (lf 811091) (lf 811091)) (lf 11543085063))) (node (node (node (lf 1122313) (lf 7822338305145354944536) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 1144026463994478664) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396576851988690042896) (lf 1130534363252768862) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3326211)) (node (node (lf 83417800140907063963435012) (lf 9371900838335818137628) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550856883) (lf 1103490769484300296) (lf 12550856883) (lf 12550856883)) (node (lf 1810651) (lf 6272559594774731063308) (lf 1810651) (lf 1810651)) (lf 3244337)) (node (node (lf 32437539397651) (lf 9150539922645040398388) (lf 32437539397651) (lf 32437539397651)) (node (lf 1116994424628740248) (lf 1130517865746268182) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 135805726941383) (lf 7453205263087864905748) (lf 135805726941383) (lf 135805726941383)) (lf 3318163)) (node (node (lf 2885984291) (lf 8043699252721969889338) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 1130514568285077542) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859795) (lf 6789167522324991524902) (lf 1859795) (lf 1859795)) (lf 868359))) (node (node (node (lf 42334217805837) (lf 8486529178191163850776) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351104630041640972) (lf 9150566957436944203852) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698602707) (lf 7674512142180183867400) (lf 14698602707) (lf 14698602707)) (lf 3162383)) (node (node (lf 7822230220957683957892) (lf 837764093523214380) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 1130494775330652172) (lf 103916265447573) (lf 103916265447573)) (node (lf 12913288357382577635406) (lf 7305604284502109274124) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3440955)) (node (node (lf 981886983818403986) (lf 12214403126) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685107373) (lf 1130517866014703642) (lf 12685107373) (lf 12685107373)) (node (lf 13282196222757368004680) (lf 891794097059708948) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3441003)) (node (node (lf 55528357404677) (lf 14362001480) (lf 55528357404677) (lf 55528357404677)) (node (lf 57729796874249) (lf 134701583761450) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986667575) (lf 7305739408983605051434) (lf 7986667575) (lf 7986667575)) (lf 8412417942723020161048)))) (node (node (node (node (lf 1335429) (lf 9150395792063801491480) (lf 1335429) (lf 1335429)) (node (lf 10847144912193109417990) (lf 136353669906516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921869) (lf 1103512762938409016) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056413) (lf 8191291218610912624696) (lf 2056413) (lf 2056413))) (node (node (lf 3288473613) (lf 7527091322972686172188) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 1035945569153761366) (lf 3288719403) (lf 3288719403)) (node (lf 14967038151) (lf 7453250292487068925960) (lf 14967038151) (lf 14967038151)) (lf 3293467)) (node (node (lf 31337759301653) (lf 9371900847131911159852) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107957911) (lf 1103478675661520916) (lf 101717107957911) (lf 101717107957911)) (node (lf 15504023779) (lf 8781415867995595816972) (lf 15504023779) (lf 15504023779)) (lf 3162443)) (node (node (lf 6936696433977169445004) (lf 8486466144289054965814) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 614467) (lf 137999447556128) (lf 614467) (lf 614467)) (node (lf 17047609574) (lf 8781541974282720559126) (lf 17047609574) (lf 17047609574)) (lf 3219847))) (node (node (node (lf 303109) (lf 119856968712216) (lf 303109) (lf 303109)) (node (lf 828759099600830600) (lf 139653278580836) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436465227) (lf 1130534361642156102) (lf 5436465227) (lf 5436465227)) (node (lf 1148555360443547838) (lf 999910174930747466) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14161191059) (lf 10469851164) (lf 14161191059) (lf 14161191059)) (node (lf 167129056116752) (lf 1103469878763061256) (lf 167129056116752) (lf 167129056116752)) (node (lf 52232909840411) (lf 891787499989942280) (lf 52232909840411) (lf 52232909840411)) (lf 3227943)) (node (node (lf 12416393367) (lf 126455917625396) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136309) (lf 1130493676490096662) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892455) (lf 8191264172823892541452) (lf 1892455) (lf 1892455)) (lf 3490133)) (node (node (lf 999903581619568790) (lf 119859250413626) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 11953940561512800731140) (lf 1130525563267301412) (lf 11953940561512800731140) (lf 11953940561512800731140)) (node (lf 2023669) (lf 7453313356075991760928) (lf 2023669) (lf 2023669)) (lf 12080021515))) (node (node (node (lf 79791760533807327459983364) (lf 9150503878454858579992) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102815948431523) (lf 119853881704520) (lf 102815948431523) (lf 102815948431523)) (node (lf 1728595) (lf 5682227753418909384712) (lf 1728595) (lf 1728595)) (lf 3178761)) (node (node (lf 117108525670547) (lf 9371927859933582409756) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824083) (lf 1130517864806744072) (lf 12550824083) (lf 12550824083)) (node (lf 1810645) (lf 7305577262904345001996) (lf 1810645) (lf 1810645)) (lf 3391797)) (node (node (lf 10404224881745549475850) (lf 9150611980239078457396) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1414164371814629402) (lf 137998776467478) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1108016365720846534) (lf 7010501419716539875348) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3391845)) (node (node (lf 12013838499) (lf 8043744288718243676218) (lf 12013838499) (lf 12013838499)) (node (lf 126458200121538) (lf 134701315325990) (lf 126458200121538) (lf 126458200121538)) (node (lf 2040053) (lf 7453313359374526644262) (lf 2040053) (lf 2040053)) (lf 125351037042699))) (node (node (node (lf 95118293049477) (lf 1035911484293300248) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 1117004865827848268) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 7010438362724686807048) (lf 14698569875) (lf 14698569875)) (lf 3293455)) (node (node (lf 47832446984211) (lf 112161729380396) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424759956) (lf 1130507969470382092) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 17114587351) (lf 7305631306099873546252) (lf 17114587351) (lf 17114587351)) (lf 3211583)) (node (node (lf 15944730714125) (lf 119858981978166) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 1130534358689366042) (lf 12684992669) (lf 12684992669)) (node (lf 1630363545429098538) (lf 6272586621870053474326) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3309935)) (node (node (lf 15369281699) (lf 868424) (lf 15369281699) (lf 15369281699)) (node (lf 58829174317131) (lf 1130507971886301232) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712130743) (lf 7674737340853250474026) (lf 16712130743) (lf 16712130743)) (lf 94568200896536))))) (node (node (node (node (node (lf 155653) (lf 8412490000317058220056) (lf 155653) (lf 155653)) (node (lf 12148056197) (lf 119860458373196) (lf 12148056197) (lf 12148056197)) (node (lf 99740291179273090748661770) (lf 138000521297968) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781943) (lf 855780693203468336) (lf 16577781943) (lf 16577781943))) (node (node (lf 112161730035853) (lf 7895981168451274506268) (lf 112161730035853) (lf 112161730035853)) (node (lf 97318390243469) (lf 8412697198885266473044) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916693) (lf 6789095448238279049224) (lf 14295916693) (lf 14295916693)) (lf 3162391)) (node (node (lf 10256777044238822162438) (lf 126455380754476) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 31339772796967) (lf 134699570495500) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826977) (lf 7453223273088327909388) (lf 1826977) (lf 1826977)) (lf 3547567)) (node (node (lf 1279039888305586188) (lf 139650191573046) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1432179320012849198) (lf 1103475377931894816) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1941677) (lf 7305658333195195957270) (lf 1941677) (lf 1941677)) (lf 3424627))) (node (node (node (lf 106663500726404) (lf 8412535036313332006936) (lf 106663500726404) (lf 106663500726404)) (node (lf 126456052375714) (lf 14362165334) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912724082829) (lf 1130525565012131902) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941725) (lf 891817186803892286) (lf 1941725) (lf 1941725))) (node (node (lf 3288604689) (lf 7527109337371195686940) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 1117012562409242714) (lf 4228243499) (lf 4228243499)) (node (lf 9076798001593970114710) (lf 7305739390291907379208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522845)) (node (node (lf 31338296188949) (lf 9372062976718496792620) (lf 31338296188949) (lf 31338296188949)) (node (lf 100617327796375) (lf 1130512368053829652) (lf 100617327796375) (lf 100617327796375)) (node (lf 1035953273856082082) (lf 7010591487311040937996) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391821)) (node (node (lf 8117414157133615890572) (lf 9371927874227233570870) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161633475) (lf 1130500274499485732) (lf 14161633475) (lf 14161633475)) (node (lf 15973843152) (lf 7305631313796454940698) (lf 15973843152) (lf 15973843152)) (lf 10200743943))) (node (node (node (lf 11074117765) (lf 139648178307096) (lf 11074117765) (lf 11074117765)) (node (lf 101166882259080) (lf 17046683754) (lf 101166882259080) (lf 101166882259080)) (node (lf 6375989323) (lf 1130534361910591562) (lf 6375989323) (lf 6375989323)) (lf 3187075)) (node (node (lf 29138736029715) (lf 1026906483658915868) (lf 29138736029715) (lf 29138736029715)) (node (lf 3691405347) (lf 1130494775062216712) (lf 3691405347) (lf 3691405347)) (node (lf 121510733373595) (lf 936823496263729160) (lf 121510733373595) (lf 121510733373595)) (lf 3244331)) (node (node (lf 12416393365) (lf 954862082686779444) (lf 12416393365) (lf 12416393365)) (node (lf 12416639157) (lf 1103483073842315286) (lf 12416639157) (lf 12416639157)) (node (lf 57731273252903) (lf 7674521155976508391444) (lf 57731273252903) (lf 57731273252903)) (lf 3490135)) (node (node (lf 158331889188880) (lf 139650460008506) (lf 158331889188880) (lf 158331889188880)) (node (lf 56630687899719) (lf 1130500274633703462) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056439) (lf 6789149506826970382372) (lf 2056439) (lf 2056439)) (lf 12482723847))) (node (node (node (lf 106507) (lf 954846691000483864) (lf 106507) (lf 106507)) (node (lf 12483649698) (lf 1144040757645852744) (lf 12483649698) (lf 12483649698)) (node (lf 5839151123) (lf 7674476113383164837896) (lf 5839151123) (lf 5839151123)) (lf 3326217)) (node (node (lf 117108525670533) (lf 9371756731943835041836) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387139475112869924) (lf 1130534357481406472) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14832738461) (lf 8781316788803793485836) (lf 14832738461) (lf 14832738461)) (lf 3359031)) (node (node (lf 14698127515) (lf 837769591081353270) (lf 14698127515) (lf 14698127515)) (node (lf 105015911211163) (lf 1130494776270176282) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076870067985174806694) (lf 7453250299084138692628) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408231)) (node (node (lf 12013887651) (lf 9371927876426256826426) (lf 12013887651) (lf 12013887651)) (node (lf 4899528713) (lf 1130504672948715562) (lf 4899528713) (lf 4899528713)) (node (lf 8523817079) (lf 7305766428382346068006) (lf 8523817079) (lf 8523817079)) (lf 125351439925259)))) (node (node (node (node (lf 286731) (lf 98966247473176) (lf 286731) (lf 286731)) (node (lf 8412526040113556504708) (lf 136353133035596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119860459299010) (lf 1103490772705525816) (lf 119860459299010) (lf 119860459299010)) (node (lf 8121032761) (lf 855785091249979448) (lf 8121032761) (lf 8121032761))) (node (node (lf 647185) (lf 8412526031313100505116) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 9371972926716181774420) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641470535) (lf 7010483398720960593928) (lf 52232641470535) (lf 52232641470535)) (lf 3293463)) (node (node (lf 14429659287) (lf 1035922479140896812) (lf 14429659287) (lf 14429659287)) (node (lf 31339772698647) (lf 1130488178797658132) (lf 31339772698647) (lf 31339772698647)) (node (lf 122060556337312) (lf 7453232280287582666764) (lf 122060556337312) (lf 122060556337312)) (lf 3162439)) (node (node (lf 103914386186389) (lf 1035927976699035702) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819325111) (lf 1130507970812559392) (lf 12819325111) (lf 12819325111)) (node (lf 1957999) (lf 7674674279463350894614) (lf 1957999) (lf 1957999)) (lf 3408249))) (node (node (node (lf 2483101701) (lf 7527109335172172431384) (lf 2483101701) (lf 2483101701)) (node (lf 12416589991) (lf 126458467762266) (lf 12416589991) (lf 12416589991)) (node (lf 130306155323533) (lf 1130514570432561222) (lf 130306155323533) (lf 130306155323533)) (node (lf 2089087) (lf 1071961172301643838) (lf 2089087) (lf 2089087))) (node (node (lf 1543675923) (lf 10469572636) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 1103458883646619656) (lf 7449600047) (lf 7449600047)) (node (lf 1761433) (lf 7305766411889671651336) (lf 1761433) (lf 1761433)) (lf 3277089)) (node (node (lf 84122774184073) (lf 102266661453876) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925158) (lf 134700107366420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047258149) (lf 8191183108030599725068) (lf 7047258149) (lf 7047258149)) (lf 3244369)) (node (node (lf 1826977) (lf 9371981917422762115126) (lf 1826977) (lf 1826977)) (node (lf 6778626115) (lf 1130507971080994852) (lf 6778626115) (lf 6778626115)) (node (lf 974947) (lf 7674674281662374150170) (lf 974947) (lf 974947)) (lf 1116976278524854283))) (node (node (node (lf 188423) (lf 981868287690866712) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 981896874993221704) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1130534362313244752) (lf 7449862223) (lf 7449862223)) (lf 3260675)) (node (node (lf 46732801155093) (lf 8412670146501176623132) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550840499) (lf 1103483072902791176) (lf 12550840499) (lf 12550840499)) (node (lf 9224371956933029609626) (lf 5903624713299868942348) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457325)) (node (node (lf 12416393353) (lf 9150503893848021368884) (lf 12416393353) (lf 12416393353)) (node (lf 12416622745) (lf 1130512368188047382) (lf 12416622745) (lf 12416622745)) (node (lf 108203214755541699262988326) (lf 6789122476433113088020) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473755)) (node (node (lf 10805813401) (lf 1116994970222919738) (lf 10805813401) (lf 10805813401)) (node (lf 98531217785703672605851654) (lf 1130507971215212582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056419) (lf 792723701350400036) (lf 2056419) (lf 2056419)) (lf 14227767307))) (node (node (node (lf 1155085) (lf 9150548914451132366872) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 9150539935839179931724) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 6789068426640514777096) (lf 14698586323) (lf 14698586323)) (lf 3260685)) (node (node (lf 7822122132367603810436) (lf 9150404810258172526636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973740181) (lf 1130488178260787212) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825364451407) (lf 675616916899020812) (lf 69825364451407) (lf 69825364451407)) (lf 3277113)) (node (node (lf 14698111123) (lf 837769593363054646) (lf 14698111123) (lf 14698111123)) (node (lf 9224218816401005428890) (lf 1130507970409906202) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66527500738633) (lf 7674674278363839266836) (lf 66527500738633) (lf 66527500738633)) (lf 3342697)) (node (node (lf 29140078338083) (lf 1144016568390074426) (lf 29140078338083) (lf 29140078338083)) (node (lf 7047094345) (lf 1130514568553513002) (lf 7047094345) (lf 7047094345)) (node (lf 8523800663) (lf 6789194546121779052586) (lf 8523800663) (lf 8523800663)) (lf 7526974227183351070744)))) (node (node (node (node (lf 548899) (lf 8412526029114077249560) (lf 548899) (lf 548899)) (node (lf 10846928735012479320070) (lf 125358553464916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14631395522) (lf 1130525564609478712) (lf 14631395522) (lf 14631395522)) (node (lf 2056411) (lf 8781541992974418231352) (lf 2056411) (lf 2056411))) (node (node (lf 9961593105863934033926) (lf 6863008536317934354460) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 8707709976289488486540) (lf 981902373625217110) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12618104419007622332438) (lf 7305658325498614562824) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195163)) (node (node (lf 1253401) (lf 9150503889449974857772) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 1103473178103300116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7181492323) (lf 7674611223571009454092) (lf 7181492323) (lf 7181492323)) (lf 3293511)) (node (node (lf 103914654638221) (lf 8412670160794827784246) (lf 103914654638221) (lf 103914654638221)) (node (lf 139650796044470) (lf 1130517866417356832) (lf 139650796044470) (lf 139650796044470)) (node (lf 69826438324271) (lf 855766399552307222) (lf 69826438324271) (lf 69826438324271)) (lf 3506553))) (node (node (node (lf 106501) (lf 112160387203096) (lf 106501) (lf 106501)) (node (lf 11879620745) (lf 126459138850916) (lf 11879620745) (lf 11879620745)) (node (lf 8707854109071898132620) (lf 134703462809670) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438225983) (lf 936857581124190278) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10134659219) (lf 119857237147676) (lf 10134659219) (lf 10134659219)) (node (lf 1369121227842879504) (lf 1103464381204840456) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 2039961) (lf 7453376393276635529224) (lf 2039961) (lf 2039961)) (lf 3227941)) (node (node (lf 10805780631) (lf 117659824472116) (lf 10805780631) (lf 10805780631)) (node (lf 9076653868811560468630) (lf 1103469879702585366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134155788370084) (lf 8781505939988143390732) (lf 134155788370084) (lf 134155788370084)) (lf 3391829)) (node (node (lf 1564823) (lf 112162668904506) (lf 1564823) (lf 1564823)) (node (lf 6778691657) (lf 1103496268921569316) (lf 6778691657) (lf 6778691657)) (node (lf 811059) (lf 7453250305681208459296) (lf 811059) (lf 811059)) (lf 11543085067))) (node (node (node (lf 13745036271621) (lf 8412634115505134338072) (lf 13745036271621) (lf 13745036271621)) (node (lf 90068884478223274941366282) (lf 1117009263874179144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513254010252525584) (lf 134706147213416) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3350935)) (node (node (lf 83418980732527781374738436) (lf 9150548916650155622428) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388643) (lf 1130512367248523272) (lf 12282388643) (lf 12282388643)) (node (lf 14832853205) (lf 6493920523659648335884) (lf 14832853205) (lf 14832853205)) (lf 3260721)) (node (node (lf 50029725442067) (lf 9371900851529957670964) (lf 50029725442067) (lf 50029725442067)) (node (lf 1531963) (lf 1103503964563554326) (lf 1531963) (lf 1531963)) (node (lf 135805726941351) (lf 720657311219318804) (lf 135805726941351) (lf 135805726941351)) (lf 3342687)) (node (node (lf 2886000675) (lf 918836585679126586) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 1103496269055787046) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859763) (lf 6789194543922755797030) (lf 1859763) (lf 1859763)) (lf 868363))) (node (node (node (lf 80999653353768227677749252) (lf 1026904285038542872) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510409228) (lf 9371927886321861476428) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14430134467) (lf 666607518621007880) (lf 14430134467) (lf 14430134467)) (lf 3211535)) (node (node (lf 7822230220957885309060) (lf 8043618180232095678508) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 1130496974353940492) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070935) (lf 7453178237092054122508) (lf 14967070935) (lf 14967070935)) (lf 3473723)) (node (node (lf 1286173) (lf 112162400469046) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 1130525562596212762) (lf 12685107357) (lf 12685107357)) (node (lf 1621361843598295112) (lf 7674755343157132083220) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3457387)) (node (node (lf 10773348923200854310916) (lf 14630469704) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101532530700077023240) (lf 138000118644778) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 17114800375) (lf 7453313361573549899818) (lf 17114800375) (lf 17114800375)) (lf 8486204919017992585240)))) (node (node (node (node (lf 1597573) (lf 9371756720948718764056) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 139652204838996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5167996941) (lf 1130534360702631992) (lf 5167996941) (lf 5167996941)) (node (lf 2056381) (lf 936849884542795832) (lf 2056381) (lf 2056381))) (node (node (lf 5435957261) (lf 8486322014807327686684) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 1117010363385987158) (lf 3288719399) (lf 3288719399)) (node (lf 14967038103) (lf 7305703361494888349704) (lf 14967038103) (lf 14967038103)) (lf 3326235)) (node (node (lf 18143619768329) (lf 9150548925446248644652) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091751) (lf 1130500273425743892) (lf 105015777091751) (lf 105015777091751)) (node (lf 15369789635) (lf 6789194529629104635916) (lf 15369789635) (lf 15369789635)) (lf 3195211)) (node (node (lf 8117288054694580748428) (lf 9371909859828724056118) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5033746499) (lf 1103512761327796256) (lf 5033746499) (lf 5033746499)) (node (lf 16040960209) (lf 7674755344256643710998) (lf 16040960209) (lf 16040960209)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 125354526933016) (lf 9463472261) (lf 9463472261)) (node (lf 101166882275492) (lf 15435907174) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436465223) (lf 1130517869235929162) (lf 5436465223) (lf 5436465223)) (node (lf 1148555359906676926) (lf 999913473465630800) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12013723795) (lf 136349911810076) (lf 12013723795) (lf 12013723795)) (node (lf 1450157) (lf 1130491476527284232) (lf 1450157) (lf 1450157)) (node (lf 1558297154224275530) (lf 7674755336560062316552) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260711)) (node (node (lf 88520954912905) (lf 12080463924) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279136281) (lf 1103473178237517846) (lf 66524279136281) (lf 66524279136281)) (node (lf 57731273482279) (lf 909804097522712588) (lf 57731273482279) (lf 57731273482279)) (lf 3539285)) (node (node (lf 1318945) (lf 125356808634426) (lf 1318945) (lf 1318945)) (node (lf 11953940565910847242244) (lf 134701181108260) (lf 11953940565910847242244) (lf 11953940565910847242244)) (node (lf 2056437) (lf 7674674284960909033504) (lf 2056437) (lf 2056437)) (lf 98960878764043))) (node (node (node (lf 9740205138888510980100) (lf 7896161310237346398232) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102266125508770) (lf 1117012562409111624) (lf 102266125508770) (lf 102266125508770)) (node (lf 5839167571) (lf 5903588682303826657288) (lf 5839167571) (lf 5839167571)) (lf 3211529)) (node (node (lf 99516339658901) (lf 9371981903129110954012) (lf 99516339658901) (lf 99516339658901)) (node (lf 6863008549520194945170) (lf 1130525561388253192) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1810637) (lf 7453151215494289850380) (lf 1810637) (lf 1810637)) (lf 3424565)) (node (node (lf 10404368996933625331722) (lf 1035926877456089140) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1414164371814563866) (lf 1103512760656707606) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1108016365720846502) (lf 8191093040436098662420) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424613)) (node (node (lf 15235063971) (lf 963872581952913466) (lf 15235063971) (lf 15235063971)) (node (lf 15436792007) (lf 137999850209318) (lf 15436792007) (lf 15436792007)) (node (lf 2007269) (lf 7674674288259443916838) (lf 2007269) (lf 2007269)) (lf 7114129419))) (node (node (node (lf 112711552966797) (lf 1116976278525526040) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460059301) (lf 9372062994310682837068) (lf 103915460059301) (lf 103915460059301)) (node (lf 8043744303020015894674) (lf 7305586267904576503816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3326223)) (node (node (lf 10256632912558071889926) (lf 116559775957036) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9002839869819446395028) (lf 1130512367516958732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827031) (lf 7453205258689818394636) (lf 1827031) (lf 1827031)) (lf 3244351)) (node (node (lf 18143888187405) (lf 125356540198966) (lf 18143888187405) (lf 18143888187405)) (node (lf 851282596235411612) (lf 1103472079396962336) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1630363545428901930) (lf 6789122477532624715798) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3342703)) (node (node (lf 125906229436579) (lf 16643981384) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979623499) (lf 1130512369932877872) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114783975) (lf 7010591507102250238000) (lf 17114783975) (lf 17114783975)) (lf 774702703623634968))))) (node (node (node (node (node (lf 286725) (lf 8486276976612030644248) (lf 286725) (lf 286725)) (node (lf 15369412773) (lf 125358016593996) (lf 15369412773) (lf 15369412773)) (node (lf 99740291233317385855918090) (lf 1130534360165761072) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16577650871) (lf 7674737344151785357360) (lf 16577650871) (lf 16577650871))) (node (node (lf 918828892453707908) (lf 9150359765465805717532) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915728511117) (lf 9150566961834990714964) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832803989) (lf 7674539163777948139528) (lf 14832803989) (lf 14832803989)) (lf 3211543)) (node (node (lf 10268893331) (lf 11543593004) (lf 10268893331) (lf 10268893331)) (node (lf 31339772796951) (lf 137998105378828) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810641) (lf 8191093036038052151308) (lf 1810641) (lf 1810641)) (lf 3195205)) (node (node (lf 88521223397525) (lf 918834384642572342) (lf 88521223397525) (lf 88521223397525)) (node (lf 1432213954964701230) (lf 1130496975696117792) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 15906676941) (lf 7010591492808599076886) (lf 15906676941) (lf 15906676941)) (lf 3506547))) (node (node (node (lf 1089541) (lf 819738702179123224) (lf 1089541) (lf 1089541)) (node (lf 11879637157) (lf 136353804124246) (lf 11879637157) (lf 11879637157)) (node (lf 121509793849485) (lf 134702925938750) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941693) (lf 8781541996272953114686) (lf 1941693) (lf 1941693))) (node (node (lf 5436088337) (lf 8043618171436002656284) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 1144034160576118874) (lf 7449468971) (lf 7449468971)) (node (lf 1761493) (lf 7453313342881852227592) (lf 1761493) (lf 1761493)) (lf 3178785)) (node (node (lf 31337759285257) (lf 100067638165556) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015642742935) (lf 1130514567077117972) (lf 105015642742935) (lf 105015642742935)) (node (lf 1876069) (lf 7305739392490930634764) (lf 1876069) (lf 1876069)) (lf 3457357)) (node (node (lf 1319067) (lf 1026920777712959542) (lf 1319067) (lf 1319067)) (node (lf 15235375299) (lf 1103483074781839396) (lf 15235375299) (lf 15235375299)) (node (lf 15973843120) (lf 6789149501329412243482) (lf 15973843120) (lf 15973843120)) (lf 10200743947))) (node (node (node (lf 11074183301) (lf 918817891968155672) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 139654620758136) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 1130525566220091472) (lf 7449731147) (lf 7449731147)) (lf 3195139)) (node (node (lf 46732801122323) (lf 1035913683047874588) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691405331) (lf 1103475376321282056) (lf 3691405331) (lf 3691405331)) (node (lf 122610245001371) (lf 999873891047030792) (lf 122610245001371) (lf 122610245001371)) (lf 3309867)) (node (node (lf 101715631349897) (lf 1116991671688036404) (lf 101715631349897) (lf 101715631349897)) (node (lf 101717107974297) (lf 1130504671606538262) (lf 101717107974297) (lf 101717107974297)) (node (lf 61029808136231) (lf 675621314945531924) (lf 61029808136231) (lf 61029808136231)) (lf 3359067)) (node (node (lf 10805813401) (lf 918836583665827898) (lf 10805813401) (lf 10805813401)) (node (lf 56630687883331) (lf 1103483074916057126) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023651) (lf 6789167521225479897124) (lf 2023651) (lf 2023651)) (lf 12482723851))) (node (node (node (lf 221195) (lf 9150539907251877609496) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 136347495776328) (lf 1417261) (lf 1417261)) (node (lf 6107586627) (lf 5534689829625983565832) (lf 6107586627) (lf 6107586627)) (lf 3178765)) (node (node (lf 117110136348821) (lf 100067101294636) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387139475112869908) (lf 1103463281961631756) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1826911) (lf 6789077436038792790028) (lf 1826911) (lf 1826911)) (lf 3424567)) (node (node (lf 120407060603027) (lf 7527109351664846848054) (lf 120407060603027) (lf 120407060603027)) (node (lf 9224227824150620029098) (lf 1130496975293464602) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66527500755045) (lf 6789194534027151147028) (lf 66527500755045) (lf 66527500755045)) (lf 3457383)) (node (node (lf 15235113123) (lf 9371972912422530613306) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874311) (lf 1130507971483648042) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121147495) (lf 8191210143922015158310) (lf 8121147495) (lf 8121147495)) (lf 1144039658134208523)))) (node (node (node (node (lf 548875) (lf 810731500642664472) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 139651667968076) (lf 1368103) (lf 1368103)) (node (lf 13691871426) (lf 1130512370469748792) (lf 13691871426) (lf 13691871426)) (node (lf 1693419988264484920) (lf 7453376419664914595896) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 385035) (lf 8486313007608072929308) (lf 385035) (lf 385035)) (node (lf 6936768500368374268044) (lf 9150621005030519259220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232641372183) (lf 720650714149552136) (lf 52232641372183) (lf 52232641372183)) (lf 3326231)) (node (node (lf 118209782161559) (lf 1116987273641525292) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424767508503) (lf 1130491477332590612) (lf 65424767508503) (lf 65424767508503)) (node (lf 1859683) (lf 6789167508031340363788) (lf 1859683) (lf 1859683)) (lf 3211591)) (node (node (lf 103914386186381) (lf 100062672257078) (lf 103914386186381) (lf 103914386186381)) (node (lf 140200551866551) (lf 1130512368859136032) (lf 140200551866551) (lf 140200551866551)) (node (lf 69826438324327) (lf 828744801788035094) (lf 69826438324327) (lf 69826438324327)) (lf 3424633))) (node (node (node (lf 73733) (lf 837753100688637976) (lf 73733) (lf 73733)) (node (lf 11879637129) (lf 14630600794) (lf 11879637129) (lf 11879637129)) (node (lf 1062970472298815690) (lf 1103496271203270726) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 8523735135) (lf 7674755370644922777670) (lf 8523735135) (lf 8523735135))) (node (node (lf 1812111379) (lf 112160655638556) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 1130480481410842632) (lf 1450033) (lf 1450033)) (node (lf 16711868569) (lf 7674701293364533772296) (lf 16711868569) (lf 16711868569)) (lf 3293473)) (node (node (lf 101715094462613) (lf 12080185396) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925142) (lf 137998642249748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1603338648727339044) (lf 828739304229896204) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3260753)) (node (node (lf 1269911) (lf 1116992771199942710) (lf 1269911) (lf 1269911)) (node (lf 6778691651) (lf 1103490771363348516) (lf 6778691651) (lf 6778691651)) (node (lf 974931) (lf 936833391868379162) (lf 974931) (lf 974931)) (lf 10469212171))) (node (node (node (lf 319495) (lf 1026904284635660312) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 1035940071326974024) (lf 58827831894059) (lf 58827831894059)) (node (lf 1712209) (lf 134705073422430) (lf 1712209) (lf 1712209)) (lf 3293443)) (node (node (lf 46732801187861) (lf 8486457122796149047324) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 1130504670667014152) (lf 12148170915) (lf 12148170915)) (node (lf 9224362949183415074970) (lf 6051198665889813790732) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178801)) (node (node (lf 6789122479188201341064) (lf 8412670159695316156468) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622837) (lf 1130514567211335702) (lf 16711622837) (lf 16711622837)) (node (lf 131407143526599) (lf 7010483405318030360596) (lf 131407143526599) (lf 131407143526599)) (lf 3490139)) (node (node (lf 1335331) (lf 7822338323837052616762) (lf 1335331) (lf 1335331)) (node (lf 98531217821732469624815622) (lf 1103490771497566246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056403) (lf 7010591500505180471332) (lf 2056403) (lf 2056403)) (lf 15301640203))) (node (node (node (lf 42333143965709) (lf 981868288764755992) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055082509) (lf 9371900864724097204300) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 7010429355525432049672) (lf 14295916739) (lf 14295916739)) (lf 3293453)) (node (node (lf 7822230220957885309074) (lf 9371765739143089799212) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103915996995733) (lf 1130491476795719692) (lf 103915996995733) (lf 103915996995733)) (node (lf 69825364418639) (lf 6272586616372495335436) (lf 69825364418639) (lf 69825364418639)) (lf 3359035)) (node (node (lf 14698373275) (lf 9150422830154240180278) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 1130512368456482842) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1621361843598311524) (lf 828743702276407316) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3359083)) (node (node (lf 29140078338053) (lf 13690830920) (lf 29140078338053) (lf 29140078338053)) (node (lf 5436416009) (lf 1130517867088445482) (lf 5436416009) (lf 5436416009)) (node (lf 7986798679) (lf 792726999885283370) (lf 7986798679) (lf 7986798679)) (lf 7822122132363240767512)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486313005409049673752) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 126458065109076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 134702523285560) (lf 1679437) (lf 1679437)) (node (lf 2056379) (lf 7674755362948341383224) (lf 2056379) (lf 2056379))) (node (node (lf 1140957193) (lf 100066027552796) (lf 1140957193) (lf 1140957193)) (node (lf 8707709974640019669132) (lf 9150566962934502342742) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12618104422856248573974) (lf 7674593206973476683784) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3244315)) (node (node (lf 18143619768341) (lf 8043735273822407524396) (lf 18143619768341) (lf 18143619768341)) (node (lf 93696104703966975552176150) (lf 1130494775867523092) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6913024035) (lf 8191120057635816423436) (lf 6913024035) (lf 6913024035)) (lf 3342663)) (node (node (lf 103914386137229) (lf 9150539923744552026166) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 1130525562998865952) (lf 1597507) (lf 1597507)) (node (lf 13503584176538181550126) (lf 7674737329858134196246) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3539321))) (node (node (node (lf 2483200005) (lf 116558433779736) (lf 2483200005) (lf 2483200005)) (node (lf 12416491657) (lf 15301689444) (lf 12416491657) (lf 12416491657)) (node (lf 1062970472097464460) (lf 138001997692998) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1148555360443678942) (lf 8191291228506517274698) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10403094675) (lf 125354795368476) (lf 10403094675) (lf 10403094675)) (node (lf 1369121227842879504) (lf 1130485978969063432) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 136353804877976) (lf 7674737322161552801800) (lf 136353804877976) (lf 136353804877976)) (lf 3162407)) (node (node (lf 101715094462601) (lf 119858847760436) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515577) (lf 1130491477466808342) (lf 1515577) (lf 1515577)) (node (lf 1099008066820260004) (lf 7453376395475658784780) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424597)) (node (node (lf 1826967) (lf 116560715481146) (lf 1826967) (lf 1826967)) (node (lf 6778691661) (lf 1130517866685792292) (lf 6778691661) (lf 6778691661)) (node (lf 679987) (lf 7010591498306157215776) (lf 679987) (lf 679987)) (lf 94562832187403))) (node (node (node (lf 40133852274697) (lf 8486421091800106762264) (lf 40133852274697) (lf 40133852274697)) (node (lf 90068884532267570048622602) (lf 1144030862041055304) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1513254010252492816) (lf 138004682096744) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3449251)) (node (node (lf 99516071190675) (lf 8486484144393913319452) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388627) (lf 1130514566271811592) (lf 12282388627) (lf 12282388627)) (node (lf 14832853197) (lf 6789068428839538032652) (lf 14832853197) (lf 14832853197)) (lf 3309873)) (node (node (lf 50031738724379) (lf 9150548929844295155764) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 1130525562327777302) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407143297191) (lf 6272631656766815633428) (lf 131407143297191) (lf 131407143297191)) (lf 3514795)) (node (node (lf 11208532131) (lf 9150503897146556252218) (lf 11208532131) (lf 11208532131)) (node (lf 14362927298) (lf 1130517866820010022) (lf 14362927298) (lf 14362927298)) (node (lf 1728691) (lf 7010591501604692099110) (lf 1728691) (lf 1728691)) (lf 16643981323))) (node (node (node (lf 81000833945388945089052676) (lf 9150611964845915668504) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 8486529206778466173004) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 5903633718300100444168) (lf 14430134419) (lf 14430134419)) (lf 3244303)) (node (node (lf 1237015) (lf 837764095804915756) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 1130500272888872972) (lf 103915996881045) (lf 103915996881045)) (node (lf 17114587355) (lf 6789122472035066576908) (lf 17114587355) (lf 17114587355)) (lf 3506491)) (node (node (lf 18143888236565) (lf 116560447045686) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685058221) (lf 134700510019610) (lf 12685058221) (lf 12685058221)) (node (lf 61030076604459) (lf 909808495569223700) (lf 61030076604459) (lf 61030076604459)) (lf 3162479)) (node (node (lf 10773348927598900822020) (lf 15301640264) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 1130534359763107882) (lf 1663051) (lf 1663051)) (node (lf 16712130791) (lf 828755796904312874) (lf 16712130791) (lf 16712130791)) (lf 9150287705672744402968)))) (node (node (node (node (lf 1335443) (lf 6863008534118911098904) (lf 1335443) (lf 1335443)) (node (lf 12282290339) (lf 119861129461846) (lf 12282290339) (lf 12282290339)) (node (lf 5436448781) (lf 1130512370872401982) (lf 5436448781) (lf 5436448781)) (node (lf 2007277) (lf 999900279326097464) (lf 2007277) (lf 2007277))) (node (node (lf 2214731785) (lf 9150404801462079504412) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 1026940568922259546) (lf 4228259887) (lf 4228259887)) (node (lf 16577650887) (lf 7453277314084833198088) (lf 16577650887) (lf 16577650887)) (lf 3375389)) (node (node (lf 31338296188951) (lf 9371909854331165917228) (lf 31338296188951) (lf 31338296188951)) (node (lf 105015777091735) (lf 1103483073708097556) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789603) (lf 7453277316283856453644) (lf 15369789603) (lf 15369789603)) (lf 3260747)) (node (node (lf 8117414157133615939732) (lf 8486484158687564480566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624729795) (lf 1130534359092019232) (lf 13624729795) (lf 13624729795)) (node (lf 16040960177) (lf 909809595080851478) (lf 16040960177) (lf 16040960177)) (lf 3383707))) (node (node (node (lf 10000343173) (lf 126454038577176) (lf 10000343173) (lf 10000343173)) (node (lf 96768164659336) (lf 136354877866086) (lf 96768164659336) (lf 96768164659336)) (node (lf 6376005711) (lf 1130525565817438282) (lf 6376005711) (lf 6376005711)) (lf 9408965512754617893054)) (node (node (lf 12013756563) (lf 139648446742556) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 1103472077786349576) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224275482) (lf 8191264170624869285896) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309863)) (node (node (lf 10805780629) (lf 136351522422836) (lf 10805780629) (lf 10805780629)) (node (lf 66524279119897) (lf 1130494776001740822) (lf 66524279119897) (lf 66524279119897)) (node (lf 61029942616135) (lf 5903633724897170210836) (lf 61029942616135) (lf 61029942616135)) (lf 3359063)) (node (node (lf 1297054836503805968) (lf 126456320278586) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 11953940565911115726852) (lf 137999715991588) (lf 11953940565911115726852) (lf 11953940565911115726852)) (node (lf 2007267) (lf 828750299346173984) (lf 2007267) (lf 2007267)) (lf 918833285130780683))) (node (node (node (lf 9740205143286557491204) (lf 8043735262827291246616) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11544125602) (lf 1144034160575987784) (lf 11544125602) (lf 11544125602)) (node (lf 6107603027) (lf 6789032397843495747592) (lf 6107603027) (lf 6107603027)) (lf 3227913)) (node (node (lf 117108525703317) (lf 1116978477548781596) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 134699302060040) (lf 1482805) (lf 1482805)) (node (lf 1810589) (lf 7674512144379207122956) (lf 1810589) (lf 1810589)) (lf 3473717)) (node (node (lf 10404369013426366930954) (lf 1116991671688314932) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1414162721943142426) (lf 1130534358420930582) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1071983720075411622) (lf 6789149498030877360148) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3457381)) (node (node (lf 11476983971) (lf 9371909862027747311674) (lf 11476983971) (lf 11476983971)) (node (lf 126458200121538) (lf 1103512761730449446) (lf 126458200121538) (lf 126458200121538)) (node (lf 2007253) (lf 8191183122324250886182) (lf 2007253) (lf 2007253)) (lf 136347495497735))) (node (node (node (lf 94568470126724) (lf 1143997876692402200) (lf 94568470126724) (lf 94568470126724)) (node (lf 95119232770189) (lf 8412679184486756958292) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 7674521149379438624776) (lf 1744981) (lf 1744981)) (lf 3178773)) (node (node (lf 10256777027746147745798) (lf 117659287601196) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002857884217955877012) (lf 1130514566540247052) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2089183) (lf 6272631652368769122316) (lf 2089183) (lf 2089183)) (lf 3277119)) (node (node (lf 1279039888305635348) (lf 126456051843126) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1564735) (lf 1130493677161185312) (lf 1564735) (lf 1564735)) (node (lf 1630361895557480490) (lf 7010483406417541988374) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3482023)) (node (node (lf 12148121765) (lf 17046683720) (lf 12148121765) (lf 12148121765)) (node (lf 58829979639883) (lf 1130514568956166192) (lf 58829979639883) (lf 58829979639883)) (node (lf 17114783959) (lf 7305739412282139934768) (lf 17114783959) (lf 17114783959)) (lf 7527046284777389129752))))) (node (node (node (node (node (lf 548869) (lf 9150359763266782461976) (lf 548869) (lf 548869)) (node (lf 15369281669) (lf 126457528238156) (lf 15369281669) (lf 15369281669)) (node (lf 99740291233317385788735498) (lf 1103486374658949176) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9372063017957162926262) (lf 7305766438277950718008) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 139275) (lf 98966515908636) (lf 139275) (lf 139275)) (node (lf 130304007577741) (lf 8486529211176512684116) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098999269653364884) (lf 693629116385280008) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3227927)) (node (node (lf 100615582834835) (lf 136350985551916) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638441930791) (lf 1130534357749841932) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810593) (lf 738667311682322444) (lf 1810593) (lf 1810593)) (lf 3227973)) (node (node (lf 88521223397517) (lf 963870381587365942) (lf 88521223397517) (lf 88521223397517)) (node (lf 1432213954964668462) (lf 1130500274231050272) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 15906676909) (lf 7305739397988488773654) (lf 15906676909) (lf 15906676909)) (lf 3252619))) (node (node (node (lf 872488965) (lf 9150404799263056248856) (lf 872488965) (lf 872488965)) (node (lf 12416508069) (lf 139652339056726) (lf 12416508069) (lf 12416508069)) (node (lf 130305886871693) (lf 138001460822078) (lf 130305886871693) (lf 130305886871693)) (node (lf 1810621) (lf 909831585313407038) (lf 1810621) (lf 1810621))) (node (node (lf 5436219409) (lf 8412553052910864777244) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 9371981942711529554020) (lf 4228243495) (lf 4228243495)) (node (lf 16711868629) (lf 7674674271766769500168) (lf 16711868629) (lf 16711868629)) (lf 3211553)) (node (node (lf 31338296188937) (lf 819754093060210740) (lf 31338296188937) (lf 31338296188937)) (node (lf 135801968320663) (lf 1130517865612050452) (lf 135801968320663) (lf 135801968320663)) (node (lf 7047258211) (lf 7453313345080875483148) (lf 7047258211) (lf 7047258211)) (lf 3178833)) (node (node (lf 1319063) (lf 9150611981338590085174) (lf 1319063) (lf 1319063)) (node (lf 1017928978064261315) (lf 1130504672546062372) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 15973613744) (lf 7453250302382673575962) (lf 15973613744) (lf 15973613744)) (lf 1026904284635267083))) (node (node (node (lf 738671712145571973) (lf 954846689523990552) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 32438747504683) (lf 954875276826345544) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 134704133898320) (lf 6375989319) (lf 6375989319)) (lf 3227907)) (node (node (lf 29139004497941) (lf 1116978477548503068) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959840787) (lf 1130496974085505032) (lf 3959840787) (lf 3959840787)) (node (lf 9224371956933029675210) (lf 5534689831825006821388) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375405)) (node (node (lf 10805780617) (lf 7822338320538517733428) (lf 10805780617) (lf 10805780617)) (node (lf 12416639129) (lf 1103486372377247766) (lf 12416639129) (lf 12416639129)) (node (lf 108203214782563847118798918) (lf 7010456383720266088468) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391835)) (node (node (lf 1319069) (lf 963872580610621498) (lf 1319069) (lf 1319069)) (node (lf 56630687948871) (lf 1130504672680280102) (lf 56630687948871) (lf 56630687948871)) (node (lf 2023635) (lf 765702103586127908) (lf 2023635) (lf 2023635)) (lf 589831))) (node (node (node (lf 352267) (lf 9371900836136794882072) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 1144050653250650184) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586579) (lf 5682263782215928414216) (lf 6107586579) (lf 6107586579)) (lf 3195149)) (node (node (lf 117110136283269) (lf 819749695013699628) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387137825643986964) (lf 1130484879725854732) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232909938767) (lf 7453160222693544607756) (lf 52232909938767) (lf 52232909938767)) (lf 3178809)) (node (node (lf 120409073885339) (lf 8043618185729653817398) (lf 120409073885339) (lf 120409073885339)) (node (lf 9224227824150620029082) (lf 1130500273828397082) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731273498697) (lf 7010591491709087449108) (lf 57731273498697) (lf 57731273498697)) (lf 3506535)) (node (node (lf 8338730055520019054755) (lf 1035930175990972474) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 1103490771766001706) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121147479) (lf 855775195645329446) (lf 8121147479) (lf 8121147479)) (lf 85772107743256)))) (node (node (node (node (lf 286739) (lf 7527082313574408159256) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 117661971955796) (lf 56628540137507) (lf 56628540137507)) (node (lf 14631403723) (lf 1130514569493037112) (lf 14631403723) (lf 14631403723)) (node (lf 136905708437688) (lf 7674737348549831868472) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 647179) (lf 9150395794262824747036) (lf 647179) (lf 647179)) (node (lf 8707709976289488486564) (lf 1117009263874359380) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12618104422856248672326) (lf 7674584199774221926408) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3490073)) (node (node (lf 14429905047) (lf 7822338316140471222316) (lf 14429905047) (lf 14429905047)) (node (lf 34638307581975) (lf 1103472078591655956) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913040483) (lf 7305676342096147333132) (lf 6913040483) (lf 6913040483)) (lf 3227975)) (node (node (lf 88521223348365) (lf 8043699250522946633782) (lf 88521223348365) (lf 88521223348365)) (node (lf 17114325179) (lf 1130514567882424352) (lf 17114325179) (lf 17114325179)) (node (lf 61030076833871) (lf 7305766419586253045782) (lf 61030076833871) (lf 61030076833871)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 9150422813661565763608) (lf 1409392645) (lf 1409392645)) (node (lf 12416508041) (lf 136354072559706) (lf 12416508041) (lf 12416508041)) (node (lf 990906280989769868) (lf 1130517868967493702) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8523735103) (lf 8191264204709729747014) (lf 8523735103) (lf 8523735103))) (node (node (lf 1812127763) (lf 116558702215196) (lf 1812127763) (lf 1812127763)) (node (lf 1369121227842879504) (lf 1103463281693196296) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 2040021) (lf 855758702970912776) (lf 2040021) (lf 2040021)) (lf 3326241)) (node (node (lf 10268893333) (lf 112162266251316) (lf 10268893333) (lf 10268893333)) (node (lf 9076626847213796245654) (lf 1130534358286712852) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134156258156770) (lf 7305766414088694906892) (lf 134156258156770) (lf 134156258156770)) (lf 3342673)) (node (node (lf 1564827) (lf 1144014369366818870) (lf 1564827) (lf 1564827)) (node (lf 5704884297) (lf 1130512369127571492) (lf 5704884297) (lf 5704884297)) (node (lf 974899) (lf 6789149504627947126816) (lf 974899) (lf 974899)) (lf 837764092583575559))) (node (node (node (lf 581639) (lf 1116976278525247512) (lf 581639) (lf 581639)) (node (lf 58827831861283) (lf 1117004865827602504) (lf 58827831861283) (lf 58827831861283)) (node (lf 12396576851988690042896) (lf 138003608305758) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3318163)) (node (node (lf 46732801122309) (lf 9150539909450900865052) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148170899) (lf 1130507969201946632) (lf 12148170899) (lf 12148170899)) (node (lf 9224371956382669815962) (lf 6124985642184786214924) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211569)) (node (node (lf 1269787) (lf 8486457135990288580660) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 1103496267982045206) (lf 16711622809) (lf 16711622809)) (node (lf 131407143526567) (lf 7305631310497920057364) (lf 131407143526567) (lf 131407143526567)) (lf 3277151)) (node (node (lf 2617548835) (lf 7896125300132025040954) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 1130512369261789222) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056371) (lf 855774096133701668) (lf 2056371) (lf 2056371)) (lf 15435874315))) (node (node (node (lf 42333143932933) (lf 9150566928849641881624) (lf 42333143932933) (lf 42333143932933)) (node (lf 1351106279510458404) (lf 9150548943038434689100) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14295916691) (lf 7453151213295266594824) (lf 14295916691) (lf 14295916691)) (lf 3326221)) (node (node (lf 7822230218758660702340) (lf 102266124582956) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 1130493675819008012) (lf 99517816152213) (lf 99517816152213)) (node (lf 1576329145188302926) (lf 7010456379322219577356) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3391803)) (node (node (lf 120409073868947) (lf 9371783759039157452854) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107381) (lf 1130514567479771162) (lf 12685107381) (lf 12685107381)) (node (lf 1621353597059760200) (lf 855765300040679444) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3391851)) (node (node (lf 55528894341157) (lf 14227767368) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028745) (lf 1130525563669954602) (lf 7047028745) (lf 7047028745)) (node (lf 7986798647) (lf 7010591503803715354666) (lf 7986798647) (lf 7986798647)) (lf 7895909108658213191704)))) (node (node (node (node (lf 1204357) (lf 810731502924365848) (lf 1204357) (lf 1204357)) (node (lf 10847144912192639614982) (lf 14227947604) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436448843) (lf 138001058168888) (lf 5436448843) (lf 5436448843)) (node (lf 2056429) (lf 909828286778523704) (lf 2056429) (lf 2056429))) (node (node (lf 2214731789) (lf 819740898920677404) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488437388) (lf 9371927891819419615318) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134423) (lf 7305676339897124077576) (lf 14430134423) (lf 14430134423)) (lf 3277083)) (node (node (lf 13745439023113) (lf 9150539918246993887276) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091763) (lf 1130496974890811412) (lf 105015777091763) (lf 105015777091763)) (node (lf 7181459523) (lf 765688909446594572) (lf 7181459523) (lf 7181459523)) (lf 3490121)) (node (node (lf 121506572181645) (lf 8043744286519220420662) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 134700912672800) (lf 581699) (lf 581699)) (node (lf 17114718439) (lf 891795196571336726) (lf 17114718439) (lf 17114718439)) (lf 3187075))) (node (node (node (lf 172037) (lf 117657945423896) (lf 172037) (lf 172037)) (node (lf 12416589961) (lf 136354743648356) (lf 12416589961) (lf 12416589961)) (node (lf 1062970472298815628) (lf 1103512763877933126) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1148555360443678910) (lf 936859780147445834) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12013707411) (lf 126454307012636) (lf 12013707411) (lf 12013707411)) (node (lf 167129056133136) (lf 1130488177992351752) (lf 167129056133136) (lf 167129056133136)) (node (lf 1794139) (lf 8191246156226359771144) (lf 1794139) (lf 1794139)) (lf 3211559)) (node (node (lf 10268893321) (lf 125356405981236) (lf 10268893321) (lf 10268893321)) (node (lf 31339772813337) (lf 1103472078725873686) (lf 31339772813337) (lf 31339772813337)) (node (lf 134156258156708) (lf 891789699013197836) (lf 134156258156708) (lf 134156258156708)) (lf 3473749)) (node (node (lf 1827007) (lf 117660227125306) (lf 1827007) (lf 1827007)) (node (lf 11953868503918762803204) (lf 1103503965503078436) (lf 11953868503918762803204) (lf 11953868503918762803204)) (node (lf 1666396739890462770) (lf 7305739403486046912544) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 918828887084204043))) (node (node (node (lf 9739988966106397196292) (lf 918817893981454360) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884532267569981440010) (lf 1117010363385823304) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712333) (lf 5460866824533992112136) (lf 1712333) (lf 1712333)) (lf 3514795)) (node (node (lf 99516339626131) (lf 9150566931048665137180) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824099) (lf 1103496267042521096) (lf 12550824099) (lf 12550824099)) (node (lf 14832853149) (lf 7010429357724455305228) (lf 14832853149) (lf 14832853149)) (lf 3375413)) (node (node (lf 50031738707987) (lf 1026919678201331764) (lf 50031738707987) (lf 50031738707987)) (node (lf 1414164371814629418) (lf 134700241584150) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135805189808295) (lf 6493992585651732906004) (lf 135805189808295) (lf 135805189808295)) (lf 3375461)) (node (node (lf 11476967587) (lf 8043735281518988918842) (lf 11476967587) (lf 11476967587)) (node (lf 15436669122) (lf 1130525563401519142) (lf 15436669122) (lf 15436669122)) (node (lf 9224480056518695862450) (lf 7305739406784581795878) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 17046683659))) (node (node (node (lf 81000834017446539126980612) (lf 9371972893730832941080) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511147) (lf 9150611993433217990732) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698569923) (lf 6789077433839769534472) (lf 14698569923) (lf 14698569923)) (lf 3260687)) (node (node (lf 47832447000599) (lf 11543314476) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 1103483073171226636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827035) (lf 7010483400919983849484) (lf 1827035) (lf 1827035)) (lf 3162431)) (node (node (lf 18143888236557) (lf 117659958689846) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058205) (lf 137999044902938) (lf 12685058205) (lf 12685058205)) (node (lf 1630363545429098570) (lf 936830093333495828) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3285391)) (node (node (lf 12148056227) (lf 15435874376) (lf 12148056227) (lf 12148056227)) (node (lf 50033081294923) (lf 1130504673351368752) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712130775) (lf 855777394668585002) (lf 16712130775) (lf 16712130775)) (lf 9371648634557661675544)))) (node (node (node (node (lf 1597587) (lf 100065759117336) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 125358687682646) (lf 15503515811) (lf 15503515811)) (node (lf 1495239061920104460) (lf 1130514569895690302) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007261) (lf 1071957873766760504) (lf 2007261) (lf 2007261))) (node (node (lf 3288473609) (lf 102265050841116) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 1035947768177016922) (lf 7449485359) (lf 7449485359)) (node (lf 14430036119) (lf 7674638242969750470664) (lf 14430036119) (lf 14430036119)) (lf 3440925)) (node (node (lf 31337759301641) (lf 9150566939844758159404) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802102669463) (lf 1130504671472320532) (lf 135802102669463) (lf 135802102669463)) (node (lf 15504007363) (lf 7674638245168773726220) (lf 15504007363) (lf 15504007363)) (lf 3342667)) (node (node (lf 8117414157133615939724) (lf 981884781439172662) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161600707) (lf 1130494776941264932) (lf 14161600707) (lf 14161600707)) (node (lf 16040730801) (lf 936831192845123606) (lf 16040730801) (lf 16040730801)) (lf 774702701744422923))) (node (node (node (lf 11074084997) (lf 10201415704) (lf 11074084997) (lf 11074084997)) (node (lf 101166211170440) (lf 139653412798566) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449747535) (lf 134703731245130) (lf 7449747535) (lf 7449747535)) (lf 1040505)) (node (node (lf 7748434236364146507923) (lf 918820090991411228) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 1130493675550572552) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224209946) (lf 909801898499457032) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326247)) (node (node (lf 101715094446217) (lf 139650057355316) (lf 101715094446217) (lf 101715094446217)) (node (lf 1405154423445291032) (lf 1130496975025029142) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 61029942616103) (lf 6789077440436839301140) (lf 61029942616103) (lf 61029942616103)) (lf 3408215)) (node (node (lf 1297054836503805968) (lf 12483117114) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1630279) (lf 1130534359360454692) (lf 1630279) (lf 1630279)) (node (lf 2007251) (lf 891800694129475616) (lf 2007251) (lf 2007251)) (lf 1026919677798285323))) (node (node (node (lf 9740205143287027277830) (lf 8412670144302153367576) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12483657899) (lf 1144039658134208584) (lf 12483657899) (lf 12483657899)) (node (lf 6107619411) (lf 7305541231908302716936) (lf 6107619411) (lf 6107619411)) (lf 3260681)) (node (node (lf 99516071190661) (lf 9372062967922403770396) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638579221) (lf 137997836943368) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832804045) (lf 8191020978444014092300) (lf 14832804045) (lf 14832804045)) (lf 3506485)) (node (node (lf 10404369013426299748362) (lf 1144013269855191092) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 105016045559979) (lf 1130491477735243802) (lf 105016045559979) (lf 105016045559979)) (node (lf 1108012517094375590) (lf 6494019607249497178132) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539301)) (node (node (lf 12013854883) (lf 8486484160886587736122) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 1130534359494672422) (lf 5436416071) (lf 5436416071)) (node (lf 2007221) (lf 828753597881057318) (lf 2007221) (lf 2007221)) (lf 1026932871938015243))) (node (node (node (lf 112160656171140) (lf 94568469331996) (lf 112160656171140) (lf 112160656171140)) (node (lf 103915460059277) (lf 963886875604074580) (lf 103915460059277) (lf 103915460059277)) (node (lf 5704933397) (lf 675614717875765256) (lf 5704933397) (lf 5704933397)) (lf 3195157)) (node (node (lf 84023517546404981246148614) (lf 119858310889516) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424645268) (lf 1103496267310956556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 140202699612375) (lf 6789140486433576091660) (lf 140202699612375) (lf 140202699612375)) (lf 3309887)) (node (node (lf 1279039888305635340) (lf 12214681654) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 34638576148527) (lf 1103473178908606496) (lf 34638576148527) (lf 34638576148527)) (node (lf 1941733) (lf 720658410730946582) (lf 1941733) (lf 1941733)) (lf 3359091)) (node (node (lf 11611185285) (lf 116561923440716) (lf 11611185285) (lf 11611185285)) (node (lf 58829979607107) (lf 1130525564072607792) (lf 58829979607107) (lf 58829979607107)) (node (lf 17114783927) (lf 7453313364872084783152) (lf 17114783927) (lf 17114783927)) (lf 7822194189957278826520))))))
set_option maxRecDepth 524288 in
private def p30993 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e743764f598a7e151461a4f579d5e2faa7aac30b13513d4e3098e6b081e2bec2118c2e9ea3028c04f8aba9e9f29047a6c63f14853d2e30a8611068e0e4a783c6671e0e0aca577c26715dd04ee01e813a9e9300a402b4f4797a215146154f458f32199a7a1c61316c62dbc2a28e6b16d93d0605181ab17013cfe5e7853d17b53cf63388092954b18b45524f3b808601f279cc067009a074c78d82530d6e1e643604f378076018277ecefd0d713cd60268f1a9e6705dc04980751e6319c43cb86649e5f026413682b2826300ec03e412b8c3618647968061026204ac0ce4f2d8c361864795c03b007a0682794c445089230aa329c7150126194c33d4f278cea024a324c0930ce219d432186490cb21c3c77ccef900b53c9604983cb0cea3c8e3c3870e9e431af43a887129e3f01340278bce9e3b07341314f1b83a60852755c6131d553c661cd848d07a13c5e30a86111dc13c56309844508922ff47358bfa9e2739ac6184f118d0e03ea787c0af035e2d92786cb6d1cd62dba785c057000603ea784c6671e0f1e643674f059dfe024a77dcefb01253c0e3c386869e03028c74e4eff8d0e3bf63c386749df719dc73080fa8c9f193c36a4ef9800e0f2a77bc57516993bd6032806716c93bce0c78e969de3012c17081190dcf0cfc07d86e71ddf1e5c3414eed80963b1276dc04b0056027408d8e9b80ae024c74d86588d2f1ddc34b4ec3957e0f8c5d743258c2a3b8a18ec61b0c2e185418e8edb1d860c94775c28f1dc7077413143258c2a18441c98ec30636306c0d48b9d1db62efc180832516ba012c08e8ee301f61a0c3218659045a2b8c015809d00ad3ba60e880670846310c01c8ee787320052772c53907a13b8e05781af16f10c6e30a861106360e4a761cbdf1dca3014773831d1d8609e45fa82a100ce013430a8611036e314474a80930cea192435c8ee29dcf3b9460281a9173a1854308809d15c606cc1c985cf0b8608dc1974ee59db62efc5ef81cf063a186c30b8615055a0a3c1318019035e2de40328ee71dca028c04f8b9d1cba2b8a773ce95036e3142772c29b009a185430880930cea19241c986b90602084a771ce9f1dc30c041c94edf823a306a759ceb30d693a8674e8e951d413b6e761831d05061c7276cc7970d693b0e583831d1db206a45ce809700c6186c30b8edb17ea0a540db81b3035e31445ae8b7902ee3b0c08d8ede9d87012c74a8ec301260a841128bde9dbf08cc5714edd8f321a4a76dcb07063a3b640d48b9d012e018c13286150c2609d41318bbf004200c40d78b7902ee01cc33286430d2206dc0d9841318a22d7462180af0972056a76cc61b0c2e18541498ed7852e3b560eb82629da71e5c3854ed18876013c767c0930ce2190c393844e9d9b1a4c441c7990ce50c760d4831c8e3b185c2d2431d863a306c4418eaf17ea019c5ce81b7036606bc6288b5d16f23a5408e8e99015e3b3404b809d014a2c1c5718c4b0076020420a8423188612e41cc815b08021a5c3bb871c9d9b02bc02580671d86024c1238ecb82b23b0676086909d8f3a6c352431d9d5e2fd430a861103522e747638c0507260c0418e831b16ba2f7c02581d3054208c411b8213177e2b8c35a802b013a046c764c6430cb2015a763ceaf17ea220c1338bbf04d22c1c0218b9d046a2b8c763817300f93b1e02480a30532019c0db81b318a22d7474a811b1d8b024c761c6711d83190c75fc6a5037d3af61098ebb8d123ae63bb86ba9d6f03ec02b8eb58d063ace3cb86589d631a9c3cc867e9107184c44188fe923b00ec72e48839106184c30885cd0b8606dc0d981af18a22d745bc84b9188639ac61c84a3091a2472757c61504bd3ab60528c4a9d57108c2074ea98c9e1af2441c61b0c32184c2e685c3036e06cc0d781a918a22de45ce84e909723a646218e6b081e128c441819f0846142a753ce6b09451dbe3cd876e9d4b1af4751c0930c9e19e2750c1ab18a13a7e0e982129d3b0abc04986cd1d371e5c3384e9982e605d40bb8b2f160e3a5e020807c9d2b184c22384431d2730e47358c429d2318442cc4e8f8b2e18da742ce850dd9077e0ef81e10bad0436086832e9d1b05540be4e8b85ca3a263c586d98f361b62743c5ed0786123a0ecc1d900451b8e3ce86e29d0b1e7436b4e8388ba1202189c0f706251e0e3c185b69d031a7c39ac78f0e691d163a2879d0d391d362f9868f8bb2183a32bc6570d1d1bd63a687550de91d063ce87448cab123c1fd8741097619543a44e7f8b6e1d243c787829cfb1cc439ec79d0e790b5e30a836706d20b5c12e4e7b85ca39e636f86570e72120236dc78f0db5148e00e801f0a4539de0f2825c9ceb399c739c1d704b939c60eb827b04b539be17780b701d139b61ce840a9cd70e742094e6985661ad43cb86cc86d718541b8836a9ccf18541b546f78f2e1bda732c3d70c020f5209dc13b00c1398e3888e618eee1a220edc36f05960bda0ecc1d903b6175a72fc0b908f539760a380609cb706ac7274e59816603aa72bc4db086d395648483711385394e4838371138139463cb87269c9f2b5425c8ada88eb177c102853683f711cc23a85d50b7e0bdc10481fb0045393627183790c51392e27186289c93077412d47598f361d62723c4db0c5139161fd84c09c87155471f4e4188da11bc0114e3f83ba088a71ec45f0975) (ReplayFast.packedGroup 6 0x185435689be8fa7013430a8e9f04263c745b246ed8dce1f4c3768fa28fa72d8c5b585cf0b8618545988333061e1ab44b546ed96c6013433f8b670dce2dac14e82c70c26173c2e186110c2a028c4df87d3145a290c3568e9d066613ac0da8b728dcf19fc16386110c2a1c740d78b671f0a2d8c026829b07263a4418081a90a722d7c10c80a31cd119fe163867e8d5b18447cf897e8cff0aec48243118f0e1ae474f42c7858e0c3630a89be858f0c440d7867f0c220c344d78311058e173c2e18f8b0c3616ec2e785cb0c22185c7c1822512be2d8233fc26506223abc5b28247058e2da477a830d0cfe099c1358b6715d606a45af81b31662012c08e86ad0ea21af474f8b63045a2adc04e802b1db6015c32c8797036e1a0c5b984ed02011ab65b481a916be2cc408e804b0b9e170c30886150d161ab47b5804100fa05cc0df809d07262adc116832e8cff09941888eaf16ca091c1638ef5061a2d840d98b3116d2184c2e785c3036e06a45b98b5f023a19fc373899e8cff012c27484eb02021a243bb86770d76024c74f809d16c608a455b42c786220994757830d058e1bb43ce86d70c26184419a8f4b035206cc0d781b716be2cc45b28ef516e6091c7cd8ab7023621f4412886d068613ac40b8edb0cfb0afc1714311861a255c1888bf90cfa08c47d28baa8cfb255c1868f9d16d50c46186895716d606b45a4804b04ca3abc5f2824706222f2c74f86bd0ea21a2c16386ed0f3a1b5c133826915f2062459080ab0cfa0afc171811901f50c461328eaf17ca06b42e785c31e923dea186c957058e1bc43c786e50dda1e7436b8265058225740d681af16923abc5f282470cfe2f2c7a48c09061a0c427a4c22704562eac1338bf88cff06bc1328eaf17ca019c0d68b490616302433f826704d62fe411b8acf036206946118b8b1db6110c223843d1ea6307a554cc1f088a30a233fcc0904ca18545d582e3046a08c45678bf90cfe2be41348be503ae098233fc09f1f2206b45a48189164202ac08b8f491f1e3e4a188c1ad035e2d2402582650b76170c30a8bcb06220cd45548bab045207541128acf04c2183c5fc8f91023e2f9404f826900ae2be432d81890f322c8433f80ab1f260ce45204aa9866a06b40d78b4904ca186c2dd85cf0c2a07a417b81a504be2e2c5f2811d04ce09ac5fc8af9045a06240a68b2105c2205a4aec30112ae184430a839316d5255e3088f9f12ae0df42e785c31eea25740d68f7a858f173c2e182c706fa255c1ae82c1057e25740d68aa91f3a089c199897e9553186c2dd85cf127625fc1a182f692bb099430a825f16c9255e1be82471f2e3e844ab895d1f36089c1188ab716c62d9c024809f1d3e190e32186b492bb16ec2e785c312fe0cac1108a3b0c1e2ddc520856913f1256e2b28a4092af186c2dd85cf0b96170c30b8b611f4a0bdc4bf832b0442183c5bb85311552255c4ad856512b93e962dd85cb0c2e14c44bf834312762aa60f78a3492bf0bdc4af853103de2aa27d1c1a716bd3e863088f9e9f2f18447cb8f9f8702290a7cbc37d1f2d3e760d685cf0b863dea7cbc1ad0b9e170c7ba8f7b865a25fa7bacf7512fe0d2431f8a409eeb184452142c786b20d6c16382c1057e091c33e46e7865e3dec112871c8cfb3dd433e81af156e1b9c7cb8aeb04d609a45b0823316cd1b9e3738f9b846e08d45b38f9984ce2d82373cb6903662cc402586e69f2f00ec7cac11300c119f61328b6b159e06b45a48f9515f204c40c4818716422e2c08a81ad16920624590804b01f61a0c34487970eee19f435d8f931d3e00d45e5822917553e561358269175608cc5fc4f759eea2dac7ca81a517153e560d68b49013a046c7c8804904ca015c32c865b0f2e1e6435a867f1d3e2f2c7c98af904d609a45d5822517f13e4e309861503122c84068817302e2005c03e41898c2618540c44f918c261854013802915f22c840c4c0b5031205c27bac04900ce06bc0d981b703522cc45b98b5f013a046c07d86830d121e5c3bb86590cee024c2238443087a3dd45b74f8f8cfe1e6432d4f8d96ca15d45b74e4f9c9e2ada48fc91f09d2246a7bbc6110c2a0e4c7bb8f850b9e170c7c5c1b3065d3e262e585c30c223e1e2af85989f0b0ab47c1c71d1ef7184430a839304423a427bbceaf055a184430a8f770e3a06a40d981af036e166477a8f7b04420e4a7bfc4471d393df60258f8105323a747be8c3115b63dfc6274f8180962b1c5f98be91eff046c1f4805e9efb111c2218ad31eea30aa7bdc6130b96170c59e8bc117022f5c2af804b0532028c7358e9d08862f427b1c44708863d8a585cf7b16162b9c0ba8aea961705ec0bb8b0a9ef72c345af817915d93dde7a58f769ef3028c5764f779ef63ddc0d48eaf1ef202640518f3715d92c46588811516713dee7bb81a91d5e3d447bcc29b041a01342e585c30c2206dc2cc81af0abe3bd41df8f791d3a3dc42218bee9ef30a6c02686110b3214e47348f1a9eef0ab438e4f6b81f602bc0558b0a95df3dac5778af29eeb184c7358f531696009c7b9c11b00ad3dc63098beb1cd62fa27b7c613081e3d4c20a802700e93db63c386b89ed709b41348ba09ed31aa47b3c7870cb93d963098ad51cd62b4a7a4c04d1e913d8e5e88e6b179d3d8602580931dfe040a7afc0930ce2190e32186cd056d3d7614f82b69eb7)) (q (ReplayFast.packedGroup 6 0x16a42268fe317163eb45fc809d04923df27f1c04906120a8c5c48fe1813a024a5f1cbe506122f8a7efc09f056d3f7660f8309181d3f6e30b85a90c263f5e22b840e9e770c0477c81af0092184c79d8ee506123f5c76181d5044e088c60785391cd6104c60b8c0d072a0fa41e54ec3809201443098bb11cd6104c5d78395091a3b0c1e44fd9864a2f8c1138ba09faf3be402481af06023cec77283250c263f645f58f71082612345f983951fad3b963098c1f1cd6104c60e8021072a123477282229fb3019c79d8ef9034a012430982a31db62e3c735841317322e341ca848d1faf0fa41e44f3b864a3be40a782c7034a06bc0348f3b0aea2f945c2830905562f8c1138fb79db62e8279dc3011df206bc0248f3b1f6e14e478c8c1b0aaa30745d78309044e303260dcc29177e0c241138c1a9f6f1844111859903aa2efa79dc069064a3be40d281af0c223edc2cc8069064a012429c8f190aaa30745c68f3b17d13ede6148b9d17ea3cee1518eda9df323b40a782c7034a06c40d781ad00922cf459a8b4916aa0c9404e8fb3167e019c15180930ce219d43cb87870cb21c3c79d83011f6e2d342ba8ef916b93ede02486131cd6104c5a58021072a088c29c8fb187c60f2a79dc1ad03622d547d981af169223b459e8325167e0a8c0d28b35013a012403380930cee1ddc37e86750f0e1c3c33887970cb23be45ae8633070d3be602486110b32155429c8b4b16b20fa477c48ed834a06c40d781ad00923ec44768b3516922d5404e82a71f663cec7db80930cea1e1c35c8f1d8c2a3a7c1098f1d167d3cee0d681af11da2d2415381a5166a02747d885cf0b860834199804916821f047dd48ed834a01444768f3b1f5f02747a88b869e773ec40d281b1035a012430986151f5e0a9c7e88b6902362c345ca8189016a2bb40b8806302e63f5435e87511e753f5630a8e9f04263c745c24fd180923c2c3a886bd0426003c0028eb691db3ec40d281b1009218547d782a71fa223b45ca811b1e161d4435e8e9f04263f4e78e8bee9e170124330868b1e153f467d782a71f620694024809d012a2bb40c48f8f161a2e1408b80ab1d3e3f3e75d80fa91db3ebc1538fb10092184447687770cee1aec1098219001614e404985991f93112c74a48ed9f5e3ec40d681af0b9e170c1068333029e0b1c0d28fc91f9e0aec4764efd9dfa0862476c6110c2a25bc75788ed04962e127e7c1a5036218643198b9d1f9b167c2854faf9f6206bc0d280490c2618547c88b8b013a046c02b86590cba1e5c3c386830d523eba7e5cb8f1cd62e327e4c6ab0d123ee27e3c173037d3f1604983871f8719dc7e0c7770df93efe5c28f9716f93ee602486130c2a046c7d7c0fb037a02a47d74fb19f623ee2763c0931d8e070a7dcc1a5035e06b402486110c2a2cd45a4809d054e3ee47d58fbb0f8a0e043eb4fbb835a06c45aa8fb31ebd3ee60d681b116aa3ecc0d78b49054e069459a809d029e0b1c02486130c2a3edc04986710f2e19947dc8ae9004e3eec5b48b09016a05c40b9807500e61054132840f1d5e2d3459f84190aea3ef65a8859f16b93eee0d68fb915d2009c0d88b551f6606bc5a482a7034a2cd404e80491f6e3a6a764cec90ce13ee60d681b116aa3ecc0d78b49054e069459a809d00923edc04986710f2e19640c48b090052048402b4fb780ce018c59f8fb59f1e2ba27d9c6130886111c5a68e6b16953ec60d281af0092184c30a830f1f222e2c04e811b00ae196432d87970f3219c434186671f5a023414d82a117f22f947578f8f04c6099457c801d00e63ebe0b981709f5b06bc0d28b8b023602740d88c230092184c7d68b21015603f42468c1d1cd6307c034844301253eb60d781a5171602740d88c230092184c30a8189016a2be40b8806302e6024c221843d088e3dbc60f4fab97f20c3c5a04fa9815e019c1aa830f02b23dac78186949107005404988830c891b1633c82510ea21b127d3c61517463b545f04fa59f4a2de27cbc1d71f2d3e961aa8bf49f47104c5fe47078f0e1c1a7d0c67b079e1c5638087149f1f185413c825e9d133a2433e4f319e62024a766c35501263b340ac4e5181261154728867081a300a4024809d02ea01647c780d09f3f02740d28b809f3b02b40558b63035a2cf27cdcbe106aa2fe27cbc61504ea09825b4c11716d13da67b481bc9f270d540ac4f7b809202547bd4f85813a02545c38b7d12ba2bb27bdc07300b23dd67b386689ed702bc07d4f4b86aa09427a4c1a503453cee33c866d012610f422184471ede2e3a377c79b0ddd3ce6024809d037a03ec78186a896d3048459a49af8e5e1c04337499f8d8a257e3a8866c92bb0a0c79d495b8d8a00543a8864c92af005c01d81a302e11d1e3cd87468f1b1e3c3c6486d8cf2024a40bcb6b035a2d22399c79b0e651bb615f82e48dcf0afc1ac42c78c261854163867f0dce1bb40d6881717f22d2402581a51716028c0d88c2310da2f94131832500422f2c209829b183e01a42218e9c90db028c3088067053221b461485990a723a7479c84471796155460e486d889621b243ec413183d21b614c80671e0120961318be4902f06b4356861b0b9e170c30b8333065a0c94113828f12091bb6373867f058e1bb419288170442241430d85bb0b86185c14782270402183c5bb8a3512b628ea40bcb6b0d5b) (ReplayFast.packedGroup 6 0x2f5c07a81a91796173c2e18333011e2d8c3098615069e2f04131802108262f4425c8ea78c26184430a897914620e044dc434f81f22e040d58bd701ea06a45e5808f16c6184c2e186110c2a17341aa89c3137212e42748bd11d4e26da07cc6110c2a0d3c770834f01f2023c5b1811b013a01247b58f178d061e5c35281c281f33c5c07c4ec980923ada1a7c11b013a023c024834f1efa3b247c88b6b17f202bc7b58f390d0605cc0bb87971ee62be432c805912ba00ac5d54f91869e3df408d809d054e3f427bec34f011e046c04e804916c62f2c0578f6b1efa3ce43438af102e605d43c38b150df63a5c7d38bc105463b9e1aa8382869f023c08d809d1dce2d8c5e583091efa2bc47c8817302ea2c5474b8fa7011e2d8c5e58bc106aa2f1c30a88290c2a18444e1834f0c7e27027d3c26500923e3c13e8bc3173e0a7401582af00ae3e7e7b386d09f233df4578808f16c6046c04e8615037a3b2c355837f06aa1ddc5e086d304be3e3c13282af17853df60478b6300ca046c04e861502ee06f476586ab06aa1ddc5e0866b04be099401380729d9702bc0328eca9dcf0c3c4128ee69ef7023c5b580af00ca046c04e80490c26016432c87970c821a0c00a80fd072a12242098c1f07360f5460e4ee79ee6023c5b580af00ca046c04e80490c2600b402c86590f2e190400a83950826307c0478b6b00ca027402480590cb21e5c3208ee6904b18540e681d310493dce0dd80f5011e06e41f6850118413be6024805e9d6f00ac02b48ed804e3be207cc11b013a023c76480f916ce3adc5b08f9711da2d9275bc11b013a023c0248611039e3f4478582a90ea22de435e8f7281f33b2407c811b013a01247b586830f2e196475b8af5004e015a764c11b013a0a6c7e84eb78092046c7b586890eee1aec34187970cb202743088eb71fa2015c154800500563b247b9c2171e2314e42cc4ef982ee01ca764cbf51f2e2efa75bc11b013a23b61508fd08ccf166460240f98092046c07c8f6b0d061e5c32c86890eee1aec08d809d009218447e8805705360a84154800500563e9c10b8f8f0a7216645fa40f9823602740478fd105360a845b38f8f16c9023e3098615036206944768ef9011e03e45eb8b811efa2f04757826304ca00740108171082605cc5e8806902363dcc7cf81bd1e721aac7ce8777162a19ac0c4807315e103e60d281b10c36184430b832501f22da43338443089610f42238e951ee216642aa8c35185e30ac2cf8f531d560a4c5fd826907de23da5b4c61900ce018c0348af317d63aac2854667864a023c77c81a5036206bc024866717ca2e1404e811b1d6e024c33a8b690f0e000c7884eb7864a1864155829d17ea3f345f04b699df206941928b85023602740248ec88ccf3be40d281af035a012430986151ef6199c08f8b6902362e245c58fb9161a0a8c01380b5012605c433881730f2e199403982691fb1199e7bd808f1df206bc024866700063e4407d82a31e09199e7bd808f1df2012430986150cce05c40548eb69ef70694028809d1ea202547d68b868ccf06940288f7b1f5e06bc7bd8feb02e6069402480930ce23fa43cb86670d4a09a40df8b869fd70a8c14c8bf89ef705cc0d281b1035e012430c8f7b1f5a3fa404982a3054a3f346144fe9811e3be40d280490ce219d43cb87870d4a1a1c07d80ab037e3ee6576818916193eb60a782c7034a02740508b9315da3aac7d68b8e9ef705cc0a782c70092025433382491d35199e04a80f9011e3be40d7804900e619a433387870f321a1c33981010126122424682a3054a307461483cd8aaa0f6a07cc325011e3be40d281b1035e01246118b9517de027403382a301f2024c33886750f2e1e1c35286871f7103e619281b117de019c77c81a5172a046c30986151fce30f473584131862007c21d844902e231146288173005a0f8c7558b010b3e3dec1348bfe811f3be447681a5036206bc02486130602023c5eb8c23172a0c94184809d02362fbc60980670546089c5dc802b03a23b6c02b86590f2e1c2c3208fe7187a39ac2098c3100420e5411180150a7203e41f183cc9fcf18442208445186231447f2c5550b313f6e2ba8c3c811f3be447681a5035e01243098615011e3e7c5e58b8102363cec7b98f7d17823abc1318265003a00840b8841302e62f440348fdb0f32199c0398af11f1e2f0c7f1c29d1d393f6e35381bc9efb23b47b98f3b1df206945c0811b035e2f2c7cf804900ce0a8c74d4f73804e00a4578818916293d8e024802d07de016279dc6131ec5023e77c81a50c26184430a83251e76023c221844b087a111c74a8f710b3215546158c35171a30bc2098f530236167c00f802717f605c41f7826902e63dea79dcef9034a06bc0248f3b0e161e5c32c8f7d00563f6c7b98b8a9fb73df40158f3b0e161e5c32c83251df206940248fdb170a3dce04e8f729fc30aac5fa4fdb9e761c3c3c386751df20694024805100ce0a8c7f18093013a3d447ecc22b170d3eb62ba859f17393df679d870f0f0e19d40d281af00923df419a82271fb22eac5be806705463f827becf3b0e1e1e1c33a83251df206940d78be31efa019c7f18baa9efb06bc77c832517c63cec38887770d121c3c3c386750e161e5c32c86650602053c16381a5036206b4028861703aa088c1128fdb1fba01a42ba8c1b0aaa))) (q (q (ReplayFast.packedGroup 6 0x112c309861114623fcc7a1c4b917f92a9607c81b30896023c3088b6316d62d9c31987d71fe523b6278844b011e019c5528b631fe62d9a278c44b0d5a023c024861309e20b1c5b188ed1dea2d947c680930aea39ac20986751e862db41ca87870e1e3ec2476c08f009218541318f8f0042073457580631d4a14e42a283d716d913c622586ad01f2069c0d980490c2a019404986710cea19dc3cb87870eee196438786b90e9e2a9478e88ed17022e2c5c78b851f7e18cc25c82631d9213c400e8fd502261224180811091db112c356804900ca024c33a87870e1e2a9478e86770eee1d3c33887970cca03e40d986151f5a18cc27784b917d6097c7c7826511da2bf27d6c0650c2a2f9412f8f8f04ca23b457c4f6f8ab60f6a78ec0490c2618541fa841300420e541318bc11efa3dc2552c44b0d5a012403280930cee1ddc37e86750f0e1ae438786710f2e199407c81a70366184c5528e6b081e104c20a83951e3a11347558fad1f6a3ecc57d81771edd3ed60328af1005a05dc03a4fb38092151478d4fad80922e045c68f7d8a8a3ec278ec05501f23ae60d386190a152a9630986111d722a9460f4eb98c660d541c2434f8c2618541a78b8a966315d44f046ad81f2069c0d98055011e184c30a809d013e02540508b5f17162e545ce8b8715da2e4c7c78eab170a0d3e5c783550aea12e44f040f980aa014c047804916622cf45aa8065069e3ecc3568b3f1d722d7415480f91d4a027c04a8fb516813ae6029808f166201545aa86150d5a2cfc59e825f1f660d3c03280490c22166429c8b771d4a0a6c15d8b409d4b3a9410a46ad80a601545aa8fb3167a0d3c0478b3100ca012430882a10d5a2d742cc8539042a1af43a8867901262dde04f80a11682167c5a846ad80a62cf4150805516aa3ecc0478b310c2618443568b4d154b12e44b1c57515491ab61a780490c2639ac2098b4b072a15141f183cb0e261d4435e82148cdb10e404940f98a7e2d6202ac053036a2cf41a7808f166201940db8b49054e06ac59a809d0b9e170c19980490c26184402a82150a7219b42cc8b4116ba15145a58e6b169a111404986710ce61e5c3cc86650d8203e459f83550aea095a336c34f011e2cc40328b35013a2d2402486ad1fe22d742c78ff2869f18540e681d304c62cfa02ac04900a606d40db8b49011e2cc459e81ab166a027402a82a70d6a1e5c366834f056e3eaa1a7c1b500a606ac59a809d011e2cc40328b3d036e2d2415380490d7a1d4433c80930d721e1c37d86c30cda184c2e585c30c2203e459f81d306aa0e1412b859116ba16642cf855f16a239ac21c8b4c81f3023c0da8b3100ca06ac59a809d0c2a097c7c7826511da2ba202ac065054e184c30a8f1d0d7a1ad435c87510f2e1e1c33c86cd0df6024c1c18355167e098c12f802104ca104c1578b4d1682111421c8fbc80a7173c2e180f501f20d3c75c837d0666014c02a47d38d7a1ae43a887870d161bec081838709d23a9a02ac30f0fa60a9c1be80f5011e258c0dc8fad00a9257e309844508923f2a02ac61517fe3a9c4af896080a703e41a78eb9061e03d42e785c306fa0ccc3e982a70092027c321805312c601546284963861e1f4c753896312fd015603282a70c26184430a805517de0d544b3896f1efa25aa02ac6130c2a098c12f802104ca104c74e84451879014e02482a7061e027c32187d300ca023c029805516ee18cc2258fc49d433f0c0494b778c2a3a847d2826504bd190e30885990a72190c10c47d3854e023c40e87d30d7a1ad435c87510f2e1e1c33c86610d9a1bec1c3863316f22ddc7ef8b6696ef023c024859f16e22ddc050843d07e2024c000805a9f5b01547538155038e225202ac6130c2a01544b34eb9811e3ae45b580f917160d3c41280f51fda3e440248fad1fb230a47f48fab013e3fc27f4c6110b32184c2e585c30c2a157c7358c1f097226e451682bb04be23fc1258be49fb3023c5b58065104a03d402486130552112c7f98fab1fb2085435e87510cf21c4c0498fe9012a307c57c84b91f1e28b42ba8be49fe70aa4024809f1ebd3fc614d86110b3214e432182149d7303e47f68f91011e06a475c8b5e9fdf098c5c24fed835606dc5c54fe98c2639ac2098c1d072a123422383d09fb314fc61347818f361e042db4fad904a02bc03280490c263eb410986bd0ea219e43458103091a30747358c1f0886024c0508faf8a1230827d6c6151f4f0a6c1508bf917ca3e1615d825e9d730d3c07c86110c2a06a41c9830100a60a6c1508b87170a1a6615d8eae80a701240578eb9171e12e4221806500a23f5435e87510cf21934345869901263dac081815b1ea2014c244848d02e62e347c281cf07aa0e5400a4eb98c2618547358413171a0084246826302062e1434482a11d723a7a7c8cc2303522e527bec6131efa086435e87510cf2024c1fe8591187a31447358f889efb184429c858d0b3231424afc065054e012430a835502aa2fbc131825f1f1e07341328b0104260254013807312be1af24b1c30f054e258a79cc26504a1258e0d580651e722e344b185011725258e0d58049014210ec4b14f398356019402486131cd62e3c1fe8501172602844b1c0930cea1e1c35c8fd4903b2dcc0d58b5e80ab02bc03286110c2a25bc27584e91ec2072440e805512c50d3e07c8b810356) (ReplayFast.packedGroup 6 0x300c5fd83e9088e11045ff8bfd03563aac5c3819f15ea05dc450466780a60c9402a8be1011e2d9c1aa86130c2218543338bfb1cd62ff44788c0513d715d431789ea91e318447f2481d85460d54008801302be0ffc12b4667811e014c1928ef500aa2f841518049012619d43c3870f0c26300c1f4866707960e541cd8fa28ccf184429c853d0ccd0f46246863313b901560478053064a3bd402486130c22185c02a871d0b3214e42aa85a9089a3ca414e8f81034e06ac40e80930cea1e1c38788f11eee313c5ac8f19091a31041e8839508253dde1f4864891e3023c02983251dea0a7402480930ce61e643498b6d18622fa45a58355015e057c74e84b904d23d4c615481d8c2e16a42268053064a023c30d8615103a2db46188be9186a110c1aa8c2b1ea63aac134829307de23c240ec6170b52014c192808f0c3618542238441103a2fbc6278c3d06aa0fa47558b0105263dda7c0cf29053a184438e861700a616a42cc85550a72015404783251dea186c30a8b5f170a2e645c6835507d219242208b8f1d560a4c5768f7784d223c2324c0490c913ca638e80530c2216642aa853900aa023c1928ef500923fb47948b8517162e645c68b95053206cc1f48447166a024c2468fa09e5301547f6871d00a618442cc85550a72023c1928ef50092069c0d48b4909e2309c60e8c2307d212342238653079d257e222895e9e1b01243098c3d1cd6104c61883951f61257e309895f089611240d58f129dcb39ac61e4e95954a024c33a87870e1e184c60f8ee51cd60c0460e848d1ec1094e029832517ca023c77a80490c2600ac0e8801504a60e542ba887c960b049c75b40558c2e01542d248ed9e5230e42208c4281f3308c0da8b4880ab03e44768e9504ce015402981271e1a06d45dc8227182501564768e9504d2185c02985a90c2216642aa808f064a3bd40248f771ec630d402a8b0508823aac6204f779d2a0a6432e87870da20ada79dceab183d3c3608d81271672089c5a24e9580a618442cc855501f20c940288bef036e06d42788b3f056e3e7c7c048ed8c2e014c2d486110b32155407c808f064a3bd4024861b1d2a0a4c75588ed17de2fa45f581b7088213c474e48ed8c2e014c2d4861b064a3a541498eab0c2216642aa80f9011e3bd402482991e7606dc4768b6d1e1a2dba79dc0530c2216642aa808f064a3bd40248c31187a3c362208e9c91db0a6430b80530b52186c1928e9505263aac30885990aaa03e40478ef50092184c30a88ed06aa3a7415a89b9137e1b4436783fd0f0e1e646208c2b0cba1b041f48251000a016a74ac0530c22166407c83250c2a3ddc27888ed11de24241c0822111c923b602986110b3215540248c23184e30740da83e916920acc08d86d500be1d44330488186aa23ba07cc1bb00a60c94047861b0c32184430b80f9087a112c22184471e1a3a547b885990aaa16a46158c351d563d4c0cf829302ee09a41f7888081f3023c02983251dea012407c8f5f09e33fac14e8be481f33e0c0294055864a2fcc14c8f5e80a7023c024805501f2069c476805316c62e045eb8f3b00ca027404986710f2e1b3427882b7178513c607c81a700a62e0404e808f16c60194476804900aa2f5c79d80930ce21e5c39384f10b3e2f6c5ea8fa787e21152029c8ed0c2213c42cc853901f2069c02a808f009218540298b73172a019404e8fad1f6a2ffc7f881cd03a63e9a7dac6110b32184c2e585c30b3e157c6228e6b087230f27d6c0930cea1e1c35c86151d4a3c6c7e94fa784c62fba029c8ed0c2213c42cc853901f2069c04780490c2618540298b5f013a3c347be8263004207342098ea500d22dba7becef516ca074c7524f0d8c26110c2238f0c80a723b430884f10b3214e407c81a70092184c03280531e3a3ccc7528443088e3f2a799c09f01422e1c2cf8b929e3b18540e681d31fdd014e032805311da184427885990a72012430985cb0b86185404e855f077e39ac78e81cd001e074c1318f71088612e404986730cea19dc3cc87870eee1a4c35c874f02be08641c084ee9e3b3a9410a843d08861ad461d87970b3e1b3415b8bfc9da30f9c22a405391da184427885990a7203e40d381b300aa014c0248817171620946118065013a3a94552c6130886111c60f8e6b183923b607c81b30c2a23b41538fa691db03e40d9861517960a8c14e8bc11f0a2f0a278c0f9036613c4356c6ad05520aac5e546ad97be0a9c61444f18d5a03e40d381b300aa023c02486130c2a13c45ef8b79173a30a46288e9500ca024c33a87870d7223b45fa8263004207342098c430972084c1808ea691db023c5bc806500923a5404986730f321b04349861306aa074c12882651d3205640ae80030972310c735840f187210547998b0707c63aac7688c4a89e31ab407c81b300aa023c30984f117ae308c5b988ed17de0d54552844508923c4e7898c3c954b23b45f781d3011e2dcc03280490c26024c33986750f321e1c360870f04ae15d461e8e6b082630c41ca8f7c91db023c5b980650092184c30a8263004207342098c3d088a3a9429c854507ae30c2278c6ad01f206cc02486130c22112c27888ed154a019404986750f0e1c3c78e8fad17962f447d9c633097228c27d6c44b0092019404986710f2e1b340d98fad0c2a2f945fc825f04ca0aca7d6c63300ca)) (q (ReplayFast.packedGroup 6 0xc7415280930ce61e64360861302e6055438789c918611c3e0aa8173011e014c1928ef500aa055c4ef80490ab20e140dc865d063a0a9404986750f0e1c3c33987990d82184c25c87791cd62e3c5a6817502ee2c9457e895d1d2e09947614779897218645c68c2b02ee3d4c226850a8cbb0154029815713be012447886670b3e2e345a58c350e5630bc08d878707e2017e32e805e870b014c02a815713be0c942ac808f1dea012430981b30b260d541518093070a19c433987970f321c9c34986c10cce0564001800f04ae1de46188c511cd63f6a3bcc08f00a60c9477a8049012619e43a887790ce21e5c32c815700aa16ec2e586110c2e185425c86890c660894582805b0a6216542b389e493bf184c4ef8fc918623f9c77249df91e2167c618843d185d0e160b98053064a055c2ac81b30b260a8c1aa808f1dea012430980930ce219cc33b87970f321ddc39386c10dfa199c1c28c3118a227265ca8e6b02ea05dc61e8b29160215d474b826504a90e162c982a306aa12e4344863307091a263098e928ccf055c02a805311e2167c61a8fa7185d164e3098c1d184639ac25c8c1e8ab33dc425c8bee82af023c02983251dea012433389c902ae2de46028b6482af055c0db8fb084a715d460f41578c26164c0ab861504a6278430889e31f6a199c1df808f0b96170c0dc831d0b1a15644ef42538b26055c7da8c4f04a61a240db8fed10fa2d22344c5931f6a2724333808f00a60c9477a804903720c745da8093054a1a240578b3e84a7164c7da89c90cce054c12981b70d123eb22c9c1a91f61055e74a8fb5189e2724333808f00a60c9477a804902ae2d640498fc3077e184c2e186110b9a128c0dc859306392d667da8c4f011e014c1928ef5009219c433987970f321964349815b000602bc5a48b3506362d14093805907d22d620abcfb5189e2724333808f00a60c9477a804902ae2ed404986891f8706dc7dfcbe5054a30a2344c053064a023c024861303720c741528b85167e2fbc24684b9177a2fac34484130eee0e5438883e307913c3678680f89f7b046c770cee11ed53ed60d98fb1811e014c1928ef513920124627866718522f94602c2a518093a566278667077e023c02983251dea012430985c30b9a05540a88fb10376069c0d481ab18062d242518be5185212341528a930aea3a527d8c253036e199c129831d03660efc02983250c26170c30885cd09463eb42c9c2a5167e2fbc2468a930b262a5a7d6c25303660154029831b02e6313c4e4808f064a3bd402480930ce219d43cb87870cb21a1c7d681771d6e2ef42468b0112ba3b6c5dc4eb780922d14574812712ba3adc59c4fad8092300c5c48b35091a047c07e425382e6313c4e4866700aa023c02983251dea01245f28c2917160a940ba817701262c8457c867312ba3a5c3cc8bab04ca191436082529f471864309861700fa020c00d841308593e8631983889d87023c02983251dea094412a81d1177e2ee42ba8ec29f23024c33887970cb2016a7c6c415081d3e0e59f8ae916723a5c79cc1d11e712ef6024811b01f92c16024822504562ef460b8b05173127762e684e50b860efc25186130c2218544f189dd097212345a64f8180a60c940478f7b858e3e345bc44078aea101a78ac053064a3c52794c053064a2e140478b650c361864579819f02ee23645f78f15836a2cfc786c11b0379236630986110c6612e446c4ecb85463f82627c9c90cce023c02983251dea01246278bf5055630125dac6710f2e19640248bb4989f023c02983251dea272402482a3180b024c33887970cb22ed601683e300b5272633383bf00a60c940478449088e10ec4768b7917ea0c746288c4b1d5630a40d581b5160e0d545ce8b5d02ee21f608d8eca8ccf01540298325011e18642dd86130b96185c30a859f0cce111c220843b188a2fb45b88c49187606ac0db81b507d2103c5c98c2116a20d5408d852f086e3b2c4e481730a5625745da466780aa18442cf85990a72014c04783251dea01243098667180a2fcc62482a307ce024c43e867508a21e1c20a870f081e0f2c1cd8c40980b01240298325011e3bd430885990a72199c1f4887d00aa167c22a8bed0546192243ec6130e561cbc3c387010e1e19ec1e58093072a0e6c151841317d5199e02a859f011e18643338b6b0e1706a40db850a8ccf0154308859f0b3214e43858c27189206a40d981b707ce2e645ac8667189d1c2e02a86110b3e166429c804907d221f46018c05171630840d38b49091a1c2c1e74c0587d2014c024831b035206cc5c48b35023e02bc246805f1d6a03f2601cfed1f2121f61f480550c22167c2cc8539009221f427281b701f2308460183cb0e171c2c3cb872708a9300e00380131ef521f61f486110b3214e4029804910fa308c18d8c13024e017c32c87970e160f2c1cd8f0c90fb0fa402a86110b3e166429c804910fa06cc6018667815e199a43ec6131842115439587870e1e0f2c1ca839b10f9300e0dd80550b3e014c047804903720c6c5a88b45024e115402f88a19ece1caa333c0490236228202ac053011e0124308805516ce199c5fc81a9036606dc38e8b8716822ffc2cc88f1023602bc29c8c0317f60fa422388a1891a03f473183ce8ccf014c192805517c2023c5b3861b0c32185c30a83550cce3c5460288f10b52) (ReplayFast.packedGroup 6 0x2240478ef517160d3c1aa8b95036a2cd40578153044a2df20a9c049005607444ad825680bf015404e8f3280ab014c047861302ae01545b68e6b11e23e0202ac15700aa023c02983251dea01240a9805f034e06a40d58b2313be024c33986770f321ddc34986c10e361d3c1fc88f10c260fe47358611070a095433d80af02be0d546118963183d09565ae825518510fe65a58be9183a0956057835502bd017e0a98157011e014c1928ef50092184c308861504aa06dc0da8b2300be0fe42018e6b080a101c34987990ce6024c5ac8aa906aa278c4f0887d0b222e72203c15b02ba02bc1aa8b48880b014c0ab81b71646023c1928ef500921de44af809287f3017c12a81b5036e054c0ab808f00a60c9477a80490c26184430a8173080a101c32e8e6b16b22aa4057835513c627840af85910d2a2e74344878702ee046c21c83f90c8e1a1c5838f6b189627447748c1a8cbb30e45c688ed087e05dc7a9440782e6101402f805302ae09540db8b23036a054c02a808f064a3bd40248613012619c433987970f32196434986c10e3619743338e6b0cf602bc0af83551716307c7b9811b080e001c02c467b96922d3440e84068ccf30741aa8afa880b017c029815704aa06dc59181b5064a1de44f2405f80a6055c12a81b7164606d419288f117d2100c60e835500bd09560a98157011e014c1928ef50092184430a8255080a2c8c0d9831d054a2e1459f8f0f0236199c0ad86950f0e1a1c770466780a60c94202825502ae2c8c18e82a5170a06cc59f811b00aa0124308861502e605dc579895d174200ac02b86590f2e1a0c770440584aa014c02a815713be054c04783251dea012430980930ce61e64349871b080a0c6c0d9831d0cce056c00880af16962cfc73589c88ccf023c02983251dea012404986730f321c6c0a980550c26199c33d8e6b0e1e004405789c9880e2d32387c6130cf639ac02a8667011e014c1928ef50092024c33a87870d0e19cc3cc871b02a61c3c59a8b89171e047c20389d301f91c3e3098e6b02e6023c02983251dea012404986750f0e1a1c33987990e3619c43cb865902a601540bb8eb7177a1224387840715fa257476d8bb08e1f0e541ea467b82e6055c02a808f00a60c9477a8b8d169605dc387466782e6023c02983251dea2e1459f817713922bca202c6770eee1d3c33987990e361b043498ef50c2610140ae815b0022199c1aa8c1d185239ac2038c1e8ccf19dc3bb874f070910163098173070a19743338c1d171639ac0ba8177183e2c8457c85750082101420a807e8ccf184c308861506aa2bec4f189e11cd618cc7ed465d973a30a474c835504ca057c0078250870b2f945f78bf50c6613ba12ac05300aa055c4ef808f064a3bd402486670cba1cbc0d98701164619ec049415382ae01540478053064a3bd4024861302a6069c0d481ab0b262c8c2ac89df012619dc3bb86fd04aa0e147358b0916520d544f58c3d0c660e241158fdc93d70d54308861513d52ca65aa84b916992c2662884b90d110e16192855906aa30e46188b4b0c660e24184822b181909560478053064a3bd40ab815303522c8c02480550356277c04986710f2e1c9c30988f10b3e30d46188c2f07e212e42288f8d1855054e0ab80530c260e140db81b502a62c8c5848b29080639ac4788aa906aa2d6443e825496b32d742228b4c880706d40db8157011e014c1928ef5171a2d2c201811b1d812ca61928be911e21de2591cb2305460a9460e88f118512c8e1928be517d223c47654b0982a60e140da81b702ae023c02983251dea012430980930ce61e6434986c1080639ac478895f1612056400780af04ae3bdc5ae4b09870a054c4af86710f2e1a940db84e506aa3c345c5495f8ce21e5c3528053064a3c545c2440396962fa460e80af1f25054e1c281b502aa100c048805f02a609564af8b9c82a7014c19281570ef202440a9815502e601540478ef5009205d40bb8255087e11147a98b4d164a2bf4615895d1d2e2ec4132802b03a2094436187870c8e1a1c00a8bbd13a70e541fbc48907a909560bb809102a6055430a86891d322c1c21c83fd07ee09941418c4b13a609545df8ee90d862c163c386468ef33dc42228bf480bf055c02a808f00a60c9477a804911e2167c61a8b8d16962fa461783f102362bec361878700bd100e1c281b5036e014c192877908063b2c7df4403870a06dc0da877902aa05cc0ab8055011e014c1928ef50092184c04986710ce61e5c3cc86a50d261b0438d89e515f639ac5828b9d1fda2e3c40e85750806095420a807104ca020c5764b0582aa05cc0da8055011e014c1928ef502ea05dc582811b03852c165848ae912ba3e0a57dc173171a05d40bb8b2315f6257474b8f39175d27960478053064a3bd402480930ce21e5c352815700aa2f947b88b85167e2fd479489c992ba3eda3bcc17302ae01540478053064a3bd44788b8d16962fa460e817705461c3e57d895d1db62eba1c2c15700aa023c02983251dea012430886150ab2277c1c281b90cba0c7415280930cea1e1c343870f16aa3ef45ca470f8e1e014c19281570ab2023c1c281b90cba0c74152805513be3bd430984b9139239ac5c78779169927260ab808f00a60c9477a8b8d16961de608d8eec8e1f023c02983251dea01540ab89df009215641c281b90cba)))) (q (q (q (ReplayFast.packedGroup 6 0x5dc20c88a287a3184c30a896b12ce0fec4b24385836a167c75c40f980ca3c7c7c488ed0d5a0e1460f8bcb063a3074412839b0a8a03e45a480af07a215d45f286891f2e2eac01880150c8a1e64339870d01263c6404b8c0287a303e45a485cf0b860ccc5e58f89063a30742a28053159e172c2b18b3081f32f2c7c4831d183a15142e185cb0ac6186c30c861301ea069c07c8b8b097227842ba8be50d123e3c0bb819f11a90e162e18f890b96158c2e783d117a2310c7a3867b1f12310c7a385c30b96158c30d86190c2618440d381b5187a18cc1c28aa106aa05545f588db1f1e067a1e8cf890d5a170c2e5856311da3c7c032861b0c32173c30a862f06660fe40d5896307a209147cb8f8f04be098c0cf8265039a100c2e68bcf167a2e043878b9f073602bc0bb8031012e005453980728b9b0c3c5a58b3515d2151404b8ea48807100c79f8f590807184c30a8969133a055444d43d18b86172c2b186150b9a0f445e78bc117b60d542ba840292c7170c2e585630c361864309861517be2d7461c830f18aa150c4b4899d1f4a05547c7819f11350fe62e785c30c5e0ccc7c483f88c5f170c7c485cb0ac6173c0da8963046e0cac75384b917ae304c183862e8cf70ccc5a6830f12f90f4618783d106aa2cfa2e6c61513560d5433d43f996aa170c2e585630c260fe45ef8bcf17ae2f6c25c853d13390fe62e685c30946184c317899d132e3d641fc8c388c5f184425c8c511eb218ba4b1c5c30b96158c02986130c222b0c5718ad31c9e258c56d4a73960a19a24e8c6170c3210cc30986110c2a2ca45a88ae9083227445398381131d2dde798807696b31d44345810296ab3a9c25c8b29061e2f5a598cb3113510f4630a830f16962d744f483d093cf184c3088bef0ab218cc4d149ab97ea172c2e1861117d2158c4f3862f8c5e26aa598c30b046e3022591cb3d060e2d124e9c5cf0b860ccc02986130c2a2b0c55a8acf1c9e274a583c177160d0c4618886fa964308dc1954afb987602945c74aa9984202945c54aa380a62aec0528ad893cb279415182a1179527964f28be4953b2f441838c0e952f094400781d302be2f4425c8bd694bb012474d4a59888223c460e49e993d22d72278cfeb09e22f824f5c44d0b4527a62ba8b3e93cf2fd42a28bc093cb0a9c5e049e39da619624f0cbcb063a184c2e585c30ac630742a28a9e93bf0cac75349dd84d223ca4e9c355061e259a4e4c25f17c9271e3c0876292c718cc2a28aa092bf185c2d4495b8c26184430a83550c66278a46cc6130c2a30c45f78c511cd60d545988c3c91033bf4049487d85423a7a40ec17711b11c6e3cc871a8ef3184c21e84391e251d3e02480930ce21e5c32c805b000a3a92387cbc11f1e2bc2344caf91f1e2f92341c0931dfe03f233dc57512d5199e1f6844e8cbb115c2d4440580ca1012323c4891ec116461878fd080ab164402a8be88b230efc220805517d5101e14e82a717851016057830f1ec1100e29e89e687a315144f3431d863a30a21c2cc430b96170c30886150ac63d1c4f4434f813e111c2a18f7686372bf4149825384d222020abcf0b02a71d4436a82b6811f1854131802100bf184c20940558b96170c30883251f0d014e0478055013e0254050805316ce2bac5b88eab0b3e3e02029c0550142025404f80530c26185402f81a90356054c7a9815706360d3c1298c23187a31441aa8b3084a70d3c0ab8055012a02840a98f5300be06a430986110c2a0e144f089e307a218cc12943d180a6015404f80a102a60c6c02f850918950e1602f81a900aa02841a783551f5d0d3e0298055013e02840a9831b02ae017c0d581a9064a184c3088be517de2fd43198a5d07de2fca18dc8f117f6167c617415782a6017c02a809501423d4c0ab85091875055e02f84b900aa02840d585091889054e02f81ab0352069c02a80a1012a014c19286130b86184430a85cd077e128c0ab815306360d3c1aa89e113b2278c1fc85750c660e141e88b5487f331442468b5c869f17342e183bf0946184c6118b491852308457c848d1d56094c549431b8b9a170c1df84a30c2618445f28b3f17de2fd42468633152d054e0ab85cd00be06ac2e181a7077e128c0d480550142025404f8053064a095418d834f06aa0f441c284b902a62ffa1e8c3f907a22c047558c4487a3184430a83d087f32c1c7558c4a870b310c61e863313b9054e029832500aa0254050805f035609540d4834f06aa069c18d80af02ae02240478ef5073612e4628857502a608945dc434f9846308457c84b91e750c6e5948ae91d562d4212acbef15e62fb425c8eab17d5055e2e6805f0356170c0d383bf094606a402a80a1013e014c19286130c2a2ddc0ab8255069e167c7cd831b17fd0d3e3098615184231141aa831b891a276212ac053064a015404f80a102ae017c0d581a9012a0c6c610835504a90c6e2cf8af517fe3aac7a1425580be069c02a8b770b9a06ac2e183bf0946028430a8c45189212341f489c682af2f842cf8bec80bf01540508095013e027402983250b76184c2e585c30c2e2e1c5c28aed17263aac5c7805f173a15d40ab837d0636300c25c8a59044a2e643078531154615ac54e415780aa027404a8aed01422e4c7558b8f0732015404e809515da02845c98eab171e014c1928b8500be2e742ba809f170e) (ReplayFast.packedGroup 6 0x26e4516826504962722095c0f902561c7210ac04d0429094630d86170c2a3b5c12f413580a618545718ac70aea0d544df412b81f204ac30a8263026a073400c84070b9e170c30881a70b320ccc29c8e5d0356069c0298ac315b62ad40268215015e0c3c3e941358256185413181cd01f2094409a8bd084a303e4095861504be098c01082650b96170c308859904a2157c24c83d484a3008400c840700ca172c2e181b904a609442af83d502160182128c05315b6110c12842538042172c2e18bff0972157c753810f07a909460298ac31ea2013474e412b81f2173c2e186110b3214e40958bd117d609440d381ab06662d342018c3c84a32fac0e98135809a2ff45c780a31fe104ae308859901f2173c2e18135034e06ac199812b04a224744e942518356069c29c840717822fbc59f804d015e0c3c3e98218825703e409583850ce504ae30d86170526173c2e1833300a6184c5638be117822fbc59f84b9061e04ac474823515dd04d630885990a7203e420380650b9e170c30a8135036a0ccc753825304aa0d541fc803b00c2044c2b182511e822cf415b804b137e1b541fe8ea284a30d54032804d03a63c6c35e86b90ea21e1c33c86c304ae09441fe8265012604c405181731f522cd22b1c40717862d047d5804d1e363aec7b543f980a618545618ab5061e258212ac1b504a9094e30d80f90b9e170c3088599026a06d41998ea70a72101c03286190c2e1854149819f04aa0d541fc856304a62bc22b1c04d1e36074c02686bd0d721d443c386790d86095c12883fd04d23de404943f98b9e170c199861517862e1c7d5862f15e909562038be117822e1459f804d01460c3c321413581f2185c1fc85630b5209545eb84b902690c6e5f58bfd0c36185c30a831a870b0d5407c840700ca186c30986170c2a0a4c33b838504d2026447987af11ea12e41fe8bd70126074c362467780a6184c30a8e4f13ba2ab2339c3550c2606ac029861b0c2e18545648bff097204ac11a828f174623cc135891d15e9164e33b809284ab013407c840700ca18541fc856304aa0d542c9813509722e5405189bf07fa024c33986770f321ddc34986c10dfa2a5c7738267060e2ee411a8c12826b00ec2e785c30269164e01d85cf0b862ffc25c813484ab00ec035844d0b9e170c12a81359d4e04ac199813500c1158e30d86190c2e1854149819f0ac60d542c985cd0972094c58045cd8c2618544dc45938c2618545c38af517fe05dc25c88a48ac7184c5798b8517de05dc25c88b287f3014c3098615158e393c1aa89b8870b186c30b82930c26185457a8b01097223cc57782350257173c2e189de81f3185407c8b6b02563e147bd412b96c60a9c0268b6f00d2184430a859f0b322dc429c843902563e3c1318aeb039a0fe2095cb6f0b3e2dc421c86110b3214e45b18053156e04ac04d80a515d617345af412b854e01347be40f98b96170c30a80f902560e142b1867b17c9158e0958385063a2f2c60f8053159e03e42e785cb0b8615d42b183331692156c61382370a7e3d546044563863a2f2c1df86130b96170c0da85930ab6309c29f8a9e870b18547c2812b183e167c61084390c22166429c8bcb104a013403289e5070a06ac5548ea4870b279409583850c22166429c859f18422f2c60f8053159e06e42b18af90b9b00ec2e681c500c117362cf85cc8ac710e4412804d00ca0fe604d8ea4870b04ac60f859f184210e430885990a72019430a81a715523e145e58825009a2794752412b8b9e170c1c2812b17a20fe41998b4d061e158c62185cb0b86184430a835512de25ac2c6855b12d10fe61c2812b1886014c56a861b0c32069c0da83f9171e30f4319870f06aa2fac7c78afd033e08dc0bb8a9d11291c3e0298ad50c2218544b78237153904ae09585c3070a03e42e5855b0d1312641ed462f82ee224a095c5cf0b8604ac199838501f20efc2e586150c5e19ee13180210ab60f5a317c62f06aa2d54344462f97ea2f0459f830f13cd04ae1c280f9077e18540d381b50c5e04ac38780190076098c33d470f8b96170c030810b1edd19ee30986150cf60d5438788d912b622945838b9c8e1f185425c8b09172a2c042ba817711511a26309861512d6259c2ba8b088cf72fd45798b85103a2fba317c0530c3618645718e4f15b62aec4ad8ac71f1e067c40e8aac87f3173c2e18b20870b03e403286110b3e166429c838517a2310402682a707f22d34187856303a6086c35c87870df63b9a2b1c6151f0a2faa201c30f015e0a9c02686130c2218541aa81d312ce25bc10d84e916b21af21fccc3b077e069c0da8afb0ef2024c33887970e4e0fac22a43d1893e0f521c2c6151f0a173c2e18385066618442cc85390b3e01944f2840303560fe42b1835507a22cf45ea8b81009602bc21c80a5012619cc3cc869302b205cc2e6c2bb1f450f4602983d1061e0c1c55a823716890f462cf86190c2e10b41e84563835601945f68b8517822cfc21c80a50ab30134187888087f3186c30c86170c2a10cc0cf855906aa0f442b1830f17aa2e041fc8af08ac7185459a8b5107f22ba22accbed170a2f045798b3f083205dc18788988807173c2e183850666167c07c83bf00a606e42018ea7123a393a201c6190c2e2744219840306aa2d541e844038c262fb45e08af30ab21064187898e87f3)) (q (ReplayFast.packedGroup 6 0x18c44c14403835a2cd45a080a31f750ffe02a81a500aa03e41ff805315aa08bc5e882351762073c60f8407035a2d34025830f04261ad43cb86cd0b9e170c1998bfd029e0b1c30a8b8f01462584157824b04ca3d5a1ffc31b045e08d40d281ad025601a4308825717962e2c5fc8c2717560a6c05181cf0362308c5528ea50a7214fc2cc831c84af06b409585cf0b860ccc18d8069029e0b1c2038ea707fa0ffc1fd853108062e1c5c08b7d061e3c747ea86bd0ea219e4326809301323ee405582568807101c0d6812b04a206242b180a301263a7433882650f2e3abc09886a502e61732128c67304a2100c57a8ba317c209ac0188b768b9b06f408a8b1104ce2c5a2b1c12b17862c6c5d18fab039e3af412a4531835a2cd45a08b3901463a7413282671d5e2cfa18dc069029e0b1c0d680530b9e170c5678ac9156a069414e804b1ea20c6c757832504ca0ccc74e83fd1d4d0fe6192804f0fa22d2c47889e8863701a40d6805315923d4455a8abb00960c6c558811503622b6c2218ec68637014c5638ac90c36184430b8189155a0a4c13481b1121218c456d42558156045407d40f980aa053c02980f90cfe08b456781a501f20c940298ad5158e09542ba8ae284af00d400a425580d20c9430888f10b3e3c4412a40f980aa069407c425384ae2c8a07cc055035a04ac0a782c700a603e440b8acf183e2f2c11b8c0906161a640348bcb13ca2f9474f85750d7a0c743a8859f0cf23084554866c81f31a6407c413584a63a9a07cc5bb00aa06b42e785c3066603e411b85cb0ac6156c30d823305ee04d418d83f917a2310c6078bb1164a3104170853f12710fe60d6814f058e115c2e6431b8c1e050403041358c361ab402a814f035a173c2e18333058e185c2988295031204d46078bb1169a2a7459280ab1de104d603489e9026a0fe418d85751dbe2e72307c03d0c361864309861512ad173675389e907f617344b943f9825601a44f481350c5e15d459783f90156183a317cbc1170a2fd45f68bf3061e029429f88808c1f04ac03489e9026a024c33a87870d0e03ec2e6c30f178215d45ef456380aa06b42e785c3066603e42cf823704660aec757853180aa053c0d685cf0b860ccc163861513ca14c45f58a9d070914c675381ad0256053c16386190c2e01a41fe83fb063614c412b89730866062401d85cd1d3e1af43a88f950ac5173612b8b15178e2e7c7ce8ef08ac719e4345809301f602ac58680a5164d14c630a8b3d168a0c1c1c2c9610496239218dc5cb0b76185c29885c30c1e04ac5e08b85167e2fb45d08bf3061e02940e78ea5130215944bd425387f6094c4b9825786120c3c5e34253967a2d1418389728257012c0268b3c81f3053c16381ad00a6184c3088ac315aa2aec55a804d054e01a418780f915c611142ba8ac71d5e3e5c7c78265157e2ab404b803116ee0fec0d889a30c662b6a07cc069009a014c30a859f15b22a8c21c80930cea1e1c35c80f9043607340e98263158d03e63088f1080ab014c30d86110c2e03e4192805516d62dbc55b8b651ef623c45b6844102562d9c129822903562d841478b7304ce18c4484425396ce23c45b6804f16d60c945b282a300a62adc77a8b5f014608a47cc8e9c8257015407c8053045a2ada02ac0f9064a014c30d86130c2e01540958acf183e2f941298bf904522eac147826711fe12e40d58c2284a7014c129412b80aa03e4192861b0c2e04ac12b8355063608a4147856303560e122b1c61517fa17345d8438586aa158c1c2862e8c87099c5d3462f8c2a2ee42e6c26711dd158e5ff83858972173218dc25706aa015430986151372014c72d425781f20c9409584f100aa3bd4029861b0c2e2b1c5f08beb04520a3c48e861315e62bbc04c890511fe1ec41fe8e9c825703e402a812b045a0d5402985cd0356393a095c0f9064a014c1168ac680ab03e41928ef50256015460f871d17f22e2c051832509e223c452c82571839015609580f9064a014c02a8ad5063600ec192861b0c2e18bc186c229051d015609580550e39041e08380be826b10e42228c4a80ab03e4095861b026a0c942788ef50c22185c478859900aa0d541c2822104523a9c1478643061a18bc2b18673170e026457646738146025c57a462f8c5e0182186c3fd0619190e30a87c28c5f186c30c8131028206722b1c0930ce21e5c3328403170e2e8c57a8177006209ac039440395de3a721c2c6190c26185c30a803d00763cb45858435114a22a41fd88a280ab2f845c2805517d2028c12bc04f1ebd04d619280530c2a2b1c1aa813511e22b4c56f83e1136104ae07c805304a603e4029812b04ae03e4116838487f33ab45ce4385864a04d212bc0f900a6094c07c88f10b3e0c9477a825717d630ec57d8c2b18820a8c027843b07ca394212bc0f90c22166429c88f10b3e0c9477a822d04ab014c5638aa315b22b4c56f82a30872013c1cd83e51e49094e1168ace825708b456a40f9825603e4284895e825704ac5b1804d16de01a407c8b6b080e2d9c5af80a304a62de42228f5e84a7028c5b58b63009a0b1c12983fd1d4e0c04321425380d2028c0268f5e825703e40958c1f04aa06ac5fc8c231796014c56782530132247457c4253853601341294255825603e438e8bf917162f2c41280a3009a3fc2129c0650c26185422184b91d3a) (ReplayFast.packedGroup 6 0x279e271807b03452796287852c93c3116c24046738ce61d5a4efc0db05f1277626c862893a717e434740f388e21322076c0f3002e03b24e8ce81030127261ce83d6938f171420349bf8d460b8a4d5c46b0805268e10282fa933b181425149978ba2139a4c7c2c905f51b1e33a86c692df3a14376496b89ae25a60b384c88e6b1cd4240496781c6100a37fc51d0dfd259623584c692c70dc4314495f8352142a0b1c1630991256e2fe8957835e13aa47fc1bb0a1523d607282fc91e71a1c478c0cd03011a761ae8f5b0d3923b615f835c91d301a403388da8f1b1e343b848db8a2215f246cc04d0e263c8c7548f270016085246ac6250c4e10b22a4c9c70a910e261aa83889153395c20748a58142025404f8d1e9147278c02d4899853a0e0a449c02d013e0fbc02d4881853a21b409a838290fb13740d14825805a0f8c1e5881d93c6016240bc03b00fd1f4e2c484348fa30c2407d475b80e61d6c0df47c3861e03ea3d8c47109a213cc26347af850602023cec79d087a111c716479d9c6a10ec71745518a9a15442eb479b8e1e124a3ccc59d0c511e5e31285a28f1f1384314431f893e04441ea8319063e1e1e1d0839f0bad1e1603382a31d991e0e1bb82f68eff136c216477d9d660852129c30f04a63aec109428d850e0a323a4c6c30e9212ea3bdc49f02211de616482f68eef17f427c84ea8eeb009c1f6841d00b23dd403a477382ee06fa3b6ceef1d7d04ae183812a8ed716843144769812a009c02b476581d603cc05b82f68ec30e5c1e4475d837e01d43adcf450d4d1d5618585628ea71a043344751883a01d23a1c0fd1cc218da39cc5d90c511cbe24681028e4b18942d4472382ea06fa38fc4df0c511c662ef85d906a10a4631c86d6851b10ac040428985221894146419380860a240c9807c8e2f007405d82f904151c3e34c85b68e133d9c77c470582ea00a4307431d9e0e01ca145c28b06391c0e02b8eb50ac51c062fe84f909e11bfe28d80228dfb046c2b14331893e0f6a194c3290b920cc2375c2191e420f2a374c04d1d491b960268880869f0a6c1a746e180ce3d2a333c0a10ccd1b5621e84548d9713945b446c5853a0ada202c2a70809034605680d080b7012402d40578092015a02ec04900b90166024805884270134109407780c601da0adc06502b5057e032815e8797013c1e5407380c601ca1e4c04f07910f3e02783ce82bb01940ae4217809a085a10dc04d0435086602682188207012c08140fd809603f207fc04b01fd04060258100880301a4200407580c601d2361c78f0f051b063c786e48d7b1e3c3ad46b98f361c8a35ac7870dd11ace3c386b28d031e1c34046b18f2e3cf2317c7970c5d1ab63cb87748d571e5c38c46a38e061b82350c7030d451a663aa87428d271d5439c46918eaa1c5a343c7550d4119fe3be87728cf71df43b246798efa1c9233bc77d0eb918e63ce86388ceb1e743b646738f3a1d82338c7010ef519b6380876a8ca31c043a9464d8e021cba325c7010e1119163a887688c871ddc37546418eee1aaa31ac7990c6918f63cc87048c771e6435845b78f0a16da31cc77f0b6d005632880148c6f192c00a46358c8a0052317c6410029183e04e831b80920c6a2e6c04d10f9158e05780fb809603ea29bc6111d1d14d60228e6e85f7177c17d42fd8bbe0bf2299c6110c7914c6308863a8a5f184431b43678c2a0d9a278c6110c6913ae30886388993184c26444cb8c26132a266c6130999131e30984c689cf176c29744cf8bb614da243c5db0a65101e2ed85348807177424342f98bbe0be217fc5df05fd0bde2ef82f686db18541b643698c2a0da21b2c61506c90ffe30984ce80a7014c7b241db8bbe076a1fec39d07a90fe60298acc870b014c567432580a62b7a18ec2890c510c6e7b4805682b30194056817502b10c4636e819b8efa1b2a0ccc19b0c4e0662186c30d02ee05d466d430d99f605e46a842c7853a0ad605182b484af136c12ac5890859094e026830f1ed5094627484e71d420e220c4cf0b026b1d4437f412b854e01341888ee681f31c0438f40938f2e1a4202ac0530c36173c2e186170c2a01540a781ad01f20ffc19682c701262b545a68fdd12c204ac1928beb04960c34472412b80aa024c09581a5171d04ae04980f917fa0ffc5e885cf0b8601540d6832d0c222d347ee8c1f130618544b087c100960a74753814f058e028c0958beb1d5e099478084eb036230f2095ce9f049639a2049c055034a01a402a814f0b9e170c0d683ff065a0b1c07c831b0126205c5c58c0917f2012c0958bcb064a08a42788be5175615d4133831d14b23c02095c14f102e012c03482c70c261854185829b12f225841fe8f0104ca092c7578be48127015407c83ff063601a40a785cf0b8606b419682c70c36185c75383fd07f604ac192822909e20a3c09a825301262e245be8b850612099c4724093809613c40a785cf0b8606b419682c704a2062404942538c2a2fdc5f083090709024e02580a301263a74184864317c504d603481ad07f214c2095c055029e173c2e181ad07fe0cb416380f91d4e0ff403486150256094c203813504ae06c420185630b9a095476a809284ab2e245c08b0d1faa02ac08c8fce812718540518e9d0126258433a824b0f0e2c5c34382548b9b015430c8617031210d22b1c61117fe))) (q (q (ReplayFast.packedGroup 6 0x13242df861312c52fd619c8af497d313545f44bed8d861dc25f4c45717cb06942854bd58b3216925e8c33912fd2ee631f8a18971318fc51c4b6f8b3e156a5b5cacf04c52d962f984ea8d3b0afc34e8180893b18fc49f43a1893a0e823adc0970eb50c7e09c831e8e2f02cc38b475d812e1d72003c0a1000d2b0e0268ac28a9b02842a6438985460e22129c2a704a52bbe2e98be493bf179c5ea4969889a2f423f2c029177101de01880768fc301345c4475181361d423edc45b15dd1dd604d87748e0b048438246e185461b8236ac0a50da91f3e05186c481a3048406847bf86ee277a34ac02f0d291eee2718b6a8f6f01940348b6f00ce023c5b247b385962fa21a2c0db06890d8e021820a810f021c1b1806300d2160c0338d110f761ecc7398d028f6715fc2c187b28f6b26ac2074721881e103401083a312d209821b1c57f010e1eec3df87db0f6e1054034806300ce0d8c68a87b5089a166c20f8d191a2e1034390839d0cea343c474862d0a7a1f942d787ce8f6b1eec3db841517da021c3dd85830f6e105403180671a2615fc3dd840d00420e741058d0f19fa0f7c3ec81ef0f690d8e3dd85830f6e105418dc25d004210320c3c3630991021e3dd8bf50b061edc20a8081008200ec0418173010e0004032806900ce1f846d38c991ac6061c6d9812106352fd63dd87b7082a160c0408bed803610323f1c1670992175473347db8f6e15fc3f183b10fb51f7e032806711d91efe3ef87bf17d92fce021808097db019403480670362369a3dfc7bb0b061f7c5f6806300d201940d88cf28f671efc3d94bed8f6e1f8620a8081003209723efc7bb0f6e160c20a806500c6019c206840f0042006c262825d010233b23dfc1ef0f9909c60f782708f6f15fc3db85810fbd1ede2c0858300c6019c3db81ef0fc209c436388e88f7b0b4419547bb8afe1efc2c087bd07621eea5f4c36f06c92f961b3836d06e239da5f1c5d30abd2f8608d856097bf3ad402c4bdb84ce0b1a5ebc4ff01e52f5622d849297a30f9c5c74bcf925a0cf44184bcb826e3cda5e1c1cf054e084a5e0c4d108d613225dfc52100452ee609280569717049c5c543b980720fac29583b896e713741bc8b72976b07541114bb180360f525d7c4e303452eae26f8402974f16fc2dc84a297470f7c6604ba189f217ea3aec02f0eb92e7e35b82148d5f06fc35784538c9a114a5cec5050c510d7e1af8e709733028c3414b958b8e17541994b93891a03f25c7c3ed07de38ca5c6c231080d2e2e04e8056970f02745c3469582f61a525c4c06703a618d234ac09700e91a0634086948ebb05ec3ae4753805e025c3a94b8782360c6a5c2c65900ad01de1368076963715fc58d4b81839e084a5bec73b0d460ba25bccc6b1ad20f9c6b54b7785423cd2367c63b0d9d2dce2c1862896e332ec20d8c6296a3146420346918bbe2d422c8c6910f25158615385908abb15842e2855c8ea705ec3a94b6d96da368c0bc8cf896db05ec0ba8cf095fb176c57e4a73861e0a9c5394b6b8b1201ec21b4b4b839e2d2a200c39b08012da65b48c6918ae05dc6334b6996d2316c0bc8c8096d305ec0ba8c588ea701d43a980d296cf160420649d38692274a5b1c57f09cd2d862c38628904b0e5c412429185220b8a3afc75f13c92d7e08e8c6496bb045463b4b5996b2049c08d81211a7d2d665ac8d4b023e34f25acc117024a35ea081c21b1d76040a4f3c37913cd2d5636c82e496a30ddc7254ae395c61bb2387c5ed0e1e3a1a5a6c0cb13c115c60e7870d0e2618ec754864503ea085c19c8570800f197c38883e70792001c02c4b4b85361ba20f3c5d10baa079a5a4c37106cd2d161b98e4a96830aac7d04b3f815e040a59ec04b10d92ce60ee825c966b0e942064b31838e2c92597c67f0aed1d2e33f874a965319d436b4b2787ea15da465c6d70d4618e43ca85270c191d163a28b270fe2032c4654b27818e033442f47459026222c064894c82ff12f43a2817e8bf7165c2d7c5fb09e116b62d685af1cf52c9626e850a868b0d1452c4b2388e2131c4e484a296431894311819f033a01040404b1b8a32139a58bcc9107c6375a4dfc5110a5a1d7e4df875e8efb1df402d4b159bea34b41348e00962303244f045378bf614da586c5f70d1d2c2e20d841719d12c262fa868e960f38246c8830b1bc92c162c5853096030fec6f945b78d2616da57ec57f0c5110ce271843295f714b433b86dc95f30af406382e495eb0af41724af18a2214b2189c5f106252bbe2f880f70192124473e848095db144412583fb0af92bae22e80cb1cf52ba61728ae38d461cea56fc24b06ba15e456dc67f0de52b6656d8ad91a9a05e467b4adb9b42351c0bd8cee95b305d40bb8cd68ca7194c1e44ad58bfa13aa569cf631d6a03ea567c1e303ca175a566c08106f201fa564c40d082613540794ac780d2110c3584ac3854e3c9a55fc0df05fd2aee020827901012ade696802f1ad92ad601f8060956318fc51f49a58a1e144c4d2481d903a0f22556cd971b3214fc6c1454d88760f9c45183ce874312641d084f10a9a0f5a554c4b908012a9602280ee95471554111445191421142550c0ab015e3322215c42b0b06020254fc6350cb51a0e0258682953b147c30185d6952f112429e83ca94e73c140804a5985920ddc17c4287850e02024f4c5030991) (ReplayFast.packedGroup 6 0x3ba6acc3f508590826070820905f935462e4868e9a9706a45904a8b81962a2a0b3c37302ce33ec4b54b518afe2d426a3c57f099d34fe04081a09a7b11747224d1f93e60ebc5014d19840e133a68acbcf13f5344e4058d059a063412687c5e90bce25da682c981066e2102681c339067a207a680c0d31d6206fa614c4590b6a30a42014cfd87aa157a67dc1b705ad33e61b9816106cd33de168838d06cd33c636c873e990338c41f18cc0987b160c4b141838306320461e840e98cf07bc6334cef8c0614842eb4c3d89be16042ee896309be16047eb8c3c98cf1b6c63382e699db14740fc840699d3283403889089903060c23584d302da132263bc6010bad319e060840298cb134c2358045080531562bf85a298630b441b6436985760a5a0c1c183186216041b48fd718a9316e22d8a9498b315fc62443698b020da25a2c6151689315626d8c3d8a16104c454801b038e01f23dec2210f79206e064881a9863060c2074bf991f6284c50a897503de159415e83390ebd060e0c18bf9186230f4625c3b113dd31162468cde987b16044ff4c318afe284a4a3c947129a0ec44a14bf997f20ed45fc81830afe3162611c6450e252fe60c185810afe28141d9858113d90c6e1d9894083070c6c26a8183171b05b41c784c914db171c2754187857a17bc31c418383060c6c26a818708ae29b42bd46bd8a2616345fc418783060c6c26a818707ea115c49888fb1426285c0f786bc965f0af417148f38352067a0c1c31b09aa060c22b850b11e629b4574c1c9096929b65f285a90992171c2e88b8d0d1d23ce0b680f290ff0b44301832e83070c6c26a8187030616fc45a887f110e07bc45c845707ea1af2390c0cb0fd116fe30a837302ce16fa35ec511086e168c2d4806b0b160ab42bb86c704e5060e4f581831e9a29b42dbc3b313f1060e0c3831b13d6033426a86bd14da144439085b703de115c28581bb0306120422c85b5086e1324173806b11e516de30a8353120e1ce425984a91caa1fe447e88e508b617ac2db8b4c8e43144406683f515d207bc57d85f9165e1b7433f87210aed2cbe62a82e895f70ecc4fd41838e761a840c14ae993a6241a536c0cd14da28dc4bd82bd096612a441d8a1f066e2a2e5748b4c94db274c51b46bd819a0fd431f8a390a2224240f787350b1615dc3b886db0d7a0ba4305852c94ab115c2854183830601ac21b49eb926e1f8e1d9892c8e43162c39a4361986224fa18dc1870e4231241b0831b115d19e62f984f08637061c18d8c4906c21f8c50b8c1f07ea284c47d89ff12ea07bc03882bd0cf21b74171833506721d3450c46798a2219e433f89eb083d1f8e624893106c3061c1b08c4b0e43135c39087e286c30d8461e8a0886c3061c18d8c45019a307c1fa836114aa0ed42888a0b12e623e42f982bd03de13c4173858b165e1b724f5c9eb0aed295618d8c1f030e31141b08a3711e30e3c5b24361819a17ec26883610a220ed4503897311f215945fa81ef15f50d86066897b1202281451982bd0bd22fd403885130dae1b7c31c868711e10c6e18d87e3184622bc6248c2312620d8452a43a3808602121b0c31b0fc6061c30a857b11f627fc50984d1081a01c40f787390042006c1d180850416132468283610c62340252acc23151629b41d88a5498a318242bd4c2398920c6c3f18c23189722b41da88b498830af419c82e28fc7135c1b987e2987b0ed451a4c23989213446258c3d18a23104066817318460ed462cc3af13e9308e50281ef1846061c30a8a0b0e721034010801b074603c410584c91ab60d843188d5898ab0cd43474c51830e23e41da890091e323c422c814f099123ce0a788f30dbd313e31f890898973114624cc210819311649b8bb9876a24ba2dfc4c90b7e18a23dec6030f790c6e0c3831a9463010c03f418786e20da45dc8187081a006c03f8a309887301445d4c318b1a24e24f5c58b13d52ff62f38a26830f2ff461881870af52ff65fe8c318bb230c25fecbfd0bb630c25fecc43030f0dc430a84d118622ff42df818698870da46208a0b076a28da620c63f187b28341da8a389877162c1be85309873090c61ac817052d30c62688962984711e40b784c8983f0e342ff84ea97ff0aec2d44bf78192202a54ec61505a22a725f4c39d08192ee626b816717ed12ee2cc85a286d312ec1b88bb909760dc422b83690a152ee62128a3086d306940d4836894630aec14949638c2a258a4b3c0d900451cde26f896689772fa425d8c23183d1cd622b85a28deb28c431f8a2e8c5b1bd41ae44bb983e12ec1b8861517fe136c39c857b9772286a25dc3710c2a09141fa8c3117fe136c39c86290bb63d3c2bd863f117628bc06684ba8af722f45188a39019a117439a88da8977117424087370e6219fc3a0857b0c5a12ea5ffc37117fd30c630a8bff09b61ce424ec49d12792ffe26d8bfe985f007c00d80ee98570ce44bd4c2981820b92613c4730045308e30a807b06f2138c31481610b82067c0d48b4898430e942734c1f84c600842094c1d835a0cb260dc78b0db21ccc17285b50901304e05984a2981f2df42404c0d8402133a39ac7350ee1302606680cb0fed301631f88bc9807033406587e697ff18541c78bfd89d62fee2dc86288b6f0af42db4bf98786151a5f4cbe909aa132426a86130b7e18a413b865c97ef)) (q (ReplayFast.packedGroup 6 0x3de47644f8d8bba184c26986289a0302ac6804f8b80760202488c41b04d624427c4c38105820d5a734c26d013239a27c3c4e108051de61a187788eff115c3bf4f858c42187c0ce4e8f8b8e3a3a7c1c26506a6096a375c543054e1baa7c0ca3f137a0e044be4f7d812a016a6a7c5b50925352666c8d4f02ee35220e0c1c10c821b4a7bdc027170d3de67cf82ae9eef01c44034b5f824606ec5ac8b5f16b93c5e78b80fa9eeb045408e8cd49ee7019c14c82671d393dc614c82b69edf3dbc6eb830f1c0d3dbe18583091bc5192e325866e9ed700f40774f6982223d9600b80608ae3150c2b883ca91b323641e5800d00261ba27a5cf4b090d2e7e025804d06291f863f08b9e9ebf15942a54f5989a213d4264412d825a3d5e059811096ab032c5aa4f5592e60ce44974d51819a2bd24e3c34d040a354417b8625138d3d4e1b782fc9ea308145a8451f8a3e0f4c2af4f4d8afe11d27a5c5d1166a13327a3c4ed0b25271e4e3868e9e87189c2854f418a8a14fc7084f3f80923e4274cc029015a05d404e815b1d32016279ec41707713cee220839b07913ce6056815a9e6b108c03f801b08150d9e1b983669e67116c2474f31822e04546464f2d857e18e2094c0a1014a04a254fca9f00b53ca603f82969e4b17742eb848305f93c8620785811fae22a278fc1151d811e76272879c8fa701ec3e94e9386ee3a4a104c377041130363088afc8b0f161c6064f1d8b0a101a03bc09900ed3bee2688c6a952b0dbc54a4a73809a29ca218c04b1df510be2188623085d21b61838bc2903b0a7443686c58c9e1b12003c3ed1df1000e08d800707ce39845de80110006207278dc45708193c6615d81fd04853bfe2688efe9e2b147c1ea4f13807a0182788c37503fa0bda717ce2f0a6d3c3e06686ec9e1b0dd43144f0789fa142a782c1a909d53a0622e80c909023a047464eff89ea142a77ec377040a101c2e982091d65395672a8ef78afe115c2d1c5a31636166277ac32d044e0cca778c603044233f2682c63f1d0925ae4b58d05177134662bf8d189ddb06bc1944ee98ba617141964e559caa13842bf8d47040e07e427385d10a36259c2014ee780c208fa74ccedd0cb5395672a8e989dcb154c2eb4ee1828605041204edf8c06157a76bc1a3033e02d45524ed583520662644c263052909be125826e98d713cc0794b5d96b232245ae8c6a9d9b11ac266818b08052ca659485789d971a8c763c7950c19395631f8e549bd727ec1d78a0a9b8b37ac6e2826d1a193b0e0d881b706cd37ee28d84e6953737ec691826d1b991d460198750952b0b2c17c45bf952a16fc54d4aeb857e2baa760c0ab01f91e76221879c9d7f00840d7805f80be015272aca0b13f60ebc50c4e0588ae020264fc10f065d0b5e64f83e31c09059626b847902ca0b5a62dce5518b62a1275ec61506e639c275dc6031d4e175a521c9c30496290a75cc1b502993ade20385d305ed3ace20385d30a36147417e8eb181ae008a756c2cd059e008a753c2d305aa008a752ce711d221692751c9c107022602750cf8b06550d861b0893a9d3f039417f4e9993fa28341d78a1a9d2b1814086443380f610ca749c0db05fd3a3e2ea832a9d0b210c522833d127d39ee4da838112e92676087899c9cef137439c40b7816e02e42eb47d389c61f4a583c381160d39c626e86289cdf11dc2064e2d92ea0ce44984d4b8c02156a689c9f112e203dc4184c5192fe20fc07b8a2297731824689833b12492a461228a9085af1034266416782ce058416b416782ce0dcc30a84dd0bba18a45a281611a950b5e1b982d695230fd42be4a03927a07bc483496b9a0a24f2482c5110aed232e1208ab5047516fe1fd8a6e82cf16fc30489050baa0b2c16881671e9e285c4b588ca82cf241416882cb0b8216fc5488b4502ce2ee4501845d1c5a0ed44b94a03876a280a548c90505a20b2c2df86090af624c45fc838f0a6d24166f285bf120a39bc26e8c510b02115c2168a91030539be2ef8b4518a318fc516c3b5141924166f28c510b7d232e49d8a2d120a25fc0f78bd1057a11742f488cb05c538b62888e2c9cb70af44df4da39c620bda5dbc45d08b628722dfc5bf176e17045a28cfb99f628626adc38f0eed2ede0e384b305960b6426e837302c2356a0b3c5d502cd25ae27a896a8b7f16fc2548de515f72bec2bd45bf9bca16fc5db857b19f70ed45054bb782c20dcc26e86150e72352c1b345bf9bca368c2df4a9186e6058467d45bf86e618545488581168a1a442df86f5093a241c51284e902c207bc73a8367036e2eda2dfc5810b7d2a465488a678766299a2dfc4dd09ee16fa47fc4e511fd37960b08de49b470dcc26e8da29cab117422f8a80971b13d45c6474b8e963912727c6010bae2efe28f8bbe9c5b17a47164e4b8a42087c2af4e3589ca14c2718c1f70406008a4d7c9af089d38be0db85fa8ccb1aac33245ab8b5614b2299c7470ede12f46d084e50b1614ca716c2bd067218e4465878905c614ac3064291857a0ce41484de586e60e3c1b347bf86961efa5a2c581168936ce1fa88da95170af419b8a8a9b4718546d14cf185ca33c42484da781960b926d1c5810e7136862888578937f07bc4df4d9980320074077447b804211ea6c8c56713c919460f78b2e802b194400a4d7b869a1d326b1c78707b9356e0ce819f0082) (ReplayFast.packedGroup 6 0xa7437d8c57013e047c0ab46fb853a0ab419a814703562ad40308cdf0036204437d83870c660f5c67185550475204678183f705632cfc0808cc9023a204210dc1a919ae069c15381a5198e3324187821b0d1604d43278ea9170233340eb823319a60e0c1a9825b04ca0ac210dcb3f020712245d88e5c8017012c187800b1e4e3d847b6800f0435002e004800b02052f2621e8e50976733541138ccc97530a7435849e387d20f2c4f18ef89723019c1518f26971f0f946704b83826e331a5bac54319c12db60158b5c96bf06dc6224571801e084a261c39707be10ec26183c9034e331c0d58c44898714ac01c83970e1a18f41dc84150e2a198c389864507be2d7462b857119a6130c2b74b5d8142016a261cf230876013c05384c303523c9c14e8cd68ae30e5c1ef843b0466333418d8039046e33542b88b59845a333a22ac0a708a9130e0328cc900d2336c0338cd115ca150c6678ee3081e2ce42618c3c8567099c1594b478a7a0c6c1f08a97184615ba408c1a519951df629f88110002002c3be4b2192de1b9a562c58116412ae6419892f067a282a07fc583057603fa559c97b070226ea477c8e511de0e044844a9f976a090a4cacea3148925562878f5e8fc30dc43f04949943222ec066893c90cf1ea4433416389ae058a448c4fd09d5223e271842c909f213c6b9841b19b9213e20e841719b5206e08d81009027127c08b8b4290230aa43a747f38fe614fc2a18c368fe72f7429e8bcc820b041405f40cf819e0f941f88ad08fcb00441e447e186d606bc1b247ab8fe62334065888c8f53302440d88908e0b0aec12d46c996b22d745af8c69023231d2148c5e905210b9e73c82e68c1f117406484808c17137408645cd84d609a46ab45738b1239322a6c34d1611150601385731efa19b433145279b6a046c6c2447f87d22e3a188cb9d0b5109be188826e82a3054444143ad9ba2150c6f8436387f6349a197cb6d1a910cb62e48be2863714ac66642e19eb61b9a16fc58509cd0a0e0d78e66821b184431440ff86ea07f414740c5818a043406084ab1f363e1430f81b10a15033e56e832d188d031608680c50232048c59981b50c3e142a062c1c5019e031414180ff0052177c408810d0c3e2e5c5c586591dde3c7c4478b5681ff176c2ef80ff10250a0e2ed85df019e204c40880c5021a0cd42ec896b01fe187c2dc85c115ba08b4447832e819f031417080cf05be0a0c5dd42df84662b74141c31b01ff15ac30540cf818a0ce408680cf00522e5c3828b8b16ea19647778fa7035a2d5a067c0c50bb617642ee85df019e1d142b58d14819f0144062833905c204340608f85019e08940d680fe819f188408680c10c3e068c0b9802900a2031419c83350bb6177c11f828306c6075c1f7805d0cb23b64067860f16fd033e2e6860f1705031608680c10c3e176c31085d90bba177c2a6881910ca21d43d587a905c20b7c3f280cf018a068c0e289491e6e11fc04e884f17660a0c1b181cd00ae19641d6862e88ff0ab431080c10c3e177c2ec88190fca068c03585dd10ca031406785db10ea2af4141880706c607340ea81d704e62b045628add0d920a8423f83ad0a4e1f842a086c2909f15342ec83ed109d25262ec87a90f56176c43a85dd10ca177c5c88b7b04660a0c55c8363172e02840e683f1075a2a7a2a6c10d0232048c599854d0c3e17642ef8955111f126c28547e58bb2223c06580cd0fe915362ec85dd0a9a2102086c10d03890c6e2ed883b0bb6177c19e8936838b18742d4410d863617642ee810d038a15360658a18838b0c6c17085d90bbe0714180854d026625aa2a6c1a9168e089459b830917510716086831b05c20cd42dc85c10a9a04cc0a380ff044a0cbc0e240ff957a2ecc59b80a10fca02ac75a80fe838b17642ee8995019a071444e454d8bb2177443280cd038e1fd2196c3e718650436196831b05c20cf419c854d046608b40868bba8a9b0c6c19c833d065a15346238add01421f9432c86631dde19347d38b570936127c6268c33087a3b422a6c31b06720cf419682e10bb604341128abd176600a405087e507e219647778fa7166e04cc24f884d175a15942a6410d866a1704086860b1d2a25c2305c5df179d04362ed85b90b8215ac4bd810d10750c6e559860b0635251e0d581a709450c6e623831b022604cc0a38b5715ba02843f28bc90cb10c6e623832d0c3e176c30e85df1f3a2b7479b8b03086e251c20e831b12913e762ef812501421f94406865907ce3bbc619849f1f392ace2ec85df065a2acc09284ab10312ace19684ab066a16e42e085d90bbe20644b58119034e0cbc1168ab297933bbc760432d8bbe24cc2ec85dd065a2a047cf80cb039621aa196c33d106e0cd45e481a906593ea631f8a26865b16e42e0813306592f2619c8976968f3ea45e4830b168d3ea6184830716753e9e05580fe9f4b16cc17147f78c7e1fda7d1c29b04293e864f1805c800f02840034f9f8bb2177c7cf4e2d9c5a28624a3c5db0bba177c4a34f9f92aa17642ee8a81019a234a7cecec116ad223e2ec85dd0bbe254443280c7119d216e46780cb111d1fbe40887ef019a216a7cdc5dd0bbe283c49980cd11613e6630183329f2f0afc125835c8f1f17741bc878e9f2712641fe4f918362131a7c7c9031476092c4de4c7b8092012c0278c7a9ef3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x334207ec2b91dde04d40d981af0646331c5508cd902a603f467183dd1545003615c8eef001a1b447b3815118ae08a466681dd03aa33620eec32319ae07840ee8cde83c306d40d88cc715421f420eec04f088e20743d281e11705075615c86ad026a075429c855519c6054c66381b3036a335c66f863308960a7c2ca41d5844600841eb400d866a0ab409a81dd001a336412181d515463d74671400d83ba315c0a88f6700920ae477781350646335c14e82b5176a338429c82a519be111c793800d13c50ad619a82ad0485077615c8eef026a086c1148ccb199a3d7467182b519a207747218cd90646335c163826504b90c8e0d981af036e331c5508b9319bd0ae609a86590d9a054462b821b045a08a46658cd3199a0ae471f8cd1056b0a6413382b4857308b4669821b1996028c10f82b91ee209941e0415199c2224c6698225199a00ac0f64135826a315c0a8822519a63384191865911250c8e09a815119c20a9466f8c57044a334c04f804906021bdc7778157037a335c665829d015e0e1c663810f021220dc3d284ed1751054609a8c57060233340158ce103da1964777815702a107b61f7805c82a3335c09a8ccd02a2334c67082a519be08ac66a8c57005608841808ae715ca3b4c77781bd199602740578b8b198e197c1918327021e19046b1869d19b23374223864903d7167c67141bd834e069466385631991054609a8c5700560c0404f80570cb21bdc777815702a2335a0abc1a9036606bc6658157198d054604f829d1ef20e0c132826703d904d61108301043608bc116822902a2332c66a8ccd198e04d434585630202332424481af07b6335c0f08cd8826b054c6718cd3199a088418081350c9e07ac66b81bd11322f6c0f6ccd106a639220f5c3910b310546114822f131e0884180821b199608b466980a3199a2b9c57281b3035a0c8c193810f0212335c66481990f46202c41b87e71ac61e9441e829d19b20f1c1e28f01110207ac0f6815086830fc4050843d1e7d0a960da81b70356331c0578cca831306241528ce08613136420142a5854a333c154853f0612331c08d8ccb035606a466f8cd70c660c3c10c86bf0ce21652184c2a9034e332c04e83ef0ef90a96024805102a60a9466381ad034e33246658065013a049c3588cd50d9a1b4a0c4c4490896111466c8cdf1f26336a0a9c309035206bc0db8ccb1992337c0c480650236054c62b430999ae0aac1e6821b045a08bc6658cd319aa3dd40518309056e1b443668f030dee158c1c38cc90c660d021e6cc570ade019466481a51996046c1e6456f98ae335c155856f023e046c66a8ccb0456089c0d58cd319c2333466f809f0056112c1f78f3e8adf315c66b82ab079a332c0d281ab1992337c225864500563334112856f013e334a322c1ab19be18cc22581a515423324155804b1d36027c669822b19aa0c243e8868b026a0e245a08cd106a6077438243cd815e33820c4c1af036e332466f80650312054e225822d19a60a7c0518153167906260db8cdf089606bc6648c57013a1b3c07ac2a519c102be07a8cd70d8a02bc6718c57013a1914666802b0e06015c664865903623bbc66f881b091212341e68cd882af1bf466440f598ae027466b8cd3053a03d4180815681eb315c66b829d013a03d46668f7904ca099c59c8cd0815f315c04e8cd7054a02bc66481b119be18cc3758cd303121f3c18086d101ea3d9c7648ccc8dd7315c04e80af199206c41528cd70dd61b1618486c48dd7335c66f863303111b161158cd4831302740c483868c8b03d41808c57013a335c1128cd30d8a3c2a057c0af19ae0a9462b8645199a00ac38180570612198466a864f0da708ac15b8cd28c8b315c07a830115a503d60dd80f519ae089c66a814d0612207a2b7c0af00ca10c452e830900562eca152cc5701120a94155829f19a2335c66981dd035206cc0d78ccb198e332408d8225199a00ac02b87030cc20c0432282230a720c6c1f7856e8d9f01940168a5c8d6b0124154853f0dd21ac40028b8487bb0f742aa86b487bb122401083dd0d6b2d7c66c464987d214f41558a97001a192234ec0a1024e070a261c397168d085e5ba81cf0436332c08e82170d7639845af810083c30c2410d8ccb023a078466781cf054e084c12986bb19923984080848d068306c466f41e18612086c665837d01ea0cd41168cd3037a0d040f08ee911ca099c1e0c25d19a106f6051829d061207a408e826505120b1c12286d10d9a1b4c78186b50dee19042b1833f07061a740de434199c20c2408e84c3078225ec4b8856b0f9e0d0432186d28783028c184822107823344724835311323f0436987ce8783013c1338f7311ee0f0448144c383d2121a158c309198d086e0818229199a086c66c8ce10986142466e421b834e331c08181a919ae08bc1168cd519a60c2437d410399c2333c0a381ab19be0ac466c821b1cba2ad4668801b004a333418d81d307ae0f5429c849f16ee331c35b863b03e6099c669823719aa0c2c08142b18562069c66342b1999e33842a183e1072e06ac66f844707961c4c75487111cc21b3c18782b08d9f085c007872e8567074c1508ccd063600e413382b30d9e07ca081c103056306a466b41038dd6336408182b08dd73384223839707c21bac5ac42b184663334158868b045a3aa45e18cce8df7) (ReplayFast.packedGroup 6 0x6000800519ba0fac6704001800a3374000843919b610f466f80031f263362000c00519ba022c00780f51996000462b800b19ae06cc663808d035e2a840068ccf0012052c66a830b1e2d00260008c57000633640028cdd0116003c004800d199e2ad40308ccd0036073c1ea86e919c202a4048408d8012001466e808b001a333c0898f75156a08dc6668b4b19a5002e0028cdd0116003c0008c57001203d4665800319b20034667804d054e164c320800b198e070c089849f07aa006c030400b801a333c0028cdd0116002415385588013001466e808b000633640068ccf00d201940468cdb19920e740d681af198e335c1fb800a800303d4665800519ba022c0068ccf015e01940008009199206b40d78cc719ae046c5ef87c2815f03d4665800519ba022c007800d199e02bc3a78cdf054e335c0a88ef901f7198c32686d481eb001466e808b001e00346678103034a06a462b8cc919ae0194153874e811702840528134801f14e4007808b18ad02a60018cd9073a003466782a719ae06bc0db8ac88123001466e800d199e013466d884f0732113c39587270e0e1ac479e82a1053633346688cd303ae09d412e408b800633640028cdd001a333c1eb83db1392006c1cf848919b610bc0308069082e044c0858cc714e6335c0d781b719920ffc66f84b91495003e29c800319b2022c4e48cdb00d2003a045c00d199e0a9c1088cd702a203d40ab400f805a3cfa001c00519ba000c66381a7199602940d68cc900ca0034667804d0366335c15381b519be003c62b83e71791003e0068ccf009a001466e8003198e069c66580a5087606b466480650366335c1538f271eda3c8c09b800f06023da4244802587be1d82001c00519ba10ec0068ccf009a009466580a50006123466f81b70362335c6648aa1054e0c3c0328f2708623db4089811b18ae003e0068ccf156a003a001c00519ba009466580a508760034667804d0116335c0d78cc900ca02440018f271e462e3c1e74003801a333c14d8cd30116335c0028cdd004a332c21d80a50006315c0068ccf046608dc6668cd50616085a048c00d16ea333a045c00519ba0094665843b014a003466782a716ea002a012c00519ba10ec0068ccf020606940d581a918ae332466f8cd7014212342024005804a022c669800518ae0034667823704663354666886d039e335c0d98cc70616084c15481ea804b022c669800518ae086c665800d199e2b9c57286bb1cc2190c7e08025198e08dc66a8f7501fa1d541858cdf199203ec08081af015212242468cd706523364153838307b60f541c3833f06a600841cf863305ba0b6c2a88ce2804b003466781b319ae0a9c0d68cc9000a315c0458cd3046633340e786bb1f821adc31d8ce1046e04dc66a8061060e04ac18d8019004a0e0c6688f8303e5022e0028c570436332c051800d199e0a6c670804d02a6333404581cf02da018418d8d4700361f640c486d10d9a3db43588215012214e41eb8cd88313332c051800d199e0a6c15b416d801a001462b8153055a052c11d41538436332c051800d199e0a6c11a8ab519aa044c15b86d11e063db409b8cc7061615c407d40fd836e078466b408b99c20c6c0068ccf199a073c156823b000a315c10d8ccb01460a6c67082b300720f846688cd90296018400c801b07ae14e410a86b70d7e3db431d866d0da207cc0fa856d0f9e099416e860919ae096c1c58350801f2f0c666400599c20034667800f013a332c0d381a50352331c6648cd7061e022c0de82531cc2001432f81ec8117003c04f8cd3031207aa007c08b001a333c0078cd90a860fa446c82a719ae054419180f59d6a3be2007c00d199e022c5738ae501ea336c03480fd02a2335c5618f6d001e331c0d3849f19960f54093801f063e3352007c2a7061e1b941098539001e191c1ed4151835206cc665811b198d03f607a8cdb00d2003466780af19be022c35a8ce31ec60034667804d0cb22b1c14d859f19a503d61ce800d199e02bc5738ae513920ff47328539005a0fbc02d86591db22ddc6688e6b159211c40b68b6a8117022c0578cdf088e110c66c8cdb073a3c6a057c00d199e06d40db81ab198e02bc66b4091812200346678543088e086466f81b5036e331c1878cd6815f2f84665400d801a02bc665821b034e06940d581a918ae331c6648cdf19ae062408f806519c63354115822719c2334c666809f053a00ac1f78f3f088e110c66c8cdb0aaa2722057c00d01ea315c1178f75198e3384114811300c2006c0578ce309860f4466c40af81ea315c006822f1eea331c0d68cc900ca06d466f822d0366335c66980a3015e33640278447103903d6006811b0312049c04e8cc719c633540d981ad036a089c1158cd71992337c6708ccd19a60a74032802b015e33641f484471e7d02be2aa8330801b0ae4777800d19a608b41158ce118ae03f466a82a50092054466b8cdf0cbe3d9c320815319960274057869d198e33740d68cc900ca167c67180f508963c9a0a9c1a7056206f2006c00d0146027c09acccb0436315a006c00d19aa08bc1138c57199a0544330864f01fa335c09a8cc7034e332c5ed82c719a2099459c4135801a335411780fd19ae0a7462b81510cc2193c67082a519be04d41138ccd05723bbc0a980af19c6332c0d28aa1055e2e4c1338cd91c86)) (q (ReplayFast.packedGroup 6 0x27cc22e892d115605540668e830e621cec3a086a1097a23fc746409188ae160403d88a901211b0e160851104962b7c1ae858b0de21c0436185f113e10a562c4807b0529227e4f6889f13e922be0db84f088f7007423d40d581aa368a44fc3b513dd226625a866d8bfa19b2449c5811cad1b8627a89fc80e700c413581d100e6267c370488181c23ac2436cc7f024e35fa433c11f023a32321dbc397076d1c462c0871090b71364086482981ee0af4678481f89a626aa40ec19d159a066240dc0e506ee3e1c40cc5d505f120567b78d8e9023160c08047e786de07523ecc7d919860f8c71947d992d20f7c65c47d1836a06cc5b247cf8b8a121a2bace2b1c4e15d46fb47c387221dda3d5c2bf0db219f43c081e90a1a121a2d7c1b70b5e0e4a372cbaf09c61b9212bc81704ae04c23d4cd2d02f636f23d1c1371ed1099e1338cfe8f1b018c0348cf28f0f237c46b84e911a519262f386488efb019c03180691a211dce72084028ebf1c3431e83ba8df3160c2d2438987120d5437c8edd02b911e622f8a1088ef11e423b4755839613740b6447788ee008a3a7cb0b19ce10746cd472f8e5e328408c8c6c8e5f045c08f8d668e4f35046c2812518f11c7e03286b08e2f293453483b314e91c4e744860c8e23177438f4183830616120b5c16b18d51c1670f8f411bbd17362e680008e0700a404e812100ad1bee1f186fa8dfb0dd40fe82fe8df71d840168fa08def0d0c52c40fd8baa11b42378e3101f91bae0a887b485ab0de445d410785aa041a1acc3590d1d1b9e31386e58c4a10da369cecb0dd901de03b8f091e5d1b4645580c710611b3640b82888d771ea443388d1018e254a356c4a501d903c600f801b01e1054e25581528c63227c45e838111290d6619a82e195c63a0a0a9c4a509521ab41bc837506e20994318815311661ad4457889f110e2bac3f34153894a12a40a9849d126a24c4495880b09f211740aa860f1d021cc40dd8741070e24ec26083fb125d054e25284a905c2054c508857b106a26d42fe84f909d60cf4063815506fa2c820a9c4a9019a0d644f989b910721bd40a9833d09f217ec3768a2b0d4615a47634359819a1294254845d1d061cc439d86930e823d6c351879306b2270c4d8882909f20cf42fd85ad0c1a15a435d4359857e05543768359097a3a141be84e515a90b8625284a9145e28643678a451ca63a0c2fe84f909d60554398837d05c118c61bc837504ca18ac366857b093a1bd431f80cd08ba394c74181550e621d047ad84bd0c621b9a366c62b18851ab61bc837506e212a435684ab18861b442528efb029e13cc356857b093a033436689c313fa1bb41d786df141a1a1c1c381bb02f91b36356857b035a189c31f89fb0d9a18141d98b23163628da368c4ab066a3bec0d684f30c4e25ac3028b2304423bb2367c6cf10b6032406389508d9b03b41c983511d46359c36686cf90ca1fd406688188d9b06b40d2869c8d8b1bbc1ae46bf9aa63cc46bf46bb937a285478788b68d6b221c3f3833d11751ab631384fe8d3b359c6da81151b091a2e7aa8a0a85470a9c1518dd08ce32cd426344ff89fe256c5eb466d81e62c8a330cefb09e62f92079c49b035a03ca32acab31471192e2e485c10c95193e2e4864b8b9e17545b541718566133205ec0bd02e1123e22f84e9091d19262f485e31335191e22f86548c8b17944aa41678a4a059a200c4410801190e1f88b6c886716f421940258876009231dc5810efd18ce0138f7c8a3f180428f459582ea3ce22c2c4d312c915e61bb8eb28ae3160c644456f985628da2b6c0170e2d158e26b8ecc8ab3340c5dc452785a633ba276c39f0805076602281d88987025c3b94469827e3c4a224c37306f2096a222ce6d073a3bec1ea431d81320c72219c5c50ba6172c6b1443181c603645df44058b061e3a1ffc5851bf62d8c2e8851d1f0e1cdc4b343f785820c4a1eec4db02190e362ff8cf705a20e3460e43cf83962c921e6c58912c50f1673e8492878307241c343a58bba27721c3c4db14a90e0e28785670a8d070605181c082fb03340be43698a4e328219fca1b019a22f2198c5ff07220caa193c29705120dc413143239b5e360408d8c9086370fec3a58576860f00cc1db864b00e90b6e0f787590db20b1e7d2852c838307043e742b982423a6215bc0c7019622ba15ac5650ebd0ace7c88170856301ac1348dc4855f1e1c1ea42a580320074075429f81c2035c5df427585e62a92129c7ab04a60324066881484a72184063894e84370e044fe421988862aa205cc0b9184d085e2bc8adb06ad084e020807e84231e3430641ff89ee058a0f9c02104b507b60a08f1283d7160c56241e186963a4a0eec3a5082107562c08e46837b160c0ff836883130384006415788d211b4778415382ae054c2f38701143905b61bc819c82a7054c0abc6090de9054e2cb85e51455054600f801b01d1022e0458d211a0e099c68b4135826a350c6c5812518f904d609a8c71023e35aa09ac119022e329a095c5db16c1040e031829904d23a72080c5df1e1903f61bb88f481eb092c7c440af829e23b2054c0e718ca0032048c5890865023640f8843070220a2045c08b1bda09ac6e5408b84da09a46e3400f835e3b52006c2cb1ea5002e01683ed16b90026209840d09aa1322002c26316920972001c54f1dc9) (ReplayFast.packedGroup 6 0x25f419c8957116e28ec6a886dd075e19fc5b18a070a1a1e4a170c3af0e2d0a464de892d097a18ac30489bd12a627bc304862b0586395456184dd098225c44fb89f91362144c17080cb106212ac4f8845b154e0a42170c2e113e619c45b144bd937a27bc4de8ac505860dec4d883ab1156303425e84d113e52b163158970937b26f42b484c1127126f64de8569154615a426086090f92395456183af140d2b0e22b84fd16611f262b584c10f912ace6068e54937b130455485690ad62a8c31f8a3306f622dc51f89bd0bb615fc1ee8c0d097a134468f4aa98ad218ac4be4aa783d2351a551c4c11429078610281e0811f204407f808f00a92a8654b8351064e087c11d447f88fe0f841f58cb4952f0d4453acf37048505be2cf870a82d305bc094410582d20412480c901146a03d44dd4a73920228d412589ba94d30cec41d412989b211ac09484cc8f670dbc3d98a5f835e39d2260cb1b09810cfe19f849c8f7f0af417344c19c5e13021c6c5df0f7e0ddc06d81e10b9e0e32327c5df03fa237c1a580ff0c9e0bda52cc339126d295661589368c57266c31546718ba213d4338412b86f204aa508cc35047927f62f385e5144102de05b80ea93c714342734207840a1de20fcc20703f2008a4eec13d0a1527465be8b4c93730ddc738499f99d23012316c017099e37ec2ed84e70ba2172c2e2862c8c5718ac58d899e9357288c49989b71f2e23f2149ca310525267e31f8a3f0ad227f2315c99b0c55148e29180b692b70fec51547938cae16043c9877e92af15ac3e449558576160c1bc8ea4924f0f6c0418d24911f18544a7462b8c562e22401c7f110a601c44014855876a2152406c6150fcd18ae2b2862b15611f26519856913e91f1e2cc86568f2b079c3b947938b162c9a3a5c4d10c511b8637086eb8c7e1baa39ac6090969086e370821a8dd7297c2b48aa68dc315942b586c38c7e298a35cc1f3081505c623584d302e202d426646919b16046c653465d8aba3c542ad46578b021cd2316c1d9080518ae31584c18c7e1302315c3910a6d14ce110860305920d0c75044c193fa15ac51c42e788b6033417340b9817231da0c1c183124d124608a8d00887f0b0c4fd441f8b0219721d5c63f13f90e360e5887d16e607545f942c59d72142a161c63f012227f215ac5810d21092626d888e843718fc52f41f192e2086c4d841298dd61032054c2c1049604a2048c091095e02a20c1c33b067220320bfc15508be0ad2094c3fb08be055431684c0815302a404884b1106103f627a81828153024425284d901fa044c2ee89f5015234540948c3d13f627c447b892d0bce07bc06382e90d461e543a5412993f602a40898d1513ea024425280fd13e226c449685e7018e14cc36940a993ea024426c80fd0c2220440bf89fb02260e3425284d90c2220440b987e711ee044c31589ed00e204a423586e11eb202a42fd8c1f035a02144fb8d130aca33aa094c8f712b627e44f989ed13e21f1c3e4811312e2344c4aa845f07f614442f385650c1a1e2c3c987590d721dbc3c0865715e2107c2be890505860b140f883ab025210fc124888282ff05fc4fd435b9eb2084627a895682ff27d407e8091094a177431588f704220cec4b885ff13e226c42f3817f08d61b844ab8f5882ff27e412585ff0c2227cc0aa845f056a0d6c4f6873f08ae0754373806b11b21394248811d02fd084604884a513ea23dc31589f11362179c36186e113f217ec2c28511049627dc1fa8565042215f2361c091094a03f44fa89f10bce26c447b89f302aa117c36189f912e2092c2ff835b0f161d2e30685338aca25521adc6ef0a660df41ad42b58e962bb207ec99f01fa22ac04884a50bba27d43088b731356253c4d889f1125a23dc32881ef0dae1b8c1fb89fb06fa14dc15a40fd9156024407280fd1f0d26ae19d89fa8d8723dc160862b13f21444361824b15be117c1ae858b13e61bc437086c10a620df41fb42b5857e0ad44fb499f92e2266e27e88d8924f249c19e8820871b0cd44188bcf06760dbc1c6897091b7092c46d495392a627ea414c5f1066e20a24b4c74f12d2047c4b3c967082e1074693496996e2105c20e8c6092cf34a420d8e14912306bc44849659e92068237bc0e50ded254e4b8833912590a561bc829491e3003c27541578ba2055a390c8ff0e411f6e15282fc812327bc4a984a912a612cc4f889f512a6176404886111062253c45588f109ca1f6c4e9897092a7024430889f513f6254c45588d30fce24b40668d5b13e2278439d86a317ea25c44adc4fd183d1f9e2ef87e692a7254c46949559c5e27da4a9c3730c2207542e08de4929f2dcc0b348ff819a032440648f5876a211246fc2cb06963c42447c589020113560d984a281230244268809109aa17cc27a84eb035e223c336c4f50cda3d6245fc3b5117d19b673784ca89ab024444f84d509ea17ec1c3866d15d123662ff839109d5234e1da89ec88e311c40ff48d1835e3d6245ec24b042d223e5b286c783520e1a25ec0cd06720b82048c9ef1362227c04888bd13ea1b1c26d845709791b1e22b8581125a27e447b824b1cae223c03583f504e21b1c46d48bd93e618442ef81d50b021a4426d845711560554373806b117a20c4459c4fd116522f630780c913a122ce0e4850a8123227c26d8457136218444088091097b))) (q (q (ReplayFast.packedGroup 6 0x3dc249849508c6117c00a84ee830f02140b4860d09b21e2c36c84bd0a2208ec2478187127222dc19f883c830f1e4433d8789030e0d8449644bd946612f449b423b810a05a430684d90f161b643048511047610fc26089390ca2240a260c7910cf61e240c3893306c30f0c1b08546847702143ac8af103d214443b7823b080a184435b44bd8a26061a247c83712660cfc45843c78a26163c1e3854686c3162c39e86e310160d8407b836b092a0df471a446d890e346428e82231dcd061e3c586d90f1230a40c343ff9de63bfa086ca07101a18ec7c78db2811f160c1ba85dd09b230f40868393011d035616580d485b30ffc25e410585b2041222ec5eb091d0d6e2e4835a867f0cdc57c42e588ae224a158c51b16c50a7e032878c832311b45d5413d827a064424280ec84f7186c30c803b007a25920b2c29b1cd1040e04c810282530ab415840c3898228f201ac0351c5e04a201ac165017215640428d0f0c1a1e2c06186d90c120d4460b821b165e07a45a880b90ab20214687860d0f161b64304821b057a0b9459787890c7e17740b2853904f600d44a782db08e62422061c0b90c120d442ac8085182e101201ac7cd1076287c01a86e3057a2e7c061423b852a2a443e94165817218241a88559010a05940768d6d1c5e079e31f833e82cb2c6c13d80b903ce1564042823b1a1e18343c586d9053e0ba417282bd02c90a7e368829f1c5e2e2214fc76f0a220b6c1d8879311f108ee05c823a84f718247178f4e83cf09942ee80b90c120d442ac80850b060aec2d485a5182e38045ce85090a022a8413d8dbd1c3a2ad44658df5014632a42aa8067053201247bf8e108313021449d897f0bd2035e15e8e8b0c1902e622e80b906ea193a05cc45d017214cc30a8248817311740fe8533001a177c16586390312035c14f80b90d861cd205cc6150172079c727463988ba0aec22e81fd0a6618e400646c388ba0aec299845d03fa0034072863986ea160c10982968b5f388c1f18cae82e310340b8435b8baa0d6a29bc3b307622142299c45d06ea07f42c182bb0d863cdc14b445d9ea214cc22e834b075a117423984b10586182431f8a3909f70ecc2bd446f8baa11bc2368e3105f511ce2cb85af0a6d117622e86150fce38bc31c882088bb18e42398e2f1042195c2c586490c1218fc2bd8b891e9e04a4513845d1386116c2888da105822fb2239c601174220842c084fb070e069c0d2877f1df62b24735847309452086304863f0af628b45c446b78c7e0eac5c483b1141918e62528e2f0c92021430482c30c7e2e247a781291086144419d860d0f161dbc1d887931419145e1bb8e9e88f30884750446187020fda1b5c0f71a9e0c4a18ac479141d0a9e122836a842b287c4f08a128187030c37180f706260c540e782a7042a1adc31a851708c218e206ac34b06de035454a47db9c82079e12c81e68f930a24111801915991be615d86f88f07160c5ff4717836a06cc27541bd86f201e40de46eb8576160c1ba80ff1c7e07f450846c39dd608f2120ca9f048119c61658de482d317940b4462d97a224ea260c97d067224e222eca431211087e260820303ee11720f3c21f03cd13061bb878305fe0384756445d86ee220475682f8875b0b2c1b7836383b6297c165836f03b639cc1b24293859a1f6a148c01b00f908ee304821b9c5e12720b2c8e503de25ea094c63f130502160b284c1010a086c3158129040a121c28685c5075625c447b89f909fa13c4275858b06fa0e3c4d882c1117904a60b28128843718ac0c1c3750b0603fc0fe82bb1c7e0a5c11e823b06963cda0b4c5e70bd226620b2c0851e9a1f2207ec33b107902160428165125902160b2808505260594304862b010a0a4407e89530bba15fc75e8dfb098212c4252835107b223dc4fc89f7136233b4125826104460eb2094c4c10122086a042c0850b0e03f60b282c2810b05944fc816501fa021447b40fd82ca22aa042c0fd08ba04a4148816509b2060c2bf862d010a0ce46fd862b0c1201c4258816908220d441b189f282d315fc26c862d19da37ec258802302d20dec7c6418382ca27b2094c16508ba0a4407e857f1bf618ac304898d11ce225c4c28d1919da01c404280230962060c41080c7000202d4094898908220fec1a88d2688bb12f407ec0fd0aca059438b40fd82ca1304462890b0ce22934038862b14c211744c5863f01fa298a338c4c102ca12f422ec0910d85059626081650ad224e20b2c56b05221774260860908ba13840b2858306f22acc08686ea82cb0a4422e84e10bba18ac30484b10f9215fc6fd862d07fe3af42ac83510afe15a42608ced04c2008c0b284111476281c7c78b011455117622e84c10f922aa42b48a3b098222dc25e84c11562281c07e8071120503f614884d90afe1774086862d1bf612c419c84bd010a1304315860906f60d4407e840d12b6349a25ec57f08ae107c72b895d1a8d0a4e1bc860909ba2acc1614291897a0a442c382c2851f0a4c14744bd85221176260858712ad0a4625e892d097a0a4430a84c108ba0dcc26e816715fa19c222ec4bd13de130414884bd13ee2b1419c88ab13f20eac6a885130dae061c22e89f309a22e3238bc4c10ce3024437544bd8ad2130449c85690ad60a4430a84c1097a13741b98afd146512f625e8569154512f62b484c10c56) (ReplayFast.packedGroup 6 0xd742f4860d0f161b640b4876f0afe07841068361075e16cc15e8793125d08364988aa7056d07864f7892d057a0d820b4c169141d05ae2bf82b10efe104c0e484f7070d05a60f08932821b083410a810d017228cc289835d1426287c19a80d70bd200540428b890c220b0c1e1831502d61cfc3b1816882d71bbc1d4880d02d50c562ef83750b061bf40fe82bb03aa037c794420d87fe17a410a835d021a0f0400a80850c12283c2bd83c701721cfc3b182c3142a0f0c1c186450b1608341858493092a116418a84e51eb2134426381ad07fa2ab21e0c58307fe0dd42ef86090af60f7416182a7876227fa086c35d042a035c2f48085078222d4509860d0f161bbc3a3876f171204340b5880d08d9043630885df06ea04340ea8a29140a38bc1fd8d3d1466053c0aa8513137615f416582a6878f1d643b78af103d20d2c0ed83a9078e36cc31d43a988da0ea218acbb706290856304835d042a0ce452c87e31c5908561ae80d7078224dc45a8a1308ea033436f869304290f061ae80150c120b0c1d983a90af613f41e04475926e22d46a88a1286bb12c400a42b78db22cba0f0cd511161035e00a838d01ae0ce400a81cb0c1224b40f082b714b20c162398e54856f18241d984b11c59078619c892d0c123d541d88a5909620ebc1ae40d7802a035c0f08085002a035c18281cb0bb61374304857f1caa2acc75e8379056e11ce27e8386856f0adc04285e90c1a1e2c2bf86ef0db20d8449989ab136e0b8c0a787ab03d23d2c5db436188b6278c3c0430583c217a42ed84b10afe24c475e89b5154e1c4a06bc4dd002a072c06b8361060a0ddc0ce846d03620e1a182c0d7010a00540e583610bd218343c5846d13ce0c1422d87890e7a1bbc1c384e508e60dcc16183b31d0e24045198e2f147111ce00a81cb01ae0d84236838709ba06c40ce446d88fa0d5c1d988d286c317a404280c101b618343c586d915ea27aa06bc4dd002a072c2f4808501ae0d841bb819d029e11b42588a1302ce18344da83c70f160b043624361810a00542f480d708da18343c586d909620d82236c1cb13ce12c41d4c3031425035e2f480c101ba036c06b893086bb07847164357942627d41d78a04860b24cc47e8e5b143d0ade15e83a88437054c314420f98060adc41a420981c6036437f416b916a26ec539890105820d5c1ae8a3906fa053c0aa8a291eb213d4536410d8c2613444084015821a0054104816b12e612944b883af12e905ae2bf8ced09b634643bf82b1004605ac2094209802a04344bd84a503cf0b0c1d98974821b04340f38305142e16dc7a68a34821b02142f481e7041218343c586d9002a24ec104883f021a129450b41e783ce3d3410741e7810a17a42ac860d0f161b64107860903ce2d440f48b2f0435079e30483510ab20214107846d002a11cc25280ed03ce35b2239c57f0c120d442ac85e90c1a1e4433d85fd094a03b46b682530a261ddc38084f9132e162c2a383bf09a911b6107857f1dfa182400a820f0afe33b42ed8ebd06a2395423982230e0213e4598859f11950f1e4da824b11f50ea6160892a841f11d45c4820f075211d41e380b9010a17a4534860d0f161ccc00a847d0c1220ec45a860f145213e42688898875300541d4846d171211d61ff820e88db184438084f90176118e2cd8b30856b184415a43a9841e0ea45c483ff87660b0a1d4c0850bd21564306878b0db2083c1d483b301210f1e04285e914d218343c586d9075320ec0868936867718fc506420f802a0c1410785e9010a182450988fb106a0cec306878b0ede15ec380858b1b42092c6ad89b486d71844408420f841e02e40c1420f8bd202142ac860d0f161b64107830506c3284c47d865112610c1625280148607312c4ff423b9e260f8c654420f8ab202142f4860d0f161b643ac820f03d22bc45978936841f005430481530576160c54b829684130cec41f418791fe1c844444015802a1cd20b4c54b0616277a086c2bd1b4d03f62bf82090af102ee2ef89b8806b04440da8f570176069c7a182f8802b0214304803502d200547a7897f18a228ec41f8a23067618343c887890cf61b8c39e89f907860dac249849506fa16c42728b050a8d005601a8085002a0cd42ac80fd011e04340c3897a821b25f42ac897712e20f0c4728971076225cc22b82e50c76203479b83fd12c2097c1258df907da325a07ec559066a05a407e808f021a061e102846c821b18fc19d884314d20b0c19d88370786144c0c387630ece043434c85b5060a124a0c3c33b106e0f0c289854b0a8e0c0c185858b021a1cfc249849508b2117c272883911a214c2086c7810762116422f8833175620e422b83ff05c9005601a80850c120054086897d12ee15fc6fd83d912e20f0c708847506a1043600a8085006a05a4306857f08ea1e2c36c860906a2351c5b181e908663104708892d12720f0c4994015810a00d40b4860d0f2219ec00a897d12ee25ec4d2897107860ec42a389730b16195a00ac085006a05a40c382c3002a18343c4873d0dc61e4433d8b891076287c51980f70786144c24a854706d6139461d4015810a00d40b4860d0f121cf43c8867b0f161dbc3ac863f15e20ec41d48039002a023c086401591d21444047801511fa280431d880d07ea236c4db4015878e0f0c2a5804d041e00543c98832802b)) (q (ReplayFast.packedGroup 6 0x12bc25286071dce01842bc848303bd049e05e836f06ee0dd42a68127002a26541c98f4d087e0e3409882e506d10e367a683750a9a0ddc313821f0106115c1c688d4843f0b940bf4127817a15341b78015132a0e4c31382ef0a9a3d3421f84a506ea00541bb861b0bbe0bb417a80e71eae018403e82e5075a087c24181270f2d0eb643a83b110b1048e34e83ad024604746a043ad9a9a04646be43a7835a06d45e0438d891e39ac33083fc85df11bc201421f8a12047a0edc65507660c52093c0031dcd02f62ef80bd09ba049c61e83ac824f02f42ef838d0842049c0ea85c30b9e1a3c17c80e50969061623b84c8824f02f426e85df03b608140fe838d0842049c101839309e611c434784af0102171c2e185c90b8a39c417c84750a2e0f6c10f83a7030a13740cf84c50a16166c0f6811f0a2616bc1ee82ef10e221cc2c688768a2f02f41c6842109e611c434785c50b8e15c410f44f3817a0e34210854d08e3206c25a4421817a177c00a84a9132a0e4c1c684210b02075422b824300aa0e1479b88a8884312a40ed8205087e0054252817e87a702044b241db817a0e3417b85170b921a3c0ed84b4830b06144f441db817a0bdc2e785df03aa0e34238840f05ee175416685d30842076c1e9821e88ff1cbc3934475862a19541d981f088db020443e44218a9615e21eece2b1c4a0fa465843838a1e151c339852c870314fc29e8de2849309241f083eb1c41092671183df1c51076e1d3821e81e703cc5134103888e040a079c977070226da06ac5690ad62a1a05ec0bd01e6076c06a802111be0b2c12e87b283f718fc4fd40f387063c442e78249070607f4079417f82fe07ec5444383817a12cc1ee820507050f761c985df07ba075422b85810c26015400a88a9132a04c41c243dd817a12c41e0c43f06d300540bf8361802a28da18ace7b14350b3e1018abe83f70ebc1d98a7682ff0ec41d98a6a824f15b408840f38576160c61c40bd8a9602f4075c2cb1e220eb205ecf1902fe02f407582ff05f207dc10282030b920b3c011868f00fa140c28385d5034a13242e98509037612d421f8393024e03ca0f3c015132903ce1d1801501e63c842ac8865076621d2075c0bd02fe03ac28483931de60c542ef81d5054a153411184a907b6271c283850907263bcc0d381a50a06085434785c709920f0420789690a2503ae05e817f096a03ac10281fb05ee1d942e4801b16a20f5c4a340eb817a06940bf84b51df63bcc2848393087e03ac093c015132a10bc735848e81d702f40d2817f096a3bec2848ef3034e06ec00a840f0ab2210205ec0eb05f2172434780eb05f20b3c17f81f70406008c2e985cf0baa08140bf85df096a10fc09382f90b92173c2ea82ff0726177c364808d03ce02f40ea83a315b20d820f3c4f30f620e742514127835a127c77d83a700fa15f45ce8421081d03ae0f3854d0f8e079c2a684a91eae271c0bf83930d1e172417b8203074603ac00f83d9024e0e4c1b485af023e0bbc438880310d20f0c69742ef8ace215443042438c261d2a0f3c17f03ce081468c876483cf10fc0bf839303ce00542c741e7896a0e4c2ef81e7093e173c1778015132a123c282824282ff023c26c83dd095e129426c839309063d5c2d98509034a140c77983150992005412f899515fa005421f848f07fa11fc217817f08ea11b22d9c4af094a00541c98f570b1f265408f88408ae30f6c2b84369811a163c18240f381e6127c2b8412783e220c408fc369023e049c08e8c78823f35f408f8c8a8b1f3e042b386548afb0e4c1978631091d15e6111823e82ff21ec3fa886b10de20bc43a885902fe201a2b8c40f074d15664b489d5119229ac7408a7088eb11d44b480f714dd1556160824b0b1a085a182c305195236f408d8d8c8a972ad4030803d05fd14ce1ef8d96862b18643098617062a0152289c84711ea2132277c4b9197d135635f812102363512247c48f07c60fb471044c187ae0852197c32f07c62da225ec42d13920852121c76b048512567988c7e891f32ac1ef8cac88ff10bc4c88969104d11d63a788c913aa244c538824b02aa35e2236c87b12d229e222cca6f14f613a453843ff923e248a1eec81908050f064c28a51138a0f0458343c7878e14fc2a18e12878f375c29e8de08783294452584e914910ea65d18cb6870715fc75b43618fee1fd21aec02107a90c16433886c856f0adc1824315886e103a182cc9507be324a15bc3ed07c637a2158c3df1935070e04e81c2842b11fc3ec416982d20fac1f68ca882cb073c0b28fa2841b134433641e785ee0be40228e5883c321e44d480f7153105a670d83ef194d035e3b78d591209005606b897f002a12ac0b4418980fe15c20b4c1891e9a062400a816b06ba062406b80850c1205a40f3892512ea343c44a860d019a1e2c39981e082d318240b481e79c5a1a2c1d7895282d3176c49289751a1e25dc2bf8b1b1d7a183422d897d12c205a43c441e192ea27844bb418981ae0d740f3897a82d3144c79640d781ae3d340b440d783c2035c45c80d7127618b400a84b1142e03340c441e182d200540f081cb0c120c120f0c01501ae28242588a17075e27e20b4c0d7002a28d425885b7142d035e06b84ab002904361a589a281af04347a6810d002a182406b816b12a63d5425883af1c59035e08680d7010a) (ReplayFast.packedGroup 6 0x16b460d860c82e305440b840f381e607c41e18f808313134426440e794d601c448b40df88f6077a05cc86f07f62162021ca0b14820fec517400d80861eba001c0b9001a000c164860308f1000e0018e2f001902e600683431c5e000a006c00d13a602e205dc2d707da0ac205cc00d1af6000a006c0b9101a003205cc00d0172037c001858106ee1de41648343017607942e18ea081bf003415a80b981721f1c00640b98172037c00680db01ce00342c080b90c22177c26d845703aa062427a835b1dfe277417d81930549062631d82e50522104a073c4b5017200340c480e7043d062626d82ee81d708ec70840b9801a02e406dc77709f21b1a05cc0b9069612d205cc611001a1c441788457017213d477f81a5178102e60c8858108261dfa054c73f092500d600c807c801b003405c82cb1e2202a412c8034815302a433880b9801a036c01a89d3017103960d788f28173003406d803501520ddc10386f7017103862e381fe81b7003406f8d7b0152036c1a286f70f8612d206dc5df01520ddc305800d01b6038410180eb01ca12d438084f908c503ae26e837705f234fc2e4889081c3003405484dd0c220ddc2ef82ff05ee03842e482cd044622441628629033e3e2c14382388153003407580a8821b0f0c1c1410995022a341e18a5281ff134c23581ca817302e415740a9801a02a401a89d301723d3451b8a0b076227ea06fc0ff1e2102a605c8d7b1e9a0bb42528d7b03ee042406f800d031204240fb800d0172266c05484f509a2277433681af0a6205042cf824082130034086898f03ee0b242ff839102123bd2086cd7b001a07dc0fe810d0172207c176410d840a043417f85d30c4a101a0fec0b9001a1bf46bd80a883ef266c6bd81fd03ee12d4268800d0bbe11ac0b880e700420a0c42d822305ea3b9a0fecd7b03ee0b3c25a418983fa0dd478882cd031107de6bd84b5133612bc26c836b03ed00361a1800d00060a4c05c834d094a0bb60bf80908527000c3bb81b309f217f410284870ba20e84251400d801a0a4c072834b069a12d2175c35d1e0903fe32580fe8527003414985df12a90a4e006837709ba0a4c10183d2852700341bb84dd0686000c17e85c911220b140ce400d801a0d0c375400d8696003417982f105d60d84193829305d90c9e193800d05e20bcc1a180031f1a11ac27a8f590b0a069477f84690b42103411e802104450c9e1a5800d05e20bac1b08343025a02e41a68f4d0106000c17680210822024419383ac86c30d0c00682f1069a000c1a58361096a134c2358f8d050713d41b18f590a16166c141436186860d340fbc0b9015100361b0836f059600340fb82ec86c30d341a5836109690d8e26881a50cd90d8605c8343069a000c16780a9920e22ec4c08a0b144a270451780a914810b3e26c84f5059d0d762e38f58864f241c45d89811482282c5128a2f00e203dc1fd8ce6859f1ed42c242c58a063c12160c8af0a5d02e67a680b8850706bc298421d8b9a355205cc0b9043909661b782c906c5087e03e82e4843b087400a899b0f8d08760f386b6842f13dc26341e7933600520f2c225083d072e0e583a70651072e0d781b70991060e10e8ea081b70ddc06d81cb059e11b2047c56b0585000e001808f1ea2060a001c035069a000c0478205090e14347a88015132a241c51e8a41130229142aa89c081fb092c43d408f806a000c047834d03cd03d60418000811f00d41a68015146e03d40478a19076610fa07ac035069a005451b89071302000c4e082c1148a0d2c4208335148203d4288824b0de2085c360858b07ee289432b84a519f5000e00180fd0bbe18545b940fd800607f4006836f0b060aec14b8041101a01fa001c2cb0006079410280fc83cb000c2ef8615006a0d344a7836080070dbc16582c500060b2c1b78615006a0d2c1a682ed05261294303821f03ca3c920b3ce3f043d000e30a85df00062dcc0018035069a3d4400a8167146d000e1658615006a0d2c2ef835d050607f415d858304b20c9c0068f37008208f42a980030a9e1f6c05b428386de0b2c1ae821f006a0d2c30a82831ce6097400c8293074a1674030823c86bb1be4165836f050615741b284a506ba0bb21b2c03506960d3425a82cb06de0a0c6a5852105db097410f425984b20b2c3f042e1846e1b3207ac0151482260448380f513810b16739821e85072ce410fc28306c904961c98995024d02f626a849518e500d67a680350966049405e837506ee189421f821f02620da4152c4571cad087e01a84b3043e0a9405e836f03ce10fc1c983db024d0a962558034843f02f41bb8375006a0494259843f002a0a94098821e854b02f41b78393006a0494259843f0c4e079c25582a50782115c0e482c4855f05fc21f42a58c36177c17682f5047e049c2ab82ae824f0e342d74125896200d67a682a5024e02f41ba837706de189c31282e10d1e17dc2e385c908060bec1ed8475156a00d422b8e5712ba107a01ac393074604941c684210a2611fc0d680350a122b62210c8c1117e230a1c6c3ef07c232aa092cd6f1c1616bc65781250a250b8605e837706ea049c1c6843f0c4e189421084571cae04c425e40d582fe03542b482e0884310fc410817e871b0a9405e862705dd0a9678980bd05ea0ddc1c682a5024e15e21c6c0bd05ea049c30d85df01ce)))) (q (q (q (ReplayFast.packedGroup 6 0x14405b848b02ba08e41cb802d03663754032809d009206541e580b10cb6016a058c1d71b86073401083971baa019431e8635076e0eec05884150a5214ac20585491f6637620cac70d1e4618f479383b7053a105455d8dd2816f375c016809d016d00460288dd51b4a07dc0248bc5178e122424b84a100222b3c00240b791461d82039c051037606b4191402780a206ec1378ddd02423574191809d022617542e480b71a12009c0ca830106420b4416982c91baa065c0398dd703ee078c0d68da483c702740bb8dd51bba01240c2826302bb3744151815c80e702cc5e28bc7035a36940bb82f11bb20e740ec8dc304c601cc6e84197804e014458b849f07fa0f540d68dd902a236940b982f0832b02dc6848051037609bc0908d5d064602cc0898f570ef612246eb81f7162e06161cb83c90e2a198c31940b78ba6172402881bb04de04846ae8323016602740248113178a2f1c02081b3035a36940c28f570ef6065403f8535016e3c742538b17087d06560fb8dd7091201946ea8041178a2f1c0b98197032a00440f18023072a2c5c1e48f231e4e0a741558dd30f323782008cdd71ba21e145c880111e462c5c1e44185835a369403281b31baa01046ee80b306020b4416982c91d4e043c074839502e6061411c8dd105460d540ae89d9097237641ce8dd703ee2c5c329415d86aa0194128835500ca05741c486971e8d08e612d827904fa08e2193c17b0eda3c7a18cc3e51bbd0c5e09b8d8085ff0fbc6ef426f836a0c8a122cb2d165618a20d0c26f0cf902be0d08245015d0bf62fa860109690bee0c388471182031c4a142f98006251217bc0f51c590bce07a8a5485e30e6420d82190cca01d205fc5d10ba602fa147c28f07c214cc6cf428f9b2e0fac6ca412d860203dc1ed81131b2e069c0968f691b7e35c40908cb8849738fc2c187c9051d0876001849c8323064410e41578c1218ac1a840e581ea25c419c89fa81c703d44c38339066e295c259884881bb092c59486ec811f34cc65885411c55022e027806908823c9a02fc1a3033e02d47b540558a4a023c00a860305e200542ee852504420bcc76f855b02ae3e1c07180dd00be008454e851f04c6071c2cb8f8701ba038c2708be9077e088400185dd0c1201542a88b7304163b9c18b83190116158c0c581b909ca18fc37a8f4f054e28343238a26811717745b984e10f3208f479b808b189d015630d832501ca015202fc4e10bba3aec30d832501ca017a0abc15700290bc600a82f105e717442188f8681cb3cdc07242f182ae1cdc7c380dd05e2018419242f18e6e088476f85dd1d760e7431d42ef81ea25aa061c0f501850bb60e3887c85af07bc16b42d983622c9216bc00312510b3e0018350859b06d459242c38872105c33340f39dde3b4c24684470fca2e4a029c6150c220e4c02a83f5070a03cc029418383060f62152cc831b560f9c6d442079a4a31741f38d28821b171c0864017803a005c10541f79bae111c6ee40f5800603d20b5ca53065e233a07fcc8107da0ea207ac0f50b0e05ac07f820682d703d42c382c281eb07dc25581f701ea1824152899b163639541ed816b010618ac165c63f147e0eac4cf8a27078634da152c99b01ea03fc5c441f7933607dc07ac2c31636266c16182a513a6395425287c7095603d2152c99b05860a944e984b502d637ac2bd40f59572241c35a80ed0d9e03d2152c2c3095e2c6c2bf82a5144a266c16c84b11a2a28f41e189071572345472a86b5010601c469b8d47156a0fbc62f42c393a603fc51b42b58a062f0207ac07101e90a9621984e683f7115c37340fd81fa201a0efc6031d4103f607e882e832300042e6826d1abd060e0a884ec82e305440c840ff93a603fa086c5d51d4103fe4cd81df15f612944cd80ff03be000c0fd8a2509b2177474285eb056a28f461e89071482163424e81ef1a2a159c08640ff83f6077c07f899b0006289451e850f13823a140b88a2f09d2117c24e82bf0e1e34520b8c00314823a142c685ed138213642ee861308d605c41258da1093a0b2c3b840ff93360cd40fd8603030608840ef8003138228942928e850bd6290428880ff145e13a422f82c31572107c0ab82a50576082c0228baa85870fec3a482bf093905c64838b730b0634540b885670d7a115c16142cb857e319a07fc22101fd0b0e06b8762856b0cd411087bd036621fa0fdc99b03be12c425982b514ce0ecc0fd42b5896615ea158c3fd08690ab6022820a83bf000c156860903bd0ab629282c3076618fc258899b14350a9e2f18bfc854b08fc773803d06110a4e1d982a683070b4c0c1429186e63b0c59842838b862fea12cce230a8a379a11dc56b0a4a0b0a10fc2ad083d064e0c98d47002a081e31f899b1471064e0c9801513360cea0c9c2070962064a103c0150c12266c1da857a832718fc0c986090006079c74241938006064c2ee821f002a18ac26c88ad125e12c425288331402081c06385e711f21b4c61e89b28327087c00a862b115a27fc0018193125d087e6a3821e8413005431f8208843f0ec41614209933624fa103c1ef067a031c16d82e90f161b7430686770b550816429885f075e2132101c5370a25061626b8184808f100c023879483fb27f430641f78c1234120f2c58706f5077e4cd8d04839717441048f8682e305c440f4193819a) (ReplayFast.packedGroup 6 0x1e03a84231bb60344213842500162f145e3803502e6009404d8659000e324410d8130804b009405040d1804a3e4c6eb403580e636bc052800b01e606fa012c0731b5e01d42118ddb082a03446d28065021a056401281b71baa0a8c14e8dd304f200d412e4159805601cc6d780d11b4a019401280750846376c21284150f7606741b9810d036e375412f82a2821b0f7c21d804f014a3b3a068c1b1004b01d42118ddb07be10ec0398daf014a10540158d5d0016377407981bf089e05d43958da51e46045c012407580ea376c0398daf0056357408680d10912126424d8dd71b0210ec1ef87611cc63c7a068c0a101a232447c58817021a01cc01581b102da135c20740d180ea376c21d8397009e057c08684e500e636bc052802b1aba00dc1fa800b000e209432c8ed3012600942f681b11b4a0194056817501a2056c0ac862f1c7a117c15f85151cfd04360398daf00ea376c052800b1bba03cc0df8173102e32441f6810d0da903ce352809b01421a9404d815f00161aa47b3800719223c8c6ee80731b5e00ac0128117008203cc004c0091b01057e1ef80a187fa375a03ac0731b5e00ac6ae800b178a01441ce84451cda0ff44e4881f16362d9c25582430406000c0c6874480e714240058ddb00ea324402480a1000e1964049818f00e6375c1ce8ddf034e36040d581a5035237746d28ad31baa10f438f837f02be12dc209407380e6063c00580751922001c32c8eef1726009a0c7c02b1aba02ac039407580ea2474684409b89123b4c7778025030a375a03ac02b1aba06946d281790a1200ba019cb93091a1a3438a8760805f376c0158d5d005e01d404d80331bad026e0c286851e8a1d4203acddb013600ac6ae802f031e375c1fe8dd9083210e403a84530cdd063e6ed802b1aba00bc019c43b083a0f7c0194185805635740058489093e3b046c0416388361d7204ac02b1aba108c0c28d090cd219ac781864102c6369404a81ad07fa36042448f1e82c7002c2614095836202520aecf1f1b0102566eb802b1aba002c04a8ddc80a3375c5e28bc702ba014464885011bba058c684803b01022dcc40b405182ba375c0158d5d0016014404e818f0cb2197c320818702e605ec6848f35098a2c5c6ee80f3016d063e01587031ab905766eb81bb00563574005815d192200a404e818f0d523d9c58b8058831f06ec6eb815d192202740158d5d1b4a05d40c3c00b037d05766d2802b0a023774282815d1a1200ec40e807e830b00ac6ae841508461a54684416382c605de2848dae82c700ac6ae800b012e05ec0df86a91e0602560d6809482bb00ac6ae802f00c6111c027800b015a05e42848daf012e130c3ad8ec50d4e099476e815b02b212dc1a98247081607cc6e84117891a02de0d68d80812b36040558b928083123418b403d9bb600ac6ae800b0082324400380a10cbe190401e843d1bba140c0d88daf0e46369201ec00b1bb6324400386630c9a0fb43338455082a10746e9803d1a1101066ed802b1aba002c1fe83d51bb2006c21c84171cba36bc052875d1a12095c0b986ae807f001c45082c2805707b4648802b1a12002c01f8ddb0a1236bc0e1800b0d523d9c3b4403f812a07b46488041087a10e46ee8f931bb100ae01f81ed1922002c5e28bc71d2e084c2c480b71b8600ac08b8ddb0a1214042118b9d1b5e37746ec828504fe027422180691ba6374414c8a5c822f113401f821309b63a5c04a81ed19220954020843d1f26377205bc03f0426136c74b8bc5178e0a2a04ac1ed1922375c04a8ddb0876010204ac5091b5e07b4648809d1bae002c1f1802d00b2197c32081c2808300fc00580b7000e2284333403f808234240c78daf02e6002c0f68c91013a00fa020c117012a010208bc1ed02e6002c64887751bb614246d7803f837e00fc3544115835636ba02ecc9100160172086c0a500161c2439540b7882a10741098d0880b707ac39c403f9ece3d8c6ef4011810a28f2005c0111b5e002c2848dda807b003411f400b8016044c79b800b002236bc01e8d5d1de60994648802d014201240d58ddd1bbe10f40d281a91b4a3754032803f1fc6374a01fc27905460d0201ec0111b5e324408b80728067026c4d780748017002c009c3eb1bbd002e68480131922107404d80111b5e016c228800a802734247ca803f007a370c6ae8ddf0a56107401980b70d661c1c1dc8013077902de0088daf0cd21d440bc80b1834a3692039c1a71b01004e00980cb03e9016e21e802783563772008c0111b0204540138d5c808307b46484011835a00446488113004e00267b281b51bba357401b8da502ea06ec55a8f3700c2000c68481990036025c1788dd91bbe370c0da852b008204440868008808300dc244849f1bae07dc1cb83e10ec2061c3af4027822600447898c90802306ec089805102420c8c6ae80b3004e004424f877b03be0f6a008c02700a206ec1378ddd0242357419180b3013a044c6eb80731b4a004402d847d17822c5c0168397000603a40a880411a1205dc17883071bb21054205405b800603b2008c1b306ce05cc059809d00a22c5c008811106620c04747832b02c617842fc84b51bae0e5c0168173036637546d281f71bba027402481bb08fa121402d8d09033e0614178830706f205746ec84150d71016e23e8173036637546eb809d0092)) (q (ReplayFast.packedGroup 6 0x1c468d8cf51a56349c67280a3088616fc24686e90a72249a038c0e700f601c4134894b019a359203dc90d075e244a03ac073010a237446b88c9110a0fec6938df304d237fa039cdf51c0234b458a8ab705420c7202ecab51a8d016e3c383ff00e2116202cc0030d9e005431f899b0d75012e28084fd0095014601f84571dee136c783404b8afe168a01fc1c70a0e15fc28485a9007e08c4025823307f22bf42c3800306f606940d48aef09cd012e0e48012807f142401f8c548083081c152817916f100fe5a8859909fa06a43e784ea807b21647bb87f4806f0f1c3824035871630c2015c2d7134d004e0158013005e00d43fa83350d1e00dc0158013006a00bc3fa87e9095e1fb41d787ea806b00ac19a8035004e12bc34785c5007a21144288b630766214a01ec027066a1a3c01bc5f50e9a1f1a01ac027006a105401588310b062ffc25483350d1e17d41ed874d0bb200ac00980f50a0a30f41c9808d024e0aec55a824b119500d6017802b006a201c25787fb075e1ffa01ac02700261054041802b095e20d40098003095e03b40388001005603344054033857a0b9c1d780e2805f1824013402b805612a4013402b80260cd4013874d095e1a3c2fa85c70bc2000c07a802b12e203d4492897712ea22544c1897d169a116c1e187310e761cf43508f3308ba124c2728979023a1344264814f02f900ae19b8887125a24c4499893908b62c4407b83c3078900a624688008027009c19a868f0b86171c00985010a1217d425784a90e9a137407a802b005e0ddc1bc83730052167c32b8035031200dc01e85791e6e3c4c7b48032807b006400e80ef103900de00681991eae06e201ac335004e004c34785f5005e00a41bc859f0cae0dcc31280f50e9a12a425785c300560f6c2e285c70a1218240d6818b031a07fc01986c9011a00d42928c59090e33b41308bb5107a00dc1ee808e806f0e046c9857504b2078201ac127113d00ce014859f07b60cd4013874d01ea2ad4030822d1a8e006400d889f04b610440ed8335024600cc07a83350a6e0f8440a88228067373c6988e270aea24446fb402981ea0cd401480610032088c465402f89ba0cd401380130a121a3c14185f50066068c0f6802e80673cdc017c5a1005100ae28484dd072605841b9805a805303d419a8240804f000c17740259e6e017a009c3350e9a03d40098393066a1a3c2e4829080270cd434785c919f20cd4009868f095e0bf425483db01ea009c3a68025011a123c4184027834e0b32012c3350e9a12a4257868f05fa0f6c00981c7066a03d408f821503e1004e78980f5066a1d340138393066a3cdc25480f51ed21a3c25782fd07b613742e2874d005218942738437113e009407a828f049204647c086550ace004a014cf3705d9009e79b84dd06e62592012c393011a0922009cd7707be35c2005c4e306f201ec05782948013008400d820a800f004c64882ff000e00ac6ae8013192200a401281851cc2197c02e40078016376c004800700a1002600982ff1921001e0158d5d00263244014805d000e37640138399001236bc32c86ab043202c2013c00b1bb600941ea801b000e37645e28bc7082a106c03a8d088017001c6ec80131922002c01f4013805e376c0048daf000e002c0a38f3712ce10bc0098844804b00246d781a71bae00246d78d81004a12340134025804a001c6ec8dd7006a1a1438d84010066377425c8da5001206946d740359b0200ac6ae800b1d8100ce0048114804b00946ed802f801205da012c007082e3762004c009005e34240128ddb000e3764221800b082e00fc6488013014a113c3968641006900260038dd900563574005800902c63422004c03d008200940038dd90056357401b8dd70066022c0048f0301262c5a01bc03d0082001c6ec83990056357401b8025088601a40058bc5178e01f4244849f030a3604730804b0156164c31b8b99013a374c0398c90801301040158d5d006e001c6ec800b0066022c7918f6700b23cec0048c9080fb0f541cf801b003e10ac03a84290c520634159896300f901d6215807f159a39c201ec03d000e37641cc8025005635746d284b90b2a1a6c07c8219082a106c1d78d090572324479b88170eaa3e2a01ec02b1aba00dc01280071bb2002c01e8da5015a05d425c807501a500f60038dd9005635740058bc5178e058c684803d013a028c6488dd300760a340448b9c807b02dc28280410056357401b80071bb20094221806900162f140558491007a1a0c0b98d09091212346eb83d5003e006c1cf82b300fe0f3403e40939796045c0ae4033800e37640128443005635740058097013a34246488bcb1b02377c05583e10065022615d818d026101d63408594808301046d281af1baa0a7415580751ba501060128089000e37640158d5d02ea12e42ca80930d4a061a004c0250056045c2468041001101d62cf8de080e707341198dc303a2374413c825c807b106c3a940259bba00946eb803d00a20c646ed40518a02377201ec03d1bb900be0158d5d02f600ba01ec0071bb200946eb84410056357400585011bb6029420b803f089e3244394872d1e8a190434a8d09006b3f1c12b40258a02126401e4007804a001c68480731b5e00ac6ae817b005e0254028402580e636bc0038d090056357404b800b07fa122424f83271b01) (ReplayFast.packedGroup 6 0x18c033879f0f421f7c379819b04e200343d3405d810e39da028c96f0fbd011e0898012808b0bcc02e895880872c7458f86288083150c29d879a807b00f428482810e4900f60d282b50c4a186c3c78371034a189c0808153007a142437388a903260a7c257802705aa010c03982770082006c1ea81a9034e12bc10a813b008a08b41248309065226542e382c4808312bc72e80410ee601441ea82148083009c00e802101d20f54023822b008101ce28181a5053e09941448ee304c600640108e5d034e0f5415b80bb18f603fc039829b0f3a3a72021c7dd106229944a289cb149e296c0638042807b12bc01e828514e900f6312861b0f1e06a40d382cf0106064c109807f102e0c2400d8b95044200f44fd40838c4a186c3c781a509b204040b885090a062f04209825480fb13f47828f0680f724ec0428af080e72294053809918c501c63fc84af00da01be29b883080db0aec20f405d81ea15ba022c23505c1010e1fd81550dda1b7436b86df0cfe1d047ad86871c8a12fc47681810b621194233824d049e01bc03685770896220a01ec509098100ce27a85fb09ea00f40198b65035e010a019c4d1008a12c401e84f5070e00ca02cc3471829011602284f509a2207c44c4045807a13d41c3804500b20844106405989ea13442e384c700061034028c151096203c2022c0e10089012e56e83e31865011627a84eb035e00f4021c4f5070e083201fc20f110d00f627a81a505d500ae01588ea806b10540c9403389ea083427f81af00662d9425a40339336003425983c0801b0034268857f132e085c2bf8c2100a21032007c2fb04a60f0c3f7400d806a12a4304800f0096014401f857f0bb614942678b1b09ce0f6c2e585c503ba1a3c001800d173a08c4019803d16ca089c1af81b318f6161c5f9877d008605cc0228059197a32cc6308c990206327202cc3ef0a82347402c8d38808b370465f8d3b1ef63672021c38f06f500f62bf8035099e2c6c27385c50d1e08c45ea40338b0e15fc01a84cf1636139c2e2868f046216942cc87d1006a15fc26784e70b8a1a3c001803d13a608c42d2858b095e14340f480330026012c0288b6506fa0e3c0d780bf0182010c022880f0ffa215c06e882a808b12a4022892f05d21b7c34988f901ba27344f089ce80b70f0c09640438952004c021804507f624d417486df0d26016c48a80dd13ad016e4f083af13e10116254893b12fe0ba415e86d70dc60c4c4ed8a9306b229fa021c04307f624ec416835910c5010e42e83af109500f62bf84cf09ce146c0fc400d806a12a42bf84e7000612bc02881dd16360f6c26781e90066004c007804b007e16a45928215001a03b417d89f1109e21144a089d1148d00d601a80030066004c007804b00a200fc2bf85db189200f426e8ebd1caa2acc1bc8e2f04be01c402d8df301fa32946dc80430236362426784e70166011437f405b95660de42bf805d0086133c27380450ba2171428d81cb0dfe12d41eb8c1280871b240d6819917e6133a01ec035007a0144021403d8afe01446248035000600cc007805b007a129407686cf18dd00f6007857f00a2312402d803d006a37ec1ea8cb307c227ea02dc035007a0fbc4fd40599a6a0d3c685403d80b200fc2bf8051189201ec6e0800f197e01cc0258e39006a000c01983510b0e020c69d899b007a016c09086ad1ae901ee0288035008501ce00180331caa01c64cd835080b3003c2bf8051189200d40018033002600fc6548dbd1c2e017418281211ada016405984cf09ce072c552405d817221ea02cc01302a203b41098d2d094a0f54075841b149d00d66a3820103ce39542bf8d471ce6003c0428325000600cc00a8059008a03b407483a5016a00d41bd405996363954001800f010a0c9401980511a8e012c00a805915fa0dec1d1805d094a060c165405d85a215fc2ed8997096a18142eb851b07ae267202cc0130afe176c31384d9062208c402c8d6c806700cc2bf8070806715fc27384b3001e012c02885cb0a32346401984dd079e04ac72a808109e2167c02e88d9048101760a188f0806715fc68c84cf0b96176c28e851b132e003c01f807300ba06b4011814d04620c44082803280e7050c09785cb00a21464255843303ba044c007804b00e6021400a80f51952385c70e8e111b1a110c24686fa80e7050c06084b100a215fc26781e9095612cc62d807305ba01ec03e8a85151e29ac08482f707f6383203ec2dd09021cec35182e901ea0ebc345407b81ca303c5294073896615fc26782f9096212cc00780510afe176c10a85050c520bd403d405d896201442bf8d19099e146425584330a3a146c4cb84b3001e00fc0118107002a27ec518832f02d60ebc464403380060792007cd4700ba014401f857f03d208cc114840f0b4a162c11a8003040212cc7c58ee1095612c409b800f01ea01cc03a807d006629bc53587bf132100ce62d80f5011602244d080331509022e07a8a8f006626b2044c3fb061a278c18d407d928a01ee4a583af12a101d607a801480e703d400a805100e6233c46483af118d01ce025857f1caa23c4038c5c509cd003e025803f0afe33b412e800300a2103c003807102e639540398e2f010a28f41ed8543001e36dc6fe81c11c0d01c63be807500f601c404287a91ad901ee6d88d0d02f63582038c2a103a6))) (q (q (ReplayFast.packedGroup 6 0xee025803987c20fbc56840118b7a16e411682370086157c008803916062bdc2ec85df0b3e1fcc06140398076019a008c5b90b7a157c2ec80390b3e1fcc00840398c3e188430e8bbb16062f646198c15187e3cdc02681cf008e0e6c01c8050808708b400385bd0b722dbc1ed403180420994003861f0c3a00c4021804f045a08dc7c58c11008a2f4c62385bd0b7217642ef8c2d0abe150c061404f80860084018826500b6013c56b8c2d07d2311a021c0210062099402d8043009e033a032c00700c9013e003861f0c3a0ff42168bb10101010e003861f0c3a3cdc7c58043008b0ff42164043846e08b402d85db0b7a16e42ec85df0abe010c6198c0b0186159c0224043846e016c30f86210bb218742ef83e5182a050412280c50786030a018caff00b60fac581402180d609940218031009e016c2ed85bd0b7217642ee802107de2b44116855f05ca0352027c0311866008600383d500420972018c05b07c6013c30f86210c3a01640478bbb00622b74116823717b230541cb81cf008e004c028c1410a0204dc1228c4d16ae02ac2468050811f016c1ef8c4680b30f8402d404380d6016c003861f0c3a023c158804307c20162047c5db0bb21774157808500b32eec1358bf080872eb41358be6805f177c0ab402b802a021407a8058800f00ac00384ab0e31001e0158015057600bc0038ba5015a17642ef8a02800f001c2de802f044a08cc6a5805b0b3e05a2017c5d90956009a015c10f000e187c2de85c104423e640d481b71f9a352a003c043046e001c0158c150476079c2ed8b88805712ac01740078122010c11b808f04660aec2ed85d90bbe28f400382ef008a042c02d856717762f645ab830b0055001e15d861f0bb617645d28007182a150c29f8c0b1832167c015849f16860c3c3858c06811f16e42e08c9e808702442dc85c10bb2023c0498a3d1082010c0f4823f0e32027456e810f16ae0ccc08d81a9172d027604780910bb2024c51e8841008607a411f8719013a2b042dc85c1021e0ccc59d81a902362dfa04ec08f012217640498a3d1082010c0f4823f0e32043c2ec8093147a14fc048808f1082010c0f4823f0e321f0c30e809d15c2167c25d409d812217042dc808f0bb2024c51e8841008607a411f8719066602745ad859f036e2d3c5a981a907e2190c07d8b32813b02442e085b9011e17640498a3d1082010c0f4823f0e320ccc08d809d03522e6a04ec0910b8216e404785d9012628f4420804303d208fc38c83330c3e05ba021c5d9004e0aec2dc85c1013a010c38c8231157a043c59b8333023606a45bd40438c3e176c31085dd0c3a177c11f8acb000e005c2a18aa51816204c0214093811e024c2ec8027010a02765dd82311829024e047809103d208fc38c862b17b2013456e83010146167c62982a917023db42808509189a2e5c225809d0125028e6238add01430fb402d408f814e028c2cf8091014208c4050805b015e2f6456e8c5317760aa41f18c330d12127c0a48c4d16ae2e5c225808e815f016c2ed85d90bba195c06a40a18142016a053c5db0bb217742ef82f7008a02961d9805a8147028c2ec80a7147a02b402d8567014902b62ed85d9146d029e2ed805b0dc2029656e83ed188d028e2ee81e70c3a187c2ed85d900b612f41574091845a08ac02d809101ea0286565809b87de3052048c05b0b72170431085d9044600841eb82150b3e0b040b380150249016e001892d00b6274c25984a912e220c44f88a8b095e021a02dc00d087d01060f38a89095201040f389d3151101060198a8314fa117c0f38a89012212cc42f8003129a176404c89930e2e0af407b85f100fe0f6c543805b01120f0c0208d8280b7264c048885f008e2a1c04c8a7d07b61c5c1e180f700b6361a04cc5f30bfe021c00a800d01220ecc51b40898c22037c11140699b8a01a41338d1a810f021c0068a1300da0c0a043c00d011228640438047096620d2043c00d142623ec001893103de022450c8087142a274c4ba86510dba19dc6c889ee8113000c5098087142a159430488fb12620bdc16d8bf90f16025a043c0871c5e15ea043cb090bea000c19a8a171262026404d893113de0034509806d083e115c47d8089046e07bc043409b93de00341498a128133274c4ba82bd13de003450989bf11f601b4149405b8912016a04bc62b01ea025c04c8e2f03f9025e252809b0c5603d431f860d0c12025c50d409b801a18ac07a8ba1094a024430685e514660ecc50a4099854e183204bc003093a025c2558842812f032c2d6405180a21d0a04ac0510d61024e0288f26811f014476d408b83620662044c2310d1d021e1f783eb191d020e5b5847b04c501fe2f9868f0bf6165c280865d0456169a039c2750bba0762034cdc5025209ac6e4401f8272127c1e8801f063e01962ee85d90969018e02283b305ed002e060800a80a3014400a8051133618fc3eb405180d21e9400187b900a21f54031869f0db60cfc4e987c080c701a43d280030f72018c02880c700ca0602028c0510f5901a625987d480a301443ea40678846020202ec1b1035e2d92028c05106f2019c001805c80cf1edc75f8615034a098c3db80670d9606c45f7405180d2018c03380510f6e3abc5798beb034a3aac16c4051800612cc257805d06e61f2c3dc8073008e032c02887c480e7) (ReplayFast.packedGroup 6 0x19d43c9407d800215ec006809680f7027403e402b80f600ac0428ca680f701ec654409d80b60284651409b9b5a38ec25c8e36813332ec25c8cc080fb329c03e8e0e8013003425380088123024470a4097814a020a037c06f040902566b6805907b635a2049ccc509de321a048ce19097236aa02ac14f00a900b603f802d010501ee03d8e1a811f12d4044c2fd0d1d016e1ef805a810b0f9402d407d87c6016a03dc3e700b501ae1f8805a80af0fac02d40078996001a02ac4cd000d00ee20480068067184c003400980f6020a000ce2f010a184401d81fb001a0004001800900b6021404180db076624c425883db08ae3cdc10a40098002003404180091c5e00b403f40098066021406d800100aa002402b84570b02136c00680830092144432b8e2f0b1601fc06b85ed0ec6151c031c3c300b50156042845709b6000400188b305dd0026000800d010607bc04280490062002410f81a0806307bc01886dd05ca066c035821f04e50026042845709b6002404c807c8013266c0008049001a020c258805b0102031c00482bd137e159c0444009810a0004031800900a90216042800100e9007e00f80828067000404280750c2200ec23984fd035200cc04c84ea811338bc03f408580020034008c011010501ee02d852500f6016c25284fa80f7129406d807a804b07bc10e400b8db21bbc0054015802a0092041c015146d020600a884080ff005451e407b802a05fa03bc015138101d600a8a0a80e7005449e4071802a2602033c015120d019600a8a4480c700544b6405d802a22ea02bc0151235015600a889c80930054520402d8ace016a00ac015133600340168b88807b11ac0034033870e12c401e402d80ea013c024802d032600cc02a82bb080a3a4438e402d83d2000c0428015012e1e2c3ac86d9005901260368032808b131c00340419782001a019c1e7189e000c019801501ea18ac16d820880671e2c04b8014805b0b1c03d402585ba0bbc25882f7014a28da000c4fd095217cc27580010bf60f6c03185a90c46257a000c033004a12a425784b3000630bc72f81ed0be6140433c859f0c2200342fd874d008a01cc00040258a1214041c385f30a0219e401680250b3e12a425788f11f162fcc000403183de0ba2016c0250be614042758679000618441c7837b0b3600b2012c049004a08d43a64025809208042578003096601243c185090a0a1844012803106f23b5a018c7830a0212cc257805b04ca000c01887450082159c2fd8252808312cc00184af0e8a03b42f9850109d606cc28480bd00e100c62578003096603b425487830a02019402d803118e60f8c6b84031895e000c25980ed0066012425487830a02142428285f309d60194308802500b6001c22b85fb00620e4402e832f00ae01042b3888d119a2884545889a808317cc001804111160d6445340658bf60f6a024c2bb0091018e02882370e99014610a805a809301442f98289095213f425784eb006618441c7804880af1fc43f683b50fd5014625484b3095e3cdc000c0330be601fc4e980010479012e0068a1f009612bc027c05b0766021a026c0070c2600d2025c04b1449002e33e86ed03d2002a025c1e71f51000600080888093000404140458002148a021c00116e500ee00081d4806b00042b94031800230f2017c0010a4d00b60008b9c804b00041454021800218a200fc001111d00461d8805a801300045a24007800e00242598a2e800f001c41c40098c120022003c0070012001c517400983ce1bd2003c4a9143a12bc00380871516274c4bc4007800624d2000c0110012052c00380210022002430f86210bb217742ef82351e6e0094367801f0001001e01080110012187c31085d90bba177c0a282350276018479b80010d9e069479540018c3a001c31082970c3e176c2ec8245161e2c64000852b04da2482010c0110012001c30f86210bba18742ef81e70042051411a863f005e04ec79b8297160630045dd824504da202448c80cb11c5008601081e70022002431f814b0012187c31085dd0bbe009435d4021802200240a58009000e187c31085dd0bbe3cdc11a8025006a007c58c8001161e08bc589829b00ed007e00485dd0bbe04fc0764011814e176c2ec85dd0022115c02d8c15010a05fa004c0090a020042004c0110062142402d802107de2e5c2ee85db0bb2016c22b817f03ce0fbc1f1802d0b7630cc00f8b5702362e1c0b98193044e18fc004820310ed00e61f7805a8063016c018805b01360082015c3e900b500860088021005617742ec84570bb60abc0f3805b089a0efc01c8043066a1924042803b0c1900860108011089a176c2ec85dd174e0efc02d84570956004c56582af0e32010e3158097007716441f94039814e2b2a018c5db0bb217742ef8062804317642ee8021096a127c015c05b00722b72010c1391596004c07a861f0c4217642ee85df025e04cc55781ad033a00544a44011800e0712004c00718022f6414d809f0092187c310861d02263b840a4856100ae09145cb8c250cb202ac0db8eef012a31345de844309120ff461f400780ca001c2ec82bb0056241a003c05b000e176c2de85b90bbe099400880090466089467e83d9007500461328007004200c4008804307aa006c0228e0515550116003804307aa006c02d83ef1c0a2c0a021c01100b6)) (q (ReplayFast.packedGroup 5 0x254009c0310025003e107803f17ee021a004c015005a002402984dd005e00c400181c707b6007c2e280430032003c3648d99055a15e200cc2df090e139c5f986251dad003e018801300f600bc22b806e801300c40098031005a00541ed8f3709ba00bc001800f06e6017c284800900b6015c708400f806200bc0168001072600a41198061011e006c1ec801d001e002423a8038801f00c4030801b005a00bc04783d904f600640f68233045a00041c98f3709ba000c284805f001e11242cf80371f02373469181231bde09ac402402980020e4c0188f3709ba00bc01680030066140428481ed00be018455a83790032006c1ea8035005a00c46c28a9b024638240148e06806700c4789800900020e4c0188f37005a00cc3dd86e5085e397455a83fd0032098403488ef0073016c7034033801200c401c8ab5006500e600083930062023402b8e0a806700c479b80331cba00640de800900020e4c0188f37005e000c01c8d231ace2a6c20e88e10196243a01cc00100623cdc01ac8ef04b601a2019c08b164900860108e4a80170d2400540318966002a015c5f7001500862fa800a803f1a3c005400f86f200d40d1802100f20a1a004c00b0966004c0058b090016386c00484ad07b6016470740098016002470d80590072383c6538e5d00362c341ea4009805e003c0048b250d1200c4707400f8112002a004c00b095200bc0048d6b003e000c0068b0900de003c1c386891c1d0026005802b00662c2400440338016000c6178b09001600ac58683d8801300241ed402b9c1e3c4c015401f808e00cc653802d00760ff400f403b8006011c01e8dbb007600cc09a813d0a06069404880068077011c01d803d8006011c0198ca7022604843488d6b00f606d424f83fd035a02440208c2f07a900ee0d38dba8067002c02381130952018400d84af0062383c04783d88063016470d402f895e002a012c3fd07aa006c1cf8e5d004a0112016c4a90015009e4e9800a803b002c3e7868e802f007400b8578804b0ff40d280238046015c01c80991909008e04980a10135007e0158e1100d6383a00acb090015004604683150c6223bc064819080170034008806d000601f42588067004e0204005808300ba01cc06380308017000410e801f00fa009400080090096019403b80150046002c39f845d0099008e00a801f00ee0afc000806500fa002402584df004a020c03384b103de020417186dd0dae19dc3718f5b0e7a118422e8071006600f439b8bab01b200b40178023009200ec02a8f96805b020c03f802d13c900960128011802201d2012c05900da00040418067004a01242888af10eae) (q (ReplayFast.packedGroup 3 0x32c000802d070e012c272845b1052001a007c02f06ad001e013897a800b001c0528005001a002e018883a800b00bc043800900160014016804a800b17bc15e845b01ee018c00280a88017009c006897b014a001a004c02f001a013c49b4007805e021a002c01316a900060048149038e1424283802d0a0600940108003005e03b4000800b0a72001c028822f046e08d40d4832d034a00141b687830022003c02b80591c41003e6f38d311b9e05947014007801205240d28f37000e0142004c0270062005400680090006007c01587a30222005c15d8240800f0ff4011800680130054001802f001200c4076802d001e) (ReplayFast.packedGroup 0 0x1800d005e013c005800f005e021c0028a330012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30993 : (runProg 6 (evenMask 217) (s30993,get4 s30993 0) p30993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h32 h34 h64 h79 h84 h96 h100 h108 h112 h116 h117 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u20 := (R u84 Z970 84)
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s30993 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4775,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z903 84),(R (R Z5599 u32 32) u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1893,(R Z6526 u116 116),Z1893,Z1893⟩,⟨(R u121 Z3058 121),(R Z7695 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4925 u100 100),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1113,Z5759,Z1113,Z1113⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6764,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3415⟩,⟨⟨(R Z518 u15 15),(R (R Z5241 u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1341,Z6092,Z1341,Z1341⟩,⟨(R u112 (R u108 Z2485 108) 112),Z6950,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,Z3613⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5441 u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1566,Z6300,Z1566,Z1566⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7217,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4801 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z952 84),(R (R Z5620 u32 32) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1953,Z6584,Z1953,Z1953⟩,⟨(R u126 Z3206 126),Z7777,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4967 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),Z5831,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2225 108),Z6839,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3456⟩,⟨⟨Z557,Z5301,Z557,Z557⟩,⟨Z1379,Z6136,Z1379,Z1379⟩,⟨(R u121 Z2548 121),(R Z6990 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3671⟩,⟨⟨Z703,Z5486,Z703,Z703⟩,⟨(R u65 Z1701 65),Z6356,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2920 120),Z7298,(R u120 Z2920 120),(R u120 Z2920 120)⟩,Z3995⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4836 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5648 u32 32) u96 96) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1990 7),(R Z6668 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3317⟩,⟨⟨Z440,(R Z4992 u100 100),Z440,Z440⟩,⟨(R u57 Z1248 57),Z5978,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6875,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3519⟩,⟨⟨(R u108 Z587 108),(R Z5352 u100 100),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R Z1419 u20 20) u32 32),Z6192,(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2622,Z7044,Z2622,Z2622⟩,Z3719⟩,⟨⟨(R (R (R Z782 u15 15) u32 32) u48 48),(R (R Z5519 u32 32) u96 96),(R (R (R Z782 u15 15) u32 32) u48 48),(R (R (R Z782 u15 15) u32 32) u48 48)⟩,⟨Z1771,Z6404,Z1771,Z1771⟩,⟨(R u121 Z2953 121),(R Z7477 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4319 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z4863,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5698 u100 100) u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u57 Z2097 57),Z6725,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3357⟩,⟨⟨Z483,Z5197,Z483,Z483⟩,⟨Z1302,Z6026,Z1302,Z1302⟩,⟨(R u126 Z2393 126),(R Z6899 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3570⟩,⟨⟨(R u79 Z628 79),(R (R Z5418 u32 32) u96 96),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1476,Z6240,Z1476,Z1476⟩,⟨(R Z2664 u116 116),Z7108,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3784⟩,⟨⟨(R u65 Z853 65),(R Z5562 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u34 Z1821 34),Z6452,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z3018,Z7596,Z3018,Z3018⟩,(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4783,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z910,(R (R (R Z5604 u32 32) u96 96) u117 117),Z910,Z910⟩,⟨Z1902,Z6536,Z1902,Z1902⟩,⟨Z3071,Z7738,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z305 7),(R Z4940 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1119,Z5777,Z1119,Z1119⟩,⟨Z2189,Z6783,Z2189,Z2189⟩,Z3427⟩,⟨⟨(R u79 Z525 79),(R (R Z5246 u32 32) u96 96),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1347,Z6104,Z1347,Z1347⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6961,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,Z3641⟩,⟨⟨Z683,(R Z5446 u100 100),Z683,Z683⟩,⟨(R Z1579 u15 15),Z6312,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u126 Z2818 126),Z7251,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4813 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z999 84),(R (R Z5626 u32 32) u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1965,Z6600,Z1965,Z1965⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7789 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z387,(R Z4975 u117 117),Z387,Z387⟩,⟨(R u7 Z1148 7),(R Z5859 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z6846 u116 116),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,Z3471⟩,⟨⟨(R Z571 u44 44),Z5325,(R Z571 u44 44),(R Z571 u44 44)⟩,⟨Z1388,Z6160,Z1388,Z1388⟩,⟨(R u34 Z2570 34),Z6996,(R u34 Z2570 34),(R u34 Z2570 34)⟩,Z3690⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5499 u117 117),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u34 Z1715 34),Z6366,(R u34 Z1715 34),(R u34 Z1715 34)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z7355,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,Z4041⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4840 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1027,(R Z5654 u100 100),Z1027,Z1027⟩,⟨(R u7 Z1996 7),(R Z6684 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3322⟩,⟨⟨Z453,Z5010,Z453,Z453⟩,⟨(R u121 Z1265 121),Z5988,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2344,Z6885,Z2344,Z2344⟩,Z3530⟩,⟨⟨(R u108 Z591 108),Z5367,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u84 Z1429 84),Z6200,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2635,Z7061,Z2635,Z2635⟩,Z3737⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z5526 u100 100),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z1787,Z6414,Z1787,Z1787⟩,⟨(R u121 Z2957 121),Z7512,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4423 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4870,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,Z5712,Z1079,Z1079⟩,⟨(R u121 Z2112 121),Z6733,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3375⟩,⟨⟨Z487,Z5214,Z487,Z487⟩,⟨(R (R Z1314 u30 30) u58 58),Z6036,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2413,Z6912,Z2413,Z2413⟩,Z3583⟩,⟨⟨(R u79 Z637 79),Z5426,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1497,Z6256,Z1497,Z1497⟩,⟨Z2674,Z7130,Z2674,Z2674⟩,Z3799⟩,⟨⟨Z864,Z5580,Z864,Z864⟩,⟨Z1828,Z6468,Z1828,Z1828⟩,⟨(R u57 Z3022 57),Z7613,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4739 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4790,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,(R (R Z5609 u32 32) u96 96),Z935,Z935⟩,⟨(R (R Z1922 u69 69) u117 117),Z6550,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7752 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4951,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1125,Z5788,Z1125,Z1125⟩,⟨(R Z2212 u44 44),Z6808,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3441⟩,⟨⟨(R Z543 u67 67),(R Z5264 u117 117),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1363,Z6116,Z1363,Z1363⟩,⟨(R u57 Z2512 57),Z6976,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3647⟩,⟨⟨Z691,Z5462,Z691,Z691⟩,⟨(R u79 Z1598 79),Z6330,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2839,Z7262,Z2839,Z2839⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4826 u32 32) u96 96) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1007 84),(R (R Z5631 u32 32) u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1973 u98 98),Z6644,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u64 Z3221 64),Z7824,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4982 u32 32) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),Z5960,(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,⟨(R u112 (R u108 Z2281 108) 112),Z6855,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,Z3489⟩,⟨⟨Z577,(R (R Z5342 u32 32) u96 96),Z577,Z577⟩,⟨Z1392,Z6172,Z1392,Z1392⟩,⟨(R Z2608 u116 116),(R Z7007 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3707⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R (R Z5509 u32 32) u96 96) u100 100),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u34 Z1724 34),Z6380,(R u34 Z1724 34),(R u34 Z1724 34)⟩,⟨(R u57 Z2945 57),Z7424,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4201 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,Z4849,Z141,Z141⟩,⟨Z1044,(R Z5662 u100 100),Z1044,Z1044⟩,⟨(R Z2053 u56 56),Z6708,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3327⟩,⟨⟨Z461,Z5020,Z461,Z461⟩,⟨(R u121 Z1274 121),Z6002,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6889,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3547⟩,⟨⟨Z605,Z5380,Z605,Z605⟩,⟨(R Z1443 u96 96),Z6216,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2656,Z7076,Z2656,Z2656⟩,Z3756⟩,⟨⟨(R u1 Z817 1),Z5534,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,Z6428,Z1791,Z1791⟩,⟨(R u121 Z2961 121),Z7568,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4453 u32 32) u96 96) u117 117)⟩⟩,⟨⟨⟨Z267,Z4889,Z267,Z267⟩,⟨(R (R Z1101 u30 30) u54 54),Z5730,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2121 121),Z6743,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3382⟩,⟨⟨Z491,(R Z5223 u100 100),Z491,Z491⟩,⟨Z1326,Z6052,Z1326,Z1326⟩,⟨(R Z2427 u15 15),Z6925,(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3593⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5431 u32 32) u96 96) u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u126 Z1535 126),Z6276,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2690 u20 20),(R Z7156 u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3805⟩,⟨⟨Z883,(R (R (R Z5589 u32 32) u96 96) u100 100),Z883,Z883⟩,⟨Z1837,(R Z6486 u116 116),Z1837,Z1837⟩,⟨(R u57 Z3034 57),Z7645,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4797,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z942 u20 20),(R (R Z5615 u32 32) u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1928,Z6566,Z1928,Z1928⟩,⟨(R u126 Z3198 126),Z7760,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4955,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R Z5807 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2220 108),Z6823,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3447⟩,⟨⟨Z549,Z5276,Z549,Z549⟩,⟨Z1370,Z6126,Z1370,Z1370⟩,⟨(R u121 Z2535 121),Z6981,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3661⟩,⟨⟨Z699,Z5476,Z699,Z699⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z6344 u116 116),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z7277,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z4830 u32 32) u96 96),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u84 Z1017 84),(R (R Z5642 u32 32) u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1981 7),Z6652,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3260 u128 128),(R Z7840 u116 116),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4987 u32 32) u96 96) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),Z5970,(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨Z2310,(R Z6867 u116 116),Z2310,Z2310⟩,Z3501⟩,⟨⟨(R u108 Z582 108),(R (R Z5347 u32 32) u96 96),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1398,Z6180,Z1398,Z1398⟩,⟨Z2613,Z7024,Z2613,Z2613⟩,Z3713⟩,⟨⟨(R u79 Z754 79),(R (R Z5513 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u34 Z1735 34),Z6392,(R u34 Z1735 34),(R u34 Z1735 34)⟩,⟨(R u121 Z2949 121),Z7447,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4263 u32 32) u96 96)⟩⟩,⟨⟨⟨Z163,Z4857,Z163,Z163⟩,⟨Z1054,(R (R Z5683 u100 100) u117 117),Z1054,Z1054⟩,⟨Z2083,Z6715,Z2083,Z2083⟩,Z3351⟩,⟨⟨Z473,Z5035,Z473,Z473⟩,⟨(R u121 Z1280 121),Z6012,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6894,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3564⟩,⟨⟨(R Z620 u15 15),Z5406,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6228 u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2660 u116 116),Z7086,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3776⟩,⟨⟨(R u65 Z845 65),Z5551,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z6442 u116 116),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7591,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4491 u100 100)⟩⟩,⟨⟨⟨Z290,(R Z4894 u117 117),Z290,Z290⟩,⟨Z1105,(R Z5748 u117 117),Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z6755,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3388⟩,⟨⟨Z509,(R (R Z5236 u32 32) u96 96),Z509,Z509⟩,⟨Z1337,Z6068,Z1337,Z1337⟩,⟨(R u112 Z2433 112),Z6939,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3608⟩,⟨⟨Z657,(R (R Z5435 u32 32) u96 96),Z657,Z657⟩,⟨(R u126 Z1546 126),Z6292,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7176,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3824⟩,⟨⟨(R u84 Z894 84),(R (R (R (R Z5594 u32 32) u96 96) u100 100) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1874,Z6500,Z1874,Z1874⟩,⟨(R u121 Z3048 121),Z7668,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4771 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4778,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z904 84),(R (R Z5600 u32 32) u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1894,(R Z6528 u116 116),Z1894,Z1894⟩,⟨(R u121 Z3059 121),(R Z7703 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4928,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1114,Z5762,Z1114,Z1114⟩,⟨(R u108 Z2166 108),Z6769,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3422⟩,⟨⟨(R Z519 u15 15),(R (R Z5242 u32 32) u96 96),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1343,(R Z6094 u116 116),Z1343,Z1343⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6953,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,Z3620⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5442 u32 32) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1574 u15 15) u32 32),Z6302,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7220,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3837⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4807,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z969 u67 67) u87 87),(R (R (R Z5621 u32 32) u96 96) u117 117),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1954,Z6592,Z1954,Z1954⟩,⟨(R u126 Z3207 126),(R Z7780 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4968,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),(R Z5833 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2241,Z6841,Z2241,Z2241⟩,Z3458⟩,⟨⟨Z558,Z5312,Z558,Z558⟩,⟨Z1381,Z6144,Z1381,Z1381⟩,⟨(R Z2556 u117 117),Z6992,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3672⟩,⟨⟨Z704,Z5487,Z704,Z704⟩,⟨(R u65 Z1703 65),Z6360,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7300,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,(R (R Z3997 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4837 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z5649 u32 32) u96 96) u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1992 7),Z6672,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3318⟩,⟨⟨Z443,(R Z4996 u100 100),Z443,Z443⟩,⟨(R u57 Z1250 57),Z5980,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2330,(R Z6876 u116 116),Z2330,Z2330⟩,Z3521⟩,⟨⟨(R u108 Z588 108),(R Z5353 u100 100),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u84 Z1422 84),Z6194,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2623,Z7048,Z2623,Z2623⟩,Z3722⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R (R Z5520 u32 32) u96 96),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1773,Z6408,Z1773,Z1773⟩,⟨(R u121 Z2954 121),Z7491,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4369 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4864 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5701 u100 100),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u57 Z2099 57),Z6726,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3359⟩,⟨⟨Z484,Z5207,Z484,Z484⟩,⟨(R (R Z1310 u30 30) u58 58),Z6028,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u126 Z2394 126),Z6900,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3572⟩,⟨⟨(R u79 Z629 79),(R Z5419 u100 100),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1487,Z6244,Z1487,Z1487⟩,⟨Z2665,Z7112,Z2665,Z2665⟩,Z3786⟩,⟨⟨(R u65 Z854 65),Z5565,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u34 Z1822 34),Z6456,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u57 Z3019 57),Z7598,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4786 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z915,(R (R Z5606 u32 32) u96 96),Z915,Z915⟩,⟨(R (R Z1919 u69 69) u103 103),Z6542,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u64 Z3089 64),(R Z7739 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4946,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,Z5778,Z1121,Z1121⟩,⟨Z2200,Z6784,Z2200,Z2200⟩,Z3428⟩,⟨⟨(R u79 Z526 79),(R Z5253 u100 100),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1349,Z6108,Z1349,Z1349⟩,⟨(R (R u112 Z2504 112) u128 128),Z6965,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,Z3642⟩,⟨⟨Z684,(R Z5449 u100 100),Z684,Z684⟩,⟨(R u79 Z1591 79),Z6316,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2825,Z7252,Z2825,Z2825⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4815,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1001 84),(R (R Z5627 u32 32) u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1966,Z6632,Z1966,Z1966⟩,⟨Z3211,(R Z7796 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),Z5954,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z6849,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,Z3472⟩,⟨⟨Z574,(R (R Z5327 u32 32) u96 96),Z574,Z574⟩,⟨Z1389,(R Z6162 u116 116),Z1389,Z1389⟩,⟨(R u34 Z2576 34),Z6998,(R u34 Z2576 34),(R u34 Z2576 34)⟩,Z3691⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5502,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u34 Z1718 34),Z6368,(R u34 Z1718 34),(R u34 Z1718 34)⟩,⟨(R u57 Z2939 57),Z7357,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4043⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4841 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z5655 u100 100),Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z6688,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3323⟩,⟨⟨Z456,Z5015,Z456,Z456⟩,⟨(R u121 Z1268 121),Z5990,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2345,Z6886,Z2345,Z2345⟩,Z3531⟩,⟨⟨(R u108 Z592 108),Z5371,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u84 Z1434 84),Z6208,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2637,Z7072,Z2637,Z2637⟩,Z3738⟩,⟨⟨(R u112 Z797 112),(R Z5530 u100 100),(R u112 Z797 112),(R u112 Z797 112)⟩,⟨Z1788,Z6416,Z1788,Z1788⟩,⟨(R u121 Z2958 121),(R Z7520 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4431 u32 32) u96 96)⟩⟩,⟨⟨⟨Z247,Z4874,Z247,Z247⟩,⟨Z1082,Z5715,Z1082,Z1082⟩,⟨(R u121 Z2115 121),Z6738,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3376⟩,⟨⟨Z488,Z5220,Z488,Z488⟩,⟨Z1317,Z6040,Z1317,Z1317⟩,⟨Z2415,(R Z6915 u116 116),Z2415,Z2415⟩,Z3585⟩,⟨⟨(R u79 Z638 79),(R Z5427 u117 117),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1498,Z6260,Z1498,Z1498⟩,⟨Z2680,Z7132,Z2680,Z2680⟩,Z3800⟩,⟨⟨Z869,(R Z5583 u117 117),Z869,Z869⟩,⟨(R u34 Z1830 34),Z6472,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u57 Z3030 57),Z7633,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4740⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4793,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),(R (R Z5611 u32 32) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6560,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7753,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4952,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1126,(R Z5792 u117 117),Z1126,Z1126⟩,⟨(R Z2213 u44 44),Z6811,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3443⟩,⟨⟨Z546,Z5266,Z546,Z546⟩,⟨Z1364,Z6118,Z1364,Z1364⟩,⟨(R u57 Z2518 57),Z6977,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3649⟩,⟨⟨Z692,Z5467,Z692,Z692⟩,⟨(R (R Z1601 u87 87) u96 96),Z6332,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2840,(R Z7263 u116 116),Z2840,Z2840⟩,Z3863⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z4827 u32 32) u96 96),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u84 Z1008 84),(R (R Z5638 u32 32) u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1974,(R Z6646 u116 116),Z1974,Z1974⟩,⟨Z3231,(R Z7825 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4983 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5962,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u112 (R u108 Z2287 108) 112),Z6863,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,Z3491⟩,⟨⟨(R u108 Z579 108),(R (R Z5343 u32 32) u96 96),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1393,Z6174,Z1393,Z1393⟩,⟨(R (R Z2610 u98 98) u116 116),Z7008,(R (R Z2610 u98 98) u116 116),(R (R Z2610 u98 98) u116 116)⟩,Z3708⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5510 u32 32) u96 96),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u34 Z1726 34),Z6382,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u57 Z2946 57),Z7428,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4203 u32 32) u96 96)⟩⟩,⟨⟨⟨Z152,Z4853,Z152,Z152⟩,⟨Z1046,(R Z5670 u100 100),Z1046,Z1046⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6710 u116 116),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,Z3328⟩,⟨⟨Z462,Z5027,Z462,Z462⟩,⟨(R u121 Z1276 121),Z6004,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2380 126),Z6890,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3548⟩,⟨⟨Z606,Z5381,Z606,Z606⟩,⟨Z1447,Z6222,Z1447,Z1447⟩,⟨Z2657,(R Z7080 u116 116),Z2657,Z2657⟩,Z3757⟩,⟨⟨(R u1 Z823 1),(R Z5538 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,Z6430,Z1805,Z1805⟩,⟨(R u121 Z2962 121),Z7578,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4455 u32 32) u96 96) u117 117)⟩⟩,⟨⟨⟨Z268,(R Z4890 u117 117),Z268,Z268⟩,⟨(R (R Z1102 u30 30) u54 54),Z5731,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),(R Z6746 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3384⟩,⟨⟨Z492,Z5227,Z492,Z492⟩,⟨Z1328,Z6056,Z1328,Z1328⟩,⟨(R u112 Z2428 112),Z6926,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3594⟩,⟨⟨Z652,(R (R Z5432 u32 32) u96 96),Z652,Z652⟩,⟨(R u126 Z1536 126),Z6284,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2692 u20 20) u56 56),Z7158,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z3806⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5590 u32 32) u96 96) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1843 u44 44),(R Z6488 u116 116),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u121 Z3045 121),Z7646,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4798,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R (R Z5616 u32 32) u96 96),Z943,Z943⟩,⟨(R u34 Z1931 34),Z6568,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u126 Z3199 126),(R Z7761 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4961,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),(R Z5812 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2222 108),Z6832,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3449⟩,⟨⟨Z551,Z5283,Z551,Z551⟩,⟨Z1372,Z6128,Z1372,Z1372⟩,⟨(R u121 Z2541 121),Z6982,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3663⟩,⟨⟨Z700,Z5480,Z700,Z700⟩,⟨(R u1 Z1672 1),Z6346,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2907 120),Z7278,(R u120 Z2907 120),(R u120 Z2907 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4832 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z5643 u32 32) u96 96) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1984 7),Z6656,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3261 u128 128),(R Z7846 u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4989 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5972,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6869,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3503⟩,⟨⟨Z583,(R (R (R Z5348 u32 32) u96 96) u117 117),Z583,Z583⟩,⟨Z1404,Z6182,Z1404,Z1404⟩,⟨Z2617,(R Z7025 u116 116),Z2617,Z2617⟩,Z3715⟩,⟨⟨Z758,(R (R Z5515 u32 32) u96 96),Z758,Z758⟩,⟨(R u34 Z1736 34),(R Z6394 u116 116),(R u34 Z1736 34),(R u34 Z1736 34)⟩,⟨(R u121 Z2950 121),Z7448,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4267 u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4859,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5685 u100 100),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u57 Z2086 57),Z6716,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3352⟩,⟨⟨Z478,Z5050,Z478,Z478⟩,⟨Z1282,Z6020,Z1282,Z1282⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6895,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3566⟩,⟨⟨(R Z621 u15 15),(R Z5408 u117 117),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6230,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2661 u116 116),Z7092,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3778⟩,⟨⟨(R u65 Z847 65),(R Z5555 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z6444 u116 116),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7592,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4499 u100 100) u117 117)⟩⟩,⟨⟨⟨Z293,(R Z4899 u117 117),Z293,Z293⟩,⟨Z1107,Z5752,Z1107,Z1107⟩,⟨Z2131,Z6757,Z2131,Z2131⟩,Z3390⟩,⟨⟨(R Z514 u15 15),(R (R Z5237 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1338,Z6076,Z1338,Z1338⟩,⟨(R u112 (R u79 Z2434 79) 112),Z6940,(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,Z3609⟩,⟨⟨Z663,(R (R Z5437 u32 32) u96 96),Z663,Z663⟩,⟨(R Z1547 u96 96),Z6294,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7192,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3825⟩,⟨⟨Z899,(R (R (R Z5596 u32 32) u96 96) u100 100),Z899,Z899⟩,⟨Z1879,Z6508,Z1879,Z1879⟩,⟨(R u121 Z3055 121),Z7688,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4772 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4779,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z905 84),(R (R Z5602 u32 32) u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1895,Z6532,Z1895,Z1895⟩,⟨(R u121 Z3060 121),Z7713,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z298 u69 69),Z4935,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1116,Z5766,Z1116,Z1116⟩,⟨(R u108 Z2175 108),Z6774,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3424⟩,⟨⟨(R u79 Z520 79),(R (R (R Z5243 u32 32) u96 96) u117 117),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1344,(R Z6096 u116 116),Z1344,Z1344⟩,⟨(R u112 (R u108 Z2491 108) 112),Z6956,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,Z3633⟩,⟨⟨Z679,(R Z5443 u100 100),Z679,Z679⟩,⟨(R (R Z1577 u15 15) u32 32),Z6304,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u126 Z2815 126),Z7248,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3840⟩⟩,⟨⟨⟨Z35,(R Z4809 u117 117),Z35,Z35⟩,⟨(R u84 Z997 84),(R (R Z5623 u32 32) u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1959,(R Z6594 u116 116),Z1959,Z1959⟩,⟨(R u126 Z3208 126),Z7781,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4971,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R Z5834 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6842,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,Z3469⟩,⟨⟨Z560,(R (R Z5314 u32 32) u96 96),Z560,Z560⟩,⟨Z1384,Z6148,Z1384,Z1384⟩,⟨Z2560,Z6994,Z2560,Z2560⟩,Z3675⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5495 u117 117),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u65 Z1704 65),Z6362,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7322,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R (R Z3999 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4838 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R (R Z5652 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6680,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3319⟩,⟨⟨Z450,(R Z4997 u100 100),Z450,Z450⟩,⟨(R u57 Z1251 57),Z5982,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2336,(R Z6881 u116 116),Z2336,Z2336⟩,Z3524⟩,⟨⟨Z589,(R Z5361 u100 100),Z589,Z589⟩,⟨Z1423,Z6196,Z1423,Z1423⟩,⟨Z2632,(R Z7051 u116 116),Z2632,Z2632⟩,Z3733⟩,⟨⟨(R u79 Z785 79),(R Z5521 u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1779,Z6410,Z1779,Z1779⟩,⟨(R u121 Z2955 121),Z7502,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4371 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4866,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R (R Z5703 u100 100) u117 117),Z1076,Z1076⟩,⟨(R u57 Z2100 57),Z6731,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3372⟩,⟨⟨Z485,(R (R Z5209 u32 32) u96 96),Z485,Z485⟩,⟨(R (R Z1311 u30 30) u58 58),Z6030,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2401,Z6907,Z2401,Z2401⟩,Z3575⟩,⟨⟨Z632,Z5420,Z632,Z632⟩,⟨Z1495,Z6248,Z1495,Z1495⟩,⟨Z2668,Z7118,Z2668,Z2668⟩,Z3789⟩,⟨⟨(R u65 Z856 65),Z5576,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1824,Z6460,Z1824,Z1824⟩,⟨(R u57 Z3020 57),Z7602,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4787 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R (R Z5607 u32 32) u96 96),Z917,Z917⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6544,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7748,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),Z4947,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1123,Z5781,Z1123,Z1123⟩,⟨Z2207,(R Z6791 u116 116),Z2207,Z2207⟩,Z3430⟩,⟨⟨Z529,(R Z5256 u100 100),Z529,Z529⟩,⟨Z1351,Z6112,Z1351,Z1351⟩,⟨Z2507,Z6972,Z2507,Z2507⟩,Z3644⟩,⟨⟨Z686,(R (R Z5450 u100 100) u117 117),Z686,Z686⟩,⟨Z1592,Z6324,Z1592,Z1592⟩,⟨Z2836,(R Z7255 u116 116),Z2836,Z2836⟩,Z3860⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z4822 u117 117),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u84 Z1002 84),(R (R (R Z5628 u32 32) u96 96) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1971 u98 98),Z6634,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u64 Z3219 64),Z7818,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4980 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z5956,Z1182,Z1182⟩,⟨(R u108 Z2278 108),Z6851,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3473⟩,⟨⟨Z575,(R (R (R Z5340 u32 32) u96 96) u100 100),Z575,Z575⟩,⟨Z1390,(R Z6164 u116 116),Z1390,Z1390⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6999 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3692⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5504 u117 117),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u34 Z1720 34),Z6374,(R u34 Z1720 34),(R u34 Z1720 34)⟩,⟨(R u57 Z2940 57),(R Z7390 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4843 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,(R Z5658 u100 100),Z1038,Z1038⟩,⟨Z2030,(R Z6702 u116 116),Z2030,Z2030⟩,Z3325⟩,⟨⟨Z459,Z5016,Z459,Z459⟩,⟨(R u121 Z1270 121),Z5992,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2346,Z6887,Z2346,Z2346⟩,Z3545⟩,⟨⟨Z593,Z5376,Z593,Z593⟩,⟨(R u84 Z1435 84),Z6212,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2651,Z7073,Z2651,Z2651⟩,Z3739⟩,⟨⟨Z811,Z5532,Z811,Z811⟩,⟨Z1789,Z6422,Z1789,Z1789⟩,⟨(R u121 Z2959 121),Z7522,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4447 u32 32) u96 96)⟩⟩,⟨⟨⟨Z262,(R Z4879 u117 117),Z262,Z262⟩,⟨Z1088,Z5716,Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z6739,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3378⟩,⟨⟨Z489,Z5221,Z489,Z489⟩,⟨Z1320,Z6044,Z1320,Z1320⟩,⟨Z2418,Z6920,Z2418,Z2418⟩,Z3589⟩,⟨⟨(R u79 Z641 79),Z5429,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1499,Z6268,Z1499,Z1499⟩,⟨(R (R Z2688 u20 20) u56 56),(R Z7135 u116 116),(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,Z3801⟩,⟨⟨Z881,(R (R (R Z5587 u32 32) u96 96) u100 100),Z881,Z881⟩,⟨(R u34 Z1831 34),Z6476,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u57 Z3032 57),(R Z7641 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R (R Z5612 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1924,(R Z6562 u116 116),Z1924,Z1924⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7754,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4953 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1127,Z5794,Z1127,Z1127⟩,⟨(R Z2214 u44 44),Z6813,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3445⟩,⟨⟨Z547,Z5269,Z547,Z547⟩,⟨Z1365,Z6120,Z1365,Z1365⟩,⟨(R u57 Z2522 57),Z6979,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3651⟩,⟨⟨Z695,Z5471,Z695,Z695⟩,⟨Z1659,Z6340,Z1659,Z1659⟩,⟨(R Z2850 u56 56),Z7273,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4828 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1010 84),(R (R (R Z5639 u32 32) u96 96) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1975 u98 98),(R Z6648 u116 116),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z3258 u128 128),Z7834,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4985 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5964,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6864,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,Z3498⟩,⟨⟨Z580,(R (R Z5344 u32 32) u96 96),Z580,Z580⟩,⟨Z1394,Z6176,Z1394,Z1394⟩,⟨(R Z2611 u98 98),Z7016,(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3710⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5511 u32 32) u96 96),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u34 Z1729 34),Z6384,(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨(R u57 Z2947 57),Z7444,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4207 u100 100)⟩⟩,⟨⟨⟨Z159,Z4854,Z159,Z159⟩,⟨Z1047,(R Z5671 u100 100),Z1047,Z1047⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6712 u116 116),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3333⟩,⟨⟨Z469,Z5031,Z469,Z469⟩,⟨(R u121 Z1277 121),Z6008,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2382 126),Z6891,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3550⟩,⟨⟨Z609,Z5388,Z609,Z609⟩,⟨Z1461,Z6224,Z1461,Z1461⟩,⟨Z2658,Z7083,Z2658,Z2658⟩,Z3763⟩,⟨⟨(R u65 Z840 65),Z5540,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6432,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u121 Z2963 121),Z7588,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4463 u32 32) u96 96)⟩⟩,⟨⟨⟨Z269,Z4892,Z269,Z269⟩,⟨Z1103,Z5738,Z1103,Z1103⟩,⟨(R u121 Z2125 121),Z6749,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3385⟩,⟨⟨Z493,(R Z5231 u117 117),Z493,Z493⟩,⟨Z1331,Z6060,Z1331,Z1331⟩,⟨(R u112 Z2430 112),Z6936,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3595⟩,⟨⟨Z653,(R (R Z5433 u32 32) u96 96),Z653,Z653⟩,⟨(R u126 Z1544 126),(R Z6286 u116 116),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2735,(R Z7161 u116 116),Z2735,Z2735⟩,Z3818⟩,⟨⟨(R Z888 u20 20),(R (R (R Z5592 u32 32) u96 96) u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1871,Z6492,Z1871,Z1871⟩,⟨(R u121 Z3046 121),(R Z7650 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z945 84),(R (R Z5617 u32 32) u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u34 Z1937 34),Z6576,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u126 Z3204 126),(R Z7766 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4964,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R Z5824 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2223 108),Z6833,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3451⟩,⟨⟨Z552,Z5284,Z552,Z552⟩,⟨Z1373,Z6130,Z1373,Z1373⟩,⟨(R u121 Z2542 121),Z6986,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3666⟩,⟨⟨Z701,Z5483,Z701,Z701⟩,⟨(R u65 Z1698 65),Z6348,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2908 120),(R Z7281 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4833 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5645 u32 32) u96 96),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1986 7),Z6664,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3263⟩,⟨⟨(R u65 Z430 65),(R (R Z4990 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),Z5974,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6871,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3505⟩,⟨⟨(R u108 Z585 108),(R (R Z5350 u32 32) u96 96),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1410,Z6184,Z1410,Z1410⟩,⟨Z2619,Z7038,Z2619,Z2619⟩,Z3716⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z5516 u32 32) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u34 Z1738 34),(R Z6396 u116 116),(R u34 Z1738 34),(R u34 Z1738 34)⟩,⟨(R u121 Z2951 121),(R Z7451 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4271⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4860,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5686 u100 100),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u57 Z2089 57),Z6721,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3353⟩,⟨⟨Z479,(R Z5052 u117 117),Z479,Z479⟩,⟨Z1288,(R Z6022 u116 116),Z1288,Z1288⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6896,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3568⟩,⟨⟨(R Z623 u15 15),(R Z5413 u117 117),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6232,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2662 u116 116),Z7097,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3780⟩,⟨⟨(R u65 Z849 65),Z5558,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6446,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7594,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4505 u100 100)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4900 u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1108,Z5755,Z1108,Z1108⟩,⟨Z2136,Z6759,Z2136,Z2136⟩,Z3412⟩,⟨⟨(R Z515 u15 15),(R (R Z5238 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1339,Z6080,Z1339,Z1339⟩,⟨(R u112 (R u79 Z2437 79) 112),Z6947,(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,Z3610⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5438 u32 32) u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1553,Z6296,Z1553,Z1553⟩,⟨(R (R Z2744 u54 54) u61 61),Z7193,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3830⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5597 u32 32) u96 96) u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1885,Z6512,Z1885,Z1885⟩,⟨(R u121 Z3056 121),Z7690,(R u121 Z3056 121),(R u121 Z3056 121)⟩,Z4773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4782,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z906 84),(R (R Z5603 u32 32) u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1897,Z6534,Z1897,Z1897⟩,⟨Z3069,Z7734,Z3069,Z3069⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4939 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1118,Z5774,Z1118,Z1118⟩,⟨(R Z2187 u98 98),(R Z6777 u116 116),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3425⟩,⟨⟨Z522,(R (R Z5245 u32 32) u96 96),Z522,Z522⟩,⟨Z1346,Z6100,Z1346,Z1346⟩,⟨(R u112 (R u108 Z2493 108) 112),(R Z6957 u116 116),(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,Z3635⟩,⟨⟨Z680,(R Z5445 u100 100),Z680,Z680⟩,⟨(R (R Z1578 u15 15) u32 32),Z6308,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u126 Z2816 126),Z7250,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z998 84),(R (R Z5624 u32 32) u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1960,(R Z6596 u116 116),Z1960,Z1960⟩,⟨(R u126 Z3209 126),(R Z7785 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4973,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),Z5856,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2271 108),Z6843,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3470⟩,⟨⟨Z563,(R Z5315 u100 100),Z563,Z563⟩,⟨Z1387,Z6152,Z1387,Z1387⟩,⟨(R u34 Z2563 34),Z6995,(R u34 Z2563 34),(R u34 Z2563 34)⟩,Z3689⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5497,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R Z1706 u98 98),Z6364,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7337,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,Z4027⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4839 u100 100),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1025,(R Z5653 u100 100),Z1025,Z1025⟩,⟨(R u7 Z1995 7),(R Z6682 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3321⟩,⟨⟨Z452,(R Z5000 u100 100),Z452,Z452⟩,⟨(R u57 Z1254 57),Z5984,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2342,Z6884,Z2342,Z2342⟩,Z3527⟩,⟨⟨(R u108 Z590 108),Z5363,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u84 Z1428 84),Z6198,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2634,Z7059,Z2634,Z2634⟩,Z3735⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5523 u100 100),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1782,Z6412,Z1782,Z1782⟩,⟨(R u121 Z2956 121),(R Z7510 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4421 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4867,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R Z5707 u100 100),Z1077,Z1077⟩,⟨(R u57 Z2102 57),Z6732,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3373⟩,⟨⟨Z486,(R Z5210 u100 100),Z486,Z486⟩,⟨(R (R Z1313 u30 30) u58 58),Z6032,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2412,Z6911,Z2412,Z2412⟩,Z3581⟩,⟨⟨Z635,Z5423,Z635,Z635⟩,⟨Z1496,Z6252,Z1496,Z1496⟩,⟨Z2669,Z7128,Z2669,Z2669⟩,Z3791⟩,⟨⟨Z859,(R Z5577 u117 117),Z859,Z859⟩,⟨Z1825,Z6466,Z1825,Z1825⟩,⟨(R u57 Z3021 57),(R Z7603 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4738 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4788,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,(R (R Z5608 u32 32) u96 96),Z932,Z932⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6548,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7749,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z310 7),Z4950,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1124,(R Z5784 u117 117),Z1124,Z1124⟩,⟨(R Z2210 u44 44),Z6801,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3437⟩,⟨⟨(R u79 Z538 79),Z5258,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1358,Z6114,Z1358,Z1358⟩,⟨(R u57 Z2509 57),Z6975,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3645⟩,⟨⟨Z689,Z5456,Z689,Z689⟩,⟨(R u79 Z1595 79),Z6328,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2837,Z7258,Z2837,Z2837⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4824,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1004 84),(R (R Z5630 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1972 u98 98),Z6636,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u64 Z3220 64),Z7820,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4981 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5958,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z6854 u116 116),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,Z3475⟩,⟨⟨(R u108 Z576 108),(R (R Z5341 u32 32) u96 96),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1391,Z6168,Z1391,Z1391⟩,⟨(R (R Z2607 u98 98) u116 116),Z7002,(R (R Z2607 u98 98) u116 116),(R (R Z2607 u98 98) u116 116)⟩,Z3696⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5505 u117 117),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u34 Z1723 34),Z6376,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u57 Z2941 57),Z7413,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4197⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4847 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,(R Z5661 u100 100),Z1041,Z1041⟩,⟨(R Z2052 u48 48),(R Z6704 u116 116),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3326⟩,⟨⟨Z460,Z5019,Z460,Z460⟩,⟨(R u121 Z1271 121),Z5996,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2347,Z6888,Z2347,Z2347⟩,Z3546⟩,⟨⟨Z599,Z5377,Z599,Z599⟩,⟨(R u84 Z1440 84),Z6214,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2652,Z7075,Z2652,Z2652⟩,Z3754⟩,⟨⟨(R u1 Z814 1),Z5533,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,Z6424,Z1790,Z1790⟩,⟨(R u121 Z2960 121),(R Z7537 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4451 u32 32) u96 96)⟩⟩,⟨⟨⟨Z265,Z4881,Z265,Z265⟩,⟨(R (R Z1098 u30 30) u54 54),Z5723,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),Z6742,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3380⟩,⟨⟨Z490,(R (R Z5222 u32 32) u96 96),Z490,Z490⟩,⟨Z1322,Z6048,Z1322,Z1322⟩,⟨(R (R Z2425 u15 15) u48 48),Z6923,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3591⟩,⟨⟨Z644,Z5430,Z644,Z644⟩,⟨(R u126 Z1533 126),Z6272,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7143 u116 116),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3803⟩,⟨⟨Z882,(R (R (R Z5588 u32 32) u96 96) u100 100),Z882,Z882⟩,⟨(R u34 Z1834 34),Z6484,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u57 Z3033 57),Z7643,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4795 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),(R (R (R Z5613 u32 32) u96 96) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u34 Z1925 34),(R Z6564 u116 116),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u126 Z3197 126),(R Z7757 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4954 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1128,Z5795,Z1128,Z1128⟩,⟨(R u108 Z2219 108),Z6822,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3446⟩,⟨⟨Z548,Z5275,Z548,Z548⟩,⟨Z1368,Z6124,Z1368,Z1368⟩,⟨(R u57 Z2524 57),(R Z6980 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3658⟩,⟨⟨Z696,Z5473,Z696,Z696⟩,⟨(R u34 (R u1 Z1663 1) 34),(R Z6342 u116 116),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨(R u120 Z2856 120),(R Z7276 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z4829 u32 32) u96 96),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u84 Z1013 84),(R (R Z5641 u32 32) u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1976 u98 98),Z6650,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z3259 u128 128),(R Z7835 u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4986 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z5968,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨Z2295,Z6866,Z2295,Z2295⟩,Z3500⟩,⟨⟨(R u108 Z581 108),(R (R Z5346 u32 32) u96 96),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1397,Z6178,Z1397,Z1397⟩,⟨(R (R Z2612 u98 98) u116 116),(R Z7020 u116 116),(R (R Z2612 u98 98) u116 116),(R (R Z2612 u98 98) u116 116)⟩,Z3712⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5512 u32 32) u96 96),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u34 Z1734 34),Z6390,(R u34 Z1734 34),(R u34 Z1734 34)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7446,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4211⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4855 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1049,(R Z5678 u100 100),Z1049,Z1049⟩,⟨(R u120 (R u112 Z2070 112) 120),Z6713,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,Z3337⟩,⟨⟨Z472,Z5034,Z472,Z472⟩,⟨(R u121 Z1279 121),Z6010,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2384 126),Z6892,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3563⟩,⟨⟨Z618,(R Z5404 u117 117),Z618,Z618⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6226 u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2659,Z7084,Z2659,Z2659⟩,Z3775⟩,⟨⟨(R u65 Z843 65),Z5543,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6440,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u121 Z2964 121),Z7590,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4467 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,Z4893,Z270,Z270⟩,⟨Z1104,Z5741,Z1104,Z1104⟩,⟨(R u121 Z2126 121),Z6754,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3386⟩,⟨⟨Z503,(R (R (R Z5235 u32 32) u96 96) u100 100),Z503,Z503⟩,⟨Z1336,Z6062,Z1336,Z1336⟩,⟨(R u112 (R u79 Z2431 79) 112),Z6937,(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,Z3606⟩,⟨⟨Z654,(R (R Z5434 u32 32) u96 96),Z654,Z654⟩,⟨(R u126 Z1545 126),(R Z6288 u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7165 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3823⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5593 u32 32) u96 96) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1873,Z6496,Z1873,Z1873⟩,⟨(R u121 Z3047 121),(R Z7658 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4800 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z947 84),(R (R Z5619 u32 32) u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6580,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z3205 126),(R Z7768 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4966 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R Z5828 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2224 108),Z6834,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3454⟩,⟨⟨Z554,Z5290,Z554,Z554⟩,⟨Z1377,Z6132,Z1377,Z1377⟩,⟨(R u121 Z2547 121),Z6987,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3670⟩,⟨⟨Z702,(R Z5484 u117 117),Z702,Z702⟩,⟨(R u65 Z1700 65),Z6352,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2914 120),(R Z7285 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3983⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4834 u32 32) u96 96) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5646 u32 32) u96 96),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1987 7),(R Z6666 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z436,(R Z4991 u100 100),Z436,Z436⟩,⟨(R u57 Z1242 57),Z5976,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6872 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3506⟩,⟨⟨Z586,(R (R Z5351 u32 32) u96 96),Z586,Z586⟩,⟨(R (R Z1415 u20 20) u32 32),Z6188,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2620,Z7043,Z2620,Z2620⟩,Z3718⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R (R Z5517 u32 32) u96 96) u117 117),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1765,Z6400,Z1765,Z1765⟩,⟨(R u121 Z2952 121),(R Z7472 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4291⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4862,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5697 u100 100),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u57 Z2095 57),Z6724,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3355⟩,⟨⟨Z480,Z5056,Z480,Z480⟩,⟨Z1291,(R Z6024 u116 116),Z1291,Z1291⟩,⟨(R u126 Z2391 126),Z6898,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3569⟩,⟨⟨(R Z625 u15 15),(R Z5414 u117 117),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1475,Z6236,Z1475,Z1475⟩,⟨(R Z2663 u116 116),Z7107,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3783⟩,⟨⟨(R u65 Z851 65),Z5561,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u34 Z1819 34),Z6448,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7595 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4531⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4924 u32 32) u96 96),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1110,(R Z5757 u117 117),Z1110,Z1110⟩,⟨(R u34 Z2145 34),(R Z6762 u116 116),(R u34 Z2145 34),(R u34 Z2145 34)⟩,Z3413⟩,⟨⟨Z517,(R (R Z5239 u32 32) u96 96),Z517,Z517⟩,⟨Z1340,Z6082,Z1340,Z1340⟩,⟨Z2439,Z6949,Z2439,Z2439⟩,Z3611⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5439 u32 32) u96 96) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1564,Z6298,Z1564,Z1564⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7200 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3833⟩,⟨⟨(R u84 Z902 84),(R (R Z5598 u32 32) u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1888,Z6524,Z1888,Z1888⟩,⟨(R u121 Z3057 121),Z7691,(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30993 ok30993)
