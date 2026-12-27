import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s22206 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 963869285632622644) (lf 548869) (lf 548869)) (node (lf 125906229436549) (lf 125356405981236) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449747535) (lf 7453250300183650320406) (lf 7449747535) (lf 7449747535)) (lf 132507192058031)) (node (node (lf 80999653353768227677749252) (lf 15436144742) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 131955086458956) (lf 7449485359) (lf 7449485359)) (node (lf 119311441649815) (lf 7453376409769309945894) (lf 119311441649815) (lf 119311441649815)) (lf 16577781975)) (node (node (lf 83417800140907063963435012) (lf 8412490002516081475612) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120623129) (lf 1103509463195516966) (lf 8120623129) (lf 8120623129)) (lf 1826911) (lf 3293467)) (node (node (lf 711654513434574986) (lf 8412553061706957799468) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377182341) (lf 7969660049559096819724) (lf 125908377182341) (lf 125908377182341)) (lf 131407143526567) (lf 3506533))) (node (node (node (lf 1335435) (lf 1026920779659116598) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 8486466144289054965814) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12396644407632502292496) (lf 8191327228716233981974) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 132507057856689)) (node (node (lf 1695889) (lf 9150359763266782461976) (lf 1695889) (lf 1695889)) (node (lf 7583703085) (lf 9150621005030519259220) (lf 7583703085) (lf 7583703085)) (node (lf 53332287348761) (lf 7453367404769078444074) (lf 53332287348761) (lf 53332287348761)) (lf 1007677)) (node (node (lf 7822230220957885309074) (lf 7822239228152575868956) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094124061) (lf 7453160220494521352200) (lf 4094124061) (lf 4094124061)) (lf 1585320401457315920) (lf 3522869)) (node (node (lf 1302559) (lf 9150548925446248644652) (lf 1302559) (lf 1302559)) (node (lf 8486466157489704943750) (lf 7453232280287582666764) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 66528037642341) (lf 3252619))) (node (node (node (lf 11074084997) (lf 963886877818667092) (lf 11074084997) (lf 11074084997)) (node (lf 860209) (lf 116560715481146) (lf 860209) (lf 860209)) (node (lf 6107619411) (lf 8191327230915257237530) (lf 6107619411) (lf 6107619411)) (lf 811091)) (node (node (lf 5436219409) (lf 8412535036313332006936) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 9150666042126304673878) (lf 12282388643) (lf 12282388643)) (node (lf 15101272277) (lf 7674755366246876266558) (lf 15101272277) (lf 15101272277)) (lf 3195139)) (node (node (lf 118209782145171) (lf 8412670146501176623132) (lf 118209782145171) (lf 118209782145171)) (node (lf 2105535) (lf 7453232278088559411208) (lf 2105535) (lf 2105535)) (lf 15504007363) (lf 3195211)) (node (node (lf 1302685) (lf 8486340042399976734772) (lf 1302685) (lf 1302685)) (node (lf 1044953874766020804) (lf 7453223277486374420500) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 16040681643) (lf 702645113813434392))) (node (node (node (lf 1630343) (lf 14362402902) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 9150539935839179931724) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406084) (lf 8560289139485441769508) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 958549)) (node (node (lf 12013707411) (lf 9150548914451132366872) (lf 12013707411) (lf 12013707411)) (node (lf 4228309015) (lf 131956428636256) (lf 4228309015) (lf 4228309015)) (node (lf 6241869909) (lf 8560262138778398425162) (lf 6241869909) (lf 6241869909)) (lf 3211535)) (node (node (lf 5972893705) (lf 131951865233436) (lf 5972893705) (lf 5972893705)) (node (lf 55531042086981) (lf 7969903241739952013320) (lf 55531042086981) (lf 55531042086981)) (lf 9003056068993060733092) (lf 3359067)) (node (node (lf 11476983971) (lf 8855392017465150701620) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 8560226080294565445652) (lf 44535388872717) (lf 44535388872717)) (lf 1941709) (lf 10201686040)))) (node (node (node (node (lf 548883) (lf 1116991672695062580) (lf 548883) (lf 548883)) (node (lf 1026919682161262724) (lf 131953475846196) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14027448523) (lf 8560081966206000955414) (lf 14027448523) (lf 14027448523)) (lf 1974385)) (node (node (lf 112711552966797) (lf 16643981319) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 8855401042256591503444) (lf 4228243495) (lf 4228243495)) (node (lf 135804653068487) (lf 7969903258232626429990) (lf 135804653068487) (lf 135804653068487)) (lf 2039929)) (node (node (lf 99516339626131) (lf 6862999529118679597084) (lf 99516339626131) (lf 99516339626131)) (node (lf 991257) (lf 7231754255613330292744) (lf 991257) (lf 991257)) (lf 123710025162959) (lf 3227943)) (node (node (lf 15944730714125) (lf 7822338316140471222316) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687883331) (lf 6051207673089068548108) (lf 56630687883331) (lf 56630687883331)) (lf 135805189808295) (lf 3424615))) (node (node (node (lf 1597603) (lf 1080963975187660854) (lf 1597603) (lf 1597603)) (node (lf 401447) (lf 123157516910646) (lf 401447) (lf 401447)) (node (lf 15101206735) (lf 7453232287984164061210) (lf 15101206735) (lf 15101206735)) (lf 9445818464107210014896)) (node (node (lf 1302663) (lf 7896017195049270280216) (lf 1302663) (lf 1302663)) (node (lf 11879686289) (lf 136353669906516) (lf 11879686289) (lf 11879686289)) (node (lf 66526426865689) (lf 8560199070791429079082) (lf 66526426865689) (lf 66526426865689)) (lf 14020074998952721350716)) (node (node (lf 1237015) (lf 8412553052910864777244) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 8559964864919107715080) (lf 1564735) (lf 1564735)) (lf 15101305049) (lf 3277119)) (node (node (lf 4228112407) (lf 8855446056262632734764) (lf 4228112407) (lf 4228112407)) (node (lf 14027382921) (lf 7453340366678639755276) (lf 14027382921) (lf 14027382921)) (lf 13282196226605860044900) (lf 3473785))) (node (node (node (lf 13221601413) (lf 1117009264881107028) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 12482986042) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134467) (lf 7305658340891777351716) (lf 14430134467) (lf 14430134467)) (lf 2007267)) (node (node (lf 14026940557) (lf 7822338305145354944536) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 1117015860944044122) (lf 1482805) (lf 1482805)) (node (lf 136903762026649) (lf 8781560010671462629438) (lf 136903762026649) (lf 136903762026649)) (lf 3482023)) (node (node (lf 7896026202252887867526) (lf 9150548916650155622428) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4765294659) (lf 8560036922513145774088) (lf 4765294659) (lf 4765294659)) (lf 1876069) (lf 3211601)) (node (node (lf 1843357) (lf 7896125296833490157620) (lf 1843357) (lf 1843357)) (node (lf 1044953874766020744) (lf 7674611227969055965204) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 130857723052202) (lf 954846692946640920))) (node (node (node (lf 10268844169) (lf 1026943869403299936) (lf 10268844169) (lf 10268844169)) (node (lf 97318390292645) (lf 117661435084876) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834291348) (lf 7305703377987562766374) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2007253)) (node (node (lf 14161207443) (lf 9150593950447406153752) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 126459138850916) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321741) (lf 8560289168072744091736) (lf 6510321741) (lf 6510321741)) (lf 3326223)) (node (node (lf 10268893321) (lf 7822230229749414133804) (lf 10268893321) (lf 10268893321)) (node (lf 15369543875) (lf 8560289124092278980616) (lf 15369543875) (lf 15369543875)) (lf 61029942616135) (lf 3277151)) (node (node (lf 8338730055520019054755) (lf 8486466143189543338036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301325) (lf 7453178242589612261398) (lf 121510062301325) (lf 121510062301325)) (lf 16175177901) (lf 954848891969896476)))) (node (node (node (node (lf 1138821) (lf 837769595577647158) (lf 1138821) (lf 1138821)) (node (lf 100617059360931) (lf 8265060179407863906358) (lf 100617059360931) (lf 100617059360931)) (node (lf 13893198023) (lf 7453367393773962166294) (lf 13893198023) (lf 13893198023)) (lf 13577312605488510992464)) (node (node (lf 7527046286980976582794) (lf 6715317487938654404632) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 1117009263874228308) (lf 16040468655) (lf 16040468655)) (node (lf 9076770979996205891734) (lf 7969930279830390702118) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905775456473)) (node (node (lf 99516071190661) (lf 810733700873879580) (lf 99516071190661) (lf 99516071190661)) (node (lf 94905178115550791936065562) (lf 6051198663690790535176) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 123160269275294) (lf 3195179)) (node (node (lf 10537361557) (lf 9150503889449974857772) (lf 10537361557) (lf 10537361557)) (node (lf 12027736550504854511622) (lf 8191029985643268849676) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 9076843046387410583718) (lf 3342703))) (node (node (node (lf 4630585349) (lf 12214919222) (lf 4630585349) (lf 4630585349)) (node (lf 860199) (lf 126456051843126) (lf 860199) (lf 860199)) (node (lf 14027432081) (lf 7453250302382673575962) (lf 14027432081) (lf 14027432081)) (lf 9445818463007429755056)) (node (node (lf 1695903) (lf 8855247886883911794712) (lf 1695903) (lf 1695903)) (node (lf 3691421747) (lf 8412724221582542372950) (lf 3691421747) (lf 3691421747)) (node (lf 123709622509781) (lf 8560145030894435418160) (lf 123709622509781) (lf 123709622509781)) (lf 140753864851676)) (node (node (lf 84023517546404981246148614) (lf 7822338307344378200092) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819325103) (lf 6493992579054663139336) (lf 12819325103) (lf 12819325103)) (lf 6913040483) (lf 3547567)) (node (node (lf 1302679) (lf 125355869110316) (lf 1302679) (lf 1302679)) (node (lf 14027366537) (lf 7674521155976508391444) (lf 14027366537) (lf 14027366537)) (lf 136905372803303) (lf 3375485))) (node (node (node (lf 7231862348606289805445) (lf 1008923973335646294) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745468587) (lf 125356808634426) (lf 11745468587) (lf 11745468587)) (node (lf 102762974726248130400632900) (lf 8560036937906308562980) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023635)) (node (node (lf 1450129) (lf 8265096191712208519192) (lf 1450129) (lf 1450129)) (node (lf 99517816152213) (lf 1117024657037197402) (lf 99517816152213) (lf 99517816152213)) (node (lf 52233044189259) (lf 8560199086184591867974) (lf 52233044189259) (lf 52233044189259)) (lf 3227913)) (node (node (lf 1677910037) (lf 1116978477548650524) (lf 1677910037) (lf 1677910037)) (node (lf 13624713411) (lf 8560081958509419560968) (lf 13624713411) (lf 13624713411)) (lf 107598678076773038304034852) (lf 3391829)) (node (node (lf 1008893188419813520) (lf 8855355988668131672116) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 13893214411) (lf 7453277320681902964756) (lf 13893214411) (lf 13893214411)) (lf 7584194661) (lf 1008889888475185176))) (node (node (node (lf 352267) (lf 15033491552) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 9150593979034708475980) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106488855) (lf 8560081975002093977638) (lf 48934106488855) (lf 48934106488855)) (lf 8121147479)) (node (node (lf 1220629) (lf 9150620972045170425880) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161174) (lf 9150666050922397696102) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 6241755165) (lf 3211543)) (node (node (lf 14563877013) (lf 8855247897879028072492) (lf 14563877013) (lf 14563877013)) (node (lf 15369609413) (lf 6124985642184786214924) (lf 15369609413) (lf 15369609413)) (lf 108203214782563847118798918) (lf 3408225)) (node (node (lf 6778429477) (lf 1116991671688183860) (lf 6778429477) (lf 6778429477)) (node (lf 8707800064226900869260) (lf 7010501420816051503126) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1957999) (lf 10470121500)))) (node (node (node (node (lf 1204359) (lf 963870384875814966) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 8265096208204882935862) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714439) (lf 7674755344256643710998) (lf 16040714439) (lf 16040714439)) (lf 132507192107217)) (node (node (lf 1187979) (lf 6715389545532692463640) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 9150593983432754987092) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348821) (lf 8560289140584953397286) (lf 53332287348821) (lf 53332287348821)) (lf 1121531563521933528)) (node (node (lf 117110136348821) (lf 9150395794262824747036) (lf 117110136348821) (lf 117110136348821)) (node (lf 104466155389082) (lf 7674512142180183867400) (lf 104466155389082) (lf 104466155389082)) (lf 53332690018385) (lf 3391789)) (node (node (lf 14832345237) (lf 8855392013067104190508) (lf 14832345237) (lf 14832345237)) (node (lf 14430101703) (lf 7231862344203410636812) (lf 14430101703) (lf 14430101703)) (lf 62129454243941) (lf 3482023))) (node (node (node (lf 2483200005) (lf 12483387450) (lf 2483200005) (lf 2483200005)) (node (lf 303113) (lf 112162668904506) (lf 303113) (lf 303113)) (node (lf 8855446076609906966672) (lf 8560181047596826542106) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 974931)) (node (node (lf 1140957193) (lf 7527091320773662916632) (lf 1140957193) (lf 1140957193)) (node (lf 12550840499) (lf 8486529212276024311894) (lf 12550840499) (lf 12550840499)) (node (lf 15101272279) (lf 8560199074089963962416) (lf 15101272279) (lf 15101272279)) (lf 17248952545)) (node (node (lf 118207768879251) (lf 112160655638556) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911309471) (lf 8191093033839028895752) (lf 105015911309471) (lf 105015911309471)) (lf 1876195) (lf 3227975)) (node (node (lf 12819095707) (lf 100067638165556) (lf 12819095707) (lf 12819095707)) (node (lf 15638143185) (lf 8559982885914686996500) (lf 15638143185) (lf 15638143185)) (lf 16175145189) (lf 3473789))) (node (node (node (lf 581639) (lf 1035945571099918422) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 136351925076026) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510330785989) (lf 8560081973902582349860) (lf 121510330785989) (lf 121510330785989)) (lf 1728691)) (node (node (lf 1812111379) (lf 8265105198911463276568) (lf 1812111379) (lf 1812111379)) (node (lf 134152566636692) (lf 125359358771296) (lf 134152566636692) (lf 134152566636692)) (node (lf 104576584825608357357961242) (lf 8560289158177139441734) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244301)) (node (node (lf 5972893719) (lf 125354795368476) (lf 5972893719) (lf 5972893719)) (node (lf 14161633475) (lf 7674728314962298044424) (lf 14161633475) (lf 14161633475)) (lf 128108474179749) (lf 3539285)) (node (node (lf 11208532131) (lf 954862083089530932) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 7453367392674450538516) (lf 1679437) (lf 1679437)) (lf 7315693613) (lf 1080947482513244184))) (node (node (node (lf 1400971) (lf 1117018061242564708) (lf 1400971) (lf 1400971)) (node (lf 1062944631225090188) (lf 125358016593996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441748167) (lf 8560145025396877279270) (lf 119311441748167) (lf 119311441748167)) (lf 7986667575)) (node (node (lf 46731190542357) (lf 136349643374616) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421721) (lf 1103463281961631756) (lf 3691421721) (lf 3691421721)) (lf 14832804045) (lf 3326231)) (node (node (lf 85231410240267290920763402) (lf 7527091331768779194412) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15369543813) (lf 7231790286609372577804) (lf 15369543813) (lf 15369543813)) (lf 128108608643239) (lf 3375461)) (node (node (lf 125906229436579) (lf 8855446060660679245876) (lf 125906229436579) (lf 125906229436579)) (node (lf 1695823) (lf 7453232285785140805654) (lf 1695823) (lf 1695823)) (lf 16175194343) (lf 819754097288069172))))) (node (node (node (node (node (lf 155659) (lf 1008905281637974068) (lf 155659) (lf 155659)) (node (lf 810742502000967812) (lf 9150620987438333214772) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5302214727) (lf 8191120063133374562326) (lf 5302214727) (lf 5302214727)) (lf 16040911055)) (node (node (lf 81000833945388945089052676) (lf 15436177510) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 136353133035596) (lf 3154468903) (lf 3154468903)) (node (lf 122609976631495) (lf 7969885243834116915238) (lf 122609976631495) (lf 122609976631495)) (lf 16577781943)) (node (node (lf 86321931657363) (lf 8486276978811053899804) (lf 86321931657363) (lf 86321931657363)) (node (lf 434201) (lf 1044926381270302758) (lf 434201) (lf 434201)) (lf 53332690034775) (lf 3391773)) (node (node (lf 837756402579759242) (lf 8486340038001930223660) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8412670172895966150788) (lf 8191020978444014092300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 127008828350631) (lf 3539301))) (node (node (node (lf 1597579) (lf 1026920779927552054) (lf 1597579) (lf 1597579)) (node (lf 3288653861) (lf 9150548930943806783542) (lf 3288653861) (lf 3288653861)) (node (lf 12396716465226540220432) (lf 8560262110191096102934) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 141303419314353)) (node (node (lf 1302667) (lf 94568200896536) (lf 1302667) (lf 1302667)) (node (lf 7583703057) (lf 126458065109076) (lf 7583703057) (lf 7583703057)) (node (lf 66526426882073) (lf 7453376411968333201450) (lf 66526426882073) (lf 66526426882073)) (lf 958525)) (node (node (lf 7822230218758660702340) (lf 8264961085922410414108) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094074925) (lf 7674521149379438624776) (lf 4094074925) (lf 4094074925)) (lf 1585320401323098192) (lf 3359035)) (node (node (lf 2080595991) (lf 117659287601196) (lf 2080595991) (lf 2080595991)) (node (lf 15637995717) (lf 8191102043237306908684) (lf 15637995717) (lf 15637995717)) (lf 7584161893) (lf 3408249))) (node (node (node (lf 13221568645) (lf 1008922873824018516) (lf 13221568645) (lf 13221568645)) (node (lf 860169) (lf 8265105217603160948794) (lf 860169) (lf 860169)) (node (lf 14430150867) (lf 8560262112390119358490) (lf 14430150867) (lf 14430150867)) (lf 811059)) (node (node (lf 9731940489) (lf 9150404799263056248856) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 131955757547606) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930389) (lf 7969903271426765963326) (lf 136904298930389) (lf 136904298930389)) (lf 3260675)) (node (node (lf 118209782210711) (lf 9150539909450900865052) (lf 118209782210711) (lf 118209782210711)) (node (lf 2105521) (lf 7674593206973476683784) (lf 2105521) (lf 2105521)) (lf 15504007331) (lf 3391821)) (node (node (lf 1302681) (lf 9150422829054728552500) (lf 1302681) (lf 1302681)) (node (lf 972891882010476680) (lf 7453232284685629177876) (lf 972891882010476680) (lf 972891882010476680)) (lf 15235375275) (lf 810731504870522904))) (node (node (node (lf 1122313) (lf 14362435670) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 116561923440716) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9003002018649834406036) (lf 7453250308979743342630) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 958517)) (node (node (lf 14161191059) (lf 117657945423896) (lf 14161191059) (lf 14161191059)) (node (lf 3691307031) (lf 136354475212896) (lf 3691307031) (lf 3691307031)) (node (lf 6241869901) (lf 8560262142076933308496) (lf 6241869901) (lf 6241869901)) (lf 3244303)) (node (node (lf 10268893333) (lf 136349911810076) (lf 10268893333) (lf 10268893333)) (node (lf 11953940561512599404548) (lf 8191264170624869285896) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 9003074083391570215076) (lf 3391835)) (node (node (lf 12013854883) (lf 9150539922645040398388) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114947140) (lf 8191327227616722354196) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1941677) (lf 810733703893778460)))) (node (node (node (node (lf 548899) (lf 1116991672963498036) (lf 548899) (lf 548899)) (node (lf 1026919682631049348) (lf 136351522422836) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14027448519) (lf 7453340372176197894166) (lf 14027448519) (lf 14027448519)) (lf 62129856913489)) (node (node (lf 6346382602072256233604) (lf 16644104312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 9150548947436481200212) (lf 11879702699) (lf 11879702699)) (node (lf 9076798002144061571270) (lf 8191264187117543702566) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8121147481)) (node (node (lf 117110136283283) (lf 7527082315773431414812) (lf 117110136283283) (lf 117110136283283)) (node (lf 1531963) (lf 7453115184498247565320) (lf 1531963) (lf 1531963)) (lf 123160269340878) (lf 3309863)) (node (node (lf 33537051025429) (lf 918828888023990316) (lf 33537051025429) (lf 33537051025429)) (node (lf 12027664488512300269574) (lf 7231799293808627335180) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9076870068535266394310) (lf 3309929))) (node (node (node (lf 7158066364012550996100) (lf 1080963975456096310) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288653833) (lf 8486529194683838267446) (lf 3288653833) (lf 3288653833)) (node (lf 16174948559) (lf 7969741122048971030554) (lf 16174948559) (lf 16174948559)) (lf 8892402629997261095088)) (node (node (lf 1433735) (lf 810731501850624024) (lf 1433735) (lf 1433735)) (node (lf 16174686381) (lf 1026938369496268886) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769369) (lf 8781559999676346351658) (lf 66526963769369) (lf 66526963769369)) (lf 2105581)) (node (node (lf 47832447000599) (lf 8486340029205837201436) (lf 47832447000599) (lf 47832447000599)) (node (lf 11732412989545260630046) (lf 7453178234893030866952) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15101305041) (lf 3309887)) (node (node (lf 6375596055) (lf 123156845821996) (lf 6375596055) (lf 6375596055)) (node (lf 15638143175) (lf 6051207677487115059220) (lf 15638143175) (lf 15638143175)) (lf 132506789404901) (lf 3506553))) (node (node (node (lf 11074183301) (lf 1117009265149542484) (lf 11074183301) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 9150593969139103825978) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14430134419) (lf 7453232293481722200100) (lf 14430134419) (lf 14430134419)) (lf 2007251)) (node (node (lf 1187977) (lf 8412634115505134338072) (lf 1187977) (lf 1187977)) (node (lf 3557187605) (lf 15033172058) (lf 3557187605) (lf 3557187605)) (node (lf 16711950553) (lf 8560226103384309628990) (lf 16711950553) (lf 16711950553)) (lf 3514795)) (node (node (lf 7896026205551489900678) (lf 117658213859356) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 5033730115) (lf 7453250292487068925960) (lf 5033730115) (lf 5033730115)) (lf 59930430971941) (lf 3244369)) (node (node (lf 1253521) (lf 918833286070501428) (lf 1253521) (lf 1253521)) (node (lf 1044953874766004360) (lf 8191120062033862934548) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 129757540335786) (lf 963853892201398296))) (node (node (node (lf 684626317392527492) (lf 1035951068658057312) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95119232770189) (lf 1117004865827717196) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 7453277330577507614758) (lf 1761367) (lf 1761367)) (lf 2007221)) (node (node (lf 12013756563) (lf 123155503644696) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 9150666049822886068324) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321693) (lf 8781695136252470034526) (lf 6510321693) (lf 6510321693)) (lf 3178773)) (node (node (lf 14563877015) (lf 7896017206044386557996) (lf 14563877015) (lf 14563877015)) (node (lf 117111747289283) (lf 5534689831825006821388) (lf 117111747289283) (lf 117111747289283)) (lf 61029942616103) (lf 3318163)) (node (node (lf 1351717) (lf 117659824472116) (lf 1351717) (lf 1351717)) (node (lf 130306155323533) (lf 8191048005539336503318) (lf 130306155323533) (lf 130306155323533)) (lf 15906676941) (lf 963856091493089308)))) (node (node (node (node (lf 1204357) (lf 918834388870463542) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 8855355989767643299894) (lf 127005338427555) (lf 127005338427555)) (node (lf 14966972619) (lf 7674728322658879438870) (lf 14966972619) (lf 14966972619)) (lf 13577312605488510992432)) (node (node (lf 7527046286980775231620) (lf 8412417942723020161048) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 14227816532) (lf 11745452199) (lf 11745452199)) (node (lf 9076798002144061472918) (lf 8191291208715307974694) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445854497302812360920)) (node (node (lf 117108257235077) (lf 8264952078723155656732) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911276699) (lf 6124985639985762959368) (lf 105015911276699) (lf 105015911276699)) (lf 1008928926440472734) (lf 3244331)) (node (node (lf 10537361549) (lf 112161729380396) (lf 10537361549) (lf 10537361549)) (node (lf 13893165251) (lf 8559964867118130970636) (lf 13893165251) (lf 13893165251)) (lf 9076870068535266164902) (lf 3408241))) (node (node (node (lf 1409392645) (lf 12214951990) (lf 1409392645) (lf 1409392645)) (node (lf 7046750217) (lf 131953610063926) (lf 7046750217) (lf 7046750217)) (node (lf 16175079633) (lf 7453277323980437848090) (lf 16175079633) (lf 16175079633)) (lf 974965)) (node (node (lf 1695919) (lf 9150395792063801491480) (lf 1695919) (lf 1695919)) (node (lf 3959857203) (lf 8855446079352376918102) (lf 3959857203) (lf 3959857203)) (node (lf 14564384981) (lf 7453367408067613327408) (lf 14564384981) (lf 14564384981)) (lf 17249018097)) (node (node (lf 84023517546408279848181766) (lf 8265060165114212745244) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819325087) (lf 7231862342004387381256) (lf 12819325087) (lf 12819325087)) (lf 6913024067) (lf 3178821)) (node (node (lf 1564831) (lf 9150666019036560490540) (lf 1564831) (lf 1564831)) (node (lf 15638143173) (lf 7969669061156398088212) (lf 15638143173) (lf 15638143173)) (lf 16175145191) (lf 3391869))) (node (node (node (lf 73735) (lf 1008923973604081750) (lf 73735) (lf 73735)) (node (lf 11611234467) (lf 126456320278586) (lf 11611234467) (lf 11611234467)) (node (lf 102762974726248130400632852) (lf 7453250307880231714852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2023603)) (node (node (lf 1712273) (lf 8412670144302153367576) (lf 1712273) (lf 1712273)) (node (lf 134152566751396) (lf 16107044954) (lf 134152566751396) (lf 134152566751396)) (node (lf 52232909905995) (lf 8191291226307494019142) (lf 52232909905995) (lf 52232909905995)) (lf 3260681)) (node (node (lf 48929945346069) (lf 8412724189696705167388) (lf 48929945346069) (lf 48929945346069)) (node (lf 14161584323) (lf 7453340364479616499720) (lf 14161584323) (lf 14161584323)) (lf 128108474425509) (lf 3424597)) (node (node (lf 1335331) (lf 9150503893848021368884) (lf 1335331) (lf 1335331)) (node (lf 13758980291) (lf 8560081965106489327636) (lf 13758980291) (lf 13758980291)) (lf 7584194637) (lf 1026904286984699928))) (node (node (node (lf 614411) (lf 15033524320) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 123158993305676) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641372183) (lf 8781442903887011250214) (lf 52232641372183) (lf 52232641372183)) (lf 8121147447)) (node (node (lf 46731190509587) (lf 126454038577176) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107986125593821334) (lf 131956831289446) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15101305045) (lf 3227927)) (node (node (lf 14563877001) (lf 9150395803058917769260) (lf 14563877001) (lf 14563877001)) (node (lf 13758931077) (lf 6272559594774731063308) (lf 13758931077) (lf 13758931077)) (lf 108203214782563847118798886) (lf 3440993)) (node (node (lf 55528894341157) (lf 12080332852) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854109071898132620) (lf 7453223278585886048278) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129856897103) (lf 810742499986800684)))) (node (node (node (node (lf 1335431) (lf 100064886997046) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 9150539923744552026166) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845519) (lf 8560199059796312801302) (lf 16040845519) (lf 16040845519)) (lf 132507192074449)) (node (node (lf 1187975) (lf 7527046284777389129752) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 123159530176596) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 8781650069469870669862) (lf 66526426882133) (lf 66526426882133)) (lf 1153058410180968664)) (node (node (lf 117110136283269) (lf 98966515908636) (lf 117110136283269) (lf 117110136283269)) (node (lf 102816283967642) (lf 7969660047360073564168) (lf 102816283967642) (lf 102816283967642)) (lf 12986944728738600517712) (lf 3457325)) (node (node (lf 14832345229) (lf 9150539918246993887276) (lf 14832345229) (lf 14832345229)) (node (lf 15503843527) (lf 7453223273088327909388) (lf 15503843527) (lf 15503843527)) (lf 7047274597) (lf 3359091))) (node (node (node (lf 4630683653) (lf 1026932874555457612) (lf 4630683653) (lf 4630683653)) (node (lf 860197) (lf 7896161328929044070458) (lf 860197) (lf 860197)) (node (lf 1728595) (lf 7674755346455666966554) (lf 1728595) (lf 1728595)) (lf 1007715)) (node (node (lf 3288473613) (lf 7822239225953552613400) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 125358687682646) (lf 12148170915) (lf 12148170915)) (node (lf 16711885015) (lf 8560262124484747264048) (lf 16711885015) (lf 16711885015)) (lf 2105585)) (node (node (lf 100615985504407) (lf 7896161312436369653788) (lf 100615985504407) (lf 100615985504407)) (node (lf 860289795624386718) (lf 8560027915313891016712) (lf 860289795624386718) (lf 860289795624386718)) (lf 15369789635) (lf 3260743)) (node (node (lf 12819095703) (lf 7896044232040197341236) (lf 12819095703) (lf 12819095703)) (node (lf 14564335753) (lf 6125057704176870785044) (lf 14564335753) (lf 14564335753)) (lf 16712016101) (lf 3506557))) (node (node (node (lf 1122439) (lf 1035945571368353878) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 8265096220299510841420) (lf 1417261) (lf 1417261)) (node (lf 121510330785941) (lf 7453340379872779288612) (lf 121510330785941) (lf 121510330785941)) (lf 1108019663920054450)) (node (node (lf 1812127763) (lf 8412679151501408124952) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 9150621011627589025888) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 8781650087062056714310) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293453)) (node (node (lf 1677893641) (lf 9150620974244193681436) (lf 1677893641) (lf 1677893641)) (node (lf 15235375299) (lf 8191246156226359771144) (lf 15235375299) (lf 15235375299)) (lf 130307497435301) (lf 3359063)) (node (node (lf 11476967587) (lf 8265096207105371308084) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 7674728321559367811092) (lf 44535388921925) (lf 44535388921925)) (lf 7315497005) (lf 1116976279532273688))) (node (node (node (lf 1663115) (lf 15301959780) (lf 1663115) (lf 1663115)) (node (lf 1062946280693858444) (lf 9150621000632472748108) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311441748119) (lf 7453367402570055188518) (lf 119311441748119) (lf 119311441748119)) (lf 16712130791)) (node (node (lf 46732801155093) (lf 6641602571436743295004) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120623157) (lf 1044925281758674980) (lf 8120623157) (lf 8120623157)) (lf 14832803997) (lf 3162395)) (node (node (lf 102815008792731) (lf 8855256905078282829868) (lf 102815008792731) (lf 102815008792731)) (node (lf 125908377247941) (lf 7305577262904345001996) (lf 125908377247941) (lf 125908377247941)) (lf 131407277777063) (lf 3391845)) (node (node (lf 99517413499013) (lf 123157382692916) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436465227) (lf 7969741119849947774998) (lf 5436465227) (lf 5436465227)) (lf 16175194319) (lf 819754097556504628))))) (node (node (node (node (node (lf 548875) (lf 1026919680147488820) (lf 548875) (lf 548875)) (node (lf 1026919682631049378) (lf 126455917625396) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 6375989319) (lf 8560054944608236683286) (lf 6375989319) (lf 6375989319)) (lf 16040911023)) (node (node (lf 81000834017446539126980612) (lf 1117024658312331376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 8265105231896812109908) (lf 4228243499) (lf 4228243499)) (node (lf 122609976631447) (lf 8191246172719034187814) (lf 122609976631447) (lf 122609976631447)) (lf 16577650871)) (node (node (lf 99516071190675) (lf 9150359765465805717532) (lf 99516071190675) (lf 99516071190675)) (node (lf 991285) (lf 1103492970789290026) (lf 991285) (lf 991285)) (lf 105784551419033653416149022) (lf 3440925)) (node (node (lf 837755303000948874) (lf 9150422824656682041388) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1630279) (lf 8559955859918876213260) (lf 1630279) (lf 1630279)) (lf 135805726941383) (lf 3359079))) (node (node (node (lf 1335443) (lf 1035927978913873974) (lf 1335443) (lf 1335443)) (node (lf 319525) (lf 117659958689846) (lf 319525) (lf 319525)) (node (lf 12396716473473078771728) (lf 8560289131788860375062) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 132506789224625)) (node (node (lf 1433739) (lf 7527082313574408159256) (lf 1433739) (lf 1433739)) (node (lf 11879702701) (lf 9150666041026793046100) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769429) (lf 8560181056392919564330) (lf 66526963769429) (lf 66526963769429)) (lf 892989)) (node (node (lf 7822230220957683957892) (lf 100066027552796) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074909) (lf 7969669054559328321544) (lf 4094074909) (lf 4094074909)) (lf 15101321433) (lf 3162431)) (node (node (lf 4228112411) (lf 11543461932) (lf 4228112411) (lf 4228112411)) (node (lf 13356277897) (lf 8560036924712169029644) (lf 13356277897) (lf 13356277897)) (lf 8121032805) (lf 3424633))) (node (node (node (lf 10000375941) (lf 1008922874092453972) (lf 10000375941) (lf 10000375941)) (node (lf 10920940892388130586632) (lf 9150548933142830039098) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 14295916739) (lf 6494001601647080685604) (lf 14295916739) (lf 14295916739)) (lf 111830139851395718072385586)) (node (node (lf 1187981) (lf 100065759117336) (lf 1187981) (lf 1187981)) (node (lf 12550824099) (lf 136353804124246) (lf 12550824099) (lf 12550824099)) (node (lf 16711885013) (lf 8191264200311683235902) (lf 16711885013) (lf 16711885013)) (lf 3318163)) (node (node (lf 6715326495144419672198) (lf 116558702215196) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17181425840) (lf 7969741112153366380552) (lf 17181425840) (lf 17181425840)) (lf 1859779) (lf 3490125)) (node (node (lf 1286297) (lf 102266661453876) (lf 1286297) (lf 1286297)) (node (lf 1044949476048404616) (lf 8560036929110215540756) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 130857723248842) (lf 819738704125280280))) (node (node (node (lf 9739988966106397196292) (lf 1106010) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90673421238057828838834188) (lf 8412679180088710447180) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9002984002601856041108) (lf 8560054953404329705510) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2040053)) (node (node (lf 10403111059) (lf 10201284632) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 8855473108646722584676) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869853) (lf 8560289163674697580624) (lf 6241869853) (lf 6241869853)) (lf 3260687)) (node (node (lf 84122774184073) (lf 6862999537914772619308) (lf 84122774184073) (lf 84122774184073)) (node (lf 13758931139) (lf 8191291192222633558024) (lf 13758931139) (lf 13758931139)) (lf 9003074085041038983332) (lf 3440987)) (node (node (lf 15235080355) (lf 116560312827956) (lf 15235080355) (lf 15235080355)) (node (lf 112713566560397) (lf 8560262109091584475156) (lf 112713566560397) (lf 112713566560397)) (lf 16175177957) (lf 819740903148535836)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12080701492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912663591) (lf 102266795671606) (lf 6912663591) (lf 6912663591)) (node (lf 14966989007) (lf 8191210135125922136086) (lf 14966989007) (lf 14966989007)) (lf 62129856716849)) (node (node (lf 7526974222789667537028) (lf 16643981323) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 117661971955796) (lf 11879702695) (lf 11879702695)) (node (lf 8191327264458147414166) (lf 8560199068592405823526) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8121032793)) (node (node (lf 99516339658901) (lf 7822230220953321111580) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638576050203) (lf 7674476113383164837896) (lf 34638576050203) (lf 34638576050203)) (lf 1008928926440472734) (lf 3408169)) (node (node (lf 10478164998020038606868) (lf 8412634126500250615852) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12027736546106338197510) (lf 7453160222693544607756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9076870068535266394278) (lf 3285391))) (node (node (node (lf 872488965) (lf 1116992772206690358) (lf 872488965) (lf 872488965)) (node (lf 7046832167) (lf 8855464076158700388406) (lf 7046832167) (lf 7046832167)) (node (lf 15101206733) (lf 8191102050933888303130) (lf 15101206733) (lf 15101206733)) (lf 9445818464107209818288)) (node (node (lf 1695879) (lf 8264952076524132401176) (lf 1695879) (lf 1695879)) (node (lf 16174686353) (lf 1117010363385856086) (lf 16174686353) (lf 16174686353)) (node (lf 12691900403601495457816) (lf 8560262121186212380714) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 2105565)) (node (node (lf 84022336846697872777953286) (lf 9150422815860589019164) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1432179319744348190) (lf 7969687068957837836296) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 9445746397716005191888) (lf 3326271)) (node (node (lf 6375858207) (lf 8855464070661142249516) (lf 6375858207) (lf 6375858207)) (node (lf 15637995657) (lf 6124994653782087483412) (lf 15637995657) (lf 15637995657)) (lf 136904835916005) (lf 3187075))) (node (node (node (lf 13221666949) (lf 14228185172) (lf 13221666949) (lf 13221666949)) (node (lf 10994520702001000833034) (lf 123157785346106) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 963886882651390098) (lf 7969741127546529169444) (lf 963886882651390098) (lf 963886882651390098)) (lf 2007219)) (node (node (lf 11879456905) (lf 112160387203096) (lf 11879456905) (lf 11879456905)) (node (lf 3557072917) (lf 15301640282) (lf 3557072917) (lf 3557072917)) (node (lf 16711884953) (lf 8560262132181328658494) (lf 16711884953) (lf 16711884953)) (lf 3178761)) (node (node (lf 7896026205551422750854) (lf 1008892084881145884) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5033746499) (lf 7453277314084833198088) (lf 5033746499) (lf 5033746499)) (lf 107598678076773038304280644) (lf 3342673)) (node (node (lf 1843353) (lf 8265060178308352278580) (lf 1843353) (lf 1843353)) (node (lf 1663051) (lf 8560054943508725055508) (lf 1663051) (lf 1663051)) (lf 130857051963562) (lf 963853892469833752))) (node (node (node (lf 106507) (lf 1117015861950873696) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 8412724216084984234060) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775721031) (lf 7969786164642314584102) (lf 52232775721031) (lf 52232775721031)) (lf 2023543)) (node (node (lf 14161240211) (lf 125354526933016) (lf 14161240211) (lf 14161240211)) (node (lf 855784546461073558) (lf 131956697071716) (lf 855784546461073558) (lf 855784546461073558)) (lf 6241820749) (lf 3195157)) (node (node (lf 119307280507017) (lf 8264952087519248678956) (lf 119307280507017) (lf 119307280507017)) (node (lf 125908377182403) (lf 5682263784414951669772) (lf 125908377182403) (lf 125908377182403)) (lf 57731273252903) (lf 3342687)) (node (node (lf 3557138469) (lf 1008905279020679220) (lf 3557138469) (lf 3557138469)) (node (lf 8707854109071898132676) (lf 8559982887014198624278) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906676909) (lf 1116978478823964700)))) (node (node (node (node (lf 1335429) (lf 954863185621057590) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 112162400469046) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714443) (lf 8191246163922941165590) (lf 16040714443) (lf 16040714443)) (lf 13577312605488510795824)) (node (node (lf 385041) (lf 9150287705672744402968) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 8412724220483030745172) (lf 12819226795) (lf 12819226795)) (node (lf 9076798001593970114710) (lf 8560226090190170095654) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153058410315284712)) (node (node (lf 117110136316053) (lf 8412526031313100505116) (lf 117110136316053) (lf 117110136316053)) (node (lf 104466155454634) (lf 6493920521460625080328) (lf 104466155454634) (lf 104466155454634)) (lf 122609909481630) (lf 3260715)) (node (node (lf 14832345243) (lf 7896161321232462676012) (lf 14832345243) (lf 14832345243)) (node (lf 14430036163) (lf 7453178237092054122508) (lf 14430036163) (lf 14430036163)) (lf 9076870067985174806694) (lf 3441009))) (node (node (node (lf 2483134469) (lf 1116994971498381370) (lf 2483134469) (lf 2483134469)) (node (lf 401445) (lf 136351656640566) (lf 401445) (lf 401445)) (node (lf 15101206673) (lf 7453340374375221149722) (lf 15101206673) (lf 15101206673)) (lf 1007735)) (node (node (lf 7600842271574581133446) (lf 98966247473176) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 9150593984532266614870) (lf 3959873587) (lf 3959873587)) (node (lf 136903762043093) (lf 7453376415266868084784) (lf 136903762043093) (lf 136903762043093)) (lf 17249018081)) (node (node (lf 84023517546408279781031942) (lf 8412634117704157593628) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819292335) (lf 7453223270889304653832) (lf 12819292335) (lf 12819292335)) (lf 6913024035) (lf 3195205)) (node (node (lf 1826975) (lf 136350985551916) (lf 1826975) (lf 1826975)) (node (lf 14564237449) (lf 8559964871516177481748) (lf 14564237449) (lf 14564237449)) (lf 16712016103) (lf 3416479))) (node (node (node (lf 188423) (lf 1026938371845161046) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 9150666026733141884986) (lf 12550774955) (lf 12550774955)) (node (lf 102762974726246480931749908) (lf 7453277329477995986980) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1859795)) (node (node (lf 14027202705) (lf 9150539907251877609496) (lf 14027202705) (lf 14027202705)) (node (lf 134152566751380) (lf 16643981402) (lf 134152566751380) (lf 134152566751380)) (node (lf 52232909840411) (lf 8560226107782356140102) (lf 52232909840411) (lf 52232909840411)) (lf 3178765)) (node (node (lf 1677910025) (lf 9150593952646429409308) (lf 1677910025) (lf 1677910025)) (node (lf 15235326147) (lf 8560145008904202862600) (lf 15235326147) (lf 15235326147)) (lf 125909316706469) (lf 3473749)) (node (node (lf 2885984291) (lf 112162266251316) (lf 2885984291) (lf 2885984291)) (node (lf 13893198019) (lf 7453340371076686266388) (lf 13893198019) (lf 13893198019)) (lf 7584194605) (lf 1026904287253135384))) (node (node (node (lf 1155211) (lf 1035953267681312868) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907620) (lf 8855464088253328293964) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215151174) (lf 7453340380972290916390) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986798679)) (node (node (lf 46732801122323) (lf 9150666008041444212760) (lf 46732801122323) (lf 46732801122323)) (node (lf 1107989974220062870) (lf 136354877866086) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15101305037) (lf 3277079)) (node (node (lf 972861642219094152) (lf 98967589650476) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15369674949) (lf 6493920523659648335884) (lf 15369674949) (lf 15369674949)) (lf 108203214755541699262988326) (lf 3490145)) (node (node (lf 99517413499043) (lf 8412724202890844700724) (lf 99517413499043) (lf 99517413499043)) (node (lf 8707854107422429315212) (lf 8560027923010472411158) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856897071) (lf 963864887586111532)))) (node (node (node (node (lf 1597575) (lf 1008906381149601846) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 116560447045686) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1712209) (lf 8191291199919214952470) (lf 1712209) (lf 1712209)) (lf 132507192074417)) (node (node (lf 1302673) (lf 7895981166252251250712) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 9150611997831264501844) (lf 16040583343) (lf 16040583343)) (node (lf 48934106603545) (lf 7453277332776530870314) (lf 48934106603545) (lf 48934106603545)) (lf 1007707)) (node (node (lf 6641530511650192507012) (lf 6863008536317934354460) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094124085) (lf 6124994647185017716744) (lf 4094124085) (lf 4094124085)) (lf 1585320401457348696) (lf 3522861)) (node (node (lf 121506572181645) (lf 116559775957036) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503909063) (lf 8191093036038052151308) (lf 15503909063) (lf 15503909063)) (lf 7584161895) (lf 3424627))) (node (node (node (lf 9463472261) (lf 1117004867103031372) (lf 9463472261) (lf 9463472261)) (node (lf 7046733833) (lf 8265096210403906191418) (lf 7046733833) (lf 7046733833)) (node (lf 5839167571) (lf 7969903251635556663322) (lf 5839167571) (lf 5839167571)) (lf 1007699)) (node (node (lf 5435957261) (lf 7896026202248525037592) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 9150621006130030886998) (lf 12148170899) (lf 12148170899)) (node (lf 14564384921) (lf 8560289146082511536176) (lf 14564384921) (lf 14564384921)) (lf 2105569)) (node (node (lf 118208171548823) (lf 954848888949997596) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564849) (lf 6494001586253917896712) (lf 1564849) (lf 1564849)) (lf 15369789603) (lf 3293511)) (node (node (lf 14966579351) (lf 8264979113515059462196) (lf 14966579351) (lf 14966579351)) (node (lf 15638077577) (lf 6272631656766815633428) (lf 15638077577) (lf 15638077577)) (lf 16712081641) (lf 3539325))) (node (node (node (lf 1237127) (lf 1117010364392734806) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 8412670172889455689804) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510599237781) (lf 8560145024297365651492) (lf 121510599237781) (lf 121510599237781)) (lf 991349)) (node (node (lf 10134659219) (lf 8486466127796380549144) (lf 10134659219) (lf 10134659219)) (node (lf 3691405335) (lf 126458870415456) (lf 3691405335) (lf 3691405335)) (node (lf 1810525) (lf 8781695123058330501190) (lf 1810525) (lf 1810525)) (lf 3326221)) (node (node (lf 48929945329673) (lf 126454307012636) (lf 48929945329673) (lf 48929945329673)) (node (lf 8338874188302428700867) (lf 8560181037701221892104) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9003074085041039229124) (lf 3277145)) (node (node (lf 12013838499) (lf 8412670159695316156468) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 8560181044298291658772) (lf 44535388921869) (lf 44535388921869)) (lf 1974509) (lf 1116976279800709144))) (node (node (node (lf 1155085) (lf 1080990363466727526) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 126457528238156) (lf 3288719403) (lf 3288719403)) (node (lf 122610110881943) (lf 7969876236634862157862) (lf 122610110881943) (lf 122610110881943)) (lf 16712130775)) (node (node (lf 46732801187861) (lf 6715389547731715719196) (lf 46732801187861) (lf 46732801187861)) (node (lf 450585) (lf 1103492970520854566) (lf 450585) (lf 450585)) (lf 14832738461) (lf 3244315)) (node (node (lf 102814874558611) (lf 100067101294636) (lf 102814874558611) (lf 102814874558611)) (node (lf 117111747289221) (lf 7453151215494289850380) (lf 117111747289221) (lf 117111747289221)) (lf 128108608413863) (lf 3424613)) (node (node (lf 125906229502117) (lf 8855464075059188760628) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465223) (lf 8191102048734865047574) (lf 5436465223) (lf 5436465223)) (lf 16175194287) (lf 954862086109429812))))) (node (node (node (node (node (lf 286739) (lf 1026919680415924276) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 9150666023434607001652) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731143) (lf 7453277321781414592534) (lf 7449731143) (lf 7449731143)) (lf 1080995317645164718)) (node (node (lf 112711552868493) (lf 16107266160) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 8412679184486756958292) (lf 7449468971) (lf 7449468971)) (node (lf 118211661586583) (lf 7674755353052736733222) (lf 118211661586583) (lf 118211661586583)) (lf 1117028512710705334)) (node (node (lf 117108257235091) (lf 94568469331996) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120606745) (lf 5460866824533992112136) (lf 8120606745) (lf 8120606745)) (lf 12913153249393488019486) (lf 3490077)) (node (node (lf 1286173) (lf 102266124582956) (lf 1286173) (lf 1286173)) (node (lf 56630151012419) (lf 8781316788803793485836) (lf 56630151012419) (lf 56630151012419)) (lf 135805726941351) (lf 3408231))) (node (node (node (lf 1597587) (lf 1035927979182309430) (lf 1597587) (lf 1597587)) (node (lf 2617548809) (lf 12214550582) (lf 2617548809) (lf 2617548809)) (node (lf 14027448525) (lf 7453223280784909303834) (lf 14027448525) (lf 14027448525)) (lf 9445818464107210014928)) (node (node (lf 1695883) (lf 7822230218754297856024) (lf 1695883) (lf 1695883)) (node (lf 16174686383) (lf 131955623329876) (lf 16174686383) (lf 16174686383)) (node (lf 53332287332377) (lf 7674755355251759988778) (lf 53332287332377) (lf 53332287332377)) (lf 761917)) (node (node (lf 7822230220957885309060) (lf 8264979100320919928860) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094009373) (lf 8191029983444245594120) (lf 4094009373) (lf 4094009373)) (lf 15101321425) (lf 3211583)) (node (node (lf 6375596059) (lf 8412724198492798189612) (lf 6375596059) (lf 6375596059)) (node (lf 15638077639) (lf 7453250294686092181516) (lf 15638077639) (lf 15638077639)) (lf 8121098345) (lf 3449251))) (node (node (node (lf 11074117765) (lf 1035944471588290644) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 117660227125306) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 7010510435711887654948) (lf 14295916691) (lf 14295916691)) (lf 2023669)) (node (node (lf 11879456909) (lf 102264782405656) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 1026943867054456922) (lf 12550824083) (lf 12550824083)) (node (lf 14564368537) (lf 8560199081786545356862) (lf 14564368537) (lf 14564368537)) (lf 3350935)) (node (node (lf 7895918115861830975622) (lf 8265105201110486532124) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1597507) (lf 8191102041038283653128) (lf 1597507) (lf 1597507)) (lf 1859747) (lf 3178833)) (node (node (lf 1286289) (lf 7822338320538517733428) (lf 1286289) (lf 1286289)) (node (lf 1044953874094915720) (lf 6494019607249497178132) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 130857723248810) (lf 837753102903230488))) (node (node (node (lf 10268778629) (lf 1138778) (lf 10268778629) (lf 10268778629)) (node (lf 90673421238059478307602444) (lf 9150548943038434689100) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 9003002017000365523092) (lf 7010555472807673069606) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007269)) (node (node (lf 12013723795) (lf 8412724187497681911832) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841255) (lf 9150621013826612281444) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321749) (lf 8781695128555888640080) (lf 6510321749) (lf 6510321749)) (lf 3293455)) (node (node (lf 119307280507029) (lf 7527082324569524437036) (lf 119307280507029) (lf 119307280507029)) (node (lf 14295802051) (lf 8191327221019652587528) (lf 14295802051) (lf 14295802051)) (lf 1892455) (lf 3490139)) (node (node (lf 15235113123) (lf 8265105214304626065460) (lf 15235113123) (lf 15235113123)) (node (lf 121509793849485) (lf 6051225692985136201750) (lf 121509793849485) (lf 121509793849485)) (lf 16175177933) (lf 819740903416971292)))) (node (node (node (node (lf 1106053) (lf 12080734260) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 7822338321638029361206) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040730831) (lf 8560145016600784257046) (lf 16040730831) (lf 16040730831)) (lf 62129454063665)) (node (node (lf 7527046280383705464964) (lf 16644137080) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 1008922871206723668) (lf 12819243183) (lf 12819243183)) (node (lf 9076798002144061571222) (lf 8781559997477323096102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13872496543863466164312)) (node (node (lf 117108525703317) (lf 7896017197248293535772) (lf 117108525703317) (lf 117108525703317)) (node (lf 94905178124558541550665770) (lf 5534689829625983565832) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 123160269340830) (lf 3162411)) (node (node (lf 10478164998020038557708) (lf 8855355984270085161004) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12027736550504384708614) (lf 7674521151578461880332) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8781695141208057757862) (lf 3309935))) (node (node (node (lf 1409359877) (lf 1116992772475125814) (lf 1409359877) (lf 1409359877)) (node (lf 319497) (lf 125356540198966) (lf 319497) (lf 319497)) (node (lf 16174948557) (lf 8560036932408750424090) (lf 16174948557) (lf 16174948557)) (lf 9445818464106941382832)) (node (node (lf 1433759) (lf 8412526029114077249560) (lf 1433759) (lf 1433759)) (node (lf 1080961229026328720) (lf 14362034262) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12691900407449987498008) (lf 7453340386469849055280) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 1941725)) (node (node (lf 84023517438318590189256710) (lf 102265050841116) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819325111) (lf 6125057697579801018376) (lf 12819325111) (lf 12819325111)) (lf 1859683) (lf 3350935)) (node (node (lf 1302683) (lf 9150611975841031946284) (lf 1302683) (lf 1302683)) (node (lf 15638077637) (lf 7453160227091591118868) (lf 15638077637) (lf 15638077637)) (lf 15638257893) (lf 3219847))) (node (node (node (lf 13221798021) (lf 117657073041494) (lf 13221798021) (lf 13221798021)) (node (lf 10994520702000933650442) (lf 9150611983537613340730) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1744981) (lf 8191102056431446442020) (lf 1744981) (lf 1744981)) (lf 2023651)) (node (node (lf 14026940553) (lf 7896161310237346398232) (lf 14026940553) (lf 14026940553)) (node (lf 93091568025196665124454420) (lf 15435874394) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9150593986187843240088) (lf 8781695118660283990078) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3211529)) (node (node (lf 1253401) (lf 1026906483659063324) (lf 1253401) (lf 1253401)) (node (lf 13356277955) (lf 7969786148149640167432) (lf 13356277955) (lf 13356277955)) (lf 107598678076773038304280612) (lf 3375445)) (node (node (lf 1843345) (lf 8412634130898297126964) (lf 1843345) (lf 1843345)) (node (lf 12175202411205714526218) (lf 8781415872393642328084) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1941613) (lf 83571944144920))) (node (node (node (lf 221195) (lf 1117015862219309152) (lf 221195) (lf 221195)) (node (lf 130304007577765) (lf 8855446073854818779212) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232775720983) (lf 8191147093527231856678) (lf 52232775720983) (lf 52232775720983)) (lf 8121147495)) (node (node (lf 7748434236364146507923) (lf 8855473066865280729112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220161190) (lf 136354743648356) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 6241820701) (lf 3227925)) (node (node (lf 10268876937) (lf 8412526040109193527340) (lf 10268876937) (lf 10268876937)) (node (lf 14295867589) (lf 6051198665889813790732) (lf 14295867589) (lf 14295867589)) (lf 61029808136231) (lf 3375457)) (node (node (lf 6778363941) (lf 1080962874132348980) (lf 6778363941) (lf 6778363941)) (node (lf 8117504253868195217548) (lf 6125057705276382412822) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 15906480301) (lf 10470088732)))) (node (node (node (node (lf 1597573) (lf 954863185889493046) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 7896161326730020814902) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972615) (lf 8560181045397803286550) (lf 14966972615) (lf 14966972615)) (lf 13577312604388730732592)) (node (node (lf 81605370723245044590002182) (lf 85772107743256) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 8855446078252865290324) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 8191327237512327004198) (lf 1777753) (lf 1777753)) (lf 1153058410315284696)) (node (node (lf 99516339626117) (lf 8486313007608072929308) (lf 99516339626117) (lf 99516339626117)) (node (lf 104466155454618) (lf 7453151213295266594824) (lf 104466155454618) (lf 104466155454618)) (lf 1843297) (lf 3309867)) (node (node (lf 10537312397) (lf 8265096202707324796972) (lf 10537312397) (lf 10537312397)) (node (lf 15503777987) (lf 7674539165976971395084) (lf 15503777987) (lf 15503777987)) (lf 1908841) (lf 3457393))) (node (node (node (lf 4630618117) (lf 12483354682) (lf 4630618117) (lf 4630618117)) (node (lf 3288637449) (lf 9150503897146556252218) (lf 3288637449) (lf 3288637449)) (node (lf 16174948497) (lf 7453376403172240179226) (lf 16174948497) (lf 16174948497)) (lf 974947)) (node (node (lf 1187857) (lf 6863008534118911098904) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 123159664394326) (lf 12282405043) (lf 12282405043)) (node (lf 119311441764505) (lf 8560181059691454447664) (lf 119311441764505) (lf 119311441764505)) (lf 2105593)) (node (node (lf 100615582834835) (lf 9150503880653881835548) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819292319) (lf 7969732104954111623176) (lf 12819292319) (lf 12819292319)) (lf 15504023779) (lf 3211591)) (node (node (lf 10671579287) (lf 9150404814656219037748) (lf 10671579287) (lf 10671579287)) (node (lf 15637979273) (lf 7453178241490100633620) (lf 15637979273) (lf 15637979273)) (lf 136905372803301) (lf 3441021))) (node (node (node (lf 319495) (lf 1026938372113596502) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 131953878499386) (lf 12550758563) (lf 12550758563)) (node (lf 102762974726248130400518164) (lf 7969786163542802956324) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1859763)) (node (node (lf 1543675923) (lf 116558433779736) (lf 1543675923) (lf 1543675923)) (node (lf 1098977826827436180) (lf 8855464099248444571744) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 104576584825608357357961290) (lf 8560262136579375169606) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195149)) (node (node (lf 48929945346057) (lf 123155772080156) (lf 48929945346057) (lf 48929945346057)) (node (lf 13624729795) (lf 7453367386077380771848) (lf 13624729795) (lf 13624729795)) (lf 130307766132901) (lf 3490133)) (node (node (lf 2886000675) (lf 7896161325630509187124) (lf 2886000675) (lf 2886000675)) (node (lf 927853687049044106) (lf 8560145015501272629268) (lf 927853687049044106) (lf 927853687049044106)) (lf 7315693645) (lf 1035911486239457304))) (node (node (node (lf 1269899) (lf 1080989264223535204) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907596) (lf 9150611993433217990732) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511432038939215151126) (lf 8191210143922015158310) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986798647)) (node (node (lf 29139004497941) (lf 131951596797976) (lf 29139004497941) (lf 29139004497941)) (node (lf 450613) (lf 136355548954736) (lf 450613) (lf 450613)) (lf 15101304989) (lf 3293463)) (node (node (lf 50031738724379) (lf 6863008545114027376684) (lf 50031738724379) (lf 50031738724379)) (node (lf 14295801989) (lf 7010429357724455305228) (lf 14295801989) (lf 14295801989)) (lf 131407277777123) (lf 3514795)) (node (node (lf 125905692565667) (lf 8486511179185817124916) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854109071898083468) (lf 6494001593950499291158) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1648378493358686254) (lf 1026915282100977708)))) (node (node (node (node (lf 1204363) (lf 1008906381418037302) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 8265105215404137693238) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62128917192781) (lf 8560226081394077073430) (lf 62128917192781) (lf 62128917192781)) (lf 132507057856721)) (node (node (lf 1433745) (lf 8264916047727113371672) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 125358553464916) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 7453340383171314171946) (lf 66526963769431) (lf 66526963769431)) (lf 1007675)) (node (node (lf 7822122132367603810436) (lf 7527091322972686172188) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094124077) (lf 6493929528659879837704) (lf 4094124077) (lf 4094124077)) (lf 1585320401457348688) (lf 3424565)) (node (node (lf 990878240020267148) (lf 8265105209906579554348) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023044291) (lf 8560027917512914272268) (lf 127008023044291) (lf 127008023044291)) (lf 8121032807) (lf 3506547))) (node (node (node (lf 10000343173) (lf 963886877550231636) (lf 10000343173) (lf 10000343173)) (node (lf 401417) (lf 9150539925943575281722) (lf 401417) (lf 401417)) (node (lf 6107603027) (lf 8560199061995336056858) (lf 6107603027) (lf 6107603027)) (lf 1007667)) (node (node (lf 5435957257) (lf 8264961083723387158552) (lf 5435957257) (lf 5435957257)) (node (lf 12550856883) (lf 126458199326806) (lf 12550856883) (lf 12550856883)) (node (lf 136903762043033) (lf 8560181067388035842110) (lf 136903762043033) (lf 136903762043033)) (lf 3162371)) (node (node (lf 118209782161559) (lf 8265096193911231774748) (lf 118209782161559) (lf 118209782161559)) (node (lf 17248542897) (lf 7010510420318724866056) (lf 17248542897) (lf 17248542897)) (lf 1892579) (lf 3342663)) (node (node (lf 14966841503) (lf 8412553066105004310580) (lf 14966841503) (lf 14966841503)) (node (lf 15638143113) (lf 6493992585651732906004) (lf 15638143113) (lf 15638143113)) (lf 1117024664621465828) (lf 3383707))) (node (node (node (lf 1368199) (lf 1117010364661170262) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 8855392030659290234956) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330671253) (lf 7674755351953225105444) (lf 121510330671253) (lf 121510330671253)) (lf 958565)) (node (node (lf 10403094675) (lf 8855401009271242670104) (lf 10403094675) (lf 10403094675)) (node (lf 4228309031) (lf 9150666047623862812768) (lf 4228309031) (lf 4228309031)) (node (lf 6510321755) (lf 8560226109981379395658) (lf 6510321755) (lf 6510321755)) (lf 3162383)) (node (node (lf 5972893717) (lf 9150666010240467468316) (lf 5972893717) (lf 5972893717)) (node (lf 1613893) (lf 7674755336560062316552) (lf 1613893) (lf 1613893)) (lf 9003074085041039229092) (lf 3342681)) (node (node (lf 15235063971) (lf 8486457135990288580660) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 7674755343157132083220) (lf 42336231399437) (lf 42336231399437)) (lf 1941733) (lf 10201653272))) (node (node (node (lf 42334217805837) (lf 1117019160754192486) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259887) (lf 9150666036628746534988) (lf 4228259887) (lf 4228259887)) (node (lf 135804250415303) (lf 8191237165519779430438) (lf 135804250415303) (lf 135804250415303)) (lf 16712130743)) (node (node (lf 46732801122309) (lf 7527046286976412385308) (lf 46732801122309) (lf 46732801122309)) (node (lf 991287) (lf 972868787232243750) (lf 991287) (lf 991287)) (lf 1008927826794610844) (lf 3277083)) (node (node (lf 6862900449933387776138) (lf 7527109346167288709164) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125907840311429) (lf 7674512144379207122956) (lf 125907840311429) (lf 125907840311429)) (lf 131407143526599) (lf 3457381)) (node (node (lf 125905692565637) (lf 9150611980239078457396) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 8560036930209727168534) (lf 6376005711) (lf 6376005711)) (lf 132507192058063) (lf 963869285364187188))))))
set_option maxRecDepth 524288 in
private def p22206 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x87a12cc07904b11b8e03c8cf48d27199434944638cd2118a0a2c05d0289052e02e814a829b01740a6408d80ea0232045c0750115024603a8090829301740a4414780ba051a2aec6670ab9159633385648ac3199c2b045638cce158a234c66908d11196334846488c319a423044678cd2119a16ac66b05a90b6633582d88d2b199434a46998cca1a620c0c077030105fe03b817e830b01dc0c243a98cd6347a04bc6f30366030c03a8c2901b6068c02a8c6b18c609f40388d81029e05cc6448241191a0ea41d6809719021b8c2388d868dcb1bd43c686e50752025a647c29d1b050ea602d83f9016a0a746478401080e0ea26d9c05d007a358a6cfc25b0592080a6aecb1703122c2a3a6c1b100ba058c6ae46f38de61d345a68c6a9ae31514015471b8f321c6a3a6c6f3169a1bcc6e6472780ba06c46db4711851201bc0eb830d049e1c443d78727034a367a379c6f30e2f01740d881691b651bfe03881a5061a1bfc0bc46f39b9e1bcc63a8229195d1bce3798c3318d63274603806f034a0c3414481d705ca1d32379c6f3045209fc02d8c6318522fe45d08071034a0c3406d825f049a1c5c3b5870102f206245e180cb1ae10ea664383a919011bce11486f280d7016c0354d93834a015c1728d928de730a43798db9829e360601e805b1b011bce5fc8055034a318c18680c304fe36e40c38d7b0de61c4a6dccbf901b601540d2830d00e205e437e86f38f421bcc6e48d929af701c403a824f049a075412d8d7b18951d3612787110f5e36e2292c1b50a4a07421d0c06107411bfe127874d0dfd373e5a68c6b1b9b08fc5a04b4d84522d326e5c6ad06892d361178b4c9b930b7c1708bf89a4f01046934db1807e36c2035c14f00d5371e21783ec8df71eb437d4dc5804e0e0a6e1c1b10169370609b80ee9b7f07641034dbd873a12426afcd5f049d36ee37280969b3f0b7c6cf4db98e4e367a6cdc0571b3536de0b481449b6b0354206c40d016936ce0a280131ac536c60b2806a9b5f183421146c780a601cc3638d728e831ebc3a04dad80f20a2c05a4dab81a207426b4c0971ad204ba6d4c05f051a02d26d3c1cd1499369621880b4865b0b6c1964d7387f6014c6b94da380a60e326d0c0c501690196029800100c91ba637480968dbf1b7c04b4d9f861a0caa6cec05300c91ca63c687289b37036c0d18071061a0b940bc8d931ad61bf26ccc76b0e2d11f602e81bd08fa051a395c1a500de1caa39fc72f0e7d1cae19581790e561dac38046e18dc2025a3a3c097084a1d1c36f4d97809636560ec82028da31b4436c4d9381b604b26c8c4df0882140c26c4d8f8a062b626a9c05f1aa5092603882488e9b1e3438a46dd8e9a1cbc36e46db8e2e1dac36d4d8d80ea031c1368d7a9b170a3410c4d898d521e8c3da87b29b0f35ac0974d6f813a02a46b746cb8d961d5a6a9c28d1aa51d8e3da87629b0b35ac38946e78dce025a3a8c7b50ea1356e0628d5a9ac7032c6b14d83881e02d26bbc0c31aed357e04b8d5f0e211c3e3d6870e9b03030c0354d7f83ae15bc10747098f421c22368c7a10da11c8e3df8722816302c419d46d78f5e1b5a67bc6450d5233dc3cd4d7d8a9e1c2e322870b0ef135ee023808a9af31ebc3884d7780ea00f404546c78e7e025c36386e89aeb1b8c04b47398f421ce26b9c34d071935c60b78d6f807e01aa6b6c07b081202d26b3cd67012d35ae3d086f29ad31bcc3d086e29acf1b94690812c9ab701d40cb8d5a9acb068c0964d6382d201aa6b0c05b00d5357e3d786e0830701dc0c14d5d81ba0512376c7af0dd91c2e3df879a8d8b1b14385420b85320bca102c205002a082a6adc0450115356604e8d57813e0cea6aac05f0532354e0ec82188f2f017c14c81d904351b2636487969aa3005c01482029a9f03341574d4d8612228a6a5c685027e0b0417846978cd20dbc27c8460896b19a425a86969a93078c0f2865a8d971b2c3d54d47827e0bca0c6c177031935160868d438cd60adc16a4d3d8d52147c69e87b29a8319fc69b4d3f8a3a198421e87730ea6114a69ec7b50ee134ee33482b9022a0b5269cc67d097634de35b8d358cca1a5a3cec79d0c891c1638287538f4e1d4a2d8c6650b6219ec34a47618f7e1d82699c6650b7a1a4a698c74f0eb71efc3ad471f8f4e1c7a697c2ad054e02d2696c679094204ac23b4d2b852a09623d2c7a50f4e1dca694c6670aba1abc2304d2780b60334035449386ae124a169c66b05a5349606e811c8e4b1eb43924d23814202c40e84d218f1a1bd268fc2b905a5347605380ad0055346e2e88d198cbe154468bc6a90efa1e9c3db4d1583ba077c32d4d13883602d2688c1b50a191a6e35b869a9a1f19ec34c4d0d804e0d4c1aa812505a2196a685c0cb036205a40e84d0982c6341e06e811e9a0b13d41fb4d0389961a6a680c6650d351d1e3d6874699ff04140fa802a8a1f0a44303449380f610441eb448d89261944246450b8a1e02c42854527836a149c67ec40d0a21192e224844b0cb2192c1698cfb840207e40154cf989fa1ac267bc7bf0f6133d60f0825899e71e8c3bdc7b50ef533c61318cef8d521c6c3cc87b8956713d4358443589be1362214c429086a02d254bc6550ca216442c5829b04312a265448a9709362aca544c49f094a2a22223c445088e00aa676c5d309d20f8a347c65d0d1d) (ReplayFast.packedGroup 6 0x1eec5ea424d8f762eba017c24d000e0a0c0eb802f16a60c3437f824f01b20cae38a8b17010b1ca4042402f849a001c0eb802f17521bfc6cd80d9171a1e345be402f80b60934003828303ae01c402b8075007a00bc19581970dc21bf4389824b04b6023c3928c0b036202d41fc8d75034e33142f0841b0b911c9603a805b050601c402b81a31aea0fe46c081c3016900be01d803d049a001c148802f032e1b8466486fd0e02347c6054701850601c402b81a31aea08c42008cc7077a330237ecd6b1a3e1baa370c1d70dfe366c06c8d1f175d09361268187000e0a0c0eb807100ae0cac5a98b0b061a069403a824f0e2635e46b586e11b260fe459086fb80ba370a195c0070506075c038805700b60cac5d4830d034a093c3898d791ad61b846c983f9171a06c40b480b506321f1a195c28303ae01c402b8d7704b6092c6bc832a8dd733fc605432b807a01d402d8d811a3e070c05a83f90dc206940d18c0a849b061c003802f80760a0c0eb82a5005e2ea4080c30d034a0b7c195402f9b1a35dc006c2251669001e01d833d001a2d040178ba1017200b46318c2918ea040400386cd1b3904066148c63001a2d040178ba1017200b46ce8189178631d43668725010b359416d874d1b9100be042803b001a2d046318c290df6065c5e1802f0dde036400386ff0dd6074c0ea810118960b241264085807600345a0818701091bee0068b41007602166c682391895001e18682850df61c3c0428007049d0936023826d0405021618681a501090036614803b001a2e8463187bb17860934377c33d18e909360c4803301b20a1418681a50f6a02140e981d50dfa1c0462586ef1b3201040808d9f0499003601d803d1b0230a40378c630f76347c0b98bc317f2322406c81a3001a312c01cc1c51b19003602a81d5047600e464683ad076e32040068c7a996b0ccc05a4cb384de172c32b81df0a72327616a8208991f06fc689433f867e1ac2635c60718ab14fc2e54c338966110c34b4b4d86920e2a04bc5fb016900ee04b8c6b00762d340a78c6b044a3154603c0411af500ee04b8c6b00762d325e8c1bb00ba323a01dc09718d632740eb8c3300de015c11882250f7632e462a8bd1076e010406c8cb31a3e00ec60383ad19fe32d437883490d8136460c483549b1700e416681009a270a746894d878a72172a6bfc08102021bbc36c4d7b81963582686c5dd0b95025e11480968dcb092c12d86e50115340e68f8be899ff0b8c6b1435584c20d52676c3e101050fa627c8462812f30a404b8c62801b11c41a4812f1a4200320cec0c9033a0fa4046413588e604d2657c29d0c0d0d3e1a783a08f7b009400987bc86170c2c19d47bf853a0cea3dec0e705aa080a3d9c40b07410fae1f5808e8de7178435846e5838a360236dc5e304ed0d5601a81d501021b6c125409784fa025c5d0825f0176373406587bb1786062406c803301021b6436a86ef1ad61c3c12581d51896010468f8d6117f2053c6b182f70201025e379827d00e201d40628097047e09045a08c8d1b021b941de87b286a70d541a9865a8dcb053c16d81b302d22fe402a81a30dca358a04bcdcd007a090468f8c8d17f20ef404b87b38182321a3d6c6b31a011cae1a086b08de71bcc16d872b0f661eb23ddc0cb02de1ee601f8d608f6b062417a451b8f6e1dd428d47b384521caa3d7c0411ac11eb66578c33193a0a1418681a503ae0cae195824e85eb036437f42ed85da194c17a472b8de60b6c6148c7518c631ac18682850e562e8412f824d0e2a1ca46b2472b98ea318c37982db1852069418687ad0e56065c5e1472b98520c340d287ad030e0a1439547ad818a0a146bd832b8e2a1ca4195472b81b21caa3d3c04d1a191b1e20186c68f43044467f46ff850a1bfa3cec0bf08411e6602c8d7e8b631aec2d8479187fa368a26dc6651a05135e34e84da82f31a7426b408580de05e2036c06d0109092e038824a871f01641c7438d80b20e32040c06d01010f3e03983ce871701641c5439180b20e42107c057041d04d602a8134825f0154097413180aa04c2099c055026504b602a812c810701b4041478f883e33b2167c663059d115e330845688ab198422a44538cc2114a127c071049d0c3e34f830e89b31a7426c44358d3a10d2188c69f062111463308450849b01c412645518cbe15422a6c65f0a99153e32f854e8f1b01746d847898f4e1e723bec7a70f111dde3d3877c8e871ed43d947318f6a1d0a38cc7b50e311c0e3da87028ddf1e8437746df8f5a1b7a35fc7ad0d7d1c8639887208e3b1cc438e47758eee1dd23b3c7770ecd1d5e3bb87568e8b1ddc3a247078eee1c1a3bfc7990efd1b0e3df86c28f0b1efc3c2472f8e5e1e423b6c72f0ed91d7e397875e8ed71dac3c7478b8ed61e2a3b4c78d0ed11d763c6875c8d831ebc36047358f5e1cd2354c7bd0d511ede3dd86a88f671ecc35447b18f621aa23cfc7b90d511e6e3db86a88c8b1e7c32246c38f361912006c6c300191b06360800c8d7f1afc0064d65861a0694142832a9ac7036c02a8d649a67017c6c54d2b8d3a364268fc05b1ac512d633e84b49a1f01e46954cf58d6634ca37ac6651a1d1a6e332869a87af01ec1eb409380ea024a047c075011d157e333855e85af19ac16b421980be0862110c05f0441087602f821c8437017c10d421f80be)) (q (ReplayFast.packedGroup 6 0xa5405a4c298926309e2f085c696db035c06d8b6c981701546b44c01809e00aa5fcc54117e71a0c32d4087855217bc043827697d309f40ea825d04952f56203856907191a9e19782bf06291a86350865305aa1a9c5ea8325038a24ba5eac6a10ca60b544e24bc3851e0cea5e0c41b0a1d2ede266869a94a7271419189868d43071452986a1174f0c9449746a194a61a844e24a538d421a9e18e8321038a246a352c6a7093234fa350c6a1064e0c844c38a53022a194c16986a106422e9c52081eb01e21a9c35281fd02e21a6c2cb8bc1175229445db8754978319f45234bb78efe2ebe298854e975310f424c8452974f1a841908da68d471e143bc46a18ca6043452981710d36165c4978653022a04344a2865305a6043433f867d0cda252c18f81eb087a241c49281fd056a256435286a30d4214c46be4a538cf6194c5298321174e04344ae4ba7863a2812529c67b14a5043608682d4974316943474b9b822a0b525cac4f30d612d8e279846096c31acc34a412781be05fa090c12700260482381c7030ee12d4e23086550ab92d2e35b86b0968317743584b358bca18c2595c79f0d92185a590c7190f252c5e32b8562960b1d5c3db4afd8cfa34d23dcc4df0a391ed615c831a8ecb1d443bd854d0c821142394c5b90ab91c9615c82d48e2b1a1424a47138d0a0bc237fc3750dfb110c23246ef86ea11a2376c6bd0a591bae22184628dcb130423046e186f6158a2c2c685027e0bc22bfc6bd0a4b19ac358448184aa0c6a23ec5390b890fae1ba8d2887771d941c3c75308a50cae29e853b00550c46260852c85eb09542e342e58f620acc391831084e33624347424f84aa093615c8314834b1af4358419d80ea36820cdc013040504b6024808c812b19ac3338208810b14fc2e2407d807a023201dc5ef07e900e6170812c805f037c0d7819102fd0036102820705760b52005c5df1b0d001e01d80070016318c006822f169500360a78d27044a314a005c00b045e003401787bb165500be0cd800d8016001c0a7803b001a0e1c595400d8016001c01d800d067a00bc0a780851a4e36e401c809500f900be19e83bb0109003601d833d005e00ec003800b001a02f40a780851a4e06741128b9a833b001c0a7800b1b0202120cdc00b00760cf43dd80848203151c6b840578afe161432d402f805e08bc00540538cd21c02017c00b0506075c003803b005e015c0298b2b067a0212029c053176e0eec0af8c3c812b057c661402f8076002c14181d7005e015e3dd80571655021614181d70201015e19e808516a500be01d800b03ae015c003814f001a02545958b1702be2d840178187067a0bd2017c0d10a4a2d8c19e81a707fe00bc5a940958076001c005814f1a4e093401d80070016014e0a78d271b720cf4141807d00722ea46c88c5a8073075c1128724801b053c5af8d27044a317a005c00d16822bf4003803b001602fc05c8c871742056c5e18d5b008a09c40ce400b800e053c0068b4102c232240aa8bf90076056c5e180dd08fa322c0d88147090232042028c29034e11ac02986ef00e20a1401786e900161cfc1c5402f80e20a141868d5e801b00ec003814f019a1ee401d8007029e349c6258bc3185207546dc8ba10f6a1bba003c03b000e00bc05b800d00722d2c05f80b9194e2e9c582822718a63634023819b012a1c0201cc00d005e001c01c8ba7017a329c11883bd195100e601d8007001a08946c0803918a506760ce8700801b1ca401780070076003459581a5067a30d20d2c1a5172a02f461d8231077a30fa0d2c6ed0655003601d833d0019025613883ea801b003400381d7005e02543dd810182022d4a006c00703ae00ec01780b7012a003417a86e1034a05a4693807d01b21bfc1128c5a834b069412780bd198208c417246e183ae00f437086fd0e261b9217acb5305ea2c5a172c3bd198d093e0eb8d9b0e2906965d48d9b171901f61128bc0801b061c0eb807d034a00345858ba91a3e08940208724801b36346d9800c834b075c12781a503ae36346bb825b04961c4c6b586eb1b260b920d2cba9034a2e32127c1d716a62c840d2c30d1b263614127402f8e5200ec19e802e80df0adc169402f807600bc5a580cd186201bc0038057193e0a240d28231044a32a462983b7077a01046508ca7075a328c1a483fd1aea1ce46b5838d1b2615bc6008cab0f1a0a4430e8cb3055d1f1e02e81bb01691b4601683e11b3a1b44041402f805e1ca611780068e4b2e6c3da8bc08e2b2e343da8bae8e030d0c35846f78bc2172a017c03b067a00ba378c0411a3d1b060098d6086ab14e42ae42e5844a2fca017c03b01a2001c01d802f186a2cac14186c1030e1bb45ca82e506aa2fa461381691a4d1bb601e8d0305be065c5db81870352035c09686f10dda362c61381c51a4d1b061958b9505ca2fa40b483879a4e0932172c2e503520e1c3dd8bb6870f0a0c0eb807100ae00cc06b812d0de21bdc69086c10d8a36ec1078387186e0eb41188c3e86573634126c225184d00be003803b005e0a0c0eb807d049a2d4c18687b50656093a126c28306aa093462d80410f76347c5ea8c0b00661bf436c8701046202046648cc704b61c46148861d055d09360eb87b51b3609340b48d270f762f0203ec07d0506075c0c4871116a63574042c30d049e021438a47118e22) (q (ReplayFast.packedGroup 6 0x144c48a84c5092e2d943b788050a432094435884710b210f42904b8b80be017402d8b4702aa2ff25b2c0ad0156018402f85670c0e15ac64c8c850ad2326a2b5cb6519b215ac66d4b658ada15bc6754b1780c2017c6728cd30ada324a48ac05d00b60ee460e815516c922be26687de900b018402f867b0a7e16423fbc06100be017460a82e319091dbe33f87cc8a4314843b78d2c8fd308343eb47e38fc61fa23f9c8050fe607b40f887f688ef11dc6988450913317b40fe8893962e0b4a3fcc7f905fa0bdc3e147f98f8a0c0c3fc478980be017415b82f28ee71e243b948918a6e1642443c05f110e08fc11c8c44910f017c02d8b3d046a2cba3b7c75b0edd1b4e6b0801504310196369873b00ca0e2a2e1c5c10b86162a43fc53f0b9921ce301853f0b150f961f2886786a20f5a431cd49043100e60d480d702a200e21adc35b0cb518be0b18146841f0a0c107462b8c561aac317452d897214b461d84288ffb1ff4431889301f62502431c0f701fa234a3fec8af122a03e44ee47e98f821f2407e87c28fc71ff43f180fb0fd11ff607c80f70ff920160f781ed1009216e02e8147003e02d242bc05f0436008405a484f913201fc448480180fe0c9c400483b8cde1a3a41cc44310671a1432d47b3878e1ecc1e54827898a1a5a411c1b318610be629b82f8902f14e412885c690271a14245481186d20de40154801831e1c1422a47fb80263712024c04901251fd603d807918a91f5607882d8861b001c3fa830d10221adc3ea8827105e208c40085310ba201d403c8c4b0a9a07ac0f882790ff617bc16988130ca60d8469a84c5102d200600387f5061a20443ea882f1046174440086b70ef61e4c05280a306760d1414f8612905f01ec03c800a8fab220c03d80790016001c3fa830d1022083433b86b700f601d403c85e309a2172c13c85c91a6a14bc0f585f10ae613343c3877b18960bf43ea4811998e221a186c007198e0c342df857710223302186cd5d061920ae3bb8794900301ec03c85f110010c363fa80a50042086441c80a300f201dc43f882f041a3194617830d067631e2400c5e30b911fd60038cc7110e1fd42ce88828feb001c66388010cf620ac2d387f49003165c0038cc70f9a2004415c88505fe20aa400c5a70b2e1f3400387f5905e168c43c857719711fae33d87cd8d6e1a522bbc07500f217b40fe827889931adc2648d3489a70b84623422185c23032003c839000e088435e84cb1a6a134605380a500f601e4327867b1abd12d627780f919890be62d7855c800f001c110cd5d111d001e35b8d7d10661adc110800709a20be4332869f0fea214c420831f09a612d425381c50f99134e2e78cf9107512d627386611b010be635b807500ee13ec25a819f038a04643e682f91001134611086b709a235f43f544d1800e088435b8d8710661c9c6be80a7014601dc427850d17d5001e11088631b0a134c27e86af0d6e08846c3883300f601e403b800b0b92172c00388630d2a15dc6be87f510761342269c6b70442218c34a86650d6221cc43344d1856a1a7c3fa884f10b6215c18f84d309a219dc298865f19ed21ce05280a30c420cec1a248638cfa218a433c6b7014a028c04c833b055e0d12110c87304411fc63f88b8f07b62e2a3f8c3dd07be304a110c221106611ac6c38727014e0294051833b0a26071403c80771746303418687e10256300a110c46b10661c9c05380a50146008403b850d1b0a19ec11088731746219c0bb87f0981b30341718c7690e7219c281887297d705dc5d1cbeb05c630b25c8cb9105c62e8a6c3c0a5004208626c2c6b71a6a028c04c84cd03a1360661a851c9afb12ec57e4d7b899634d26b8c64105b203c422a4d698eae1142322c7570c8935962f286b087e713f41f9483b8bb620ea6afc5cb0b9a17743034d5d85fe20ca689c65705a5331e03a80790556331a681c6811b791bae27984b10dd520ee03d80790bb220ea67fc5a30a9d332621f8452998b10f424e84528eb31c843ac47278e4e007c0518145029a332466284bf111d332635b888e998b028c00f814d0e4e3312663c5e904ed30ae2cb8c2a998b2bf44474cc38f3e1dfc2a64c2b883a0f2240fcc6b0b911c9e40f87269077002c41d4b2d8d3e1d0a40fc6af102201ec03c874d05aa195c2e5481b8042081a408c2ff060a1fea393c01f0146051439384bd02991c9e40d80a3003e05140e687268fcf174c3db47278146007c0a6874d0dd6330c40880770e4e1f9c0bb82ff103e2cb4052802100ee08bc10c8c2a8fcf0bfc3f3481b85fe206a40fc817094a207a661c01f014607140a24cc1905e32e617b880a8d971b2c2294cb3814a02641574387870e1e6a655cb0508a132a632e868f0f46329e3bd87430c76153a408c8110146007c0a6814519460bfc41a4ca38cfa12fc69b4ca18526078410d4c9f81a232340ec8d330d060a3410382af040617942d585370aba0cf415b87010cb60b54178845903323422646c28d190d322e3b18c898ee21472643c1d90435320606a84388a0f14642834c7b81a231d60d980b498c7034462fc1b50169316e145826903b60962629c02717f2111c08f4b5198a62d441178c7098a70904114823f1691312e2e88bae987f0e540154c3b80ba30ea61ec3dd07b62de261dc061091930de1ee8082986b1dd43db4c3180f2) (ReplayFast.packedGroup 6 0xac4315883f1aa5296e24d84a51561048e0e2812292670afc197831684cb33bc13249319266296c49884e9127d296e27584f114b524ce27684e709de24ca6afc047011935762d982b09a6314dc2d5855e8c5b102420a862c9a5b20442ae4d178d6616f46804cff960a115a67cc6810b1533d61e0804307912aae21f843d1555251e24d894699db345c2a74ceb916a0c044dc47a58a3a1e943474ce5861222d266dc0170411334e224802a999304fc5874cc18642271265cc2250ae5115622a8c9b8eae1e0263dc44b005531de1b882f898ab0bc4625c1b701ca0602624c32512c50ce619c82f0988f03f407d88969877112c32d4c3581ba0bca467c6bb119d2d2e3328b4a983b1aec1a24c158d1e19c44f54c1383fe158a5f5c95f01fa2a925d9c65d0cc2278a5d6c5370b5e157a5d4c2ab0fed249e18e8325124d2e9e3d1868e97470c745d348cf85560d12400c49f119d0b9618e869f05c9141e277880087ff0ffc28346c7817e1b1a58bc5d1162d0636190818c8da70a3436948398cd220e25c7c0bd19d92e2e1478c7a8da302f43684799850e1e62372c4f30dc91fa614687e8844f13f411348178bc6205a317c1b10c5d2d962cc8c4a96bf139c5d444db8d6a136a23ec5df08f919262bc86488dc70a4c3714b5b818a0242593c2bf05dd2c6e07d8cc4962f07c467f4b1389661182587c4bd09192c362cd81ef0bb22eba523c28d043d252e0128013041124560ec821c8a9b17442a6487d8f5620ea43ac5390bbe157a435c65905e521a60208d94871f0d241c740c98192024242cc41b041f06fc28841d783ae083a42ac94b0642291a428c325064e25ca423c4f308c5210e33a867115e9057e0af8b0e907f1a0c29b858a80fb030c03e4829807e03740b2811e9043076c103418d89ca063240ec65b06a6200e2a1802a85f7231445a82fb11f11fde35d862c8fd315ec10f47d9882614423ebc5e10a8a0f4c2e246498c9e192432a8d490e8f0a3410d427f84fe030430787468fa72c6c0aa8bb28fa3127425084a315311f262eb854c8ee71dcc421849f107d1dce252849b10a1064e0c9808c8edb138421f84508eb730d42914735835611cc09740818dae0202367c26b01151416282876d0df1164e32c86530929163e5af83df161915ae2708cc880071cec39c8d211aea000c097450d8a6e157a256c6550c9e124223ac5310a990ac62c9864f0b1d089e2f7808907ed019603284c5044e1adc03282b10ede1a5433d8b650a1a1fdc25684748a1b13343e244ad80be08bc1218c9888ef17942ae447580be016c2b58b46806300c46ce83630e6a1b3a158c0650562133411387c90fa201942738597092e16f42dd85b50fb21f4c3eb823918961e043ba851c8563019405680a900be016c25d84cd0b7616d41588513168d0ac611380ad0152016c007801b0fd208940ab85130561089e113815706062032113c065098a11dc28685bb00ca165c24b84bb0b7a16d45c78ba3095a10f411385d105fa209433a8229044a312c3bc877b0eb61e4c23a856f0c2514863b9851c8a1b019425d8b8b015a02a428644778d6e0194290841d00c2016c3b784bb098a0f141af8065092e017434a866d0cf62d944018b8b0ad611dc2b68155184911de412884710d62164273843d025611da2b5c05d00b62c9c5b482e30ad5200e030805d00b62d6c0aa8c148fff08243e7c5ed0d61186633e87cc80cb2014032823380be016c110cb67045e325a032c06100be01940ab86b71a6a2bf430c88050cf608843e587e9115e08cc2388c848443019435b8d350cf6194c4028afd02ae018402f805d00b62e6c3e78b47190a2ff411f847118de206419e82208f9f2e3c48a84991745055e33f878880cb201430c85210d12018402f805d00b6006400781570d3605d40e28125089e1f3c5a38c8517fa02fc1fe80648f9f016c007801b0b7608bc11282b184122ce20abcd410a421074030805b02ae19f433d83c90ffe18643f441579a821adc349815717d616d458b82b1171d12b6414820d10f9019623884ad0eba0192158c67d1805089e410820d10e905761118227169d055e2cb806100ba006400787ff0922300c21d812302ae33d42da85bb0561055e02f805d00b6055c58e815d1759055e02f805b02ae054c58942b18f8a1f0c3ec87d30fae1f3c33182b10ba207c42988baf0cee1a7438547ff80c2017c02e800f003616ec10487ff10061f0c3e981f117de11c46244803801e006c104805f00ba128440e880310d204ac0f88bee8fff003c00d820900be017402d87cb0ffe21540f88b2f02ae2fba601c06100ba110c2484beb8b6a1fa448a84a71747211c1068814971f2064106885896cb02b4054867d0a2508ce02f805d17fa2c5c11985b518492c5e3f484a1122b2074106886a8fd31fa43e248af80c2017402d8b67164e11c45ad45218a42018402f805d00b6201424688af16ce2c9c5a38b5b05c611c46a08818915f1484402805d00c2123402f822f192e32145fe847110c1201605680a90a21186630c80ad015201740aa816118421adc57e85128c3302b4054805d00b61adc57e851316ce0564593456b8ada2092290cb650d6622bc26280a9015a12ec2898b8b122a125c33280610ede201434a86530a422c5c2b58619029e02a404d81d10d62066416a87f896cb22bc05480ad0976)))) (q (q (ReplayFast.packedGroup 6 0x48e09184c91c5e0192264c3031011048e3ef888b099a39cc438805d00b6048c0ba84c90fde1f7c25087d28fdf34dc42e44c980ba016c0ba84c90f9612ac3e944c980ba016c0ba849f0fa61f7a091c12310c239cc43887ef093e128444584c90fbd1fbe0918861015a02a42898e7310e2017c02e8e2f115e325c6108e7905c61f7c418810f164e39d43f78837188205dc4324e79894205546104e778d0a218273ac0a9003239dc1978e749cef017c02e82ec9a5705dc6954e75838a05fa739c80d060a2034445867f05ee20c25fec2e105be2ff2092c12502e9048e00c800f02460492601c4b3180539c602f805d1cdf195c32782f28d971b2c3474e6d8bd21aec15586289ca713346a04e218d061e2217ac5e305e921b61ba82f8909311ac3b98849093221b26e3cd430411370e2ee8e5281130224710494d89f2371a49ec94d12791b862f586e09acf17b46e1462f81ba18ba629c02918a50fc602a8d668007015400143ef87e21abc1f74e6b873a12f41e44ca78cbe329a734c2a9054a02d2733c2bd05a939960698d828e0b139421f80f908a61c140c64c638522318a731c309060a229a71fc07500f60fd26e2c14105e503be6348e3e8187194432980ee811f030c0474d999b8a3662730c53b06da157272fc6850921397632b864f05e1396e34185909b8714f40fb855e82fb00ac0be8dc29cb311241ae4ddd8d0a377265ac843196927b64ed876d13d939061008e409caf080c72ac1d91a8d2fe615b8bf894931a7434f8a489ca717e42e34c3b8d0230ea728c07b1ca12e3e14582910b8d06de0db8146964b00dc5c747d38fa6056c0a88b24833700940cd4e5186a200aa672c30519c9393e18289fa8e5f0c7c18e89748e5b1cbc396412f81ae04ba726c2ab04f5392e1ac83d69c93196416a4e4785e60bbc0dd81469bcf199c41986671c7e379a5d9c6631765382e09f8d470e262ab614c821a90670adc4194a919c162ab45484e4199f638e47204e458d0631a432d4acb8bb6099a549ca931595390e17980e90cb5390608482d49c7f1a1461d4d139a26157a71ec5cb0bfa096271dc109005538e615d82bd005531a61608c689c6f11ec32d4e359356269428189a298d30b0c0154b5d98d211cc5fb4b29965211cc5ae4e33981211cc65b4e318536086a717c87110ca140c4304e2d8d0a112c161865a87e702241f94e2b827e0bb2714c8130d0a389e32c82ee85cb198c1724e2591ca140c4714b5196a2090c12082311679388e33f8e2281c30384071865a9c470b0c1774e2189fa00ea70fc88b0b3e2202412c8250b3e20b265ac66f157d0cc61988cb49c3b178c27b81a49c37003c00e805b00c20e0c1e14e19801e007402d806107060f1a6d1c3231b45385e20b83c89c2b19c45614e138ca634d2708c4330791383e1ce84b9078d3836341858c9af707cc4da44d989b21ec235ac6b51af51c2e3858b649c1710fc2208a8a9c1313ec2314ab191ce128c55848db893e236a180ca2f060223b246dc4ab11b5381e3388aba950f127c5434e0585fe26e2701c49f13453806340865b100715044014dc78bce0dbc6e34dff8e9e114a6fec49b156d366e6cd802a917f0bfc18488be9bf7128c4754db981e237ea4cac49f094a2652455cdb9115537ee1af846889c736e42714df9860a25d26a3c6851a8d2366254849b11b137ce0f98df295972b2c54d4df78eee2d92549c4e709be2a4a5dbc5bd176d37d60f78df383e225d225fc4bf0d3137c65698d2b1585276627384df13b115ce10685729bdf0e4c1ae4db986de36e26d2c4271b4937b6014844c9bd7123c24884170a2137a614d88629bcf112467d4de588920e541ae4de3857204326f0c2a10c253776224865a89b31d8426c47338a6e33e2394c5e50e511afe3408ddc86c71afc39983629bbf14dc2b04cf9873a33e2698c5e51a6115962f285649bbb0e742c84435887e10d26edc63919552fce333853717e521f63ab887c9bb32a6c25588d684c70a841314dd78d021444241841b0b292b2627384e1159137563378a04858b0b1418a4dd389be2a426e8c05d00b605d26e7c6730cde28c26e6c14705d937264f9850313d5371627484df1395370e18b831900f20b12163c07700f20c62162c2c5058e00aa0cfc07700ea067a589c44309f62c4a6ddc44316250c1e18388a285f70c1c17d4db989f6043c2638468964f0cbc5934db786ea365263bc5eb18ed36ce2da87ea9b6316d437a4da78ea61e526d1c1f31a31138e6d184e309be29c26d1cac909d229aa38fc71f0c860b3a6d0c3231369367e19189049b371a0c2a1865a92a3254456484e512a9254626f84eb12a136664e684e313d92446488891309ca27b2488c4df09d62442138c65d04e136562f285370b5615726c9cd93126e13a44aa4d9389e213ac53849359b2613a427589349b2729b42788952903b1a0c40e4939927229cc2788956927313a4275893897532ea44e684f112252ea627484eb12152d862de8b6086670ccc18a4a8f8bd22ea249ec93d09be139449f493d951e13ac49e4d699ad21e02556c43d1559253627784e109ce2532165c2cb19ed364627084e713d92b2e27084e71595363607c88b48da703343694d8b8cfe0bba6c4c4e7124527de25289f69b0f1a0c1794cab8cc232aa6c2c6610f6e1d5c58d435b86b20d6a6c0c5ab1a62) (q (ReplayFast.packedGroup 6 0x2dcc0d982991aaa08645b781d304ba0c2c124413180b604c40998b6d034206a40d5807716ee2e0c14c840d016a2dfc2098c47106d09fe09a8407076e2de45a6873b1a4209fc0a7838905c23b5a1c4c133069306a476b427f876e2de42038135077e2e045a6873b1a42349c5b7827f0da60b6c19e8b7702b206a4099427f844a2dc2111c0cb1ac2032c1db8b79026a101c02d804116de088c5b883bf17020ef45a68b7f0e6e1ce430680c11af21d2c211842507be14645c181b5082620245f48b72845b3b4c5c38169076e2de41a4822d026a101c57c838b0e761da413f8b75077e349c38b8b8116de1a1419e8b77044a2dc417486490cb612145c181ad07fd09fe5c38407026a0edc5bc834907161ce43a5841d03623b5430680c1106e2e0421283df0a2e14643ec8b82826b11ac09a8b6b045b06c4116413588e204d2116c0cb02d21b040a34135877e2e02004c009170205cc035c24116ea349c11d8b6e801300241c284970b2e10741e0400989a2032c02d83fd00b2010c1168005069a2df4004806b082a15a42b6838916e20a6c37d80b516d606840da81b317062ddc28c827f16ea04d437c868d02b21d7c257456987fa16a2004c04307fa2e1c2b480090b530e442388d1f16d500261208b75045a0024065873b1a4208c411d8d611a3e2dc45b7814f16d6354c23882db026108b61168b87048215a45ea860b16ea1cf43c5868d046208ec2d48b7116de15246a981d91b8d08b606583fd00d60e341c5856d08d611c42368b7116d62e0c14d81b102d2106c42d406b89a2032c02d83fd0e761ce4690874b00d604d45ba822d0c1d04d6065805b052230945c580b50df62e0c5bb81af16d62db4170813480d71cec3ae80cb08362e0c23685190d1a01ac2574ed7867a2dda307c0c10c1e1092116c519170606d405a829b045a2dc276ac241077e2e12769c3bd16fd3b4611f8b069d9708c45c2499385a6350c244c04b023d11fe2ec85d7132511e623f84790cb5120e24184891a913b264da89ab094a2672761c3bb11ad3b0663487129b1b1a142474bdf89fa0fb25edcc3d17b50f7e6238bdf07be2dfa623c3e107b62df2620c6670cd61d260ec820887e301c41f84741809e0e0a1e7c7490e820f3a3ccc2db0f31191e323864d05e51b7636e8422981b32846468278981717e46204bfd9816000c004838a919323246288243165d232611c823b169110fe5fe8c0c8777311c6c6891a82f310fc1dd817881d703ac0bf485389ce2322403c5dd171e17f431444d1905e13442d28806833f04640cf480790a63b24403487786e23b020cfc4fb033d214e00880211d8621dc765484580f601e468648419082126c25288529083210424f88449d9f107c291418f864601fc07e818e9d9b10f424d84529d97081c0374dbb86ea36ea764c30509a13b1e008802104113b1635d85e50a4921de43b84d09d8719ec268800710ef331c2bb8ec30b4e21da761c5a509a10fc614283f0960b2d7c3308b0484c3098412f8bbe966b178c3fa487f80f601e443f48838ca6195c2c54699899a19fc34c487980ea01e413b8075002201e401085ed041209ca40fc6bb16691ed633d800689a320bc268467b80f201dc3da44d189a2223c2cb867b0d2a1aac3fa44d1910613442cd8878834f069c1e244d180f201ec05380a50b2e134434a86ab0d66207a760c5eb0ab93afe0838139096e05d275ec94309ce25524a0c4eb09ce2502609c5ed0702304a063c279018e0232752c3a90e4a012c7524ebb998e001a679ccf316c912561d584949d730e642484eb781ae04c275ac9f503de25b2759c1f103da269a464c4e911913ac612a86a68ee706a4097452d8ee62172284c5090a593abe4a180fb12313ab621b86309ccb18047324eab8c0218a2712ce2511d53aa62f18ea78a7e171a752c25504ae081a2b9c6770ae53a267448a470c512e9e10c81e305a51d963b28ba698e701140494c6385760b4a1bdc4f906f61182077c0ef0055309620d8c62903b31a440e41a789820e0a0d1c1a3034e3092141c287050609f46394ea388863a86342813f0921023e3578276807b00f40474e9f8dd613cc258804d08c1370e29f8dc29a131d3468481fb00dd119e27d84669d3b17e40424e278ca2389a74dc2990431316662c8241047608c46224c5998b2089411a8c7098b331641148c5095cf13e42344ae595ca2b9a74cc1ed03de27fa572c59f0b4a169c5724ae79d322bac2ce8ae69d33166c2d18af09d2f104c4334e958982211a5f7c2df17dd33f60208209040617b42ae41bd837a33f2149c1e105260862692c0dd1ade05120dbc80d0082027c6b040e581ca06da01fc03f1a493a4e208835707413a461028dbf1d1f0adc02582d48fdf177c3f74e8d8bd209d2745c0dd02913a2614d821e9d0f06ec0a54e858d020e742ca4e8387361f1a3dcc5030f71395671c802b020a0b52705c2b71caa382a2d0c5a10ba23a0632f8ca90c6e18d46764e7f822a131c2324e7d8232350a73dc41307ad2fe63358bf89cf317845a54e758ca60b4a6d7c335068934de27c83f6988314fc2c648af8c5a17ec2e24865852a0cea430c3210e8520de0608dae901b076410c440d819e016c0df840c901301e414980b48807100c1a6838a83cf09640f385c4826b06ac09a47ef8a72171a091c123060a2032264c53f05e9) (ReplayFast.packedGroup 6 0x189624c89a3094e12646518d391139188e705806e88f31264120446b88f211aa30dc3090b4a0bfc46046118cae0b0c160881108ed183e6c68813028230fa305c327064226122fec66119fd17de5ac83dd16ad00d63f88c10805b00b401a8037166516ae00a8025023d16a608b81091005162634f88608afb16e443a449389260f0c20483d68adf038c669456d8bc62d2a2b4c2b717f2366a257c3950d0a110c3348377074a31a475f8d471a9200aa242c0df030102360628045808a0232241c4bd1b790f962e58279082a0f9223cc231119111ae464822f044a2cea226c4a504e110b60128013040d109620f86108847179c35c8ab288431ae45ca433982760afc19c441d8d7617a41558630812f17f404b441786c21f22209ce8f00dd103615b82d30e2607ec0a0802a87ff18e431a84ef070d0e7e2a0839f0b150fe6025804102e90fce01581051b8d0f3e15b8d46874f0e74448415b8fa2056c25484ab15090e8e03d841318bd0e3e355834482b71f440ad8ab4871710b4682415b8fa2129c545415182a22ec40ad8b2282a305440aa8b188693140c561432d865a23a446a849911c10cb619688d911a10cb6252880085d70c1445842e98ca21964178428b815e086a144c6650cfe1adc3b78d411b160bc41a286491c6e0392132c3270bb601fc2788264850f0dbc57342818d761492124c81105f1090621e836109da1142111c1bf0a2507960fd811b05ad078e75e84ef09d62a620ebcac91ba62a620b0c5ef07e5057e32b864f05dd05663e9815902c2057a0a5c29d18e904ce1468d5303b232341578e911b2a013c6a1820281ab181c20a85ca800300040688288801305ac0a3400183ca00245838b7505022e1400080d516fe0e2c5b8828d0afa052a06acb7500020a041d38b848003088c14080d505d60004099828d10ae21fc6d440d580022dec206813316fe03545be81d716e601e46d68da916e201745b58009160e0d240f186c683af00245838249048e03540008281170a04cc324832d0b9906b638481d682d30a2c17440d5800204cc03d8da9044500065bd838f044605a415586af050210341fc80b3015a029c5c28009160e04cc606857b170e00045bf8db517060e8c0d6821504820cf45b98b77050e17dc39680d487470a4c6a98278800305a40048b07084a2e0c000842316e505a614080b3170a0abc0048b0707162dc40b48c8d1aa616ac748438f850202cc5c28009160e0e3c38882af0c4a188c3108525047208bc5b78b71040a3604646438f80122c1c1c7826f02d10e3e57c8700871b09bc380434d867a0bb2140c009069908f66a4821a8087010c6b041ad835606b4140414b991a2dbc1c68419029608f45c2414b829606d21c6c0d10266215a1a5c5390ac50bae1758b75170a0ef4768432d853615ec42b42eb970a0bac2bd8b71077a0e3a175c40f170a186c28740d5851a0cb410c407181aa01c2144cb7503cb08fc17541e385123b5a0a5c38d15f2120c5c181e303ca11e45c08519170e07841d18b791852100420e8b7d07be052c1a583ce871b00a41d08e9307f2105c5be8b8307fe2dc41c681d916de2e14004823d160d0ffe20b8b8307f23b2c1c6c3ab075a0e8c5c08b0716f230f428c834b079e1e72120c0d108460aba0a5c38d083a2df41ef83fb084101c61488d82800300040d68ed68003101c1438071089a00042b783fe800301c41438407089a01641c686e70d8a1ba439f86df0d9a04cc3c8830b072200045b5846b1b3a09040a78b710f32052a226c059071a1ba439f86df0d9a04cc2b3879106160e440008b6b08d636740a7814702960b0c074823917e62dbc6a1894a884b0a3415783fd082610345be8d730e7a1dac2118b73050e17da211c26902d110362b38009160e0e2c1ffc24116e10e2e004838e8007000c1c5422396e2088c1c7c22f160d0e3605f82ea82670bac0998248836b15f410d4133836a0024583815502650e2637c873f072104ce0578b070266321c0b44133826606d60d88b6a82670d345c2857b170e15f45bd8407071204cc0da4389960e02bc10c81d902d104ce5bd84730ace068416d8132869b090c58341b5836a2e0a099c1330df21cfc185c47307210bae0048b0685d309a4157428588320e8213fc1bb029909760d4825c848332340b4c23916dd04d606886fa8263017c174865b06a603a4223844c80d70d341c6400980d62dec1118131170a2be411d824116de2dd402081d9191a354c64f80091b8e09bc5bf83b105f101ae0358223026a04c45c284d100b608ec1208b6f16ea01046468d530b120bc41cb8c6880d704c45c2816900d5088e5b88ecb0263032c1d68b7b02620bac5c38b7704462dd41db82910e220efc5bc8b8106162dc416f83890e2e2dac23881a9050a1be439f838f169a0fe413f438980b60bb40d881691a3e00440098c251c52051a185c61d0af61fa46068d410bda16fa175c33d04462dd209ac2eb170a0eb45bd8135067a2dd2175c33d04822dd2142c47102b204ca140cb6b05d62dda13fc5670ada181c30e8b8484bb01c41428d74849308bc5b8422d86a63002111c13504522dc20e9c73f169904d60988b87053615ec643823516dd04c609a85f1045a2dac13f8b750446053c1148b710502101c06583b716f22d3439b873b0e7235e4690874b02620b6c170829316ee))) (q (ReplayFast.packedGroup 6 0x10400381050206080c0228058800f0edc00380c280ab076464e400783b2016c020805504120dc42ad8555000e31040c9805901da1d1c650827680b3076402082090ab60a4c6a9827680ab001c1d281d9008207f46e38058800f21a46a180411882355400340398762010401c80551a3e307a02cc2d50432245414d888280ab1eec094829b101a1fa4094829b101a076471885810ace161c06580d7074a1eec01c805507fa0104620805b06e2016403c88111c5a03b40988bb5183630245f6806b01821cdc36b8073172609ac01e40738066062461b405983b204a471885670196035c1d287bb007201541fe805900ee01d43788bb5183630246028bed172601ac060803304be0624040873680b30da4094829b101a076471885810196035c1d2803900aa0104620805b102201640748e4480b3204471885810ace0ff402c8c1b1812301471680ed00e601ac060827d17da1ce46ba81a10346106c28a41298f7601040ec812901961eec0ec8293036e24541d2888300820b5410182090ab60dc413b81c500f9035e3dd804101ae04bc14989150fde3aa46df412f8f76076402081298492328418540d7853620342e183710fd1032e3dd81d9008232346a98dc704920da41b883fb00820ed401c80cb1aa61eec0ec8d271b8e0dd41b88369019a04cc64682490b021a6413683a51882016c0e6833d1a3e0ba45c98c1b1c8a1b9c1ee88411079032e68f8c2280ab010468f8c1680731eec1da83a50762076402d812901960a4c6a98219036e355448a8a970536053c373803919aa2f7466e8cb7194a32fc06b8401018206a417083f0807318ac2b3805502a60ff412e803908e20e4439c8313179a2f4c0978bd686273adc3b98ccf1962183437a82ff158100e65f28039199909761fe86f91ad61cfc12e84710721054e5f08ce31996339c2388773080e0e22065c7bb076a0e941d8804103b20b6c0658be119c633540a984711d6e371c37c83710e7e100c66f83130b861fba065c7bb03b201040658ca11c620c2e3f78dc684bb015465d8cad199a04be060825c81970ed402d8567042e04bc1fe846f0df21cfc53b830b072211c467480cb074511be124858105b61eec1da80411882076402d846f180e053c6e384d51d6e11c40768c4289ab03b45dc446f9ac6053c603412f849216043dd83b5074a010462081d900b6335c5ee80cb1b8e0da42ad8371025e172c1fdc41507ad03b61b48077102203b4722412f86d2054c341812900f2170441b88111c8a334417880ed07f6323c61c81a319b211bc26a8519025d29de1fe8a7684931a0c3dd83b5074a010441f82490b1636fc35785ef0caa1504231838294ef0e44035847119c1288e0b280dd1ade051a124c2490fd307640208dc6849320fc29b83a50ab9001e43487e903b2016c511838f0f761c946a182d5000e245415e82489447010464f48af8a7222bc14b4a1b86420c7448c49e38d3e29624deca8915be2b0424c8aa493772d74637496196522da24a2c2550db5170e20a886686270a4c65086830b8503ae0dc831301d5230e6e581cb0295134e17184d2917b0b8c60748bb978e2f3c3068bc8893b22ec24e88c3093622f224ec49d0952288a45dc8bb142e128c50d426184c20002183c30712e9129e55484a715c502ee01980bb04be036606c81891afd249e32d82d501c608b2474c6530cae1632370c6e114ee176c4d746e18bb2175c4c8437b86f6195437048e185863702143c4c7050d2366253870491ab197c2e8858891a3107c30b48c1873a1f3a459c3bb1d86251407b89e490ff1a1443f4125801e006402d81249163091c6e148af8c0a021244acd671a5921fe24882e905321d92105c0a518d21a141058ec090d7110c5b1486190c23abc07c80f713c5218646a889501fa22ca42dc4e71225215e2e889d0906f195c1618d2c906704e4256481d94c203f449b47598ca61242167c759059d204e1928321137520264938913124e0c844de46fb8ce62892083c107022600aa270c1371039120e06986fa880b1a04241430b880a0c2a0bcc4e102f120062ee88ae898713cc2614713898e1c4a1cfc681073d1fa60208dbe801306c4004403f82ca00fa3e9c2ab1d191f460b28d248f9f12dc75146ff89661bfa3d6c68919691e762f48e4c811b065c04643558bbe0d523ccc5dd1d391e462218e9e8047008c629478b8586390a3b5c5dd1c791da61648df28a0b19ac419412f8a0a04ba0c9c0c503251d96328886a8ebf10ac2f285ff07363602360c6b70d81087e14c821e8ebb13a41b084a50ec9043e27d810f0ddf131c377474b89d23b3a39ec53108f2166464d84168a6b13343d643638a6214d41b1473b8d760ab42f285b91d591cb63338d64869f0f2c1a783c88e27044c1bb8464884b174c21241e9842a07a21c3c661070d130e26184628e230d9c23044d989ca05dc26c47098a6215ca381c6670f9d1bee207814a884319a421045ad8b5a1dba131c5d504c51ba6569817712c11b9e34084908dbf39540888d428da70c9c03f84f119de099a366c3710e510a5e2e585c5052e181a363c4f908c112fe33e84be8d8b0acc18e82ce8c8b10f43228b5e847b0bc41798299047906360c687030f711b0670982d28d730adc6f3468d865e0afc2c2434b8bbe0d2a324c13f1aa20fe46348e568c4b267431285171d91) (q (ReplayFast.packedGroup 6 0x3c00d832c80330ee43fb400f8036006402f805d0eca39c4282800f10ba0c243e5400f911600647108d430036003c00e8871093e03c4054809b1102387c41d87a30ea22d7c42684fb03a1006e00c801d10e20c4c00d849707d6350c3c48e2101e2222c73b884d1102387c43e8b5e8037222c00e80190626006c1c8831110e2129417f88148037007405680a900360c442898e2f0465006e44580191ba203c402e8313038a003c26e801d10e2018400d8b0f0a0214743b8875105fe2054229843b0c7210141c4401b80c2016c17f881510322d7c3ab87510f561dc40c98c2b0a45006600e8019029e048c00d87f880330074739812318060064201401b815a02a4288830a8033017425e81c50249003e00e8019001e39cc6018122801f02ac00c8313001e006c02980190626003c055801b046f0bf4200401b80de388411b85be801f0064055866900be016c007801b16a211ac1c68206815700641ba80ab0d7616e42b285e50a4a0a02055c01d00320dd46dd8343015602a404d800f00360abc12e820306260b9c0e843439132048a11bc5b90d76003c00d8281046e081a00cc05f003201741a083f08327064c3474019803a026c054834d03a2017c02d800f0036006404a86b106862d442ab85e3040d0d0e00d800f012a02ac04d834304de05c41cf82ae8033007400c809b01520d340e880ad00be016c12e846b07f61c0c155840705b214940b885ef06c5101e00e801902450fee055809b055e1884292812287e30bb41f5c83105fe222a1eec239045e313a1a1c0ab0136003c380834304de0abc396800c872321242964019869a018402e8019001e0e44587811f06161fe416a806100ba164a188c05f00ba1d941884391803a20121c4c2ff0fca205441284eb094a1e921a6c1c50fbe0c24445432d85fe1002140c00f00360d3410141a78bc6171a0d2c5e70501014e02987da803b1af40d2801d0556069c11b834d04b9069e21985e90842069a00ec1a50866007427981a789ea14a4196405385fe1f1200ec1a5039a014c3fc81a50d7a003c00d866b0a4a108c3968207003a188412e411d87220b5a00ec43300c2016c00e800f034e0e22029c6bd001e006c02983dd00dd014e02f805b001e006c10181c907d611ac00781cd0032047400d820300be016c2dc86210fe6014c3f18b11045e2eea1f5c00f0036080c12e434d801e006c04a87fe834b119c1f883eb0d7a02ac04d805f00b6003c00d81cd034a0abc12e8b51040e080c2ab83fa834b101c00c800f0bc6069427984f7023e1f041a68d4308dd101e02f805d0c8d0fc60e687df00ba017c23382ed080e07341f8818700b611bc71081fd0b7e135619e8b5088df006c007809500ba016c00c811d041205642f685290349119e0e683eb0801101e0e683eb069b097402f805d069a1002201c7db060a1f0a200c82d06121f121f8c0ab01360abc12e83f10156026c15786bd001e006c103820307f71494030805f00b62d442ac85290a560f0a1f8c0ab01360abc02f805b001e006c5a883f104bb0974117888687e3155c10343eb85fe073417e87da87bb1cb410343b58996350212fc23f04bd0e8e0f587d4873f179c2f2832d0c3e38621c8c659108d0e26030805b1c210d8e21c8e1a86b3175c3ae432d80c2016c1e485b91c350c4e26381151ba10c46030805d097a397a185c06100be01743b2871485cf0464724846684fb12ec265812284bf08a45a1425d80b6221c112824984522cc211bc5e90a49086617082df17fd06de2798310835322f463c41a38a660d8a0d0c2371689064e33886731031062618f83211209054e32b86530cb216446f4888280d7131c5cd86570ca6196408a8d431a7619a42328dd100d602943938863061a05d41db83a50b2101ae5cd865902a601aa0adc977064e2472035c7131caa0d9c035415385762e6a099c5bb06ea131434986ab0d5a2d4a098c64f0ca213141f5412f8a7a07642af4129932a267c24d8996820712944b440ef9d663ad2002cdc913f5000e5fe8005000503b63428491095a196402c40d98cbe198454e40d78ce21bea061c4c109e611a202ccddd01dd01160ad832c800f001c0ec804100b6301c02c80c302ca035c02282d50e4a039c15b82190e4e3954057829b073e053206bc16503b2010402d8915043604dc6e380a50656035a061c7bb00b2030c48a81d9155a001c72e80d79a8633f2061c059000e0764020805b008a035c06c80c3043202943dd82d511060e5c71c40d983b2001c02c80451aaa0b9c06540d783b2001c02c80450536203415b80cb8f760b52061c68300e50306083846480e70adc178405983b201647188ca1122a01043dd830a80b301040ec85af00b201ca040c07b00721b7a039c0410b5e36fc2bd82931d5101ae2238e7e80ab10142248c7a806700cc06c40458082082429b8cfc80730d645fc40358fe200d45c683e11831001e60383b7007213441d8804103b2016c37880450e8e24545568e310c561a645728369102231a43dd800705e101161db804500d6016c01c84d100d21bc43418041074a01541b48c6905e2180c0a5406b808201140ec80598f76371a02ac68303b220fc2c582090a821b7a022c3a5076e076410c829b1106011402087bb00a901161d281d9076e016c10c829b007213442aa83711022162c378806903b2) (ReplayFast.packedGroup 6 0x1a0c0bd85370cce15841bc84d106d2085401580e11a8605ec09783db0d12015c26786830a6e199c2b0837909a20da410a8435005603a4070830502b222d202bc17b0ac21a0c2cb805706b31e8443a405782f614dc2cb868306b21634302856106f213441b483f10cce224402b839b05e6389c0e587c686b305ec10a83590bda05ec29b86670ac20de41b484d1005610d463b813705d21cac0e284fe86b305ec2b0837906d2134410a83590a46080a1acc17b025e0f6c037850b060a00141ac456182f6102e2cb835487b714dc34184d10b2e0e74448821508160f6c1cf440b8da61582097c59702f604bc0248c7701a504be205840f107d034e0698438809301240bd85e50826350c03781f9025e041436f87028e2b1c6c3aa47038b3e0c2447946df9a861794209806f03f204bc06e873b0d061d7c381833700e5012602486a5839a339228ec4b30f8a123a1edc6670a7238b2024c59702f6179402484d11cc21d643b94285994238c42e3412f89a2165c35240498d1205ec09787730bca13442cb873b0826350c03781f900920f6c28e84cf050a1a961cf832b0ab90a1635d84d10b2e009c06e82850dbe0bb228ec06f0826179426885970a461cfc1b4847687b701bc0fc84130e76165c268851d0bca1a14311871507b635841a1839f0dbe0e541e24285850a1a923e5c5fb10cd0a1614286268f93050411e47c5837e37aa3e1c4bd1d711f0610d8e31102d04ee19b813a8ee704bc2cf830514091cfe26885970e7e04dc195412f82f613442f282f91a620da4097840302f61dcc0978db709fe3b12097c59702f617943af84d10a3a1cec3818337025e17e4736412f8bca0be41bc8d310d06080c09782ee8f4b28ec24f8a3c8c031a0c30082170b191e861d2800711211e2e54d849f15191e264a3893e8e2b350c06e87148ee7165c1b883548ebb357c13b475980de350c08583428e7f195c39f43db85de086c71882a707b51cfe32787148a4707e4291473989a2165c39bce6d083a120c467471585e60bc40978aac80932ab47188c8d07b500f6024803d079517f61b085fc8e17001c1e346fb8956127c46e46f185a61b9e0148017040d039607282ec8ad313b454a417b82f610a62d2859f15d10f6e35d838f0c51079e0f385c882f717dc0bd86fb0d060ce42b443598476090c59c41af983a070c1ac417b8de21a0c2fb85970df624cc0d783db08521c2c0bd8568885313442cb8e6d0e2a10a21edc6bb0dcd06be37d8933035e17dc37886fb0d760f6c24289328e5b0adc0378e9105dd1c5619b88ce8e1704842d5806f0826081a37dc6fb0bed1c0e35d84d10b2e0d6475580b48ad31aec26885970bba15a42fc83590c511bee2cb86831b8617e46058e6d0dc51bd604e80a10a211bc66a18ce48dcf17742fc86268dbf0cdc19a86ca8daf19a432d46d3800e0f12365c42b086e02d235cc30514011ac65438a94827704ec1764023802e008a352c3c919ea358234cc2b7028e037416a461182361842349c4f906fa118c230836b020d0df627c84450622041c1be84688ceb150c32a8541020e118a325c6af0d5a18a2324c649156e12ac4714649893e37ea323c5ff0f8d162e277885a895b0e74342813f097a101466484ad05d221642c5430b857e0cbc18589328c57037c0c24621857e0cbc62a89328bef16942fb461f8bb61b4a308c10b0055183e10a8e5a8c1b13a42738a5c8bef169c57645c38f16391a167c43d01fa0b3c22945a9928213bc4a94593856e350c2c7c34d05a5161e22485048b03037c08f44f58366355c0e844b1896221aa140c4f5050115be3018605016915a63018873082202122b3c65f19850f6e33484fb168109ce0ce827280cb110c2824035806a0554032858f07b60f845854565809e0032076c1cf0169003e00780ec80b3003c02c4081801e0202060c00f0181015600780548abf003c4614533801e249a083c00f020d082e007820a89c3003c270452d801e2252295c00f106d149600786488907003c2414523801e1b7a257c00f095d1476007861087e7003c1f9440d801e103228cc00f0add145600788028a0b003c70044f7801e16a2269c00f0c1d11be0078568812f003c04b4467801e35b2116c00f045901c600780708297003c0a54447801e3b0221ac00f1c890cae007832a8853003c73242c5801e0b12211c00f1cd110860078e5482fb003c0be4407801e3942201c00f1c81100600786b88663003c19843fb801e38e21f8c00f18d10fae0078da4873f003c4084391801e208a1c6c00f1b59008e00780228713003c618419d801e06721b1c00f191d0d660078d2e869b003c3d04343801e33ea196c00f0c9502d600780b48627003c214402b801e00aa188c00f088d0c2e07282f0850317bc292427d8cd62d0212ec5310cea1c2a120c4ed06c20d6431b86391ad21f2211bc4fd1cf1062e28186a50316322c21a423381e237fa0c9c0251bd9055e32d8101801e0402092c41719360902091c5e30d6102b61b586c68157003c08b8e3a81530854706409b81ba051a032c5f71611003e032800f015209f404d40a980ca003c0ab883105fa1f7a032c00f039a01946518e2e813735043fc406189a62fbc5f8405f8c6a18f4365405d887a0e1a02dc1fd0bda344a029c5e1003b13d42bf401b8cb21d62007c01d00361f6c0078236803b))))) (q (q (q (ReplayFast.packedGroup 6 0x227e2eb85d114251d763ae8e7e83cb079416981f507f522763658a8e86db20bc1b6834a8f430bfc3d0483d83f218323f2c7db03de128e25184ab093e2272251c89f0946267a306c32b0c1910264aa8943093225221e0c42d1079033e1e083c70812033a21cc4391322174c4d9419f833e1f9244dc309113522e654c836114e1019608d80649123224445c48c39bee1e6a1a7ce17069d13c654184f112c505fe55e8aa109322b6a04ec09d02fd10e62ed85d514fd0c5e1e58399087109861308bbc81cb039418b48bd812e171a453c47f114d1e961b283ee8c7b1a7c31e8a39082e2902337c6710cde2ae21f6c41b052d0cce19983ec89371e9424d84a5148522e656b85d5134d22b62fc853f19f1229e53c85db1361179e34e8ad488ab179c217836f1a6d105e1b08455082d226646688d7048223aa44ac3670c2104ae56288f9025628d239fc73f136617444d748918bb217444d444b98972340a1c0c11b10e10db61c0836c8ae337c4570454f8a6215c4351854e91171944327835c819f033c21c47f58fea2b7202fc05f04e1221e34e8a2691070d5c1c98296910317442eb8a7e818f031c13a447995c62b145418479155121f626e86f31261017e654805e90e7197c33088d280bf017c54f487186221fc2435c845012e1722434c65f19d91dae2ee876b0b89219e1d083c290bf29bc2528a5e9097363c56648419082212c437849910bd096612c8830837b06f41e147738d1e09c43d1877b0ee5104620885cc90c70f4c37b47738fbe2d943b9470b872a0f1a2c8c4a911d50d4e1cb83530e161642253c4a711f1217634f8a5090b7216c2ea85d30ba2263242dc85b135a176c53a485b8bae17644c747f5959e140c55f473f8baa1764575449595c62b542818ac4891f194c32c8495091d192e39f81f503f61ba2305c7f50b0d160e35d864a83130624305892c82f70adc335817b1032160a42cc0b301420aba427c32700fe2b2a2c3c53f0b0d18c62ee86308b0f30ec2c3802a909b219c14b43df87be2f6c5ec484988c21abc2b1484787aa0d7241fc797191a0d122b0c67b06190fee1fd8560907b20842e44837844a2d1a418c0d50b8d20b62e4850f01aa151468e45c98b8e172403d8100834339d43e6415d8342057459b822b18ad068663681a118991cde6638736904b2094114822f169d20965a2823f18d9170e2e182709047009c00b811e83a3027c05781d08e0b25fc4c588ff13121c1444d457f847e08e41178c448a8310241ae422384462b82294c6570a82150c2b043498a5215fa111c34915a502c605980b0837f06fc11180b30675206616982d50096341a2c1c58305e5205e277869f06420e1a40acabb094623b21ffc3ff04e12046338849f04e109e650e84ef124901d603c807504f11f9656384e512a51f163e289d7093e276a242c1fd0aee2264169836906f20fea199ce930785047618d83330909030e06187e503ea0472402c8a7094a22b2399ca5d083e2a521b6c36d07f50586113840702c1090625282408c6716bc39943a78b5e0e9a054c543015104c62dd813081b3197406c44d98d3e13621f2c3e50b8d0fce1f9820887ff18cc1ff444d89ce1132237c66b08dd200e15b89928fff19546eb418f89e2063a162c2c70589100e201873e8f131e24252849f12751fe67458e6702911fce19088fc87070d4c026c04d07051fc63f286e48f2319ac22186eb0f22042c28247e9953e139c56c419f89be13ac4a74119833e04623f2c37706ce18441888e948fc70f1c1e080cf1ac11f7e3ef8929064e26023efc31f064224023edc8db1561054e33584d10b2e054c1cb83fa8d031a0447d831f12111e863ed87a114311f6e252849f142d1f563e38975064e246a3e3c3250646241a3e2c4a50936279a388c377009611a2231c4c708c6131c38881068ad715ac7668aae8f43126c50f478b8f1612946fe458f8572163c392464d8c9a054a358ca5b0d61170e33785c281f703ec462460d873e1ca22b4c60d0ad229b23b9c77312060c844c14773864e0c7c49542e793ee277a0dcc327130d049e07581b9024e0b5208cc11905ce0b543aec37706ce0fea397c72f14a51d6651484a514391cfe16982d9022e0fea381c1bf03761232296c52d137e0c7c4b7461b8092186a374c3fb01560b52302c60509d613c450845338a66286427589208b530bfc2d446df85fe0c2446246d3909e22e2244c2d305aa10b42444681864e0c844b2464b8c96372c24186308c0b247c27489228b5316a450784f1124116a627784ed123d0e9e34083a6819325042d48a94807b032401e45c38ce219cc51045a78eba09d22cfc0c504ed162e3748a5680cb19a403245618c220b522aec76d13dd114631e8450859f0c94167453389de3622296c31d06462602286c1cb06610566650815887b71c2c448417b81c2047a097c58b121a13ac4ed40578cae08f2024c05700920f6c0bd85df02f604bc34182b70b2e14340fc866709a214dc299855c825f012402b812e8a470cd41764057839a015a1edc5a70b3e0f6a0b2c1650ec90f6e18488ee86b318bc17642eb8bda14b2146c0af013a0aba02bc0570092169c2cf8af282b3086c1468274825f169c18482ea80af05ec2cb805706ea0d5202bc68302f6165c2b0835902f604bc1ed805709a215841bc836907e214dc34186670b86) (ReplayFast.packedGroup 6 0x175c28e830506121a6445282ab0fa61e642fc81c30fee09440e5846681230c144e6408d823618f4048808d0bee18f431c82ff0dbe285403586a58482287231cc6d305fe28a2248c5011a790b9e2d98736852b1b4c08d82e7092201bc14a86058a3a0de47278ce5060a181434f8eb11389181602488110bb6082c4f545918a621ddc3be8cb9175d14761828590852b331c3e9879d119e0a5406281c303961b2c1c485fb151d1246369860505ce046c344863d05b21b0c0468ae50b7e14742488afb044a2c0a248c3a9061a0b4c15d86530cb2373c13884970dbe01ac24888fe8a3b174431c44918f420e54248882908d5082e09f86850f9e110c1ca8713041614747158d4b04350bee6fa8e8085cf0bec36986ed00de0c141bc89fb00921a74352849f00921a9434c865d0f361ddc173874704f71f3c221813f072a1c4c13d80a3066e111a3a3c96b161a27a2173c2e7161a162a352c6991baa1a92376c0910c791a96376869d04e10bee352809105f51cc6486824112151a7634e89f28e13175c2e8885e8bb727ec4f2824113a916462c885da8da7073436946fb982a282448d89c511aa1e8a376c7691d011b4e34086a580de339234cc5d90bae259a340c1cd0dbd18f61828e0484e70e44139463b8c7618f231cc2ff113d186e03f8b9e8bb727f42e989ce81231a243da83a9012116a6182880e85a30b44102458f8b361c220a9c2b702a5159633d858e8a8706ec2d440b38bbe02ca0f4c54303d111162d988ac8267151443140ad888a02b2098c13102651476221851c895f12bc3e743db8b5e0f6a168c2d10ac9097632f825c89b30c8426c45c38cf614322d4c6991d0d0b3e27782ce816702cc457452b858214aa255c4ab13a116462eb88568b1725b44b3824112d115c6150861e8abb175c2e88a80818b233c69180c5072113c64ab8589149902363ce808d05b112ae4fc824113c108f633484430d0a04fc3e78713047a0e541f844a389e619a425144a985422342251c85b093b1aec5a0410381de07bc0f881028423078410844798cce110c25b813f06ea015c424445b8a72177c2e587cb0fdd08b632e822d0f461a3c31a8dda845b1d4411644518b1615c202bc65500ad10961468daa87cb38ac6a5874682bf158c0ac815e83d30b040f443df8582086a1bcc305175109ee22184b70d0a04fc6f5415d8f8e1a02096c3df0e09046e1a58375025604b408d8425038a398c2548305100904b621285df0cce04b427f8700825b14e41a588750bbe15f40ae827b025a02842d7884c82bb1144212811b0afa0d2c2ef8bad06f20da43c58667105e14e41f8815d0bbe1a1427f884d016620c4371872b05dd0576197815b8d4e24cc6508c4b05d9046e0ae85df069614e443a85b9175a0de4417845106d20fc433383e500b210941af812b02361eb4347830502b505761a588750bbe2eb42dc8539109a02cc4188ca102b90846108883086db0c141b6442582561a92201c42511b905f61bc836902f9056e3d1875113da100c0ad845a82bb21341d983b710b205720a4c3750291116e2ae89e082b71ea436487a30e62056a1b6c36d12e2176c4e8445185fe04ac18289b8884b17542e98978880f204c4874403938e1db44e540c1898e03021b6c5d30baa259a17dc68905f633aa180c40f08361bb20bac175057b06c40a6422d88a21d0a0adc78f084a0f340ad41b9894a16420adc5f108f904ae242812a829316bc6ef412b869601bc3da812b06d2100a095c06f07521ed434480910bd60dc444940d781ae06e4497411b8b2e21d2048c0910dbe0b4c16c84bd0cb2194c15d88ff072a1d3424840d7863e0c84483409181ae278c0c482d3057a0aec32b8963150626d4278807f02362bbc116865f01222aa40ad836105b20734639811108f22e6420387570ed61f9c57b409180d60524095809108b5046e06b8a83136a176c2788ac50312046c554815b13c60b640e680f1160a2b8a0adca3505fa23e208dc36d05a5035e16980d71212046c16c80f102220e040ad830112061a7c45381cd0f1618e2214c2ff145d0e060e689308603054c214411b81ae0b4c32c875c81af242408d80d706020e040ad869f094616a432e87430f460bfc24e8ba08947175c2ec889a8237242406b865d05a60aec32c87f11492170c18088bf0c0a056c16c847f0e861aa4308811b0f461c741cb81530d1e193440884a30fca12ac2d988df05fe0a8436982668b870b4c4848a490cb20aec3f88301117e11fc302815b0c3619743cd85c30eee1f945d786fa92130b4c15e82bb073e0d2a481c2ff1419056e17f815a8257258c54189b5025608b403f8b8888b729644b18ad5025608b40bb8be6845b2bbc0f789b481572d0422d81568073042415b866b03ea02ac116803901110f9612983e487ef0fac1fb460b8bc6182a2a3c2b71072151c30843c987d60f22480c0af013502762d1895e8123024c048801301391bf625b86fc91ff0414088802a91fb0fe400648fb949628fc24c8a4491df168c56847f3953a168c552404d809a1d0416b415b82b60c7c3f9489f913e28b246ec97b0bb6284a338ca550b46293a31cc65d0f3609c43a986390ce219cc2298a168c0b0bfc30248b783de21a2361c21d122a318a1c0c2ff061222da061c4c101860e0401482bb03c908ce0f586c304660b6246dc3eb07dd)) (q (ReplayFast.packedGroup 6 0xd6e2638879038a02342f784f906de1a4c05682750f6607840b0407d80721cdc2a481eb07fe3b1c3d6835b0a3a01f413486a7038a0de43028809060a168424f840680fb00e42a483ff1d8e0d6c0e2807c86b7131c27c836f0d261ecc0ec816080fb15241ff84c7007201f43d98b5106ee1d2203ec54900ce01f410481db0db5059633a868307fe1c441f983f10152085417982ef1cb60a7474141618d8e059423441598b0a38ac160815880730d6c037803902c207d40fd86890a92073c0e481b510e210ce18487e0836b1a0c6a182b70cd606d20e7c5bf0866073a223c0b5084636ba1adcce502c3073401cc0390bd20d6c33582b71a860b4c0fa8161088e331c46785b3001e06f4206c1990e5506f634282b705a607d46a18823103210343cb82f2801f12cc22182b705a6012c33583fb112a134c1ca86f5001e35840de444782c20d6c15b82d31a861a2401c8447008a133c15586bb0f7616cc41f8824888f0d6c0b082b705a6350c335803905561aec3dd85b3107e127422e864910490d6e0b08ce4831704fc1ff83f9088e0fc43cb8d4682c300e46638085919e070c19a81cb012e227201cc5490d1216fc01c808500eb01bc0fa81fb056e19ac3054039807201bc042403980ea152434485bf0d0602140fd81f51a86062c1ad8109089213f40b080390bde0ebc71f444980920dce184889886b70adc3358683036b20644018d8701c615e432d418b810a350c0fa82b70d1201d42a485bf0d06042c7238217036a15e40c54329804618420c5c1fb03ea350c59a8683056e19ac308889506220d6c1ae408599ca01d62a486890b7e02141ce84bd027e3324750887f0896112417487650e0608540c581070bde01d402a83eb00ce0dcc1e1418b87f234742884085810a01bc2a48689010a062c19485bf038a0fd6341862100920df60978429060a1bea194c5ef0b7e131c187c4f906de1a5c71f837d03d3094c0f4418b810a041e0e2808c810b152434485bf010a041c59a8d43069a0d9401dc3d302661f5c13582690c06157c01d4107810a152434485bf020e07142a4894b03d61a0c0248339031504be182812e831710a40c585d11c2a1a3c3d1876308a1062e49e84291d02202442a8ba313ca246c0c589f2820f3b1c1ff85bf0d06131c143836f0d2e041c32c81db042a021c09d8d8705de288c19a80b507d61132042c1c50a921a242df8b350bc6152434485bf03d6120c2e281fb03ea1a0c6a181050b1a0ce4187866b03ea07ec34182b71a86041428a815701020fd404282690af61d94511816710490c3e3358683056e350c08285151262012432f870909361e2419087b110d21c8c32185e302ae02041fa8085048e15ec18783291c4d171602483050bb5120e2a4806b1d8e178c241433992660ce40c045a580d60ffc26381db0412070c033804f0926072c2b780848907152434485bf00d60ffc2638483042a15ec0038209009e124c04244838a921a2426385bf0d0604ec2d28067009e1c4c32a8e2703960cd405a839b089a120c2ca45a58a921a242df806b07fe252c341820907e214540ed86d707eb3aa42e586031c950dae27c813306d60f4c13583f48b43012434787a30ef62ebc653891706423ac44e044638622118a2c6ceb114910fb61f685c48b1736444ec89da8a8f093c0e286de8113178427e8e3f01120f4c32545338a1616fc3fa8ce8837306e46ec44f58b2a0eac2c644b18f361c7c434440f8bc20f442078bde88cf0e5c441444d8b7e0e6c1e1422787660ee41134429860a1f121ffc02919b50e8e4cc841f131109061208a7c849f1694127426599e620ea127c4290dbe073412782ff08cd093e31e824f0a920a52127c2ff0c7a1b7c0358429039a24945068533143a0c8434f8265049e28cc2e885a107460ffa132c63d0dbe01ac50e81cd145225f413285d90899119e5148759093e30cc512424f885e0694155824f198e233c2588a8f0162157a198c6bd0502119a15dc65f0bb207cc678425585a60b6415d88fe849f10bc54785fb198e0954198824e8957231450688d9144d099631b86350ce625f4514892504ca176427588b68663021c19844298956169431e842909e912c646782ab036612c227ac68105fe1a9451444b189ea0744691819d1289090656e8241154512be2ff839b1ab912ae17f8a148923009c0c04467839a1222214c06b0dbd0a563928ea505720472132c925064e25f20e7ccc7151e233c2fd81cf0295040e25784b0818b151c37540918a7e10d2046c11b012201bc04686b88123023408d8428811b023403780910faa3ac4046809100de0c14660808d00de0c1448d4091811a01bc18289d50da60234037837908ce0c1404882950d3a0124062881119ca040c46089ea8207012440882410cba12ac4eb841f073a124466440c58da602340378e4e81230c2418284670da60234037837900920a5434e80c505f6040c3458091114a113440889c711822722062c6bb0189040e04680490da601bc1bc8305052a1a74233826510220c2417d84970bee16cc01e8103118225ac48781ef0c35040e182808d009201bc369811b0e62162c081861a8bef11144544265860a023403786d3052a1a7408d865d12260b9c077896d11620992062c2ab198e1f4c3ce88cf018a072c0d98335016a14fc4004467811a01bc14a811b0b9e) (q (ReplayFast.packedGroup 6 0x7041a281c7066a09d2096c33702860bb205bc23504722c52049c3dd1671000613d872f1b660002016c53f0ade02d420885948003000435b81c11afa00b442c8093067a0902049c1c71b5100b66a085490ede0efc102802d00db01442bf8249165d014611a822504722cf2016c6b7068a0cd46a084c51afa19fc332821b03263522000cdb31a8215243b784c502420ecc1df86b71afa081400080150026014433f82fb1c8e195c01685e116b500062128d41098a22cc35b85490ede35f40008101005a0e3c6a080090bc2024c33284c510fa173c09083bf077209ec10284970b2e19fc31d806d0582055c723843b03c209840a880b701df2efc11f8b10816f152407781ef070e0e8a036c093024215241028d0f04c205440368b1102aa2eaa036c63b0a9203bc0f783a30bfa1c12016c67f005a0b041088e46805b09ec17d8259015e0b2a000c76f1a820ecc1df83b9098a1adc6be827b092e1994012802705f6388c19a83371a1e348c05a819d016e22cc0908549040a00045df8b1104562eea000c549040a0484000802d0a2607bc09686af0c0e079c1ec806d0daa1c3c0ea8bcb1176088a0eac1d50506092a096c6f307ae04b2130c549040a228c0f7826085f7074410d42cd803a3682165c33504810b0e1618dc4851312545f1427b857e0cbc144893283cf181c0f383d70052151412c42758bba02d404b862d03cd09961ea83671bdd09067118dcc83e7178423383d306b906e6285849519d105e650d89c3064a24b20b3c16712e60c7c4e1416786460c744c2412f81fa1b1206bc43d05960172062c869059a0e1a053cac509322aa2046ca6714e228dc49b8d2b14d5007600e808d0a920044010820700de16a2046c01d0a92023409780a70b9e176418382b71a8607242448d5b09460dbc1c540a7825e023400e8549014e0adc037841303d610b44108e910d4e05e40e484891492031406b830902cd031603786e70189059e24b81c90092391c3288b6306be059c68c4179803a152405382b7025e02340bc8549003a023409780a700de104c10381df1d22301c6a182b7098220e431782ed067a20920bcc1c90911059e44b84e511c904be00e808d025e17646a6412f814e01bc2a4801d0826081c0ef808d025e0adc0dc88390c9104be053806f0a92007420988210d4e07ac046801d009204bc73e830911d6228c46388d7063e139c740412f81ae0c24475889709d63a02094c1f3020636e40c540a799ca02360e6801d0a9202340378e91079e104c41086e707e6077c6a180f100d6029c2ec847f025238d44d2899d02f20f3437b40a7811a351400e854900de3a4420988210d4e0f3c0f5806b00921e2c06b893d1d0102360e6801d04820234053830502cd029e0e2808d025e09d2046c01d0482152400e80a7038a0814046827b092e1a4c012827304ca125c02487d5050e1a5c07886510672059452482a983e6062a13dc1c504e609d600e80490faa0bea139c3051221099670189aa848317646fc41bd87a2079a02ac13f080a015410a87648317197c258416793f612944f2416593f627ac4e2869f102104ce6c380dd1c8d040e2ec8da2814f040c13d408f814210c4433407d8ade309a01cc5dd1179008e2e485cb082a052a00ec01d014e10ca00ec02300fa00e42f7801c8073029c047802300fa01bc6a182b70cd600e42a48c0702661a141c181c91c1e06f2099c06f180e350c02582b70cd6152409986830706072440c817b1b0e0bc41e28217066e0c4a099c549019f01bc6038d430cd6178c70e880310461fec1a487b2814f0734011408f804601f403cc06f03ea350c0258870804701e4219807d00f200e4011808f0e6e01bc0fa8d430096029c374808986ca0222053c68900de07ac6a1804b0cd601242a488031046038c04881bd008a133c285853319d20994111408f804617bc03e806f1a86012c03d402380f201241b9807d00721cdc03c806f03ea07ac6a1804b056e19ac73e83fb02160c4400788950bc60124758810102ae008c233866d06ba033c24b868f0f461eac3ba877b0cbe24e42ae84f11d022ebc42a80818f722b3a03dc1f506d60fea03cc5e3007201f403787371a860414025808100f201ec05280a718d61722040c07d00721cdc6a1810500de07d4025808f054a09a4080882d0102172a047c07d00de164c0e1808f020f0d9409983d304d6094446d408f80fa35146a181150702012401c806f03ea023c2c98737020a07ac02582b70cd63ac408084670a16041c3418e5b06a6001c24b81670aba3a0442a8961047e38cc65e41079d62350c08a8d4500de07ac024810682b3342417641078f161eb434787a30ec609041328450811f041402582b70cd6382c28c850480fb33940e681c500fa00e4256807d00721cdc1fa807d098e023c04685ef061d023e03e84c7007215241ff8ec7010e023c1548165098e19a40e1833d08460e6c0838d0b078e0ddc22c84e0820f0fe41748e5d0869021e76384c709f21a4c0b281db010d023e0e58ec7098e05946af86af0b4a023a03ec54900fa12f408381c5027e1a1404681c3039617bc0ac8335067a09cc13a87c319421d92083cec7031501f60e2807d020d082e1828a08820f012401c87371d620df203ec20b007201f41ad81070552131c33485ef050e13e434b836f015a1ecc19f878d05d1) (ReplayFast.packedGroup 6 0x104c15b80010cd600742a4807b0112021c2cb8ae509ee02341ce8e5b042a161a046cd4309ee1a0c73e806f056e19ac267811706a6192a044c5490e7e2204044864a810f026c01e807b0002007473e85e7011a038c043402d825a0cd40e3802c81c71a1401e8d43021201bc20982b70cd6038c0fa851902ad038e01e806f0826000400e85491b7e2c9c07140879a8603c403781eb10d219042538086813700f46a1807b021239f4000806f056e00742a484cf008a051c3418e470a1612540038b6711f2055461081b10135051e73e8045099e16fc0dc40e394b20c7c4da408d9cfa075a03dc001007a350c209866b0a9201ec572808d1006024641180e3012102362a48ae50d06165c6a18413056e042c0468e47042a0c44237408d8a52350c007839d0c1d01ee01e8d430826000400e807b0b0224cc0a3808d0ba223d456f8a5512be2a9446c8ad0828f00f46a1841300f616044998102811b152415b8489044e350c2d581e301e201bc0f584130cd621a4297864100b2078c0228087870e2aa203dc001007a350c209806f003a021c0fa800f0022040c03d8951011901ee2e7807b1101040e000801d02060c844b141038002007452c408d882601bc0fa83111a86089c08581eb056e21a429780770bc611bc1424087807a350c085800100de07ac20982b7003a15241038dbf10421cfc0ef86a713c606244a8807790d214c441c8e470d062bd201ec001003a00f440583030fba0734000803d003a202c18187dd00ee07140434077803a000401e880b06061f740e28001007a007443788850ba2202c03b8933106a0c7434f83030fba07c4268865f0fda13ac130818b10d2346c078864106be079a043c86f198e202c03b893309a2040c115403d828e073400081d5044600f2042c5dd012e189a01ec15b010a051c0008549007a021c39c8001028e021401e8549010e1aec2cb85dd03c2070c0e580970c520cf41f240878b2e12b4572403d810a165c0a38001003a00f439b80870b462b7a043c001010a152400e8597028e00f439b8671056602740bc89e30cbe13ac04387f301fa0234354872104761b12046c5d10a962b044de82ce810f15242cb873715ca14fc2f1865f11de12540bb808711021edc1728767048e135c1e685ca810f131c04381e90d2500f60bc85970a92081401e85a30b362b7c0f08ada807b165c01e81e1025100f66bd89e30b2e197c2a486710e7e027427586a90f6e1c843b386c501e203f43f984c7050e26d42858495011a00f403f8b9c8253166c57a4085800200745058147038a04a40a38001003a021457182491af61aec12581e304561a34353832f0482091c1a2829f057626d2115c1e3049235ec4f1822b04ea17644da4275831621a4298844504e908ae6bd82830bb224144c289a113360acc115428383c609246bd818b10d214c413a85b303c109d655080fd12b5092e0ad810393c609246bd8549040a25444da85d9020621a42d9853115e904a600e8001141604a4111c1c5028d04a6000801d049604a47588001003a088c094822712c60986000801d03c605e40f8818b01fa2aa2111c01d000204a4113814704962544111424b8ba22bda113ceb113c5088e000801d03e2312432f818b10d23464078864106be258c0ad81e78dfa12540d6ca5909b22b52094c1e70252051c0008223059a007400085e71af6152439f814f05b6089c0eb8ca7030e197c3cf88691a321c6c2988af70f261c3415082630c2e099c59286d10db206b41224227800200744da42238252051c00e80010492078c6bd82230d1a1a9c1208247044d09264288d9e844f35ec2a4873f044e26d2120c63f15c62b1455489630457126416742278cbe062c3cf8beb0e36098a111c1e31af6152439f865f02ce278c0c588690a5e088c5f581e30f3e1b2438d82630542089c12386130be2309c40e4223933603f44824129803a00040948a0a8423138c4a84129828e04a40e2815b865e056c34186208253051c0e2801d0002059c6bd85490e7e051c32f89b50422278c2638951118204a44348ca70f6e125427c86410f261d9c046822704462952113c2a10952187c4aa422392be1364568410395f60aa408180f106be1bf4285849518c108460b389b51af6152439f82050b7e2bec263895110d2329c09485310f2613e456d8af1095229ea0f7c09708562a3a0f3c00103a907863418dc30dc6302a0eac01d1415051e00e80010147282c18188f880230afc18586a7065e1a0c65080e48003394c0008021018a1adc6be80010022152476380991ac2029405180211b66086c120833d00d9000633f86b5000103160a38d42800300040a88a928003394c00080c51a8601bc0fa8147856e19fc35b876f1afa16d40e040c582a2000406289fb0cfe2d840628d41092e1adc6be827b1b661dbc4f28a0513d628244e2843d0e7a17444ea82270776205c48d40c59a82125c3b785970d6e35f413d8db30cfe2d8418188d711c623dc46388f3087a174434f831d0a620312057ce470f2e321c17880af028d045e15b806f1a86045c0848dbf1c8d07060e08aad186a391a0e0c2f105de0a2c04d40019a8213340004193846e216a000c6b70cfe152400082b700de10b47488d7d1c8d04d633f81d11a4636ac19e8135051a0bc417685b107bd05462628d4080031dbc2de80008287)))) (q (q (ReplayFast.packedGroup 6 0xf602e81cd0079023e703827080bb339402e40858e560ba202ec03d039a028c1da803c807f277418188d2807b00fc01e808f19ca12f40568525023500fe01e803f00ba000404286b880bb00f4727805d09be00fc0a7803d060a02da02ec03d00ba0c144ba85d50415017601e805d013600fc05581c50fa902ae2148049041637e41828165182a279435387a3045a091c38c835f04c607ac1a5405d807a026c01f804900ba043c0ad836d02ba03d204dc03d011f000435c403f99ca00f604d8101007a2b8c01e803f01fe1a140558973140e023c15080f713a6107c069868d02ce278c0818bb31182035a069ca0713a6107c4b982a1011e1a140698bb30bce040c0b388510d4e0cbc593891904ae05f429c85df06960be403c410396561e7c2ce86c91406045c30a40d393a625cc1ba86ff1626056c4f88c730c56246469189c302ee01fc0698b9681ef00f4081803e815700f401f8663021610e408980f7029e1a3405589e30f6e1aa43838721025207140f689e30cc604cc097818f12c504be49b812f146d04ce5528a610ae2250a094c03d1369045e2f88632822700f401f80ff1b761abc436823d0145042e01e803f01fe040e05180ad86e231dc2f586670d0a04fc25e80570a4a158a02ec4c706ea17ac1bd828718ee02b40cd8d9700b900fe01f810181ee0404042c0850e7616e43af8d311b2a14dc0cd8601073e02d410a813a810b1cec2f285b90d7615f429c8079100e04ec3658084820300f407fc00115dd00fe01f809b81ee00f410881d6807f00f4571803d007e2bdc2ea89b4811f25cc2ea8a0680bb131c14384f908c21a4c08981611c4e1d940ed85c9011e2f44199403f807a03dc0008aef00ba31dc01f8bb315ee282c4da8ac515522a0c1918499083e026a01fcc770b5e14dc3418375021e131c0a4886d1a520f6c357865907361bbc0698d97079600fc6c3405d800200f407b8aef01fe2ecc57b8a0b111a26d44448ac515ea2aa46d082a11086167424c843d0bce017207fc10f02b612545058ac512c62b543318441035903de01e80a281eb0c140b240ef8d1e1e8c3b180e3957625645288d2b1599035e23c84b70a49033e4308121051102de139858b11563662055c16706461a34450409b892a179c28d405d81ae01746558b2b01ea03fc20f81a280f30764142403d807a1dbc2dd8204807b19fc5b08d41099a1dbc2dd815104f601e46a08001032601cc29684bb000209ec42e8d41092e08dc01e85690e861d6c3b88aed0e961ccc4658a651b0a273a03cc76f0b7635043b78001099a13141df81210ffa04d403c409381260f7441b4079816e03ba039c9f50606239a01ec6610cc6277201ac0051c4a256407b801d92b2294456c8acd031a2aea000c035000200744474035807a073401a403d806a0724039809b006a00f415b80ab1a8601bc0fd81f50a3201e440c84b8815701cc04d8035007a0adc2a48489056e1e42039c0350392026c3418035007a0adc2a4806f0826350c35e87bb0076085c10a8e9110e206d440c8073066e0c4c4118683050205ec3a083c4813700d401e809b01531a1415b806f0d7a20fc09682f305de072440c833509e61424076409b806a00f4000809b039200f415b80010a9202762448331039e033a04dc6bd00de20fc6a183590a8639bc3b28337066a0c4c3dd84130a92130443881b70dca1a5c0ed834f1d2e34342df406582160192044c2b70cd60ca201dc683026500d601e854900de00ec04380770a9200f4037803b010e350c15b8001003a00d4094862f1b0d021e35d8e9105ce20fa03bc6851a860adc33582ef00ee021c2f4840c810f04b43428b2700de104c103882103be1aec2ee8143055a22f203bc2b70d0a0bcc0a086bb00aa350c209866b0156206201ac03b007a350c209806f056e152401a810500ee1a0c2d982e70a2a1cb41038dbf0c0202a46c381cb0c8d01de01e803500761aec6a1806f107e04ec1ac83350d9601dc54781cb012d01de01a803b0d7600f4037883f0276104c2a482071042077c0e580770b9e22f203bc03d006a351400e800100de104c6a1806b01e2022201ac03b007a350c209806f056e000400e8549006a16cc173808d1b7e026c03b403580761aec01e806f180e000400e883f006a39f426780450a16125411040358d7601bc41f8c071a860adc2a480350b9e175c04d82ab119e074469181b3033a09dc3658a8f0b822a0c4a68086813712246ad84550dc100d635d806f107e301c0f58d43056e01dc15588cf0bd207d40e88d2303660674317827703821b2c54785f10b8200d4043c4cf008a209201ac66d08aa079444a888b070a153c478803514f501de03781eb1a86104c15b8549040e208421684891ab6077c353845513c606246c9807680f71274686845d08be124a01dc03d0002007432f854900f6351403580550076021c04e8ae50d061884477849515221364338403b9a860414209806f0a92173c39f88810b2607d41b2810100760a1409d810680ab104c02a8622810f007401e807b1a8a000404386830c4201ac54884951a8a197c0d68962810f000401e807b1a8a007403581e31a8603c403781eb08260224113808702061a9c1978ca102b1021e32f80868113078c0f5865f0a92208435389e30312021e434879b0c8214c43a98aa102fe114a03dc03d1a86) (q (ReplayFast.packedGroup 6 0x9e1aa855b0aaa007c1cf802703b6171a013c355003e0e7c0ed855b0aaa001c1d38027053a0352013c01f06aa0e7c0ee81db062a001c1ba861906d20d0c5d98c0706e200ac2ad855506be0e9c013843902ce07740ed831501aa278c05983cd039a2a4c3db874515060f8c571841f15ed009e6a5863c80430084101867b079e0c3200fc355003e15542ad8371000e0e9c60383a502722c3c0138e7b07d9007e1aa83b1004e007c01280410e7610740218421033501ce013801f004a1082037c3fd0e6a11cc0e986f880bf0ff41f0805e80cb048408f804b0751017e05e86dd0105017632f85d10f610166000863c80ab000417e8a24809308640d44047808e3a646bd8972808f3a644d740458baa378201fc1fd025500ae0ff81f7005500f63c48408807706a401ac23104862cfa016c2fd142900a61cb864c803b212c55d40158ba2230a005c371069614e43668c770bd60a5c005847d0142109c20783ef008e1b3a007c59b0a6215d2000c00f000220bc43d40118b52223a007c00f0022005400e8537080201ba00ec011002a015400e8015001e01d4008401d802a003c00882b71a860194209806f0d0a3a443968821005a1222007c015001e0044037841303f20214200400f801e004400a806f010e01da007c0110d0a005415b866b00de104c6a18d3900aa16fc054801d025a017417982ef066a003c4018157090e11ec01483830fc500a60e38d610791003e342866b08863454007401d994220fc64681d91d221aac17d819704ed004600a80111a860074082806f005207e401a4029802a350c00e806b1a8a03c40088db30002073457780c90d62056c54f80291556114a014c74f0ec2038c56c401d8022005415b8d43007608540148109003a00d62d7839f06a900760088683002a0adc6a1866b005213dc6d98e7d008a03c400081c9011a1fa42cb865b08762bbc00e84530eae1eac703803e805300540088d43082619ac0148091023d00a615b8d430076085404440118052005400886bb1a86066413e4029802a00446a2806f056e350c08480af0c9e00d401e81f90052177c0394035806a00540088d4500de0adc6a18109015e19b40248e7d0cfe011434787a30ea203c4000801d03921fa42b54035802a00446a2806f056e350c08480af0cfe000401a848515dd00d600880151a8a01bc15b8d43021202bc33f804b000200d441e8aee808b07240224035802a004401a85df1a8a01bc01a81f900520adc6a18109015e193c03940359a8a01bc15b8d43021202bc33f80fe802300442ef8079002a004401a805903f200f429c805f005201ca03cc03500b2004435d85b9107e0d6419a83370d960cf440f405f8402041419581f9007a056c317805e80530adc197802901c901ce02f890104b1017e12c80790a450166037801480af2c84133403d83fa01ba01acd430029004600881cd002a00440358e531a8603c40378001006a00f404386bb0276072c0f780ac807b2b94577866f0d621a3c3d1875115b22aec5af8a9e806b0004729819f1a86041403580f100de07ac20982071d2220840ef813b0d4e1f7c01a81cb15de012433786b100be173c43540358fbe2b94577866f0d62017c07788908023005415b8011076a027400a806f00221af441f8d4306b2150c19a833706261d943358035082613cc43884c10dca06dc07681db06021a5c74b85cc803b0c244694011802a350c037803d03ea0004062801101e2007201fc7db0d1d00765778815003900f603781eb1a86104c15b866b0002081c244842d0dce20840ef8151015e1a9c328866d0fbe217401f803d180e01ea01ec93510b600f201fc85d09f21a5c0d2849715ca26c456c895915da2bbc27585d50ee500f65728aef0fb6023a01ac64f00ad005600a81cd002a0ed40514015802a071405180d30002026c0008d41099a00fa014cca1155a0c5200ac03d006a00542dc8736802b00f401a85ed002a01cc01a80150a6e00a401e85ed0cce2eb417c81ff06d20fc402c40858cce195429d80b680e707dc5d64029805201cc01a80150b5a14dc341803d0bda199c2d7852b05d6056c27f80cf026e0bc419b818301c204dc04288e0805300d463b8015807a00d406080730cce03dc01e8015006a0da42f680290182027c06b81cb0a76031c09d8e2704a2119c42380b4818f04ec06380ab05da389c211816b1a160e4c2a083c2818300f401a85ed002a0da429d856301ae070c0834015807a00d406b80c100e6005407a866701ef0d0427f8122818f0cf405540158bda00540fb8253018d03d62f6809f05da04dc015839f03fe03da04fcca10436027c15285a68183035c01a803d0bda0dc40608101066a0cdc55680f5005604dc737856307d620c413583f707de1ab41e880ac820300f401a83710182035c07b81ff005604dc3e082ec81ef03042f6815e81eb07fc1bf834a81af00d406980a2819f0114267850b19ca033a069c5bb0edd02de34283f10f9200aa039c03d00e602dc01a40c18bda14f40fb8562816f0dd429c834b182607dc231831101821ab413280ad8386072c223407380e6028e67280a28157167c2d34073826200d601a800100e6026e35c8aee80e70004651803f94020c0c476403580021ae407f80011a82125c26284cd01921ff401f801100e600d455584530ea2322202ec6850585) (ReplayFast.packedGroup 6 0x134413808116be0174471408180ba235a026c8cd14d201ac5af8a628007107c274808d053e0a8c3dd862f0e96147c051846d0356000a016c7750eae28945af8a1d00d61a5c462802d09421d2a022c0150d6e34d432982d50d82012c0f58d010b7601ec02985970c9e35044108081009a28bc4be8a2916ca1dec02287930be2023c6138a14809b020400a86b71a6a194c16a86c1009634042dd882103d636c46a086c300f6014c2cb866d0c9e2bf402687bb0c5e02b403580af15762b6454f8499104902be361853116ca1de43bd87850f2620941068573001e17c40518471156e268c613808f14d102b60428b650ef21e1404d404d8d6e00543608d350ca60b540578081015a36c457e8d010b761b9c42c83a10a1e012c410864f01660f0c613804c8167309c64040af82de349a056c015051a020403581191b55020600a86b71a6a194c3608d010b7607ac6a0807b00a619440e481cd09121a5c0428b650f061c740408345053e02b417e88a3112e213c46640ad92fa24944278a14810301ec02980150d8207ac6a08db10d6e34042dd81cd010a2d943c1871d0ef21e1469a86510392194c2448697180e2bf43fc866d067a026c4be89250102285204dc6c3041a0bf4412800f11c611c40514085945e0bf4476405d869a016e1b281f2802b005402d8d411371016e0298015041a350435b8db1017a01ec68085bb1402174432f8afd13d60bf445a85971a6a19b404285f100ba003c04d870d015a1dfc057820512ea016c1508c4d048a311423683dd10b2073468840af8c9e0bd42b686a1138a137434f879e815b005402986b71a6a19b46808597010a17c42e885310cbe2bf44f5864f161a25d417a856d0d42271426e869f056a33dc22089f28137197c327877b161a25d417a856d0d42271426e8b2c80bb193c3c387850ef62c344ba82f50ada1a844e284dd0d3e0172042c5d10b1e16443c387950ef6184c11a8b6480f7350403d8a3305fa23da03dc08500f61adc69a86530a92026c086829481370054504407b80f6021635b8d010b762bb203dc01500f601ac504407b80a614c435b8d3500f600143368d41010a073457040858cbe28cc52b8aa70d3e0ad4322407b8d6e2bf4561401585ee005468b8d411465005617b86b71a0216ec6a08a2f00a614c400a835f0d6e34042cb854d15fa350451282c9000a36c41db83af017a01ec5148083015901ee3bd87930f021d5c3048b5f143a0dbc50a807b04be023200ac66300a6001435b8d350ca22bf46a082f7144a026c517853103e22c5c3c08757015e02145148b5f143a118427d8887124a0c9400a40af83922d8c13c8a1d163602b60e688c4810b13742308a9280a7014c6d88d4105ee28c2040c2a1109d014e6d88a050d6e34d432982d500a636c46a08a311546045417e88f280a71adc6d88afd157e021435b8db11a02165c00285bd0b761b040f5808115e62ba456e85d10392257427780530f021d5c66281cd11e5014e2a8836100a629f2040c49916be1d443b88080810b36c450240058d6e34d43298db101e20b5400280af1409001604280ad0d6e34d432980f105aa02cc6a086b71b6234d432880f1017a130c57e850b08ca02b432982d51a020bdc17e8005116a16ec1db81751296024a059c2f713c9021604280af85ee02b2042c0ad0d6e34d432980f105aa02bc48d81c5010902be35b8d010b761adc69a865301e20b54057844f030e22cc07980f9015a2a4c1068afd13d627ec24c843d0cc219b46d88d011a82280429880b5076e0ef41d680b3016e02f610f8a47068902de57f8c7d1922320c5fd806f05ba148205ac175004a252c10e8c4d04722d12059c1871a1502be35b8d350ca603c416a844f0392073445940ad8d6e34042de86b71a6a194c07882d51a8226e43318afd144a194451980af124a03f41928a1d09860fa449c8a29142a01ec44380ad0ba634f2057c6b71a6a194c07882d51a8226e43288e09038a03ec50e40ad8a06289a054c49909ce34fa051c0a3045208bc58f40a3963a08fc5fb409f9d4a316a032c531087a08cc12e402f81be00bc0c88064813b14c409240458b322c344158044813716ec34d4039908a00e204cc5770f6902463578582811f174c254408d8ba62342044c2011079017e2768416806f00dc02f4035806a2d541178c78810b0bf445a40798b1e1a8c23a405b9bea26c40f68a00804f009c47582fd0087009c0008043145101562b784c8808702140218079000201d451787eb0f9a1a6c0d08d391462194c26281eb00aa0b5450e80f116be1d543bf8b65161a28cc39b897c8087000402d8042810f21d40fc8007073e1c2c1a1405b810a000402d87b500f21fac3e681310c320684329864f040207e416a80f110ee021c306872902120d7c0008a1500aa25f450e8925087a141a043c0f10002100c50a8055146625f45188a1d0b3a2d7c6d384a8810b01e4041c001060626e203dca15083e28ca03cc001118900ae32f8d190f6e159c0f587571ae1009e015802709b623e203bc0011a663a6c1a240758002010e51a802b80021b7a013c0010dbe136c17e8021800228d200fce8916a100462db87cd0c9e1b32003c875000e01041d380110042004400f80410656183423b86cd03b6116a010c0991ac2331c0104011800e0e9c0208619180e009c01081fd0021))) (q (ReplayFast.packedGroup 6 0x1c5c60440118016003416f820d045208c417f8001013607ec0fa8019009200d4658824d0fa20044693872705aa2bd401484208033000400c801d0e2e2d4200ec019037600045e1874d0e490066005800d04620b8c114833d18110036002800b05fa0214000800d00c6090c4648b511602006402480d103621d340b48bc5003a096c137826d0e022e9405c8033185e0654016401d801a00140318b51119203440b482af052200743f78204803b0034121806316a2001406882af052223240b4800b00320124000874d03620b54073801f028a05342f081cd02d61fbc168801c8047066c0a6401f8cae2e3a00cc00d00c61352006c09b001a2d2400582ff05fa004447c806700d2021400081c3038a1eec68f82d50e4a2f14024865701d60cf4058833b071230bc638829d18ca02ec5d281a71aed005e25e86bf073a20cc28a400d801a005c010801700160bfc0028af700160bfc17e801711f2019c2ce8af502a6032a00bc08d002306840268c06801b002c00084d5006a0b8458e800d0f9a19f4046804d0ff1003600582ff05fa23e426a803505c22c745a884d1000a0084040800d097a04f4008808715c90046735839d00e20ac2006c00b05c22c7400082bc800b003400f85b1176e16f400880010d86068435d80050f5e1352008c01f001a2edc2de81a10d7616c400287af000234e43fc86c30016012401d8231048600da006c01f0d76000400686c300ee084c02b400d808e1abc00080271d76002c17f82fd11f21aec00880170396233c1a281af03860a9c2578af5001a1b8404b81bc801b004400f800b05fe0bf447c8017119e00040138ebb035e10ac00686bb068a083401c802303d610ac47c8081038a06142f8841b0c3a006201cc01f00160b6403087bb04722cfc01bc2e11639008e02386af003e00040138ebb00160bfc17e88f9002e06bc2158011119e00340e6802302220f02011c2d50cb2194c3e1800f8a16014a006c1c3010200043a6814d02d60b640068399001d005e00582ff003e009c00082fd11f202c46ac801703760e240b182d50cae00e200cc677041a2bbc2cd8079003230bc5ff8c99192a036c03740198b36153a00bc01f00160bfc17e88f90002009c75d801704aa011c0588d59003210840ef8011038a010c41086af0102008a00cc6af07f20cf40a580190121005e00f800b05fe0bf447c81c50002009c75d80b11ab2010c02381cd00d6005c01b808b09fe10bc3d240438556052c1c88042806f009c00f801100160bfc17e88f9038a049c00080b1008e0734035860906ae0d4402f820f09fe2c3c21783e7092a2e4401b8af50b660b9c32686f0806f08346428c7f185a324c52c8177006d015e4068ba680a7125421f4047803e19ac24e40438bd22a3c21780aa804f004400f800b05fe0bf447c86bb004e00fe04f8344804f0ea4392867b00d6071433580010b8602842158027151e0b9c2b2817102c61eec1b1841907862c3c34387a6804f1c9408883a905720714410811c803f007c005808505fe16f4505401f803e16c4010c00b05fe0214505401f80160bf404288b500220bfc000853513fe2bd435d87370b3608341028047017a3142008c5e500160bfc17e808500021aec01088f9116a00442d885b700a62d8424287b5004e0224603865305aa007c0788109053e225c0018b610c9e1ca41af84c510a6125c0f588a311ae233422b8715109d008600582ff010a013450585b90e6e179400080810f6a0224689400b8002016403d8021001600fc04c812b040216e40448073008500fe03d80210002151c517400b8002002c03a81c51249002e03a807b004201640008081013a02a404c812b007e0d0c0f583690816002c2018a15146625f4514808f00fe0a84193805680170f4c00540a980f600040108187049e28ba04ec1cd00eb01d403dc00100f6013402185bd146501ee03d8059000201340018043099613142dd8a1d1452285411b8925052a12aa03dc00100f634e46d980030152125c2628a1d146228bc04e8a24813f0ea404f824c8153168c2ce8a2a81370214022c0450107020c45a4059810a00040468059136d0236042804f808a013a042c305010a0bdc1818001009a2312042c2f7004101562b7805510ca3aa2041c04d00b2282a040c01300e501ee02685bb0085014e35985b700a5017e0008a2700be2b5417e804d11c9017e00082ff144d01762df85590785016e163830c805b060c0c08013005900ae190802a80a739d434a404f8006133445a404d899a000a022c2fd010500b616284910631007618b83c6802b14ec72c400f809e01041e14005886e0ab431840038d6e34042de80530d6e34d4336864f1b62340457e8d4100f600542b086c10b7607ac02280030392073406187f9180e02145b287810eae00145128925118a12d450e400583d602145b287790f0a026c2c7809f0be2069a001c045002a1b0435b8d010b7634d432982d51b6235042b08053000a165c327865115fa000c56c8ab7145214c417e88eb00d60d3454d843d00be016c53940038d6e340400a85bb1a82001457e8003157602140358a9f003a02a2001c045002a1b040f586b71a6a194c16a8db11a821b0c2b0807b00a6001468085970cda193c3288afd0a622d943bc87810ef61e143ab87750f2600b410682fd0ae6003c2fa85f30006) (q (ReplayFast.packedGroup 5 0xe7474287030f7d004e29f80090002003c6ac800b05fe0bf46d988f90102001c2d7827f00260b5416c81b30ca60cec052829d00aa13d447e40138026002c17f82fd1b6605c447c401380160bfc002800700120bf46d988f9001e07340358af70b5e2bbc2e88001038a14fc4f180b11ab203642cb80130f7620941c88051007a210447d81b300aa01f4541801d0ae21892009c00b05fe001400382fd1b6623e400781cd00d603c457b85af038a14fc2cb829f002d004656289b5054226ea007c00b05fe0bf46d988f9000e16bc6f182948013004c007800b05fe0bf400888f90012001c00281c30396006432c8653097a123c68187c3178216fc1c687ee8033001400582ff00220bf447c81cb0386004c007800700320e741cc85bf071a143c3f7401980160bfc17e801111f2003c25e801b039a070c0048007091a0064169801f000a149c02e401b810a002c17f801105fa23e40078009000e05cc3dd801b1415004e007800b05fe0bf400888f90012001c00981730f76006c010401f8ffe101200dc2d5075a006a007c00b05fe0bf400888f9039a003a009c0090016028c17182e10025003e004800b05fe003a00eca9312aa2a6c45c802a80330084008cd39010a001c0278003092e1adc00582fd1b6601342dd84c5099600fc549800d918e002c15a869f000a002c17e88f700160bf443988e311e623b446b867900c9002600680111a7200240014013967e08fc6334011813600340038011002600142df800b05fe0bf447c800100b6058c000800b05fe0bf447c81c3029a0cb40e682d90ab2154c1a1813d097a37941ca87d90915004e00582ff05fa23e40b18012802f278c06c8a9315522bbc52c8ae312c617442c483210f261e6c30987530be22d7c7428ac48027026c00582ff05fa23e400680010e4a0b5439386570362072c0a6856f1d09004604d800b05fe0bf447c865302c60b52006c0e700160bf404280dd001a0b5c041400d81ba03a40738013004a001c00582fd010a025416a88b5041204e400685530cb50036000800d0b5e1a1a006c6910005001e002800b05fe000400682310452089410682df002200640038049006a32c402087d1019a349c1468cb3055e01341488af511d2005c16a8022800f00140068231044a002c16f801100320b8c1148001067a2d4460487d10f7a0034118822900160b8c19e8c090376001411282df002200645a88041041a0bfc000814504fe12fc57a80071036005a00ccc5908d631741478d4e8023002c00682e3044a08c417f82fd010a0004008846b17ea1f4416c88b502da000c505401180160034171822904620004008826916a2) (ReplayFast.packedGroup 4 0x80030526026c00286c3000e0a6414d838f1d4d001e04d80030002015a002c09b000600046a98c631a65000e04280450012002c00282ff05fa23e400184c5000e1c9415c802f0901001e00582ff05fa001447c8003098a132c5498497000e16ec009800f0019002600582ff05fa001447c8003098a132c54980070b760efc24b8013001e0024036800d0e4a0ae4025802f10420c6a004c33d001100160098001001e0024003800500160bfc02680810b7e2bd413f8485041a073457180150a022bdc00b83ab067a004200bc00b05fe00140268007002601ac0078af50b7e121400481cd15c62bdc4da82a115522b1424c820d067a31b200ac00b05fe001c0048013001e013457a8001002a083428b8017077e00641d481bf0125006600580010012004c0408007001e1584002804d0b7e0bfc57a820d038a005428b8017077e0ee41d9806b0a9219ac17e855706860d1c2858b4718fe324c11f80bf18de00c419f83d909fd005e2858c96802b01ac02681cd014e2b8a009c001001e15840048007000a002c17f82fd1a7223e42df808100260ea42ac8343072a00541ea850c8027001c0048d39001e00142df80011ab202c465783910fdd003e004800b05fe0bf40008db311f2003c29f8013097a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22206 : (runProg 6 (evenMask 217) (s22206,get4 s22206 0) p22206).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h80 h84 h94 h96 h100 h109 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22206 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4280,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z910,(R (R Z5407 u63 63) u127 127),Z910,Z910⟩,⟨(R u7 Z1987 7),Z7232,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2858⟩,⟨⟨Z268,(R (R Z4706 u63 63) u127 127),Z268,Z268⟩,⟨(R u7 Z1139 7),(R (R Z5751 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2224,Z7612,Z2224,Z2224⟩,(R u121 Z3058 121)⟩,⟨⟨Z461,Z4931,Z461,Z461⟩,⟨(R u28 Z1404 28),Z6442,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2401,Z3447⟩,⟨⟨(R Z647 u109 109),Z5229,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1758,Z6897,Z1758,Z1758⟩,Z2652,Z3782⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4346,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,Z5476,Z969,Z969⟩,⟨(R Z2052 u36 36),Z7287,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2917⟩,⟨⟨(R u71 Z322 71),Z4782,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1195 20),Z5781,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2249,Z7661,Z2249,Z2249⟩,(R u62 Z3183 62)⟩,⟨⟨Z489,Z4956,Z489,Z489⟩,⟨(R u62 Z1510 62),Z6758,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R Z2479 u16 16) u64 64),Z3570⟩,⟨⟨Z705,Z5283,Z705,Z705⟩,⟨Z1817,Z6965,Z1817,Z1817⟩,Z2677,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4556,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 (R u20 Z988 20) 28),(R (R Z5550 u63 63) u127 127),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R u57 Z2095 57),Z7392,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z344 7),Z4807,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),Z5814,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 Z2279 100),Z7782,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3319⟩,⟨⟨Z535,Z5015,Z535,Z535⟩,⟨(R u96 (R u80 Z1642 80) 96),Z6812,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,(R u121 Z2547 121),Z3663⟩,⟨⟨(R u96 (R u80 Z787 80) 96),Z5335,(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨(R u100 Z1865 100),Z7089,(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u117 Z2761 117),Z3974⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4618 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,Z5715,Z1082,Z1082⟩,⟨Z2183,Z7564,Z2183,Z2183⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z421 65),Z4874,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1347 28),(R (R Z5851 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u62 Z2354 62),Z7838,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3384⟩,⟨⟨(R u28 Z566 28),(R (R Z5055 u63 63) u127 127),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1729,Z6870,Z1729,Z1729⟩,Z2610,Z3733⟩,⟨⟨(R u65 Z849 65),Z5379,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,Z7165,Z1937,Z1937⟩,(R u126 (R u117 Z2806 117) 126),(R (R Z4048 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4306,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z914 u84 84),(R (R Z5416 u63 63) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u71 Z2007 71),Z7246,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2878⟩,⟨⟨Z293,(R (R Z4729 u63 63) u127 127),Z293,Z293⟩,⟨(R u7 Z1146 7),Z5758,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2232,Z7619,Z2232,Z2232⟩,Z3071⟩,⟨⟨Z472,Z4938,Z472,Z472⟩,⟨(R u28 (R u20 Z1414 20) 28),Z6723,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,Z2432,Z3501⟩,⟨⟨Z657,Z5258,Z657,Z657⟩,⟨Z1779,Z6903,Z1779,Z1779⟩,Z2659,Z3787⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4358,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 (R u20 Z975 20) 28),(R (R Z5493 u63 63) u127 127),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R u100 Z2061 100),Z7326,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z2926⟩,⟨⟨(R u71 Z327 71),Z4790,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u96 Z1222 96),(R (R Z5788 u63 63) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2258,Z7676,Z2258,Z2258⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z493,Z4973,Z493,Z493⟩,⟨Z1553,Z6762,Z1553,Z1553⟩,(R u80 Z2493 80),Z3610⟩,⟨⟨(R u7 Z722 7),Z5295,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1851 100),Z7003,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R Z2687 u36 36),Z3862⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4582,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,(R (R (R Z5565 u63 63) u109 109) u127 127),Z1044,Z1044⟩,⟨(R u121 Z2123 121),Z7494,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z364 71),Z4849,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1288,(R Z5821 u109 109),Z1288,Z1288⟩,⟨Z2284,Z7786,Z2284,Z2284⟩,Z3335⟩,⟨⟨Z543,Z5027,Z543,Z543⟩,⟨(R u1 Z1663 1),Z6816,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2560,Z3690⟩,⟨⟨(R u96 (R u80 Z800 80) 96),Z5364,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R u100 Z1869 100),Z7113,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R (R u117 Z2769 117) u125 125),Z4010⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4650,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1103,(R (R Z5724 u63 63) u127 127),Z1103,Z1103⟩,⟨Z2188,Z7581,Z2188,Z2188⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z428 65),Z4887,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,(R (R Z5856 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u62 Z2362 62),Z7849,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3390⟩,⟨⟨(R u80 Z577 80),Z5198,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u100 Z1741 100),Z6881,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2619,Z3754⟩,⟨⟨Z859,Z5385,Z859,Z859⟩,⟨Z1965,Z7182,Z1965,Z1965⟩,(R u126 Z2813 126),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4316,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z954,Z5457,Z954,Z954⟩,⟨(R u71 Z2016 71),Z7266,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z2899 u64 64)⟩,⟨⟨Z297,Z4736,Z297,Z297⟩,⟨(R u71 Z1165 71),(R Z5766 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2239,Z7623,Z2239,Z2239⟩,Z3105⟩,⟨⟨Z480,(R Z4944 u109 109),Z480,Z480⟩,⟨Z1472,Z6734,Z1472,Z1472⟩,(R (R Z2451 u109 109) u127 127),Z3519⟩,⟨⟨(R u80 Z679 80),Z5266,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1790 u36 36),Z6914,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2663,Z3825⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4366 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 (R u20 Z979 20) 28),(R (R Z5502 u63 63) u127 127),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R u100 Z2069 100),Z7337,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z2930⟩,⟨⟨(R u71 Z331 71),Z4796,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),Z5796,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2269,Z7703,Z2269,Z2269⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z517,Z5002,Z517,Z517⟩,⟨(R u96 Z1581 96),Z6795,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u57 Z2509 57),Z3620⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5302 u63 63) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u100 Z1857 100),Z7048,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2697,Z3873⟩⟩,⟨⟨⟨Z87,Z4594,Z87,Z87⟩,⟨(R u117 Z1053 117),(R (R Z5576 u63 63) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2157,Z7499,Z2157,Z2157⟩,(R u121 Z2956 121)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4861,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1322,(R Z5835 u109 109),Z1322,Z1322⟩,⟨Z2297,Z7821,Z2297,Z2297⟩,Z3353⟩,⟨⟨(R u28 Z549 28),(R Z5034 u109 109),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u65 Z1692 65),Z6837,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2586,Z3708⟩,⟨⟨(R u80 Z806 80),Z5370,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u117 Z1900 117),Z7122,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u62 Z2783 62),Z4022⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4670 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,Z5736,Z1118,Z1118⟩,⟨Z2198,Z7586,Z2198,Z2198⟩,(R u57 Z3021 57)⟩,⟨⟨Z440,Z4896,Z440,Z440⟩,⟨(R Z1390 u92 92),Z5866,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u62 Z2368 62),Z3424⟩,⟨⟨(R u80 Z585 80),Z5205,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u100 Z1750 100),Z6888,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2634,Z3759⟩,⟨⟨(R u20 Z879 20),(R Z5395 u109 109),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1973,Z7206,Z1973,Z1973⟩,Z2825,(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4334,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),Z5466,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2022 71),Z7278,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2907⟩,⟨⟨(R u71 Z318 71),Z4769,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),Z5772,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2243,Z7630,Z2243,Z2243⟩,(R Z3121 u92 92)⟩,⟨⟨Z485,Z4950,Z485,Z485⟩,⟨(R (R Z1497 u94 94) u125 125),Z6743,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2459,Z3528⟩,⟨⟨(R u80 Z691 80),Z5274,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u100 Z1796 100),Z6951,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2667,Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4420 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 (R u20 Z984 20) 28),(R (R Z5541 u63 63) u127 127),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z2080,Z7381,Z2080,Z2080⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z335 7),Z4802,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1268 121),Z5802,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z2273 100),Z7721,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u126 Z3304 126)⟩,⟨⟨Z523,(R (R Z5011 u63 63) u127 127),Z523,Z523⟩,⟨Z1591,Z6803,Z1591,Z1591⟩,(R u121 (R u117 Z2538 117) 121),Z3645⟩,⟨⟨(R u71 Z745 71),(R (R Z5326 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1861 100),Z7066,(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u100 Z2704 100),Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4602,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,(R (R Z5586 u63 63) u127 127),Z1070,Z1070⟩,⟨Z2167,Z7520,Z2167,Z2167⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z392 1),Z4869,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5842 u63 63) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2318,Z7830,Z2318,Z2318⟩,Z3375⟩,⟨⟨(R u28 Z556 28),(R (R Z5046 u63 63) u127 127),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u65 Z1703 65),Z6858,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2602,Z3715⟩,⟨⟨(R u65 Z840 65),(R Z5374 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z7146,Z1924,Z1924⟩,(R u62 Z2790 62),Z4038⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4688,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5742 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2217,Z7603,Z2217,Z2217⟩,(R u57 Z3034 57)⟩,⟨⟨Z453,(R (R Z4903 u63 63) u127 127),Z453,Z453⟩,⟨(R u28 Z1397 28),Z6030,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u126 Z2391 126),Z3430⟩,⟨⟨Z620,Z5211,Z620,Z620⟩,⟨(R u100 Z1754 100),Z6893,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2643,Z3775⟩,⟨⟨Z899,Z5400,Z899,Z899⟩,⟨Z1977,Z7221,Z1977,Z1977⟩,(R u117 Z2852 117),Z4254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4286,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z911 u84 84),Z5410,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u7 Z1990 7),Z7235,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u117 Z2863 117)⟩,⟨⟨Z269,(R (R Z4708 u63 63) u127 127),Z269,Z269⟩,⟨(R u7 Z1141 7),(R (R Z5752 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2226,Z7614,Z2226,Z2226⟩,(R u121 Z3059 121)⟩,⟨⟨Z467,Z4932,Z467,Z467⟩,⟨(R u28 (R u20 Z1408 20) 28),Z6443,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,Z2402,Z3452⟩,⟨⟨(R Z649 u109 109),Z5230,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1763,Z6898,Z1763,Z1763⟩,Z2655,Z3783⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4348,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z971 20),Z5479,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z2053 u36 36),Z7288,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2922⟩,⟨⟨(R u71 Z324 71),(R (R Z4783 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u20 Z1201 20),(R (R Z5782 u63 63) u127 127),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2252,Z7667,Z2252,Z2252⟩,(R u62 Z3190 62)⟩,⟨⟨Z490,Z4959,Z490,Z490⟩,⟨(R u62 Z1518 62),Z6759,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R (R Z2480 u16 16) u64 64),Z3589⟩,⟨⟨(R u7 Z716 7),(R (R Z5284 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1847 100),Z6968,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u20 Z2679 20),Z3859⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4562,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 (R u20 Z990 20) 28),Z5552,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R u121 Z2112 121),Z7393,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z361 71),Z4811,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R (R Z5815 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2280,Z7783,Z2280,Z2280⟩,Z3323⟩,⟨⟨Z538,Z5019,Z538,Z538⟩,⟨(R u96 (R u80 Z1652 80) 96),Z6813,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,(R u121 Z2548 121),Z3672⟩,⟨⟨(R u96 (R u80 Z790 80) 96),Z5338,(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨(R u100 Z1866 100),Z7101,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u117 Z2764 117),Z3986⟩⟩,⟨⟨⟨Z141,(R (R Z4620 u63 63) u127 127),Z141,Z141⟩,⟨Z1098,(R (R Z5716 u63 63) u127 127),Z1098,Z1098⟩,⟨Z2185,Z7572,Z2185,Z2185⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u65 Z422 65),(R (R Z4875 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1349 28),(R (R Z5852 u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 Z2356 62),Z7844,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3385⟩,⟨⟨(R u80 Z573 80),(R (R Z5056 u63 63) u127 127),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R Z1735 u36 36),Z6871,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2611,Z3735⟩,⟨⟨(R u65 Z851 65),Z5380,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1945,Z7167,Z1945,Z1945⟩,(R u126 (R u117 Z2807 117) 126),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4308,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z916 u84 84),(R (R Z5417 u63 63) u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u71 Z2010 71),Z7259,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2884⟩,⟨⟨Z294,(R (R Z4730 u63 63) u127 127),Z294,Z294⟩,⟨(R u71 Z1158 71),Z5759,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2236,Z7620,Z2236,Z2236⟩,(R u28 Z3081 28)⟩,⟨⟨Z476,Z4941,Z476,Z476⟩,⟨Z1447,Z6725,Z1447,Z1447⟩,(R (R Z2448 u109 109) u127 127),Z3505⟩,⟨⟨Z658,(R Z5260 u109 109),Z658,Z658⟩,⟨(R Z1787 u36 36),Z6909,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2660,Z3799⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4360,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z976 20),Z5494,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u100 Z2062 100),Z7328,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2927⟩,⟨⟨(R u71 Z328 71),(R Z4791 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 Z1223 96),(R Z5790 u109 109),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2261,Z7677,Z2261,Z2261⟩,(R u126 Z3201 126)⟩,⟨⟨Z503,Z4974,Z503,Z503⟩,⟨(R Z1574 u32 32),Z6773,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u80 Z2495 80),Z3611⟩,⟨⟨(R u7 Z723 7),(R (R Z5297 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1852 100),Z7039,(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2693,Z3863⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4584,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1046 u53 53),Z5570,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u121 Z2125 121),Z7495,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4853,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u28 Z1291 28),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u100 Z2285 100),Z7789,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3337⟩,⟨⟨Z544,(R (R Z5028 u63 63) u127 127),Z544,Z544⟩,⟨(R u1 Z1666 1),Z6823,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2573,Z3691⟩,⟨⟨(R u96 (R u80 Z801 80) 96),(R Z5365 u109 109),(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨(R u100 Z1870 100),Z7115,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R (R u117 Z2770 117) u125 125),Z4014⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4654,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1108,(R Z5730 u109 109),Z1108,Z1108⟩,⟨Z2189,Z7582,Z2189,Z2189⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z4888 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,Z5860,Z1384,Z1384⟩,⟨(R u62 Z2364 62),Z7852,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3412⟩,⟨⟨(R u80 Z579 80),Z5199,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1743,Z6884,Z1743,Z1743⟩,Z2620,Z3756⟩,⟨⟨Z864,(R (R Z5389 u63 63) u127 127),Z864,Z864⟩,⟨Z1966,Z7185,Z1966,Z1966⟩,(R u126 Z2815 126),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4328,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z956,Z5461,Z956,Z956⟩,⟨(R u71 Z2018 71),Z7267,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2900 u64 64)⟩,⟨⟨Z298,Z4745,Z298,Z298⟩,⟨(R u71 Z1167 71),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2240,Z7624,Z2240,Z2240⟩,Z3118⟩,⟨⟨Z481,Z4945,Z481,Z481⟩,⟨Z1485,Z6735,Z1485,Z1485⟩,(R Z2452 u127 127),Z3521⟩,⟨⟨(R u80 Z680 80),(R (R Z5267 u63 63) u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u100 Z1792 100),Z6915,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2664,Z3827⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4368 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z980 20),(R (R Z5507 u63 63) u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u100 Z2073 100),Z7347,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u71 Z332 71),Z4797,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),Z5799,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2270 100),Z7706,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u126 Z3301 126)⟩,⟨⟨Z518,Z5005,Z518,Z518⟩,⟨(R u96 Z1582 96),Z6798,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R u57 Z2521 57),Z3632⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5310,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u100 Z1858 100),Z7049,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u100 Z2698 100),Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4596,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z5580 u63 63) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2159,Z7506,Z2159,Z2159⟩,(R u121 Z2957 121)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4862,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2306,Z7824,Z2306,Z2306⟩,Z3355⟩,⟨⟨Z550,Z5036,Z550,Z550⟩,⟨(R u65 Z1694 65),Z6850,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2590,Z3710⟩,⟨⟨Z811,Z5371,Z811,Z811⟩,⟨(R u117 Z1903 117),Z7126,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u62 Z2786 62),Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4672 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z5737 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2207,Z7587,Z2207,Z2207⟩,(R u57 Z3022 57)⟩,⟨⟨Z447,(R (R Z4897 u63 63) u127 127),Z447,Z447⟩,⟨(R Z1391 u92 92),(R (R Z5867 u63 63) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u126 Z2386 126),Z3425⟩,⟨⟨(R u80 Z590 80),Z5206,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u100 Z1751 100),Z6889,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2635,Z3760⟩,⟨⟨Z882,(R (R (R Z5396 u63 63) u109 109) u127 127),Z882,Z882⟩,⟨Z1974,Z7209,Z1974,Z1974⟩,Z2831,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4340 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),Z5471,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2023 71),Z7281,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2910⟩,⟨⟨(R u71 Z319 71),Z4773,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R (R Z5773 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2245,Z7631,Z2245,Z2245⟩,(R Z3123 u92 92)⟩,⟨⟨Z486,(R (R Z4951 u63 63) u127 127),Z486,Z486⟩,⟨(R (R Z1498 u94 94) u125 125),Z6744,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2475 u64 64),Z3531⟩,⟨⟨(R u80 Z693 80),Z5275,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u100 Z1797 100),Z6953,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u20 Z2670 20),Z3833⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4532,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 (R u20 Z985 20) 28),Z5542,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z2083,Z7383,Z2083,Z2083⟩,(R u57 Z2942 57)⟩,⟨⟨(R u7 Z337 7),Z4803,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),(R (R Z5806 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u100 Z2276 100),Z7728,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z525,Z5012,Z525,Z525⟩,⟨(R Z1605 u127 127),Z6804,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u121 Z2541 121),Z3647⟩,⟨⟨(R u71 Z748 71),Z5331,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1862 100),Z7082,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u100 Z2706 100),Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4604,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,Z5710,Z1076,Z1076⟩,⟨Z2169,Z7533,Z2169,Z2169⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u1 Z398 1),Z4870,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,Z5845,Z1341,Z1341⟩,⟨Z2319,Z7831,Z2319,Z2319⟩,Z3378⟩,⟨⟨(R u28 Z560 28),Z5049,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1704 65),Z6866,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2605,Z3716⟩,⟨⟨(R u65 Z843 65),Z5375,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,Z7147,Z1925,Z1925⟩,(R u62 Z2792 62),Z4042⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4692 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u94 94),Z5745,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2219,Z7606,Z2219,Z2219⟩,(R u121 Z3046 121)⟩,⟨⟨Z456,Z4921,Z456,Z456⟩,⟨(R u28 Z1398 28),Z6395,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u126 Z2393 126),Z3441⟩,⟨⟨Z628,Z5219,Z628,Z628⟩,⟨Z1755,Z6894,Z1755,Z1755⟩,Z2646,Z3776⟩,⟨⟨Z907,(R (R Z5402 u63 63) u127 127),Z907,Z907⟩,⟨(R u7 Z1981 7),Z7223,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u117 Z2854 117),Z4256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4290,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z912 u84 84),(R (R Z5411 u63 63) u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u7 Z1995 7),Z7236,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u117 Z2864 117)⟩,⟨⟨Z270,Z4724,Z270,Z270⟩,⟨(R u7 Z1143 7),Z5754,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2228,Z7615,Z2228,Z2228⟩,(R u121 Z3060 121)⟩,⟨⟨Z469,Z4935,Z469,Z469⟩,⟨(R u28 (R u20 Z1409 20) 28),Z6470,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,Z2423,Z3454⟩,⟨⟨(R Z650 u109 109),Z5233,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1765,Z6899,Z1765,Z1765⟩,Z2656,Z3784⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4350,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 (R u20 Z972 20) 28),(R (R Z5480 u63 63) u127 127),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R Z2055 u36 36),Z7290,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2923⟩,⟨⟨(R u71 Z325 71),Z4788,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u96 Z1210 96),Z5786,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2254,Z7671,Z2254,Z2254⟩,(R u62 Z3192 62)⟩,⟨⟨Z491,(R (R Z4965 u63 63) u127 127),Z491,Z491⟩,⟨(R u62 Z1519 62),Z6760,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u80 Z2487 80),Z3606⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1848 100),Z6969,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u20 Z2681 20),Z3860⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4564,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z993 20),Z5557,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u121 Z2117 121),Z7490,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4812 u63 63) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1279 121),(R (R Z5816 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2282 100),Z7784,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3326⟩,⟨⟨Z540,(R (R Z5020 u63 63) u127 127),Z540,Z540⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z6814,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,(R u121 (R u117 Z2550 117) 121),Z3677⟩,⟨⟨(R u96 (R u80 Z796 80) 96),(R (R Z5339 u63 63) u127 127),(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨(R u100 Z1867 100),Z7105,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R (R u117 Z2766 117) u125 125),Z3990⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1101,Z5719,Z1101,Z1101⟩,⟨Z2186,Z7576,Z2186,Z2186⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4882 u63 63) u109 109) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z5854,Z1358,Z1358⟩,⟨(R u62 Z2358 62),Z7846,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3386⟩,⟨⟨Z574,Z5194,Z574,Z574⟩,⟨(R u100 Z1739 100),Z6875,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2612,Z3737⟩,⟨⟨(R u65 Z853 65),(R (R Z5381 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1957,Z7168,Z1957,Z1957⟩,(R u126 Z2809 126),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4310 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z926 20),(R (R Z5430 u63 63) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2012 71),Z7262,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2888⟩,⟨⟨Z295,(R (R Z4731 u63 63) u127 127),Z295,Z295⟩,⟨(R u71 Z1161 71),(R (R Z5760 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2237,Z7621,Z2237,Z2237⟩,(R u28 Z3091 28)⟩,⟨⟨Z478,Z4942,Z478,Z478⟩,⟨Z1461,Z6726,Z1461,Z1461⟩,(R Z2449 u109 109),Z3509⟩,⟨⟨(R Z675 u16 16),Z5262,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R Z1788 u36 36),Z6911,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2661,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4362,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z977 20),Z5496,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u100 Z2067 100),Z7329,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2928⟩,⟨⟨(R u71 Z329 71),Z4792,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u96 Z1228 96),(R Z5794 u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2266 u36 36),Z7683,(R Z2266 u36 36),(R Z2266 u36 36)⟩,(R u126 Z3202 126)⟩,⟨⟨Z514,Z4977,Z514,Z514⟩,⟨(R (R Z1578 u32 32) u63 63),Z6775,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,Z2501,Z3612⟩,⟨⟨(R u7 Z725 7),Z5300,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1854 100),Z7040,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2694,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4586 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1047 u53 53),(R (R Z5571 u63 63) u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z2131 u109 109),Z7497,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z4858 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1302 28),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u100 Z2288 100),Z7792,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3351⟩,⟨⟨Z545,(R Z5029 u109 109),Z545,Z545⟩,⟨(R u1 Z1672 1),Z6833,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2581,Z3696⟩,⟨⟨(R u96 (R u80 Z803 80) 96),Z5366,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1871,Z7116,Z1871,Z1871⟩,(R (R u117 Z2771 117) u125 125),Z4016⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4666,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,Z5732,Z1114,Z1114⟩,⟨Z2194,Z7584,Z2194,Z2194⟩,Z3018⟩,⟨⟨(R u65 Z431 65),(R (R Z4893 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1388 u92 92),(R (R Z5861 u63 63) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u62 Z2365 62),Z3413⟩,⟨⟨Z581,Z5201,Z581,Z581⟩,⟨Z1746,Z6885,Z1746,Z1746⟩,Z2623,Z3757⟩,⟨⟨(R u20 Z875 20),(R Z5390 u109 109),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1971,Z7186,Z1971,Z1971⟩,(R u126 Z2816 126),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4330,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R (R Z5463 u63 63) u127 127),Z958,Z958⟩,⟨(R u71 Z2019 71),Z7275,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2902 u64 64)⟩,⟨⟨(R u7 Z305 7),Z4749,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),Z5768,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2241,Z7625,Z2241,Z2241⟩,(R Z3119 u92 92)⟩,⟨⟨Z482,Z4946,Z482,Z482⟩,⟨(R (R Z1495 u94 94) u125 125),Z6737,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2453 u109 109) u127 127),Z3522⟩,⟨⟨(R u80 Z682 80),Z5268,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u100 Z1793 100),Z6926,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2665,Z3828⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4416,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 (R u20 Z981 20) 28),(R (R Z5508 u63 63) u127 127),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u100 Z2074 100),Z7364,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z333 71),(R (R Z4798 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),Z5800,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2271,Z7712,Z2271,Z2271⟩,(R u126 Z3302 126)⟩,⟨⟨Z519,Z5006,Z519,Z519⟩,⟨(R u96 Z1584 96),Z6800,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u57 Z2522 57),Z3633⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5312 u63 63) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u100 Z1859 100),Z7051,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u100 Z2700 100),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4598,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1058 117),Z5584,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2161,Z7516,Z2161,Z2161⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z370 71),Z4866,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2310,Z7825,Z2310,Z2310⟩,Z3372⟩,⟨⟨(R u28 Z554 28),Z5040,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u65 Z1695 65),Z6854,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2596,Z3712⟩,⟨⟨(R u1 Z817 1),(R (R Z5372 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1909 117),Z7139,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u62 Z2787 62),Z4028⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4674,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u94 94),Z5740,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2210,Z7599,Z2210,Z2210⟩,(R u57 Z3032 57)⟩,⟨⟨Z450,Z4901,Z450,Z450⟩,⟨(R Z1392 u92 92),(R (R Z5868 u63 63) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u126 Z2388 126),Z3427⟩,⟨⟨(R Z596 u92 92),(R (R Z5207 u63 63) u127 127),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u100 Z1752 100),Z6890,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2637,Z3762⟩,⟨⟨Z895,Z5397,Z895,Z895⟩,⟨Z1975,Z7213,Z1975,Z1975⟩,Z2832,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4342,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R (R Z5472 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2030,Z7284,Z2030,Z2030⟩,Z2911⟩,⟨⟨(R u71 Z320 71),Z4775,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5777,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2246,Z7637,Z2246,Z2246⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z487,Z4952,Z487,Z487⟩,⟨(R u62 Z1507 62),Z6751,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R (R Z2477 u16 16) u64 64),Z3534⟩,⟨⟨Z696,(R (R Z5276 u63 63) u127 127),Z696,Z696⟩,⟨(R u100 Z1799 100),Z6956,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u20 Z2673 20),Z3837⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4548,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z986 20),Z5544,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u57 Z2086 57),Z7384,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u7 Z338 7),Z4804,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),Z5809,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u100 Z2277 100),Z7730,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z526,(R Z5013 u109 109),Z526,Z526⟩,⟨(R u96 (R u80 Z1640 80) 96),Z6807,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,(R u121 Z2542 121),Z3649⟩,⟨⟨(R u71 Z749 71),Z5333,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1863 100),Z7083,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u100 Z2709 100),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4614,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z5711,Z1077,Z1077⟩,⟨Z2175,Z7537,Z2175,Z2175⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z415 65),Z4871,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1344 28),(R (R Z5846 u63 63) u127 127),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2348,Z7832,Z2348,Z2348⟩,Z3380⟩,⟨⟨Z561,(R (R Z5050 u63 63) u127 127),Z561,Z561⟩,⟨Z1706,Z6867,Z1706,Z1706⟩,Z2607,Z3729⟩,⟨⟨(R u65 Z845 65),Z5376,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,Z7156,Z1928,Z1928⟩,(R u126 (R u117 Z2800 117) 126),Z4044⟩⟩,⟨⟨⟨Z247,Z4698,Z247,Z247⟩,⟨(R u7 Z1132 7),(R (R Z5746 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2222,Z7608,Z2222,Z2222⟩,(R u121 Z3047 121)⟩,⟨⟨Z459,Z4922,Z459,Z459⟩,⟨(R u28 (R u20 Z1402 20) 28),Z6426,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,(R u126 Z2394 126),Z3445⟩,⟨⟨Z631,(R (R Z5221 u63 63) u127 127),Z631,Z631⟩,⟨Z1756,Z6895,Z1756,Z1756⟩,Z2649,Z3778⟩,⟨⟨Z908,Z5405,Z908,Z908⟩,⟨(R u7 Z1984 7),Z7224,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u117 Z2855 117),Z4274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4292,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),Z5415,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1996 7),Z7242,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2876 u127 127)⟩,⟨⟨Z289,(R (R Z4728 u63 63) u127 127),Z289,Z289⟩,⟨(R u7 Z1145 7),Z5755,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2230,Z7618,Z2230,Z2230⟩,(R Z3069 u127 127)⟩,⟨⟨Z470,(R (R Z4936 u63 63) u127 127),Z470,Z470⟩,⟨(R u28 Z1410 28),Z6713,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R Z2426 u63 63),Z3456⟩,⟨⟨Z652,(R (R Z5234 u63 63) u127 127),Z652,Z652⟩,⟨Z1777,Z6900,Z1777,Z1777⟩,Z2657,Z3786⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4352,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z973 20),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u100 Z2057 100),Z7314,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z2925⟩,⟨⟨(R u71 Z326 71),Z4789,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 Z1217 96),(R (R Z5787 u63 63) u127 127),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2255,Z7673,Z2255,Z2255⟩,(R u62 Z3193 62)⟩,⟨⟨Z492,Z4972,Z492,Z492⟩,⟨(R u62 Z1520 62),Z6761,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u80 Z2489 80),Z3608⟩,⟨⟨(R u7 Z720 7),Z5292,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1850 100),Z6976,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u20 Z2684 20),Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4570,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z5558 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u121 Z2119 121),Z7492,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z4825 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R Z5817 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z2283 100),Z7785,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3328⟩,⟨⟨Z541,Z5022,Z541,Z541⟩,⟨Z1659,Z6815,Z1659,Z1659⟩,(R u121 (R u117 Z2551 117) 121),Z3689⟩,⟨⟨(R u96 (R u80 Z798 80) 96),Z5363,(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R u100 Z1868 100),Z7107,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R (R u117 Z2767 117) u125 125),Z3996⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1102,Z5723,Z1102,Z1102⟩,⟨Z2187,Z7579,Z2187,Z2187⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z427 65),Z4883,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1378,Z5855,Z1378,Z1378⟩,⟨(R u62 Z2360 62),Z7848,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3388⟩,⟨⟨Z576,Z5197,Z576,Z576⟩,⟨(R u100 Z1740 100),Z6878,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2613,Z3739⟩,⟨⟨(R u65 Z856 65),Z5383,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1959,Z7174,Z1959,Z1959⟩,(R u126 Z2812 126),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4312 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,Z5454,Z943,Z943⟩,⟨(R u71 Z2013 71),Z7263,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2897⟩,⟨⟨Z296,(R (R Z4732 u63 63) u127 127),Z296,Z296⟩,⟨(R u71 Z1163 71),(R Z5761 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2238,Z7622,Z2238,Z2238⟩,(R Z3092 u64 64)⟩,⟨⟨Z479,Z4943,Z479,Z479⟩,⟨Z1469,Z6731,Z1469,Z1469⟩,(R (R Z2450 u109 109) u127 127),Z3517⟩,⟨⟨(R Z678 u16 16),Z5265,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R Z1789 u36 36),Z6912,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2662,Z3824⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4364,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 (R u20 Z978 20) 28),(R (R Z5498 u63 63) u127 127),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R u100 Z2068 100),Z7330,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2929⟩,⟨⟨(R u71 Z330 71),Z4793,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1231 u84 84),(R (R (R Z5795 u63 63) u109 109) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2267 u36 36),Z7699,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u126 Z3207 126)⟩,⟨⟨Z515,(R (R Z4978 u63 63) u127 127),Z515,Z515⟩,⟨(R u96 Z1580 96),Z6793,(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2507,Z3613⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5301,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u100 Z1856 100),Z7047,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u100 Z2695 100),Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4592 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1049 u53 53),Z5575,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2136,Z7498,Z2136,Z2136⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z367 71),Z4859,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1313,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1313,Z1313⟩,⟨Z2291,Z7796,Z2291,Z2291⟩,Z3352⟩,⟨⟨Z546,(R Z5030 u109 109),Z546,Z546⟩,⟨(R u65 Z1689 65),Z6835,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2582,Z3707⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z5367,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R Z1894 u53 53),Z7117,(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2772,(R Z4018 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4668,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1115,Z5735,Z1115,Z1115⟩,⟨Z2196,Z7585,Z2196,Z2196⟩,(R u57 Z3020 57)⟩,⟨⟨Z436,Z4895,Z436,Z436⟩,⟨(R Z1389 u92 92),(R (R Z5862 u63 63) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u62 Z2367 62),Z3415⟩,⟨⟨(R u80 Z583 80),Z5202,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u100 Z1749 100),Z6887,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2632,Z3758⟩,⟨⟨(R u20 Z877 20),(R Z5394 u109 109),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1972,Z7202,Z1972,Z1972⟩,(R u126 Z2818 126),(R (R Z4118 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4332,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,Z5464,Z961,Z961⟩,⟨(R u71 Z2021 71),Z7276,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z2904 u64 64)⟩,⟨⟨(R u7 Z317 7),(R (R Z4750 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z5771,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,Z7627,Z2242,Z2242⟩,(R Z3120 u92 92)⟩,⟨⟨Z483,Z4947,Z483,Z483⟩,⟨(R (R Z1496 u94 94) u125 125),Z6742,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2454,Z3524⟩,⟨⟨(R u80 Z689 80),Z5270,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u100 Z1794 100),Z6927,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2666,Z3829⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4418 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z982 20),Z5540,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u100 Z2075 100),Z7377,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u57 Z2939 57)⟩,⟨⟨Z334,Z4799,Z334,Z334⟩,⟨(R u121 Z1265 121),(R (R Z5801 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2272,Z7716,Z2272,Z2272⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z522,Z5010,Z522,Z522⟩,⟨(R u96 Z1585 96),Z6802,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u121 Z2535 121),Z3644⟩,⟨⟨(R u71 Z742 71),Z5325,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1860 100),Z7062,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2703,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4600,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1067 117),(R (R Z5585 u63 63) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2162,Z7518,Z2162,Z2162⟩,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4867 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1339 u94 94),Z5840,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2316,Z7828,Z2316,Z2316⟩,Z3373⟩,⟨⟨Z555,(R (R Z5041 u63 63) u127 127),Z555,Z555⟩,⟨(R u65 Z1698 65),Z6857,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2599,Z3713⟩,⟨⟨(R u1 Z823 1),Z5373,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1919 u109 109),Z7143,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u62 Z2789 62),Z4030⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4684,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u94 94),Z5741,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2212,Z7602,Z2212,Z2212⟩,(R u57 Z3033 57)⟩,⟨⟨Z452,(R (R Z4902 u63 63) u127 127),Z452,Z452⟩,⟨(R u28 (R u20 Z1396 20) 28),(R (R Z5872 u63 63) u127 127),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,(R u126 Z2390 126),Z3428⟩,⟨⟨Z609,Z5208,Z609,Z609⟩,⟨(R u100 Z1753 100),Z6892,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2640,Z3763⟩,⟨⟨Z897,Z5398,Z897,Z897⟩,⟨Z1976,Z7216,Z1976,Z1976⟩,(R (R Z2851 u53 53) u63 63),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4344,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z968 u84 84),Z5474,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2044,Z7285,Z2044,Z2044⟩,Z2916⟩,⟨⟨(R u71 Z321 71),Z4777,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R (R Z5778 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2248,Z7654,Z2248,Z2248⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z488,Z4955,Z488,Z488⟩,⟨(R u62 Z1509 62),Z6753,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R Z2478 u16 16) u64 64),Z3566⟩,⟨⟨(R Z703 u94 94),Z5278,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1805,Z6957,Z1805,Z1805⟩,(R u20 Z2675 20),Z3840⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4554,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 (R u20 Z987 20) 28),Z5549,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R u57 Z2089 57),Z7386,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2944 57)⟩,⟨⟨(R u7 Z341 7),Z4806,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1274 121),(R (R Z5810 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2278,Z7780,Z2278,Z2278⟩,Z3317⟩,⟨⟨Z529,Z5014,Z529,Z529⟩,⟨(R u96 Z1641 96),Z6809,(R u96 Z1641 96),(R u96 Z1641 96)⟩,(R u121 (R u117 Z2544 117) 121),Z3651⟩,⟨⟨(R u71 Z751 71),Z5334,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1864 100),Z7084,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R Z2714 u84 84),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4616,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z5714,Z1079,Z1079⟩,⟨Z2180,Z7552,Z2180,Z2180⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z418 65),Z4873,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1346 28),Z5850,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u62 Z2351 62),Z7835,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3382⟩,⟨⟨(R u28 Z562 28),Z5054,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1712,Z6869,Z1712,Z1712⟩,Z2608,Z3732⟩,⟨⟨(R u65 Z847 65),Z5377,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,Z7158,Z1931,Z1931⟩,(R u126 (R u117 Z2803 117) 126),(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,Z4704,Z267,Z267⟩,⟨(R u7 Z1137 7),Z5750,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2223,Z7609,Z2223,Z2223⟩,(R u121 Z3048 121)⟩,⟨⟨Z460,Z4926,Z460,Z460⟩,⟨(R u28 (R u20 Z1403 20) 28),Z6435,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,(R Z2396 u109 109),Z3446⟩,⟨⟨Z646,Z5224,Z646,Z646⟩,⟨Z1757,Z6896,Z1757,Z1757⟩,Z2651,Z3780⟩,⟨⟨Z909,Z5406,Z909,Z909⟩,⟨(R u7 Z1986 7),Z7225,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2857,Z4278⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22206 ok22206)
