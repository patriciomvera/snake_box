import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H4_R1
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
private def s13856 : Store4 := (node (node (node (node (node (lf 155653) (lf 103916399583387) (lf 3473693) (lf 837768494790950964)) (node (lf 1433735) (lf 99740291179273090748661770) (lf 3359079) (lf 117654187327560)) (node (lf 1279038238836817932) (lf 14967038103) (lf 116557293027412) (lf 134702522892336)) (node (lf 26941055131661) (lf 679987) (lf 819740900531290140) (lf 6272586621870053474326))) (node (node (lf 7158066364012550996100) (lf 1564735) (lf 3424565) (lf 1053941275965521972)) (node (lf 46731190542357) (lf 13758980293) (lf 3252619) (lf 112158239916108)) (node (lf 10671579287) (lf 999920078253867162) (lf 9328951392) (lf 6789167505832317108232)) (node (lf 12819226795) (lf 8121147495) (lf 981870488727535644) (lf 738675004505620506))) (node (node (lf 319495) (lf 4765294659) (lf 3457353) (lf 963870383869182006)) (node (lf 84023517546404981246148614) (lf 14966972619) (lf 83572212826136) (lf 119854821310554)) (node (lf 1351717) (lf 14967038159) (lf 774702705502683160) (lf 7305586270103599759372)) (node (lf 31339638464533) (lf 16510599358) (lf 8043600165833586163756) (lf 7453340380972290916390))) (node (node (lf 1155085) (lf 112163408068740) (lf 3490135) (lf 963872581281824826)) (node (lf 1269787) (lf 1744981) (lf 98965375615028) (lf 1103475376321282056)) (node (lf 1368201) (lf 13208400238163494748198) (lf 954846690597830680) (lf 693635709696950292)) (node (lf 1515577) (lf 3293453) (lf 963864884700430380) (lf 1515577)))) (node (node (node (lf 1204357) (lf 855787295844155546) (lf 3227943) (lf 918833286473154612)) (node (lf 1695919) (lf 129206375243971) (lf 3441003) (lf 6711672904)) (node (lf 14832345237) (lf 1753240) (lf 116557561659476) (lf 1103503966845255736)) (node (lf 1351104630041640972) (lf 2007251) (lf 837755299309240348) (lf 7453232285785140805654))) (node (node (lf 4630585349) (lf 12819325103) (lf 3359031) (lf 1053941276905127988)) (node (lf 99516071190675) (lf 13758931085) (lf 3449251) (lf 116554944217172)) (node (lf 14966841503) (lf 14832853205) (lf 9060679780) (lf 7010591485112017682440)) (node (lf 167129056133136) (lf 7986798647) (lf 85768752889884) (lf 7453250302382673575962))) (node (node (lf 1368199) (lf 13624729795) (lf 3293515) (lf 100062404018230)) (node (lf 1253401) (lf 1728595) (lf 85770967646236) (lf 6845923424)) (node (lf 11611185315) (lf 1859683) (lf 810731502521712664) (lf 6272640659568023879692)) (node (lf 1387137825643986964) (lf 3162371) (lf 837764095133827116) (lf 7231952432688632627242))) (node (node (lf 774704907278172292) (lf 56630687899719) (lf 3490139) (lf 102261293056058)) (node (lf 120407060603027) (lf 1531270608053633044) (lf 100064618807350) (lf 1103503963892465676)) (node (lf 58827831877675) (lf 1630361895557480490) (lf 83569729601560) (lf 7231871355800711905300)) (node (lf 66524279119897) (lf 3326223) (lf 94564711661612) (lf 66524279119897)))) (node (node (node (lf 1335431) (lf 12685107373) (lf 3440941) (lf 954862085102796852)) (node (lf 3288473609) (lf 8634058124478226456714) (lf 3285391) (lf 8053882952)) (node (lf 121506572181645) (lf 1558297154224275530) (lf 117657073287254) (lf 134705073471582)) (node (lf 103365704237196) (lf 2023603) (lf 85769960620060) (lf 828744798566744086))) (node (node (lf 10000375941) (lf 1564847) (lf 3473723) (lf 100062001168438)) (node (lf 117110136316053) (lf 7449731147) (lf 3219847) (lf 116556286443604)) (node (lf 10604478616) (lf 14832803997) (lf 9329115238) (lf 8191183105831576469512)) (node (lf 3959873587) (lf 206716307161144) (lf 1053928082765594652) (lf 7305676355290286866468))) (node (node (lf 106507) (lf 1613893) (lf 3391829) (lf 100063612026934)) (node (lf 1261038683667202056) (lf 5839151123) (lf 94567060668460) (lf 8053899360)) (node (lf 810742502000967812) (lf 7181492323) (lf 819738701776470040) (lf 855760899175481356)) (node (lf 9002857885867424645268) (lf 3416479) (lf 918828888426643500) (lf 7305793452179133595690))) (node (node (lf 7527046286980775231620) (lf 117661100425350) (lf 3440993) (lf 102262635266106)) (node (lf 8043492070650799079562) (lf 14295802005) (lf 102263642062906) (lf 1103490770289606676)) (node (lf 129204361715875) (lf 129207784521898) (lf 6715389547731715719196) (lf 882786895388868628)) (node (lf 12416622745) (lf 3227927) (lf 94566053871660) (lf 12416622745)))) (node (node (node (lf 1597579) (lf 1548445) (lf 3244337) (lf 981883681524891700)) (node (lf 14161240211) (lf 182524098199620) (lf 3391859) (lf 981896875798642764)) (node (lf 6375596055) (lf 122610379350219) (lf 119854821228555) (lf 7305586267904576503816)) (node (lf 7449485359) (lf 1108019663920054450) (lf 954848890963263516) (lf 828744802190688278))) (node (node (lf 13221798021) (lf 12819341497) (lf 3350935) (lf 918834387595395126)) (node (lf 7822230220957683957892) (lf 1695947) (lf 83571944194072) (lf 117655798054998)) (node (lf 12013854883) (lf 14967070935) (lf 702645111196188696) (lf 7231790286609372577804)) (node (lf 12148170899) (lf 16376365244) (lf 810742498980167724) (lf 7305676356389798494246))) (node (node (lf 1155211) (lf 55531042086981) (lf 3539285) (lf 918836585008037946)) (node (lf 10268876937) (lf 14295916691) (lf 98965375418420) (lf 128650914381926)) (node (lf 10847144907794593103878) (lf 195719848542244) (lf 1053925882802536472) (lf 6789077440436839301140)) (node (lf 34638307581975) (lf 3227913) (lf 954857685445673004) (lf 7453340390867895566392))) (node (node (lf 1302667) (lf 180324806459400) (lf 3424613) (lf 112158239719496)) (node (lf 1286173) (lf 12618104422856248672326) (lf 9060679752) (lf 1103483074781839396)) (node (lf 8633913990596238000266) (lf 974931) (lf 6715425576528734748700) (lf 7453313349478921994260)) (node (lf 1414164371814629402) (lf 3424537) (lf 819754094939258932) (lf 1414164371814629402))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105015911211163) (lf 3490077) (lf 98962489540660)) (node (lf 1695879) (lf 120410416455883) (lf 3408231) (lf 117655797940296)) (node (lf 156132597465100) (lf 9076798001593970114710) (lf 116557561462868) (lf 134703328297008)) (node (lf 24741897609229) (lf 1666396739890462770) (lf 819740900799725596) (lf 7305604289999667413014))) (node (node (lf 872488965) (lf 34638576148527) (lf 3473717) (lf 98964100350004)) (node (lf 46732801155093) (lf 14832738507) (lf 3375481) (lf 112158239932492)) (node (lf 12819095707) (lf 999920078253801626) (lf 9060532320) (lf 7305676339897124077576)) (node (lf 12819226791) (lf 8121147479) (lf 85768618639388) (lf 6272640667264605274138))) (node (node (lf 581639) (lf 5033746499) (lf 3490121) (lf 981884780768084022)) (node (lf 84023517546408279781031942) (lf 14966972615) (lf 85770967449628) (lf 1053962166686498906)) (node (lf 55528357404707) (lf 14967038111) (lf 774702706844860440) (lf 6051225687487578062860)) (node (lf 1387139475112869924) (lf 1818814) (lf 819749696624312364) (lf 8191246172719034187814))) (node (node (lf 42334217805837) (lf 116561454579844) (lf 3359067) (lf 963872582892437562)) (node (lf 50031738724379) (lf 46734814781461) (lf 963870384875814966) (lf 1103483072902791176)) (node (lf 1515685) (lf 1925227) (lf 954846691940007960) (lf 7231817312605183361044)) (node (lf 31339772813337) (lf 3162383) (lf 963864886311043116) (lf 31339772813337)))) (node (node (node (lf 1335429) (lf 846779546229620890) (lf 3260711) (lf 918833288083767348)) (node (lf 927837191354269830) (lf 129207314784459) (lf 3457387) (lf 6845890632)) (node (lf 12684861581) (lf 1736856) (lf 117656804655190) (lf 134702523334712)) (node (lf 103915460059277) (lf 2007219) (lf 837755300651417628) (lf 765694403246637078))) (node (node (lf 1409392645) (lf 12819325087) (lf 3359035) (lf 837769592691966006)) (node (lf 117108257235091) (lf 14832738445) (lf 3473785) (lf 1053958868151566420)) (node (lf 1302685) (lf 14832853197) (lf 8053882891) (lf 7231952413996934955016)) (node (lf 1466419) (lf 7986667575) (lf 1053928081826021404) (lf 7453313352777456877594))) (node (node (lf 1630343) (lf 14161600707) (lf 3440973) (lf 1053942375477149750)) (node (lf 13745439023113) (lf 5839167571) (lf 85769960259595) (lf 128649974808672)) (node (lf 12148056227) (lf 6913040483) (lf 810731503863889944) (lf 7010528436916257636364)) (node (lf 103916265447573) (lf 3195139) (lf 837764096744439852) (lf 7305739408983605051434))) (node (node (lf 918820095354028164) (lf 98531217821735768159698950) (lf 3539291) (lf 102261427273786)) (node (lf 120409073885339) (lf 186922681532436) (lf 100063611633675) (lf 134700106907668)) (node (lf 102816082665643) (lf 15772434634) (lf 1053925882802765848) (lf 6789167512429386874900)) (node (lf 12416639157) (lf 3195157) (lf 94564845879340) (lf 12416639157)))) (node (node (node (lf 1597575) (lf 12685107357) (lf 3457325) (lf 963869282746941492)) (node (lf 1543675923) (lf 8634058124478159274122) (lf 3309935) (lf 128649974825032)) (node (lf 8117414155484147122316) (lf 1558297154224275482) (lf 119855827910746) (lf 6789032397843495747592)) (node (lf 103365704188044) (lf 1859795) (lf 918820092333621276) (lf 7231952421693516349462))) (node (node (lf 11074117765) (lf 1564831) (lf 3506491) (lf 100062269603894)) (node (lf 6641530511650192507012) (lf 6375989319) (lf 3416479) (lf 1053958869091172436)) (node (lf 2886000675) (lf 14832738461) (lf 128651921129578) (lf 828737105609293832)) (node (lf 12282405043) (lf 2007261) (lf 6715425585324827770924) (lf 855774093315014692))) (node (node (lf 221195) (lf 55530236715075) (lf 3424597) (lf 1053942376416755766)) (node (lf 1253527) (lf 14430150867) (lf 94566053412875) (lf 128650914381920)) (node (lf 1368103) (lf 15772442819) (lf 837753100285984792) (lf 7231952416195958210572)) (node (lf 34638441930791) (lf 3514795) (lf 918828890037256236) (lf 882798992835510314))) (node (node (lf 253963) (lf 117661570228358) (lf 3514795) (lf 102262635282490)) (node (lf 8043618172539944263818) (lf 9003002017000365523092) (lf 102262634921995) (lf 134700241125398)) (node (lf 6862972516324592599178) (lf 13503516619794991923246) (lf 774704904257503260) (lf 891794094777827348)) (node (lf 1515673) (lf 3277079) (lf 94566053888044) (lf 1515673)))) (node (node (node (lf 1335443) (lf 12685058221) (lf 3309873) (lf 981883682867068980)) (node (lf 7748434236364146507923) (lf 182524098199564) (lf 3424627) (lf 981896877006602316)) (node (lf 1302683) (lf 122610245066955) (lf 119856096542810) (lf 6789095448238279049224)) (node (lf 3154468903) (lf 2007253) (lf 963856088607408156) (lf 7453340372176197894166))) (node (node (lf 1105927) (lf 1564861) (lf 3547567) (lf 954863183003811894)) (node (lf 47832447000599) (lf 1695943) (lf 83572212629528) (lf 117655798071382)) (node (lf 15235080355) (lf 122610245099679) (lf 702645111464624152) (lf 7305577262904345001996)) (node (lf 12550824099) (lf 16577716415) (lf 6863008545114027376684) (lf 7231952430489609371686))) (node (node (lf 1269899) (lf 117111747289283) (lf 3359063) (lf 918836586618650682)) (node (lf 12416393365) (lf 14698602707) (lf 98964099989511) (lf 1103463281693196296)) (node (lf 819750800901554310) (lf 1603336999258325028) (lf 83570937364504) (lf 7231799298206673846292)) (node (lf 93696104730989123407855638) (lf 3293449) (lf 954857685714108460) (lf 882806689416904760))) (node (node (lf 1433739) (lf 1663051) (lf 3457381) (lf 116554675683400)) (node (lf 15944730714125) (lf 12618104422856248672278) (lf 9329115208) (lf 1103503965503078436)) (node (lf 8633913991695749628042) (lf 974899) (lf 810733701276532764) (lf 828743702679060500)) (node (lf 1414162721943142426) (lf 3375389) (lf 819754096281436212) (lf 1414162721943142426))))) (node (node (node (node (lf 1106053) (lf 855787295844221098) (lf 3522845) (lf 98962757976116)) (node (lf 1433759) (lf 129206509478091) (lf 3359083) (lf 119853210615880)) (node (lf 10537361549) (lf 14430150809) (lf 116557293224020) (lf 134705073340464)) (node (lf 26941055082509) (lf 2023669) (lf 819740902141902876) (lf 6272631657866327261206))) (node (node (lf 1409359877) (lf 1432179319744348190) (lf 3506485) (lf 98964100382772)) (node (lf 46732801187861) (lf 13758980237) (lf 3408249) (lf 963886874932985940)) (node (lf 14966579355) (lf 990912328639266970) (lf 128652189450336) (lf 828737101985349640)) (node (lf 1369121227842879504) (lf 8121147447) (lf 85768752857116) (lf 6789149501329412243482))) (node (node (lf 1122439) (lf 13356277955) (lf 3162443) (lf 981884782378696758)) (node (lf 6715326495144419672198) (lf 1695949) (lf 85771235885084) (lf 119854821326938)) (node (lf 55528894341157) (lf 1004422578034032798) (lf 810731500642664472) (lf 693631311650439180)) (node (lf 1387139475112869908) (lf 16510599358) (lf 819749698234925100) (lf 855777391849898026))) (node (node (lf 81000834017446539126980612) (lf 954875284410613892) (lf 3391835) (lf 981886979791339578)) (node (lf 50031738740763) (lf 186922681647172) (lf 100064618610742) (lf 1103503963624030216)) (node (lf 101166211170440) (lf 61030076604459) (lf 981868288362102808) (lf 7305649324896429572116)) (node (lf 66524279136309) (lf 3211535) (lf 981879283209945132) (lf 66524279136309)))) (node (node (node (lf 1597573) (lf 1548475) (lf 3309863) (lf 954862083492184116)) (node (lf 1140957193) (lf 8043708269824413548682) (lf 3162479) (lf 128649974775880)) (node (lf 14832345229) (lf 1794139) (lf 117656804851798) (lf 1103503967650562116)) (node (lf 103365704237220) (lf 2023651) (lf 85768350007324) (lf 6789167513528898502678))) (node (node (lf 4630683653) (lf 1564859) (lf 3391803) (lf 837769592960401462)) (node (lf 99516071190661) (lf 990904631520952460) (lf 3539321) (lf 116556286394452)) (node (lf 1302681) (lf 14832853149) (lf 9329115236) (lf 7305739390291907379208)) (node (lf 3691421747) (lf 2023639) (lf 85769960849436) (lf 6272640672762163413028))) (node (node (lf 9739988966106397196292) (lf 14161633475) (lf 3490125) (lf 100062404050998)) (node (lf 31337759285257) (lf 6107603027) (lf 85771236081692) (lf 8053882976)) (node (lf 12148121765) (lf 7181475939) (lf 819738699897421848) (lf 7453250294686092181516)) (node (lf 9002857885867424759972) (lf 3252619) (lf 94564443029548) (lf 7453313361573549899818))) (node (node (lf 918828891447050372) (lf 963883583311200390) (lf 3318163) (lf 1053944574500405306)) (node (lf 120409073901723) (lf 14832804037) (lf 100064887242806) (lf 1103483073708097556)) (node (lf 129204361732267) (lf 15772434602) (lf 83570937593880) (lf 7231889370199221420052)) (node (lf 1515703) (lf 3162391) (lf 1053936877919010860) (lf 1515703)))) (node (node (node (lf 1204363) (lf 1548469) (lf 3522861) (lf 963869284357554228)) (node (lf 10403094675) (lf 1679437) (lf 3482023) (lf 8053899336)) (node (lf 2080595991) (lf 1558297154224209946) (lf 119856096346202) (lf 6789068426640514777096)) (node (lf 1433647) (lf 1859763) (lf 954848889352650780) (lf 7305739397988488773654))) (node (node (lf 13221601413) (lf 12819325111) (lf 3522875) (lf 100063611781174)) (node (lf 7822122132367603810436) (lf 7449731143) (lf 3383707) (lf 981902374564741206)) (node (lf 11476967587) (lf 1826911) (lf 128650914381835) (lf 7305766411889671651336)) (node (lf 12550840499) (lf 2007229) (lf 810742497369554988) (lf 765703199339659302))) (node (node (lf 352267) (lf 55530505183301) (lf 3473749) (lf 102261024423994)) (node (lf 12416393367) (lf 14698586323) (lf 94567329103916) (lf 8053899364)) (node (lf 56628540137507) (lf 15772442787) (lf 837753101628162072) (lf 7305739392490930634764)) (node (lf 34638441930775) (lf 3178761) (lf 7896161321232462676012) (lf 882806686598234160))) (node (node (lf 647199) (lf 40136939708425) (lf 3375461) (lf 1053944575440011322)) (node (lf 8043618171440365453450) (lf 1761367) (lf 102263910498362) (lf 1103483073842315286)) (node (lf 8633859947400709554314) (lf 1648378493358686254) (lf 774704904525938716) (lf 7231952420594004721684)) (node (lf 34638576050203) (lf 3293463) (lf 1053936878858616876) (lf 34638576050203)))) (node (node (node (lf 1597587) (lf 12685058205) (lf 3375413) (lf 98962758172724)) (node (lf 1220629) (lf 1495237412451287052) (lf 3506547) (lf 112156897706060)) (node (lf 1564831) (lf 122610245001371) (lf 9060515936) (lf 6789149491433807593480)) (node (lf 7449468967) (lf 2007221) (lf 963856090218020892) (lf 8191246163922941165590))) (node (node (lf 73735) (lf 1564857) (lf 3162439) (lf 954863184614424630)) (node (lf 84022336846697872777953286) (lf 1827023) (lf 83571944390680) (lf 1053959968602800214)) (node (lf 12013887651) (lf 14967070927) (lf 702645112806801432) (lf 6272568601973985820684)) (node (lf 12550824083) (lf 2015454) (lf 7822239236948668891180) (lf 7305739406784581795878))) (node (node (lf 1400971) (lf 117111747289221) (lf 3408215) (lf 954865382027067450)) (node (lf 1253513) (lf 14698569923) (lf 98965107179572) (lf 1103464381204840456)) (node (lf 1368229) (lf 195719848296484) (lf 918817893310365720) (lf 7305586274501646270484)) (node (lf 7010591510958326464662) (lf 3195149) (lf 954857685848326188) (lf 8191246182614638837816))) (node (node (lf 1695883) (lf 58829979623499) (lf 3506533) (lf 116554944118856)) (node (lf 156132597514260) (lf 12618104422856248573974) (lf 112159514951756) (lf 134701314867238)) (node (lf 1417261) (lf 811091) (lf 810733701544968220) (lf 7453367392674450538516)) (node (lf 105016045559979) (lf 3391773) (lf 837768493180338228) (lf 105016045559979))))) (node (node (node (node (lf 1138821) (lf 855787295844221082) (lf 3162407) (lf 98964100153396)) (node (lf 1695903) (lf 120410282221763) (lf 3391851) (lf 119854821228616)) (node (lf 12684861595) (lf 1753300) (lf 116556286296075) (lf 1103489673193881656)) (node (lf 1351106279510458404) (lf 2007267) (lf 837755299040804892) (lf 6789149499130388987926))) (node (node (lf 2483101701) (lf 12819325111) (lf 3522869) (lf 98964100399156)) (node (lf 83418980840614172431630340) (lf 14832738501) (lf 3424633) (lf 981901275053113428)) (node (lf 14966579351) (lf 999919527894007962) (lf 9060679776) (lf 891787497708060680)) (node (lf 1369121227842879504) (lf 7986798679) (lf 1053928081825988636) (lf 6789167515727921758234))) (node (node (lf 1237127) (lf 13624713411) (lf 3195211) (lf 100062269800502)) (node (lf 7896026205551489900678) (lf 1687756) (lf 85769960259591) (lf 1053962167626055770)) (node (lf 55528357404677) (lf 23623114846) (lf 810731502253277208) (lf 7010501415318493364236)) (node (lf 11363446580124630417428) (lf 991329) (lf 7822257251347178405932) (lf 891806189405732906))) (node (node (lf 112711552966797) (lf 116561924366468) (lf 3440987) (lf 981886981401952314)) (node (lf 120407194837147) (lf 186922681647124) (lf 100064887046198) (lf 1103483073171226636)) (node (lf 1400875) (lf 1630363545429098538) (lf 83569595383832) (lf 6789149498030877360148)) (node (lf 66524279136281) (lf 3244303) (lf 981879284820557868) (lf 66524279136281)))) (node (node (node (lf 1204359) (lf 12685107381) (lf 3375405) (lf 954862083760619572)) (node (lf 3288473613) (lf 8634004080183119200394) (lf 3244399) (lf 8053850184)) (node (lf 103914386137229) (lf 50033349713947) (lf 117655797940235) (lf 134703328641092)) (node (lf 95119165653132) (lf 2023635) (lf 85768618442780) (lf 7305676347593705472022))) (node (node (lf 9463472261) (lf 1564855) (lf 3440955) (lf 837769594302578742)) (node (lf 117108257235077) (lf 5302214727) (lf 3187075) (lf 116556286427220)) (node (lf 1286297) (lf 14832804045) (lf 9060679782) (lf 7453313342881852227592)) (node (lf 3959857203) (lf 2023607) (lf 85769960865820) (lf 7010528450110397169700))) (node (node (lf 83572078723204) (lf 8338874188302428700867) (lf 3375445) (lf 100063612010550)) (node (lf 1261038683667218452) (lf 6107619411) (lf 94567328907308) (lf 128649974825056)) (node (lf 12148056197) (lf 6778806339) (lf 819738701508034584) (lf 828739301008605196)) (node (lf 9002857885867424759956) (lf 3318163) (lf 94566053642284) (lf 7305766430581369323562))) (node (node (lf 918828892453707914) (lf 113263053914246) (lf 3375457) (lf 102262635233338)) (node (lf 6862900449933387776138) (lf 14832803989) (lf 102263910301754) (lf 1103489670777962516)) (node (lf 102816082649251) (lf 15772237994) (lf 83570937610264) (lf 828743699055116308)) (node (lf 1515701) (lf 3211543) (lf 94566053838892) (lf 1515701)))) (node (node (node (lf 1335435) (lf 1548461) (lf 3178801) (lf 981883681256456244)) (node (lf 10403111059) (lf 42336231399437) (lf 3359091) (lf 128650914381896)) (node (lf 4228112407) (lf 1558295504352788506) (lf 119855828107354) (lf 6789077433839769534472)) (node (lf 3288719399) (lf 1728691) (lf 954848889621086236) (lf 7453313350578433622038))) (node (node (lf 13221666949) (lf 12819325103) (lf 3309887) (lf 918834385984782390)) (node (lf 7822230218758660702340) (lf 7449862223) (lf 117656804573195) (lf 117654455844950)) (node (lf 11476983971) (lf 53332690034775) (lf 128652189565034) (lf 5682263784414951669772)) (node (lf 12148170915) (lf 1810621) (lf 810742497637990444) (lf 7231889380094826070054))) (node (node (lf 614411) (lf 55531042054213) (lf 3490133) (lf 102262635036730)) (node (lf 1253525) (lf 14295916739) (lf 98965106982964) (lf 128650914381924)) (node (lf 10846928735012479320070) (lf 195719848542276) (lf 83569326751768) (lf 8191237151226128269324)) (node (lf 31339772698647) (lf 3211529) (lf 8043735273822407524396) (lf 891813885987192880))) (node (node (lf 81605370723245044590002182) (lf 180324806475844) (lf 3391845) (lf 112156629106760)) (node (lf 8043618172539877081226) (lf 52232641372183) (lf 9060483144) (lf 1103489670912180246)) (node (lf 8633913991695816810634) (lf 974947) (lf 774704905868115996) (lf 7305739396888977145876)) (node (lf 1414164371814629418) (lf 3408153) (lf 819754094670823476) (lf 1414164371814629418)))) (node (node (node (lf 1597603) (lf 12684992669) (lf 3391797) (lf 98962892390452)) (node (lf 29139004497941) (lf 182524098150412) (lf 3539315) (lf 112157031923788)) (node (lf 1826975) (lf 999920078253867210) (lf 6711672843) (lf 7305658325498614562824)) (node (lf 11745452199) (lf 2023543) (lf 981870487385358364) (lf 6272631660065350516762))) (node (node (lf 188423) (lf 12752224440) (lf 3342663) (lf 963870382527004726)) (node (lf 84023517438318590189256710) (lf 13893198023) (lf 83570936971275) (lf 119853479100506)) (node (lf 15235113123) (lf 14967070879) (lf 774702705234247704) (lf 6789077436038792790028)) (node (lf 1482805) (lf 2015422) (lf 7896026213243641315372) (lf 7453313359374526644262))) (node (node (lf 1663115) (lf 116561924366530) (lf 3424599) (lf 954865383637680186)) (node (lf 1515673) (lf 14698569875) (lf 98964099989515) (lf 1103473177297993736)) (node (lf 1515687) (lf 61029808136231) (lf 954846690329395224) (lf 6272586620770541846548)) (node (lf 9076653869361651826838) (lf 3244301) (lf 954857687056285740) (lf 891813888671662136))) (node (node (lf 1302663) (lf 99739700883462732043010058) (lf 3539301) (lf 116556286296136)) (node (lf 156132597514252) (lf 14967038151) (lf 112159515148364) (lf 134701583302698)) (node (lf 26941055131685) (lf 811059) (lf 810733702887145500) (lf 882786898207604756)) (node (lf 105016045559963) (lf 3440925) (lf 837768493448773684) (lf 105016045559963))))))
set_option maxRecDepth 524288 in
private def p13856 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x144419a82c905aa142417d84c103e2138405281c5102b109422b884a85f70eac05d80a105f62054173486989da06c410c81e100b20054003805b03e607bc26084e110d2044c05b886d87360ee2435c34d02d209f41b4486986620cb4284851b0f430b3405188128f3f07143afc42708b11cde39b84cd03de1384434875f09aa1d0c0a2852c8e87016402e805b0e861e7c0c087a090d307bc003801702a2086442f476185aa0c923afc05900ba063a39bc86901f2016400a800700ba016c0f981ef098202cc270809f0e6e1d840c0875e90d3219426a486783de1382432c21710bd218e23d835690c30edc42fc05900ba0642193c05f00b60b6c19c832690bb017c02e836e899f0f1c267485b873a20a242cc05f00b60b6c1924079802a01e406980c490af0f1c27344ef878e13ba1ccc40903ed04f609e813f073101b6036821f00d52156091820301dd214e1b1817490a30d341ad484f80ba01de0d0808a807f00fc03b42ff85fe0b0e161827284bf0afc12f484d86960d62425c2cb05cd21262408474905f0d2c4174847816207c40e7426785b60c8212fc24904dd003612f800d04cd211621381c2908706d4105484188a211dc1ab837d05c920fe16a82f2907b07c40e84829842a0ee2413c215039d209619680eb0641114e02980570fb20b34233845305cd202611d83b8900f0e6c4044801814a04023e0c1af03f512ce02b80550fc912c61dd8206883312cc20c84b10f811f961a683688fb30b3418b42b180ae0ac41ec479b80b2022a25ac32b064900be017806a896710643cd44b183b2075c3ec44af8242025c07744a9875a0efa05ec11703b202f204cc0ef01e6026418f449986aa126224fc33107710436155810d00d5127623284670621008e04680230079125604482c6845708ac04543cd879a0562249c1af03ed044608882ab00d5123600f826088f30cbc1dc4461875a0ef21f4c461092d06a60d4803c83bf091413141dd83ba0e440ef428186662002026c05107d100f601e804c80cb0144032426b80ae0a02021c04304d5030e01f80c2817f00fc05f40c1807e030205ec03f017909fe02b827e88cb12a4232445f8952117a1fcc4a907f111ce254847887fb12cc1fe43d9895e0f621e4c4af07911116257848c887712bc2224435887610d2213c43b084d105621d8414880b10ec202446988e611a2230c47308c1115e2398456889b11cc226444388e6110a201c4730805122e24a848a88831254220447b892a11ea1e5c4b50795121625a8484890312d4240446d88da124a001c4b100050e0e24f8382892f12741c143cb892e0e0a001c3cb00050f261e4800282af08b40bd40418082055a3dfc20f10491e2602e8806851b017c146407180b201c2036c05900d90a3e02f828e82b701240ad417b80ba05ea0b9c05d02e505d602e817482ef01740bb417980ba05e2062c0470189031e02380c680d70164035406980b201a2037c05900dd0bce1cd82f2839f0e740e741d1873a07420e6c39d039903c602d80f081df016c07740f580b603d2138c04b04e109ce025827284db092413644a180921f92027c02f009d12661a9802088271254209442b835210aa085c10b021a0ee2223c217031910de2368436887f0edc11f441988321e240ea87be883307640e98796833700f441341578336055a1f3c4b1088d0a4602f829080ef01dc1f380be8527017c14943e9804601921f1c3e900ed0f661f1807683530f64250841903511036259849907050f861f0840c804f00f4013804c887b017421e4439887210fa247c82910690f961f2807687bf123c1ef483b859e0cdc189442d896610b21f0c46d07c1129e25484a688a312cc2284839835e071241bc1af03f120d60d781c2906707b411f48318252022a247c4a107b110ae0208830881312d421543cd88120f3424783729063009402643dd89620f72417c359105b0e0c4168474882f105c0d441598082056220dc059005e01a20acc13302b10fc602f82b901150f9e1f884a107cd0f3e1e7841a87db12bc1f64827809a01dc41383d4892306640d44407895e101a21ec13502f5102e257843c81e7016c07943f387e6124420543eb89620faa416c4b5092d20ae1e7840c890f12cc24341578266055a0d2c1a500ee105c413c4af07c503de02d80f68277209c2154139827204ec1cc40fd81c603f2414c4a5083f12cc20f41b3873a06ca17cc3a704d20be20d9c1b3039d10a625a8428904f12d420e4825873606d405881ce90470b34173449b86560ee20edc0bb03b5119624d838287ff0ffc229c4a908a5118e23184b507f50f46189846507a2117417d4821862607e440fc46908e610ca40ec4b508c5206e07181fa90330c4c40bc38308ce12a424d4815889e116e25a845a902707141e9c42507a6115c1734811838a203e1ff842189521082406c2cf0625202e1d580bb05f5202610c83b8900f06840b9480585960b92401c22d040d20061db8131023a08fa3ffc21707711ff6043813084df012c137426d80960afc13647fb81be0c2a3fcc2bd0fef047c1a247f581ae0c2a3f8c05f048e1fc23f9c2bb00960914137404f808a013a3f8c2a105720a323f7c333043e0ee23f6c3890fd708643f4c33307711f9e2528477896611da16cc2d705b200823f2c137033e056a3f1c337059e0c423f0c26904ed) (ReplayFast.packedGroup 6 0x30a08bc0550266000a061c04b008a011c38c8093008a012c0238719047a1cd408b80490e3e1c9c0cb81d901860fd421b8224820f01fc007810703fe03ba0c5c0b5009601140f9872c816b0bd418440b3833a02cc05a410f85a60bca05ac083058e09dc0ce80b50096012402380450076001437187150e5a1c7438b872b0566046417b82410f160994392835f008610e4177871302220a941dc872f021e0f340c5872085df01440cb808f07c509de0ce876b0167020c163807f01be04c43fd80b30fda0ccc179426181060b1a0cec013000a09840ce80d10ee90676009800504c6011406880b50096012402382f10e2a1ddc3ac876705020324182876f056600ec08c82f7096e02440cb83d9007e0f54000803c821f00140874181842e064a068c013000a0e6c13140b5816a1fd405a82ef0736035c3a940b581a202d404182c70a3a148c29383a1076212ac251844108b609dc12882570a020cbc17982c905a60be428540b5816a09d4068819d009206043bd876706be148a05ac045016904261d883cb09450346022810901a202d638a80df01060b1c02286db07c102ce041800f000a0b1c05a839b065e02ca068c109068e11c41fc80d101ae12f205bc141009201140b240b5801e001405b80b5034b0e743a44109834a04243b540b381660ee2084c0db021111263a8874a87c31d8418541a58ed6020c0d282c700961dcc1f08141078e11241db82ab0e76064c0c284d08893012c1e386f10772085c42d879c87c3012c3b241a58ed609d40c0819d802600141cd82630ddd060604182c70eea1dfc3b88091030206743be82a309fd0676024876906be067415a80470eb6020c1638295010201fc01d800f0022015c121844906c60d943b6817502fa08440d283b90396045419980f10ec5060602487690efe0d7c0ce82b5052a020400881810efa090c224836306ca05ec3b6418180921da43b880910efe067414a808100220a8c15283b90e72085c0b9876d030205641f0804c8eeb0a9c1dc80df0ea11dae04180810096012400887af0eee1bb43b382c704ea0a543ba82a1054e1de41dc877b055e090c0ce835f08920d8c1b2876b02f608440ba47af81ae0c2c1cd8280821f043c034476582c61d92084c07f02621d44084886d06151eb6185839b00fe04c43a8849e8f4f0cac07b47a385160daa25ec3c70979146e11c83b881ef01fc00780f10a3603da3cec4d109ba0514294478b832e1c923c2c34b06ad1e060c7884c8397020c24d82c68167072c10c80b28ec30cbc3a9c3b90ea301fc10c8130850301fc098821901060b1c14083b88e9b012c02480470fba1e740eb87c28e970a9c1dc4749843a1fa23a1c81510711cf63af883887d30e9c1f482f88e67012402381dd845e07722cbc0a31095158610882068a4b0ebc1df444984d60dcc23684488a37084c3f443cd86be0d941e644ad884e12b41d845158a2a146c29d80a30b2d146e04f80a50ac114562a4857d0142183a284c1b101c62062231c46301fd13fe10683b8838f095c175845508b211ec213835b06fe071a27ec25709eb0d341ab437986f20dec40944ef875e08bc1e044e785b60c7c12f830289ab09541ab44cf823a213a266c25710810b8e1be82e306b50a661a58357053212ee226847c892f087c033819084cb1f6c39982750fbd07361a68359031f211423f407b829a063a00bc865002b005427784f4802b005402f805900ba135403d839b09da146c00b84ff10ba14dc0b4827d0e9a018c266817f8432127a00bc4ed0a3613540038017065e14b44368219042a1334270815101c605143a1407b802a01ea089c221077d01ee26a807b00be017400b836f0a6e05a40ad84fb0a1201f400c800700ba14c4137852d04c6095c3e987d106be1eda05cc473085d01e610a81cc802b0f1c273807902fe133c1e380150226131427684ba802b01e40bf84cf078e044c02f8015000e017402d8265098a140c42e852502d2125c0718515064a0e241dc82150172136405281e50ed509960bf84cf078e044c0bf8079098a099419584bb8a2a038c24b885d0a49125e03d805d002e016c0b487a70f02075c0ad87a284cb13140bf807900f6016402e801709fa018c132885d0a4a05a439e81d702b61d22132c4c509fa018c28180590032001c290826504b21d4a089c745025e140c27381b1074a017c02e84bb03ce044c199832d09fa145416684970a4a05a413e87cc892f017c02e83710a420d2412c84970e8f115c17241138432016400a800700b6044c05b839d07711d1610c82fb8736127a0bfc2fb02fe2194267451188f6108a20bc1ad013e07120fac1ad038905fe17d84ef05f601e442b81ef047a05fc02c805d03ea105c0af8511030a1cf40ec87488a231e2c0ec87b4882f016402e87c5030a1d2a0fac1ef047a05fc02e81f502be1442158c2b1082d07d60be8007002e05420bfc17d00b2001c00b874503ea05fc0a887468e8b05f400380170e8a05443a1417f830605fc3a8474580b2016c0c1817f0e891d1e3a381810f651cde1a683588a231ebc3c281d90f590c4613e831089db017c02d832786521d820edc3ab03b50bee0f084f509da1cdc43484cd01c6146c17d83290a12219c0d880a5038a109422b884b064e144217dc4f50e6e21a426680e30a3613b40d881e100be016c42c8323064a)) (q (ReplayFast.packedGroup 6 0xaa001c00309ca07b4399402b86720c0a001c45b0a46149c024804503c207940f384d7097208540b281410a3a13dc1a5835908fa115c001850b0096011c18280d70a02073c12b8397072200ac18183390a25000e0018522817f06bc1e54003817e149c1d18049008a117c399816509ca050427b851d000609a41a5835903ae21241b040bf88b6149c024804703c202fc25c81e703b902fe05f852304d213da05fc1e10a4e119c0f284d7042a01fc0258047001e001406b812f0eba02fc0e884c301de05343c1806901f61d02233c04703c201240eec1dd09c9117e0f980b480d701ac0c9431986320daa22dc00309ed0fe619683f881d30cb407440bf841e02fa224c14d0325111605288388887086c1dc40fd81fa203c41c443b85060c7a1ffc2cd01420b9c1ff80fc887308fc21bc2330462022a115c05900be0ab20c3c169030d06d6094820681d303a4115412182d207da062c13502f102fe0da81ce812f048404b80c48127024c05f442b885616e221ac24d05190a3e147832481cf039c190442b8c0205a43144421836e06e4010441985b60cb418f42df835e06b4315422b85be0c82114c2290455102e13f84d4880f094427a43f981d60c921fbc5f3028a189a1f7c00309f10f961a68145035a0f9213ac2cd04e908de11b83be85330a642fc81e70a910f660d683d887db0f1c31441a7828a069c42842bf857e0fae0978308831f063c1ac425b84b60bca113c2271065052e0a5814f00410f9e0f9823e86830d041de42bf875a0afa1e8c2cf07a10f661d582cf07b1071e05181c687cb0f2c23a873687c706b40f180a303890f860d683ab08c90f76221847c87b3205c3f14367869a0d9a1ebc14503990f3620f83f6870306b40f187a084f311f42218278855f0b3c19b82af10750dd60d682cd1025021e04382c686e702241b2c4a9068a0f0a154c2a90fc507fe05181fe85cb08b4172428f85820a3a1afc33507790bde1d682b485e312941d841bb83760812177c3c709b906f602d805d041106ee0dd81bd00410b961038391057d034606882b485c708841e0415582aa0ab215fc22d077d0ad611683c0856707940f4854e855f119c22f880a8553117c233418f86f6063a153c0c5060505d61058207034205d214cc1e503d21542144c39b065e13fa13bc42108e6072413b835a8503095434a4101835a027c0f18811020109fe3f383b084ef094404e82f284eb0b3c2ea426b89460ec2132c25709fa1d1c23e4261845a0f0a124c03904c5090e00d817484830ae4148419d833a11f211ec1ad07520f2a112c1ad0385040e030810283ff1e7c2cb41d9884a100c08141cb838a067421241c1871e0c82019c03300d5069e28881c8833f11f423f842708ae07241c082e8833b115c1754197878e1832068c39101a1062e12482bf051d05f61ff884a82ab0ae4149413b85d60b940e082e2826f129420f8451038a0e041734133870a0ee208bc38b0ac104563e08111827620d2087c46509120da2086c0a3014a14e2083c43503f503de09b819f02f5037e00183c709f1036e12a8298811b0854423404d811a0132068c20d100500c601881108187036c0b240c180a601543e040bd857a0b1a059c1450311029e117852480eb181433e80a50b1d01ce35882590d4501b616a832080cb0d4c144836a8087037c098403b87360c2a016c32f05e500961c483850605000e0598003004a0c24185809d00fe0b4c1798331026100ae16682e4804b000c0688024800707cc00180c9008a030c023802b0e2e1bd413a80250f2500ae059800301960114371800301920a02012c08308920b1a001c003004a00ac1fa846d01860114024871d00961e2c13282b506be0dd2015c083058e011400180490e3a011c38b80b3012602f439486e3005a1c4c01582a3101100b615588088057030c02280030e5e0abc02b829501660094395802d0482011c38b809300921c74371803b00c2010c15683b70f1604cc392871b011e04541f240258166011402380030e2e024c024871d0dc6030c03687130056098414a82a1054e1cbc157824300860fbc05e80250e52045438d81070771010e02480450e3a020401d801107ce0f7408b826b0e420d8c0ba817d00ca023c39240258006011405980490e3a011c38b86e304c2030c1508093017a02fc39482f505ee1cc43fc830705aa12d408381ca8007000c048808d018609d43ea810d0e9d000e0598025007a043c1eb83dd07aa111405980250186020c0408049008e004408680030f0e1cfc163829505421e6403287970f220ad41af819906e60d940be836302ea1e32001c0d107ae0fac1ea83ed0166009406180830092011c04982c705420a9c1dc80a7017e03040398075022a000c3d581070831000e14a83d50876102c1eb80490076090c13f804300060c340aa80f70f49029e0598093004a0124022800500220bd418382e1014e06fc10b815982a20592087c0c304ea01243dd83db079e0f5422284070102012c022801104ca1f5415a835f0332069c0ac837302fa214c3e440c38166012c02480470186043c3de879501961f7c3eb8199012210aa086c0d100db001408683b9055201b2087c10f01a2062a087c0b3013a01fc06f87fb02620c24198810e8317020c03f80df02620b1c199875282671e9c1dc40c380960114059872d0316) (q (ReplayFast.packedGroup 6 0x52c33c83c70ced052e0a581dc85db06c41d284648297052c0a64259878e1a120a5c14b04b20a7633f83c70cf509660538259059a0a7434a8635069606c41d484b0853b029c166829d078e1a2a14ec25906960e8425883c7036218c2018c1ef0061093e1c683be83bb037c32b41b9800610e20bbc38f06360ef20a6c685078e1a1a0a5c69101f70f1c34440df878e195205bc1770516080c1b7407d80061262024c07d0cfd011625e836a80730d4c05b402b840603ca002c81d0095000e00183c70a521eb406f81e10e6613a4024804502ca11b40a084f10a5e06c41d4834b109a11d41e580050056145c16683050a090016002850d05961414058803881bf07741f7408d813a0cea040c329107d019e10f8067032501c623a847f0812105421380fa8073004c1828003000a037a009c1f3073608543df808d09ee00e4038814d072e06ac1c8839503720504009814b0102000c1a283c70a52134411f836d044214cc39b8169073211d20d9c33d00d9053e0318255053d004e0f9808d00260e4410a8071029e10e416083bc829f02341cb8391072a053c176824f05fe0ef20a7c39b105101c610a80b103e206cc02c4039811a0e5c05884f703e21efc14e803905e60ddc0168305065205340a78071097219c432b865b0b16198c33385cb04aa0cdc03187f90ead00e60f880b1029a00e225cc3c7053900e614e803903e21efc1e38670807302c427b803904a20a740f887bf042a06cc00b808d028206e41cb858f078e172c278802104b604bc32d858b05b3018c25c429d83e21efc10a80b10366005c046839109ee05040dc8395072e163c00182d904a200e4010825b0cb219a41ae847d089a165c2e4812f047e161c21b8063077a020c19e829d0cda09f43324597816207c40a642d983e21efc00180b109ee02341cb8215036618ac33780170caa053c16c83290cca0c1433082cf0372008412d8659074a06ac33485390cd5163e0db808c8ac706c40d785f68a9f10dc2544235846a0efa21ac6cb02d219a2133c33f014a099a18dc31b058210d2102c21104090b6616c82f2891f123c1d84479873611e22a4c22d041a08120e8c0bd0779053610d814d03a114f60a287808a7313541a5882c89ab0d2c26a4527859e0cdc1f444ad8ebe208a251c4ad1071011e023830288871cf441142dd889e088416e43018602128c050809f0c210c062b1853d014a152a143c2570885099e3af81c881df139c18084af04cd02be0778324815702ac0578020824f0a1c0934373810a0dca12dc32f04b5119e0f6846686830eb41a0437384620dca172c20d05c91496122824b05e514461a5851087bb0f743f043ed87da1882291c33d077909e626a825504f1144628888048a3b038419241db8362076a288c86308a90cfe05282ea86770d64288851285f70cfc27240e781160cf427240cf8676039a018c14d043607440c9803105f502ee05d80ce8a2706bc0e4450b89ea05920f5c22f03d512de1e385cc879b06c4206413b828a11dc20f84b706b1049612b813a81eb0cd41a340c78602031a077c0ef01ea049418f407983e201e2146c2b905190be610b8418819f027c0f180cf079a07d2154c337059e0aa417c450185160dba27cc2ab0771097612e802c89ef085441e41eb842a07ac11f40fb835e05142468169016603ec0e44443814a1cf417542fb873a110a109c21305f512f616084bc89eb068c0ad44e5877a0e341b544e3827a05ea013c091004d137609283c0849b0db412641df81160af41de40e7865a039a01ac03503bd117e2fb85c3028a191a1e9c3d303910b9e16680a105cd083e10c807b83da117a02cc20f00b2017403d801488c3018c14f423d859e08f202dc05d00b6083410442dd881220da107c05d00b6083c4214127803a0b7425a8127063d0f7e19c8460809b0f7c02644d783c2117a264c39b060d130e1e385f6897b0c743fb44b9853e12ec1ae44b786fe070a258c82d06ad0dc633d80a50b1905561a5823c80fb02942c8405f87660e1c1cd805d000e006402c805f00fa21641b8826302aa0b1a0efc39b03bd128e2cc80a30afd127e2b780a30c4d12360d7811b82d207ea068c11f02360342236c22d041a08fa149c39b043e127a126c24d06360a4a233c21708bf08bc11f445b844207da210c00b091906d609281b488330e6c19483b886230b3c188437786620bca1a2c13d02e50c8609e8788860706c40fc4127824a03ba063c127018d0bbe10b823e809f013c0b2418f842e0f9a0bbc28b096905661bb818e827f108401080a9039d02de160828c81070ae41b5407f86721062023c81f0625010608d80ee8023075c020400f82ee05cc09f836a800b003c041807f03c20bbc05b8047073600143ff83bd06520d12002c049008a0014008815880db0ca403640b783c214340f2873309c5011e177830900060f1c0f087330a0a011c274884b035a116421380b703910bbe177800281d70e441c780eb104a084c258400f80060f1c007404b81c620ea023c0a5025e1322007c3ad060e0fbc1d681e1071a0e140018083010201fc0258049008e00441d7850d09f214bc2748269001e1d341a283290ffe13fc26884f102e60db429981690f72075c3c7400f870a0e3c19a83370a2e0ca4190807f001e13fc1dc821901dd07761e3800280570eb4025804705b6) (ReplayFast.packedGroup 6 0xdf41744253869a12c2126c1410399090616a828f00d9070e0e1837b076108a61e3861c844f1494138404f831a064c250804e842b0b2401641ef845a07ba109c2c10499081e0f18416824f0cac09341bd85ae096a09fc1bd027d06ee129834f06ad046e0d8811a83570e8c1d2863e834b0e941d0864c81db03b40a48323072e06d20a4c0ed064901ae005814900d503f610b80b481d3027c07e4095812a0b6c07482a683130f1c2c0410f8362043a05ac0b5031905b605281ca82230f1c32340fb888a029440a40cf86720ca427340b580660642058c2c5011502ae1068226812b0b6c0674087803e05ca007c00f06dd01d616a8329015e02541924065859602941e9405b8222124a024c3bf008f08c4119814a808702c41df402b809200ac023820d045a0a2433c80430b9e084c2c8806305ca038402d8607014e18d408083e70ab5016e0558046808b12a41df83c307220e34022820680870124021804780561a4402486570d1e02d42e780750b22021c1db82150c0e016c07d80470d2e00c61a68030808f164432b84fb014e026431a868701c606dc3418337059e0194110804681f7195c0d785910b9e19e403180fb0d2e05b434382d50d2a0d2c13b8411089602cc0b3836f04f60a6a0b6c0a70c6a195c186816c810f00ac03a8591016a173c34786570d22012423c8679010e181c02d80fb0d2e029c0d2863481f706bc031834d02d2062407d840f03f6121407080e306d21a1c13d8326834b11e432b84190d0e05b601c86950d060d2c1d48337059e1422043c02b016a173c03a85910cf2018c34786570d22012400981eb0ab6021c31a868701c60abc07f8683080200e4245886b0d2d03ee1a6842f086211cc209848b06b602cc14b8368816b00ac347804905f20a4c2338635016a037e25487f9078502d632b86870b22038c1108303086611a427d8687107606dc34140658d2a0d2c1d582cf0a120cd41e1402b80560124144806501f602d41098439078e173433b868b0c06018c1a5814506b211fc236841503c206243c081670356152205ac0ab00550196024802b008708b417780d10526010a015c0a7005500c60388358805700ac07d8031016a019406f410784f6147205ac02b0092004c12c808787be0c22018c04905f20962015c0a701be03ec018802b00cb06941e381b10c06079403240758e8a0122032c5cd0d1614f4301402b8062037c07d8049042e0a4c23c843901c606940d8807500ca00ac0f281ba80570c3412083c7042e0c34345868d0cee180c3c0827d02820f9c0f98447025a00ac3d5407581be038c024821708f203ec043806507ce08c405e816d09c9019611481b1078e155c345860302021e0403080648063005c1868049042a004c01884b7034a02d402480fb01be004c03a829d01c606c41d282cf020d02d623c8039016a097201cc39b075a0b4c25483bd064200e214ec1b704bb0f1c3404075809201d421c422f828a07943c0422983ce07942a2410784520d340b481068453156434981e706960422087c169021d08760d687808437118c18b4107820e0e0a0bbc3ad06720f0203ac39b066201d2058c1770071004e058801283e30b3c0aa409b82d21f92010c09b04ba00820f7c22f002a03ba02dc607028a173a024c049045a016c0efc307036f0d040db40eb81d60efa0eec365039f0af41e141bb878e180a055c1ef08d9000e00180aa836f000c2a7416d80060fc20a5c00303bd04fe00181ba81df000c21b40e7800608a2056c003099d02a6001884e8143000c3cd408b8006022a010c003004101e619c80788133000c42e828b0a0201f417d816d01cd01f614585010f46003c1c683ee809301241ef830680f7000c10c832d10ba0ee41c28523086e0efa03cc3ad01dd01d610e83b880cf0264191406582820602024c29d029a01ec0a5806703ba0194024814b00ce077403d806500ea10e41e385cd0252180a032c2cd03d6028434885cf0b2218d407183ff0362156c0328697069a05a40fd842f08661194234839f06be0c4a032c00303e207ac00a821500ca06dc03c81cf015a02a409f807d026a0db2050c1eb01f610e407182cd034a06c41d283c70b9a0284346834d02d20bb421781fa8143038c16681b70142208c2278409079607ec1a482fe81430274050882703e2155a0dbc391072a06dc1df878906d906961e3863080931a442e78607009205141bb40758c0a01d422181e5014e18ca03dc14d0296086403381dd034a086c303812f0ab60e0403d8634843708640d280fb078e17343018145035e086c345863109ae1e0210dc3a503ca123a094c145014a208c22a845908f6109c0e4837f06b1019e14e814b00ce07740a6821b0b22038c0948607014a208c221844f03c210241778221106d04a609483ff0ab5086e10b821b0872038c1e38603014a110c0f082dc80ef000c43280770ffe0b141518437049e0daa094c1f1025110e61e3858c873307a40f2854c8253000c43282ef058a10da03bc00310ba0e141c383bf077a0db4041812900ed019e3f7838500ce125c09a839902f705ec1f7c1a1077d0e66001821f0fde217c24b8387070a0efc041816d10620ef210dc21b073a13e42244377895a144a1b8c0a303c6110a17fc16706d90b76301837110460b7411f41778342003c0bb832080730dbc01c836c8297)))) (q (q (ReplayFast.packedGroup 6 0xe6c063832f0ffe071404cc3c70c9617dc315858108be00c42e14005800a02641e386430c9618ec16682650055001604c80c7000a0f1c32185f70b0204a431d4005802e01dc2e185bb0b7a16cc2b885c1014a208c0db844f000a16fa04cc0c701320f1c2fb85810c76029414b802a816f018c1e382b30bed025610b815880df02643d18393071a02dc1df406380b2018a033c4090235018e063806707360cbc3ff8067018e0a240378063045202541d282d2812b018c0378229002a031c0338095078e06340db817b04d5063616a83b10946129404e8477080e00b204ac3c70b9101be03380c705120c4c00a806300ce0d3406384c3012a0f1c2fe818d0033185c00c842f05da0b3c037418d812a0f1c19782d505e20626216848705b6042608387e4812b0f1c18885b480cf018c0338095031a04241e3863b01a206b41264109831204dc08440d1888e03440c0409580c6063404a82af035a0f1c1eb85d8812b04dc04a4189826e06220c6c19709860e941e383b1094a1334301406780c6087410b81f103860e940d6822f078e07340a081370a0619740c68167036e1a9403383b10abe12940c7842d08b508be08483c70b2904260d683a5069a0f1c08484c5036e166a0e1c1f1038606220f8c063069a130c1d283c709b207c210ec063043a025411483c7026e1762114c3d7078e0b7a04ac189035a0f5c04a421d80c600541a684c3074a0f1c0f8c60d0bfa158c084806f836e184a031c0c700c601bc09dc39b065e1ffa037c063027601bc1e386ab026e169a0acc49b070e1e8a09dc06307da01be03b80c680c7018c03781f1053604ec0ac82f083e3031c14482b9071e0e341cf836b04b60a84016809d078e128c2e4417b8bd6170c2f081f10bc905660a2815880df031c031828907da026415c838d073e0db40b383b1094a10b41e380198af617dc2fe80190c2d018e031806f008a0a6c0a283c7043901be02283ec80c7018c037817b078e04dc355417b802a070c1d281c5045206dc09b83b10b8e05ec2524229874a096a0e2c099018d070e09b82ae80df005426183a5036e0f1c30685fd0c260c0c30f406380de06241d283c70ae6018c2c340c780b2031a00ec01d01e1031e0e180c7007205040e281ad03ca1e0415641c5818e0a720e1c0c7078e1822063c0c7038607140f281e1045e0bbc110846d00720504015825506ba11d420483c705be08a4315422f83ca00ac1e3822f0b8507160e281e105de08842368039028200ac12a835d08ea0f1c20485fd0ac608a60fb80fd82ce03f20e2c039028200ac12a835d08fa11341e384610b69070e0e28039028200ac12a835d08fe11ec21384ab0385071601c83c70c3e0f1c2fb83a5028209fc42640c780de031c01c814100de06240d68781078e1692063c1e5031101be1e3857a80cf027c1d184a280c705142474039814e08a412081c5078e01640d281f308da168c30e869d0bd21b24323866905be07941d88137094a1aa4216848700721b2c21a835106d207dc13e82210d7e04b403340398d3a168c2f480630d9200ac063803900de1d5413486b68453029c0e281a500b20a6411483b1094a107c1e38246848307cc120422f84aa0c8a0e2c3c7062e08bc23382c1088e0604250802f01a2059416f802b03c207cc1d884a508ee107c0e2832109aa157404f85928643169404f8568862f08bc23382c100b2182430f834b08ce111c0c084a1005e059401581e1081508be1e38321062e07cc236822f0ba21a7c32c8145014e06bc3c081e50c6d08be01580a704aa0b0416f822f064617ac2e184d503ca09fa191c14505b108be2c085a5045e15ca190c0590c1215ec30f80590b6a00ac12a84d5063311f42268460862f0f1c18b80a705820acc1d884a5083e04ec2b9853f040e170a18bc3c7014e016430f83a10c12151c2fb81e70762129423b84d50055091e2b385a3040e191a120c217030201ac017824684270ca412041bd8726084a010c1bd004100e61ef8038819f0eb406742b990ba0122033c1f307ce10fc10680bd058e0ae40334313874a130a0e0c1c107790346116816b01a2073c050431182d217f210ec64b043a1b3a181c1b106960426165810880070204001830885f70b2c05f42e986d60c6c1e242dd867213ba12fc25f085d0b6e2da811b0bf904de0528379026e0ec216bc33905ed0b4e1e385c285830e841d28648808b08341168044855709443f0404d81de0f0a011c04d004509d635c86c10dae0c44350426f8d421b0413e86d6812b0f1c2b9407f875a01fc19c809482f7176c2eb85dd04ea09ba09ec13d02f506860d080b505560642157c3c70c750ab61e3869e854f0efc1e1838d06310a8e1518641074e1942151c3a907561aea131c85d0161062e15186d6812b062c04a422b89ea0efa091c0f30246137200cc1b11035001e003801904c608aa127c24f06d9010e02183bc84df0d2c1e6425f894e0ec20f5c08902b5031e12f826f03d5025e04b80c700d90a8e33881690be109be1a9836a83d709bc12f8089001d01660f58058852f18ec323819d0c95016602c81b7052d047608e8130853b0f1c31b429b878e17b214bc30700260c22147c32f055900de01b8262835302440d44085810a04c2123c50b047d067612b819d09f9090616a8241048e0c9212ec2570a21096e09d82f084b3) (ReplayFast.packedGroup 6 0x45403985a30d6e079407d406581de0efa02bc12f00820ce41844041808201ec2778005008203ac02c83c7022e191c03783c303ca00e41de822102820e3417f8056808313bc002805900820f1c08b85210c8e0be40f2807300ca04dc2d14065842e0cb409980470781010627780eb008201e4070800500b20f1c03286470bd21b2c08a81e5074a097c2464079865a0702020c0eb00b201e401c81510082033203cc3c3077a0e3c03c81ee819b0164277800500da0f1c03285a3019a191a075c2d70612037e0f9846c819b079409440c1878e0194086807280ff0b7403f40a3874e0bea01fc119007d000e276800280130eb410682f705ca08b416b82bf046e0d0c07882430011004e009819a807f004c01f405b80260f2202bc11700b6045202ac84d00aa095434c405590a221343614053809e071a00ec12d03b9002607980f100120072028c309098206da009c0a70026001400983c70a3d004e029805700a2015428c80a3097e004c28387d908d6101402c84df100204bc265401380aa028c25f851900a6015c028801309be1d1426580ff04360fec167881d0812143c18a80c1075a0cd415a84f28147015428c805909be028c283805909be01443a284cb037e029c27540a38146114a02ac05300a2016426f80cd09e6030421884330826100c06f84cb1002141c02a839b06521ffc269405580a20154059852a81bf016426f80cd09e60304218848b0a5612cc03d8534819b0164106822d05ae143c06680eb0995033626f805300a2106428380a502fa2002065c46d014e032400b810481530324185404f809e078c0f38108809f06340f4802f019206340f480df014e193c1a580f90196086402780cd014609e431e84790c71013e0f08219014e193c1a580a9009e050415f833b0c5d03e6064818d03d2078407c809f0152047417740a9814e193c0f080a9067611b4317418d819203f4084413f87361ffc43081b6812f0c1404b80ce803b04fc00e820882eb0f1c08b416f8dda0ee20b5c0730c8e0dd435f401f84e209cc00f81ea8293155409dc3c7022901f642e81b680bb017403e40838656020a03cc32b00f104c61c782e8825304dc03941178c460196032861c8227044c09041158cde0194334410b8a8616e405185de815302a42e240ed8a960f1c2a340e7853e12ec26a405d80ba0cac27f838b0a9102a60c6864e80bb0834073828b065603b4130805d01520ee41c58175036a05bc05840ed863a0982073c32b01ce0ee410081fd096a0e3c1df40e7871212d4101832b07f205241da83e7026102a6054832b04220ee442f80ed01ce05ac05840e78716084442f8205058a039a054c26104220cac18e8283077208441c581b50ac202a4105410980b203242708105836e0c2207ec0a7000a0a6206fc1970c0d032e06581e303ce01642bf40cb814e16140f480590af102562ce82690b2101ce35680650d51008e0c2802280cb029c00240338196008a017c02f0ce608b4032802f0ce60bbc0b18181006616bc0828117021500ce032805905de029c0198163030201842b78627037e1942019c18f00c900be01780fd0a62018c06f402f80ca085c01784190d6100be0e286d500ca03f404a86a305c2029c32881b100f60f7c094807300661aec0a084a103021d0c01781e102c903f60e286d901fa1ac436a869504ae029c32884fd08fa11fc22b842707c615bc097833f0b5d03f636c86d50212019417c86c50d4609f4053865103621d142d780e3022a03f40fd411580ca10c424580fd0fc9042609d80658be6069c2d78065033e1a8c144867300b2189c36a810900621b62084c065033e1a8c1448673034e16bc053865100b21b54368862702121b1407183f7036214c40db82b90d760a8c1c6836d066e0b3c0b383d11042075408a4109865e042403786d8833f07140cf86d4837f027c0ec8206833f06fc1fb82810be6069c16c85ae80cb071435881a70b5e029c32881bf035a067c35d806507ee1b520cfc531036d01ce14a86b1025201cc0e4819f084a0d6c22b8258834f1b5405386510e8a1ac42f981cd0db2016431381ad003201cc0d3812f093d07363a286b100b2189c053865100f61b141c0812f0add006600c8333100d04262f981690c4e06b416a834d07ee09dc21784890212046a050c0a10301071602c862683871454002830082f702940bd40c7818e16e20cbc0a70732029c31a81e30ab500ce10b8191088e0dbc1528032831b051402c85fa82a3006c0048150831316b433886c104de062c07187a882ff0b0c136827104960c7a0bdc19f06b905662d880a50d6504a635880a50b5d031e2ef80a50aed02de12a83dd09a900c60a28030811b0504046406980d20a3a04cc3af046a010a041c2d500f30cf421d404d82c60bba002c04d073605fc0024063846608c4077814b071a020a026c005003304bc185400580b2018c04c80c7016e0cbc1cd8063000a07941d280170ffe04a41f6834d078e16d42fe81690056006430f85fd07360cbc3ff85b502d20d3416a80790312184c22e848304d20d840eb82fd058a0cd40264129818e005c15c806f075a056418440b780c600140f28017036e0f1c015860d0c26097430f4005800a018c04cc1e108d9001605b80c7000a0e6c19787ff002a04a404c815985720e341b58373050a04b40454129800a)) (q (ReplayFast.packedGroup 6 0x194c0d680bb00a2063c1108231045a08cc0458675006e07e4219846900960be4003403781c2038c0d98006806b001401b812f006a0a4c3594035800a006401a805907da0afc33a81af00a21e840ff800700fe1af201bc12f006e12a41844037800a0afc33a803500b20fb42fa85370002051441a841d0852014405386530442076c0db86bc806b0014006809e8013084c0404001800200bc015807d0d7200241c6836b04f6005c03786cd0552001a004c52d009100060008025031619c401f85f100b21894053864f005e00d423780090d9a00a607a83c2801308ec00880430012016401581e10c4a009433881af0dae00fc35c852d087e00dc02340098b5a0004012818b0ce200fc35c85f100b218940178029014e193c0158269006a107441a844503ea1abc04e8009044e05043eb87cb030a03dc3aa841b02c900d635c83a70dae0d442048485014608f405f811b06d21abc00382c901c209ec00483248053016431281f303da014405d864e80030004012c22d006a018a000c00100ee005a000c0010dad002635c8329000e1b3419b80088003029c327802900b2189433881af007e1ae41b1802b006e0094223816700020b24017835107c20fa4217833505c607da01bc073065200bc00386cd06a2149a012c2170a5a009404481630371009601282f9060d0096296843d004a16b410b819100c2029c327867100b2189400380e3020215b4096814a804b04ac0a540098d9a0c3402c8625004a00ec01b8009015609bc01786b90c9e01e41ec402580b218942968671035e009400c85ad01c600bc03c8045036e1ae2022c2cf008a2032012c02f00b2189433881af061a01e401286b904ea0b3c022c3a7102d009603c830d04de01643128671035e0dcc1d683410522029c32783a9093a0b2416680250d5e04fc02181230311010e1f5803f8a5a06da01ec219002100ee116804d01a100de1168035851201cc1df4001800204f2019c001008500a600087fe804b0004271402380020d12009c0010271004600083b8801b01640274007800a004c01580070022087c0a086c103260184006869b04aa039c01740138d8200ac00880590c36001c14986a700a6027a008c0010026191400880590c361b042f38145001a02ac3338835084602640a6847b00a9004e0a6801100b2186c36085e7028a0894211847b001a1a6c26a802e80230164003804f013d003600087eb000f029c003800d000a168432286c10d4e06b405280110bce053412b833f04ce11640a0840502060602008c0a5028a0724211842508f6115c0a68257024a05b2007c2570055003600280070d82003410b814d027e11e435a807b005d003632285a10bce05140a6800d0d8e0d34007869b04aa0c641ad400f851200c4333400d829a0dcc2f38145035a01140078667005e09ec3f8834b0752036c19d882f0d36027410a400780b2001430d40018002037401d4001800e02f4000400780020af41cd83b3000e0e14032400181d60004069803a800303241da839d09920bd401282bb00460004014800d009e033402f823f025a02b406b808b032a068c0d486f30dfa1bac37f811901260fcc008400d8992009406480010052008c1cd86f50e0204643858199056e02a4380809100250006264802501920ecc1da839b00021bd43808707006a091400682490dce00dc14a86f902de0614019400181921324012802305ea00f43818091073a013c37b81190e1e066415b803f0002004a01ec4c90fe60092011c2bb07360e743828709009e0b1c14a803d0e1a00d412282490dd2008c37d403d873a013c3828091005200f41ed83cf09221c42064c4c901aa1b9401282bb05ea1b7408c839b0616017c06480eb01ae1b6c04983f510561b8c1da823f025a02b404586e10346004436f40d587360c2c06a86e301a60332075c39b0ff503361ce80c1809e03f402840b1816200ac12b805907da00140ac82eb08aa11ec3c2802e81630014359409f825e014203dc0b70d3501e61a583510dad01ce1d6830680c708b4031820d07cd018e00b830b0612015e09f80088083047c1e14017802e073c163401790ba018a002c057002e010402c82bf00f204bc00283c7022e1afc323811500e60dc42b340798e8a005a02bc20f002d00e60968308802f015c05381f308da04ec02c804103e611b400281a5002e05d41b981110082007411981e5091e0504058803880af010402c80fd00f207b40b18005007206941d884a5085a114403d85f90c3215f407682e70c1e0e6c02b832f0ffe146c2ff85b70362038c0fd811b02ce093c1f6407b80b203f400281a50762129420f803900f6030404f8552818300e4002805901fa010414480c1078e05aa04fc62d040e162203dc487085a107c00281a500b203f402081af1072070c1cd832f0ffe146c03d809f0b0615d42d4859f019a16ac0b4811b06a20f341878368819b01f4184407b8aa214ec2b2854101c6046c0fd856b02ce093a03cc0cb014e0164076846d029206bc07e8041000a069429d856501c60ec424784a3094a050428a83fd085a00e41cd81fb065e1ffc2a0818301fd015e144846d02c600e2020c04100ae0ce40538005035603ac02c83c7022e045432386b703ca0ec425184ab013a00ac220808105561b2202bc05700820ce40758059014e00141e381170c8e) (q (ReplayFast.packedGroup 5 0x2c02c8040801f0c2c007802f025e00ac0008073028a213423a8409003a01240088044803b06bc089400f800a016402780570002003c060812f005602640ce400f80ae003c0d78059003a015c097802b050e019200ec057013e072a00bc001028a0d4400b8007003a11cc426401d828a05a40d78411085e12240598187023604841b3809b011e039411182b0802f05140d782d5065209dc21784890236041c04d40138612003617980d90185000e0028002801706bc0d6804a80070134014802b02ba057c0b0802f00020d2c02c84a102a6000c048806100c600ec04983a90362002c1d68079003e09a41b087b10f8e1f2c3918483028e050c006802708ee10341ea81bb05a2016a005c22b00260b2400b4003809a00a4015815f000212840a9802f0196014409780030016007400982c900420514426847502aa012c018803480430b240278047035e09941d4853904a6015c03b8251077a06f4034401d805600bc1a5838f073e0eb4039801d008602dc134807706c2120c23b878504a2035c016401d80560d2c0a2884d08ea12041b08269012a01c403d400382be032c028812f002a0134014802b005e00041a584f50456056c00e838f07220eb40398089058e049c06980d70006008412880e106ae0f7423a804300fe019c03d404d89420db41c683550455010606083d6802f1194217811280130a5413d827d000e01d4004401184ae05ea002c00510ca077a002c0050526085c0088479034202d4035801702ad001614982ef008207cc04282ef03e601343fe80a0800300140004051800a014204fc0050215026600280c6812b001404a402f800a00ba049c0050855024600284da81170014263407f800a190203dc0050cc501e6002861480ef00142e9406f800a182a032c0050aed018e002860080c300142fd405f800a184202bc0050bbd015600285ee80a7001432d404f800a172a025c0050c5d0126002865e808f00142e24045800a162a021c0050bc500ee00285b8806f00142bf4035800a1612014c00500b20fb40008029028a00dc2fa4029800a000402c83ed006a16c405880290cea015c05386bd0ca602ec06f80508053001401a800100b20fb42d881af0052001c071803b007f001402880c101d100ee002801d005e088442680b903f100a6002805907da00d400080b1035e0ca416a802f00f209dc238802901c201b419a83470da500a6002805907da00d400080b1035e1b4c01d8221000a0b541948001005e01e413b8471005100ee002805907da00d400080b105aa0ca40d781f9085e09dc03c802e806f001402c83ed006a16c400080b10da614dc09f84670d7a) (ReplayFast.packedGroup 4 0x538025000600040148005000e0174004838d03a1002602e836d001212540b9400986da01741ef813500120efc153813100e61084009400986da05c400d836b00ba00241dd831b004500261de8073065201b401e8854800f00140008029000e00cc1c6836d06d60dcc043828c800f0004014807d06e600e4131400180b200bc1a8800500120184031803b03620004039805f077a0cd40058007067201e416583e90055002e01783a906a20164166810f0a1209f401b801900dd00060028015036e016400280010012018c03081b106c6024c08b8015005e0d4400180790056149c05b8269000e01bc16a8329010605fc00c800b018a05e400d80af0542004a005c7b9061207cc3e581d301de1f3a004c02b000a0044023800b001e0004001802f0012006403b80b701b609f40218097000d00260278001005e0d441b18065001a01dc05b80db04fa00240218007095e033a006c055000200bc02c8479002e09440068051007e032c05d8007047205dc021400d865e0c140218527000e0b54040808d0019005e000802f06ae11fc213820700a20c141ee80428023002c0078001005e0514008812f0056213423e847f089a109c0e4809d002e012c02283a907ca0b240a78053005a0c1412883dd00f5005e00080310116005c01a40118002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13856 : (runProg 6 (evenMask 217) (s13856,get4 s13856 0) p13856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  intro h64 h80 h84 h96 h100 h108 h118 h119 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u116 := (R (R u120 (R (R (R Z2926 u88 88) u118 118) u119 119) 120) u128 128)
  have u104 := (R (R u120 (R (R (R Z2928 u88 88) u118 118) u119 119) 120) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u40 := (R u104 Z2030 104)
  have u112 := (R u108 (R u104 (R u80 Z2498 80) 104) 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have good : Claims4 f s13856 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1481,Z3455,(R Z5338 u124 124)⟩,⟨(R u71 Z328 71),Z1894,Z3784,(R (R Z5673 u100 100) u112 112)⟩,⟨(R (R Z677 u30 30) u46 46),(R u108 Z2222 108),(R Z4562 u112 112),(R Z6494 u88 88)⟩,⟨Z1079,(R u57 Z2947 57),(R Z4959 u112 112),Z7176⟩⟩,⟨⟨(R u65 Z34 65),Z1553,Z3566,(R Z5399 u112 112)⟩,⟨Z453,(R u104 Z1951 104),Z3854,(R (R Z5741 u114 114) u124 124)⟩,⟨(R u71 Z742 71),(R Z2344 u125 125),(R (R Z4652 u112 112) u114 114),Z6819⟩,⟨(R u71 Z1169 71),(R u57 Z3020 57),(R Z5034 u124 124),(R Z7309 u88 88)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u1 Z1663 1),Z3656,(R Z5479 u124 124)⟩,⟨Z517,(R u71 Z2018 71),(R Z4044 u124 124),(R (R Z5826 u114 114) u124 124)⟩,⟨Z864,(R u127 Z2444 127),(R Z4778 u114 114),Z6910⟩,⟨Z1302,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z5214,Z7599⟩⟩,⟨⟨Z247,(R (R Z1761 u100 100) u114 114),Z3722,(R Z5552 u112 112)⟩,⟨Z599,Z2136,(R Z4308 u124 124),Z5982⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z2637 u52 52),(R Z4862 u114 114),(R Z7057 u88 88)⟩,⟨Z1394,Z3378,(R Z5278 u112 112),Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1497 u125 125),Z3501,(R Z5366 u112 112)⟩,⟨(R u71 Z332 71),Z1903,Z3805,(R (R (R Z5687 u100 100) u112 112) u114 114)⟩,⟨(R u80 Z691 80),(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124),(R Z4584 u124 124),Z6558⟩,⟨(R (R Z1101 u30 30) u54 54),(R u121 Z2952 121),(R Z4973 u114 114),Z7221⟩⟩,⟨⟨(R u1 Z39 1),(R u96 Z1581 96),Z3572,(R Z5413 u124 124)⟩,⟨Z469,(R u104 Z1963 104),Z3861,(R (R Z5768 u112 112) u114 114)⟩,⟨(R u71 Z751 71),(R u126 Z2380 126),(R (R Z4686 u114 114) u124 124),Z6839⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R u57 Z3033 57),(R (R Z5042 u114 114) u115 115),Z7337⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u65 Z1698 65),Z3668,(R (R Z5489 u112 112) u115 115)⟩,⟨Z546,Z2083,(R Z4114 u124 124),(R (R (R Z5838 u112 112) u114 114) u115 115)⟩,⟨(R u84 Z891 84),Z2507,(R Z4793 u114 114),Z6959⟩,⟨(R (R Z1313 u30 30) u58 58),Z3317,(R Z5228 u112 112),Z7644⟩⟩,⟨⟨(R Z294 u72 72),Z1773,Z3739,(R (R Z5566 u112 112) u114 114)⟩,⟨Z632,(R (R Z2161 u46 46) u58 58),(R Z4362 u124 124),Z6090⟩,⟨Z1032,(R (R Z2744 u54 54) u61 61),(R (R Z4884 u112 112) u115 115),Z7099⟩,⟨Z1410,Z3390,(R (R Z5292 u112 112) u114 114),Z1410⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u126 Z1535 126),Z3530,(R Z5380 u124 124)⟩,⟨(R u7 Z340 7),Z1921,Z3823,(R (R (R Z5696 u100 100) u114 114) u124 124)⟩,⟨Z696,(R (R Z2316 u46 46) u61 61),(R Z4616 u124 124),(R Z6706 u119 119)⟩,⟨(R (R Z1126 u88 88) u118 118),(R u121 Z2957 121),(R (R Z5000 u100 100) u124 124),(R Z7238 u88 88)⟩⟩,⟨⟨(R u65 Z66 65),(R u127 (R u96 Z1588 96) 127),Z3594,(R (R Z5447 u100 100) u112 112)⟩,⟨Z482,(R u7 Z1993 7),Z3868,(R (R Z5781 u115 115) u124 124)⟩,⟨(R (R u80 (R Z806 u72 72) 80) u112 112),(R u126 Z2393 126),(R (R Z4704 u115 115) u124 124),Z6845⟩,⟨(R u57 Z1248 57),(R (R (R Z3095 u44 44) u52 52) u58 58),(R Z5052 u124 124),Z7505⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1712,Z3708,(R (R Z5501 u115 115) u124 124)⟩,⟨(R (R Z572 u16 16) u44 44),(R u57 Z2099 57),(R Z4246 u124 124),(R (R (R Z5845 u112 112) u115 115) u124 124)⟩,⟨(R Z915 u114 114),(R u57 Z2518 57),(R Z4807 u114 114),(R Z6983 u88 88)⟩,⟨Z1340,Z3331,(R Z5261 u112 112),Z7660⟩⟩,⟨⟨Z298,(R (R Z1815 u100 100) u115 115),Z3760,(R (R Z5575 u114 114) u124 124)⟩,⟨Z647,(R u108 Z2177 108),(R Z4414 u124 124),Z6142⟩,⟨Z1062,(R (R Z2770 u118 118) u125 125),Z4922,(R Z7120 u88 88)⟩,⟨(R u96 Z1432 96),Z3425,(R (R Z5301 u114 114) u124 124),(R u96 Z1432 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 (R u96 Z1542 96) 126),Z3547,(R Z5391 u114 114)⟩,⟨(R u65 Z431 65),(R (R (R Z1945 u40 40) u46 46) u54 54),Z3835,(R Z5727 u115 115)⟩,⟨(R u7 Z723 7),Z2323,(R Z4643 u124 124),Z6757⟩,⟨(R u7 Z1139 7),(R (R u121 Z2964 121) u125 125),(R Z5019 u124 124),(R Z7256 u119 119)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1633 96),Z3613,(R Z5462 u124 124)⟩,⟨Z491,(R u104 (R u71 Z2007 71) 104),(R Z4022 u112 112),(R (R Z5805 u114 114) u124 124)⟩,⟨(R u65 Z851 65),(R u127 Z2439 127),(R Z4744 u112 112),Z6893⟩,⟨(R u121 Z1271 121),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z5206 u124 124),Z7571⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1729,Z3715,(R Z5535 u112 112)⟩,⟨(R u108 Z587 108),(R u121 Z2119 121),(R Z4288 u112 112),(R (R Z5864 u115 115) u124 124)⟩,⟨(R Z940 u20 20),(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4845 u100 100),Z7043⟩,⟨Z1358,Z3353,(R Z5270 u112 112),Z7735⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z1844 u40 40) u44 44) u52 52),Z3778,(R (R Z5661 u100 100) u124 124)⟩,⟨Z652,(R Z2210 u44 44),(R (R Z4506 u100 100) u124 124),Z6362⟩,⟨Z1074,(R u57 Z2940 57),Z4937,Z7131⟩,⟨(R (R Z1470 u30 30) u61 61),Z3434,(R Z5321 u114 114),(R (R Z1470 u30 30) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1487,Z3456,(R (R Z5356 u100 100) u112 112)⟩,⟨(R u71 Z329 71),Z1899,Z3786,(R (R Z5678 u100 100) u124 124)⟩,⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z2241,(R Z4564 u112 112),(R Z6502 u88 88)⟩,⟨Z1082,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4960 u114 114),Z7181⟩⟩,⟨⟨(R u1 Z36 1),Z1564,Z3568,(R (R Z5401 u112 112) u124 124)⟩,⟨Z456,(R u104 Z1952 104),Z3858,(R (R Z5745 u115 115) u124 124)⟩,⟨(R u71 Z745 71),(R Z2345 u125 125),(R (R Z4654 u112 112) u115 115),Z6822⟩,⟨(R u71 Z1172 71),(R u57 Z3021 57),(R (R Z5036 u112 112) u114 114),Z7320⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u1 Z1672 1),Z3658,(R Z5481 u112 112)⟩,⟨Z519,(R u71 Z2021 71),(R Z4094 u112 112),(R Z5828 u115 115)⟩,⟨Z871,(R u127 Z2446 127),(R Z4782 u124 124),Z6918⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R Z5215 u112 112),Z7615⟩⟩,⟨⟨Z267,(R (R Z1762 u100 100) u114 114),Z3733,(R Z5557 u124 124)⟩,⟨Z609,Z2145,Z4334,Z5990⟩,⟨(R u116 (R u84 Z1011 84) 116),Z2719,(R Z4866 u124 124),Z7060⟩,⟨Z1397,Z3382,(R Z5283 u124 124),Z1397⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1498 u125 125),Z3503,(R Z5371 u124 124)⟩,⟨(R (R u71 Z333 71) u72 72),Z1905,Z3806,(R (R (R Z5688 u100 100) u112 112) u115 115)⟩,⟨(R u80 Z692 80),(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124),(R Z4594 u112 112),(R Z6566 u119 119)⟩,⟨Z1110,(R u121 Z2953 121),(R Z4977 u124 124),(R Z7227 u88 88)⟩⟩,⟨⟨(R u1 Z40 1),(R u96 Z1582 96),Z3589,(R Z5424 u112 112)⟩,⟨Z470,(R u104 Z1965 104),Z3862,(R Z5770 u112 112)⟩,⟨(R u96 (R u80 Z787 80) 96),(R u126 Z2382 126),(R (R Z4687 u114 114) u124 124),Z6840⟩,⟨Z1235,(R u57 Z3034 57),(R Z5043 u114 114),Z7356⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u65 Z1700 65),Z3674,(R Z5490 u112 112)⟩,⟨Z548,(R u57 Z2086 57),(R Z4115 u124 124),(R (R Z5839 u112 112) u114 114)⟩,⟨(R u84 Z892 84),(R u57 Z2509 57),(R Z4797 u124 124),Z6973⟩,⟨Z1326,Z3319,(R Z5233 u124 124),Z7645⟩⟩,⟨⟨(R Z295 u72 72),Z1791,Z3741,(R (R Z5567 u112 112) u115 115)⟩,⟨Z635,(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z4363 u124 124),(R Z6126 u88 88)⟩,⟨Z1051,(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z4890 u114 114),Z7108⟩,⟨(R u96 Z1421 96),Z3413,(R (R Z5293 u112 112) u115 115),(R u96 Z1421 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 Z1536 126),Z3531,(R Z5383 u112 112)⟩,⟨(R u1 Z389 1),Z1923,Z3824,(R (R Z5698 u100 100) u115 115)⟩,⟨Z703,(R (R Z2318 u46 46) u61 61),(R Z4622 u112 112),Z6721⟩,⟨(R (R Z1128 u88 88) u118 118),(R u121 Z2961 121),(R Z5005 u112 112),Z7249⟩⟩,⟨⟨(R u65 Z67 65),(R u127 (R u96 Z1589 96) 127),Z3595,(R (R Z5448 u100 100) u114 114)⟩,⟨Z487,(R u7 Z1995 7),Z3875,(R Z5784 u124 124)⟩,⟨(R u1 Z823 1),(R u126 Z2394 126),(R Z4714 u124 124),(R Z6847 u119 119)⟩,⟨(R u121 Z1265 121),(R u126 Z3205 126),Z5193,(R Z7513 u88 88)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1715,Z3710,(R Z5504 u124 124)⟩,⟨(R u108 (R u80 Z579 80) 108),(R u121 Z2112 121),(R Z4247 u124 124),(R (R Z5848 u112 112) u124 124)⟩,⟨Z917,(R u121 Z2550 121),(R Z4820 u114 114),Z6993⟩,⟨Z1346,Z3337,(R Z5266 u124 124),(R Z7666 u119 119)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z1816 u100 100) u115 115),Z3763,(R (R Z5579 u115 115) u124 124)⟩,⟨Z649,Z2187,(R Z4415 u124 124),(R Z6190 u88 88)⟩,⟨Z1070,(R Z2848 u56 56),(R Z4930 u112 112),(R Z7121 u88 88)⟩,⟨(R u96 (R u84 Z1437 84) 96),Z3427,(R (R Z5305 u115 115) u124 124),(R u96 (R u84 Z1437 84) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z1544 126),Z3550,(R Z5395 u124 124)⟩,⟨Z436,(R (R (R Z1948 u40 40) u46 46) u54 54),Z3837,(R Z5730 u124 124)⟩,⟨(R u80 (R u71 Z733 71) 80),Z2332,(R Z4644 u124 124),Z6769⟩,⟨(R u7 Z1141 7),(R u126 (R u121 Z2997 121) 126),(R Z5022 u112 112),Z7259⟩⟩,⟨⟨Z88,(R u96 (R u80 Z1635 80) 96),Z3620,(R Z5466 u112 112)⟩,⟨Z503,(R u104 (R u71 Z2010 71) 104),(R Z4024 u112 112),(R (R Z5809 u115 115) u124 124)⟩,⟨(R u65 Z853 65),Z2440,(R Z4745 u114 114),Z6894⟩,⟨(R u121 Z1279 121),(R u127 Z3256 127),Z5208,Z7589⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1743,Z3716,(R Z5540 u124 124)⟩,⟨(R u108 Z588 108),(R u121 Z2121 121),(R Z4305 u124 124),Z5958⟩,⟨(R Z969 u115 115),(R (R Z2585 u54 54) u58 58),(R (R Z4847 u100 100) u124 124),Z7045⟩,⟨Z1364,Z3357,(R Z5271 u114 114),(R Z7747 u119 119)⟩⟩,⟨⟨(R u71 Z325 71),Z1871,Z3780,(R (R Z5665 u100 100) u112 112)⟩,⟨Z657,(R Z2212 u44 44),(R (R Z4508 u100 100) u124 124),Z6390⟩,⟨Z1075,(R u57 Z2941 57),(R Z4945 u112 112),(R Z7136 u119 119)⟩,⟨(R (R Z1472 u30 30) u61 61),Z3451,(R Z5325 u124 124),(R (R Z1472 u30 30) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1495 u125 125),Z3458,(R (R Z5357 u100 100) u114 114)⟩,⟨(R u71 Z330 71),Z1900,Z3801,(R (R Z5680 u100 100) u112 112)⟩,⟨(R u80 Z680 80),(R u108 Z2272 108),(R Z4582 u124 124),(R Z6522 u88 88)⟩,⟨Z1088,(R u121 Z2949 121),(R Z4964 u124 124),Z7203⟩⟩,⟨⟨(R u1 Z37 1),(R (R Z1578 u32 32) u63 63),Z3569,(R (R Z5406 u114 114) u124 124)⟩,⟨Z459,(R u104 Z1954 104),Z3859,(R Z5754 u112 112)⟩,⟨(R u71 Z746 71),(R Z2346 u125 125),(R Z4660 u112 112),(R Z6829 u88 88)⟩,⟨(R (R Z1203 u20 20) u32 32),(R u57 Z3022 57),(R (R Z5037 u112 112) u115 115),Z7322⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u65 Z1689 65),Z3661,(R Z5486 u124 124)⟩,⟨Z540,(R u120 (R u104 Z2059 104) 120),(R Z4096 u112 112),(R (R Z5830 u115 115) u124 124)⟩,⟨Z882,(R Z2449 u112 112),(R Z4787 u100 100),(R Z6921 u88 88)⟩,⟨(R (R Z1311 u30 30) u58 58),(R u127 (R (R Z3263 u119 119) u125 125) 127),(R Z5220 u124 124),(R Z7634 u88 88)⟩⟩,⟨⟨Z270,(R Z1763 u114 114),Z3735,(R Z5559 u112 112)⟩,⟨Z615,(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z4342 u112 112),Z6018⟩,⟨(R (R u84 Z1017 84) u88 88),Z2735,(R Z4877 u114 114),Z7088⟩,⟨Z1398,Z3384,(R Z5285 u112 112),Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u126 (R u96 Z1530 96) 126),Z3505,(R Z5375 u112 112)⟩,⟨(R u7 Z335 7),Z1919,Z3818,(R (R Z5689 u100 100) u112 112)⟩,⟨(R u80 Z693 80),Z2295,(R Z4614 u124 124),Z6618⟩,⟨(R (R Z1124 u88 88) u118 118),(R u121 Z2955 121),(R (R Z4995 u100 100) u112 112),Z7228⟩⟩,⟨⟨(R u1 Z44 1),(R u127 (R u96 Z1583 96) 127),Z3591,(R Z5425 u114 114)⟩,⟨Z480,(R Z1975 u118 118),Z3864,(R (R Z5772 u112 112) u124 124)⟩,⟨(R u96 (R u80 Z790 80) 96),(R u126 Z2384 126),(R (R Z4688 u114 114) u124 124),Z6841⟩,⟨(R u57 Z1239 57),(R u127 (R u121 Z3056 121) 127),(R (R Z5045 u114 114) u124 124),Z7489⟩⟩,⟨⟨(R Z162 u20 20),(R u65 Z1703 65),Z3677,(R (R Z5494 u114 114) u115 115)⟩,⟨Z560,(R u57 Z2089 57),(R Z4116 u124 124),(R (R (R Z5841 u112 112) u114 114) u124 124)⟩,⟨(R u84 Z901 84),(R u57 Z2512 57),(R Z4801 u100 100),Z6976⟩,⟨Z1336,Z3322,(R (R Z5251 u100 100) u112 112),Z7646⟩⟩,⟨⟨(R Z296 u72 72),(R Z1813 u100 100),Z3756,(R Z5568 u112 112)⟩,⟨Z641,(R u108 Z2173 108),(R Z4364 u124 124),Z6130⟩,⟨Z1053,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R Z4892 u114 114) u124 124),Z7110⟩,⟨(R u96 (R u84 Z1425 84) 96),Z3422,(R Z5294 u112 112),(R u96 (R u84 Z1425 84) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 (R u96 Z1539 96) 126),Z3534,(R Z5388 u124 124)⟩,⟨(R u65 Z418 65),Z1924,Z3830,(R (R (R Z5700 u100 100) u115 115) u124 124)⟩,⟨(R u7 Z716 7),(R (R Z2319 u46 46) u61 61),(R Z4624 u112 112),Z6738⟩,⟨Z1129,(R u121 Z2962 121),(R Z5014 u112 112),Z7250⟩⟩,⟨⟨(R u65 Z68 65),(R u127 Z1592 127),Z3596,(R (R Z5452 u100 100) u124 124)⟩,⟨Z488,(R u7 Z1996 7),Z3881,(R Z5794 u124 124)⟩,⟨(R u65 Z843 65),Z2401,(R Z4715 u124 124),Z6849⟩,⟨(R u121 Z1268 121),(R u126 Z3206 126),(R Z5201 u112 112),(R Z7567 u88 88)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1724,Z3712,(R (R Z5525 u100 100) u112 112)⟩,⟨(R u108 Z582 108),(R u121 Z2115 121),(R Z4248 u124 124),(R (R (R Z5855 u114 114) u115 115) u124 124)⟩,⟨Z932,(R u121 Z2551 121),(R Z4824 u124 124),Z6994⟩,⟨Z1347,Z3351,Z5268,(R Z7689 u88 88)⟩⟩,⟨⟨(R u7 Z315 7),Z1822,Z3775,(R Z5582 u124 124)⟩,⟨Z650,Z2189,(R Z4416 u124 124),Z6194⟩,⟨Z1072,(R (R Z2850 u56 56) u63 63),(R Z4931 u114 114),Z7129⟩,⟨Z1461,Z3428,(R Z5308 u124 124),Z1461⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z1545 126),Z3563,(R (R Z5397 u112 112) u114 114)⟩,⟨Z440,(R (R Z1949 u46 46) u54 54),Z3840,(R (R Z5732 u112 112) u114 114)⟩,⟨(R u80 (R u71 Z739 71) 80),Z2336,(R (R Z4650 u112 112) u114 114),Z6808⟩,⟨(R u7 Z1148 7),(R u126 (R u121 Z2998 121) 126),(R Z5027 u124 124),Z7275⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u96 (R u80 Z1638 80) 96),Z3642,(R Z5471 u124 124)⟩,⟨Z514,(R u104 (R u71 Z2012 71) 104),(R Z4042 u124 124),(R Z5812 u124 124)⟩,⟨(R u65 Z854 65),(R u127 Z2441 127),(R Z4749 u124 124),Z6905⟩,⟨(R u121 Z1280 121),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),Z5212,Z7590⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1756,Z3718,(R Z5544 u112 112)⟩,⟨(R u108 (R u80 Z590 80) 108),(R u121 Z2126 121),(R Z4306 u124 124),Z5962⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4852 u112 112),Z7046⟩,⟨Z1388,Z3373,(R Z5272 u115 115),Z7751⟩⟩,⟨⟨(R u71 Z326 71),Z1879,Z3782,(R (R Z5666 u100 100) u114 114)⟩,⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z2214 u44 44),(R Z4528 u112 112),(R Z6406 u88 88)⟩,⟨Z1076,(R u57 Z2945 57),(R Z4946 u114 114),Z7146⟩,⟨Z1475,Z3452,(R Z5333 u112 112),Z1475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z1496 u125 125),Z3498,(R (R Z5361 u100 100) u124 124)⟩,⟨(R u71 Z331 71),Z1902,Z3803,(R (R Z5685 u100 100) u124 124)⟩,⟨(R u80 Z681 80),(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124),(R Z4583 u124 124),Z6538⟩,⟨(R (R Z1098 u30 30) u54 54),(R u121 Z2951 121),(R Z4972 u112 112),Z7217⟩⟩,⟨⟨(R u1 Z38 1),(R u96 Z1580 96),Z3570,(R (R Z5410 u115 115) u124 124)⟩,⟨Z464,(R u104 Z1961 104),Z3860,(R Z5766 u124 124)⟩,⟨(R u71 Z749 71),(R Z2347 u125 125),(R (R Z4666 u112 112) u124 124),(R Z6832 u88 88)⟩,⟨(R (R Z1205 u20 20) u56 56),(R u57 Z3032 57),(R Z5038 u112 112),Z7333⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u65 Z1692 65),Z3663,(R (R Z5488 u112 112) u114 114)⟩,⟨Z544,(R (R u104 (R (R Z2078 u72 72) u100 100) 104) u112 112),(R Z4113 u124 124),(R Z5833 u124 124)⟩,⟨Z883,(R (R (R (R Z2476 u16 16) u40 40) u44 44) u46 46),(R Z4792 u112 112),Z6950⟩,⟨(R Z1312 u58 58),(R u64 (R u62 Z3276 62) 64),Z5225,(R Z7636 u88 88)⟩⟩,⟨⟨Z293,(R (R Z1764 u100 100) u114 114),Z3737,(R Z5564 u124 124)⟩,⟨Z629,(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z4344 u112 112),Z6062⟩,⟨Z1023,(R (R Z2741 u54 54) u61 61),(R (R Z4883 u112 112) u114 114),Z7097⟩,⟨Z1404,Z3385,(R Z5290 u124 124),Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u126 Z1533 126),Z3527,(R Z5376 u114 114)⟩,⟨(R u7 Z337 7),Z1920,Z3821,(R (R (R Z5691 u100 100) u112 112) u124 124)⟩,⟨Z695,Z2313,(R Z4615 u124 124),(R Z6626 u119 119)⟩,⟨(R (R Z1125 u88 88) u118 118),(R u121 Z2956 121),(R (R Z4996 u100 100) u114 114),Z7231⟩⟩,⟨⟨(R u65 Z62 65),(R u127 (R u96 Z1586 96) 127),Z3593,(R Z5429 u124 124)⟩,⟨Z481,(R u7 Z1990 7),Z3866,(R (R Z5777 u114 114) u124 124)⟩,⟨(R u96 (R u80 Z796 80) 96),(R u126 Z2391 126),(R (R Z4702 u115 115) u124 124),Z6842⟩,⟨(R u57 Z1242 57),(R u127 (R u121 Z3057 121) 127),(R (R Z5049 u115 115) u124 124),Z7503⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z1706,Z3707,(R (R Z5497 u114 114) u124 124)⟩,⟨(R (R Z569 u16 16) u44 44),(R u57 Z2095 57),(R Z4228 u112 112),(R (R Z5843 u112 112) u115 115)⟩,⟨(R u84 Z904 84),(R u57 Z2515 57),(R Z4806 u112 112),(R Z6982 u88 88)⟩,⟨Z1337,Z3326,(R (R Z5256 u100 100) u124 124),Z7653⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z1814 u100 100) u115 115),Z3758,(R (R Z5570 u112 112) u124 124)⟩,⟨Z646,(R u108 Z2175 108),(R Z4396 u112 112),Z6138⟩,⟨Z1060,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R Z4896 u115 115) u124 124),(R Z7118 u88 88)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z3424,(R (R Z5296 u112 112) u124 124),(R u96 (R u84 Z1431 84) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 (R u96 Z1541 96) 126),Z3545,(R Z5390 u112 112)⟩,⟨(R u65 Z424 65),Z1931,Z3833,(R (R Z5703 u100 100) u124 124)⟩,⟨(R u7 Z722 7),(R (R Z2320 u46 46) u61 61),(R Z4642 u124 124),Z6754⟩,⟨(R u7 Z1135 7),(R u121 Z2963 121),(R Z5015 u114 114),Z7251⟩⟩,⟨⟨(R u65 Z70 65),(R u127 Z1594 127),Z3611,(R Z5457 u112 112)⟩,⟨Z490,(R u7 Z1997 7),Z3939,(R (R Z5796 u112 112) u114 114)⟩,⟨(R u65 Z849 65),Z2402,(R Z4716 u124 124),Z6885⟩,⟨(R u121 Z1270 121),(R u126 Z3209 126),(R Z5202 u114 114),Z7570⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1726,Z3713,(R (R Z5530 u100 100) u124 124)⟩,⟨(R u108 (R u80 Z585 80) 108),(R u121 Z2117 121),(R Z4286 u112 112),(R (R Z5858 u114 114) u124 124)⟩,⟨(R Z938 u20 20),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4842 u100 100) u112 112),Z7013⟩,⟨Z1349,Z3352,Z5269,(R Z7690 u88 88)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z1839 u40 40) u44 44) u52 52),Z3776,(R (R Z5656 u100 100) u112 112)⟩,⟨Z651,Z2207,(R (R Z4486 u100 100) u112 112),Z6202⟩,⟨Z1073,(R u57 Z2939 57),(R Z4935 u124 124),Z7130⟩,⟨(R (R Z1469 u30 30) u61 61),Z3433,(R Z5320 u112 112),(R (R Z1469 u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u126 Z1546 126),Z3564,(R (R Z5398 u112 112) u115 115)⟩,⟨Z452,(R (R (R Z1950 u40 40) u46 46) u54 54),Z3841,(R (R Z5733 u112 112) u115 115)⟩,⟨(R u80 (R u71 Z740 71) 80),(R Z2342 u125 125),(R (R Z4651 u112 112) u114 114),Z6811⟩,⟨(R u71 Z1167 71),Z3018,(R Z5030 u114 114),Z7308⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u96 (R Z1654 u88 88) 96) u128 128),Z3651,(R Z5475 u114 114)⟩,⟨Z515,(R u71 Z2016 71),(R Z4043 u124 124),(R (R Z5817 u112 112) u114 114)⟩,⟨(R u65 Z856 65),(R u127 Z2443 127),(R Z4777 u112 112),Z6907⟩,⟨Z1288,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z5213,Z7591⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z1759 u100 100) u114 114),Z3719,(R Z5549 u124 124)⟩,⟨(R u108 (R u80 Z591 80) 108),(R u121 Z2128 121),(R Z4307 u124 124),Z5978⟩,⟨(R u116 (R u84 Z1005 84) 116),Z2632,(R Z4861 u112 112),Z7056⟩,⟨Z1392,Z3375,(R Z5275 u124 124),(R Z7753 u119 119)⟩⟩,⟨⟨(R u71 Z327 71),Z1893,Z3783,(R (R Z5670 u100 100) u124 124)⟩,⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R u108 Z2220 108),(R Z4548 u124 124),(R Z6450 u88 88)⟩,⟨Z1077,(R u57 Z2946 57),(R Z4950 u124 124),(R Z7151 u119 119)⟩,⟨Z1476,Z3454,(R Z5334 u114 114),Z1476⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13856 ok13856)
