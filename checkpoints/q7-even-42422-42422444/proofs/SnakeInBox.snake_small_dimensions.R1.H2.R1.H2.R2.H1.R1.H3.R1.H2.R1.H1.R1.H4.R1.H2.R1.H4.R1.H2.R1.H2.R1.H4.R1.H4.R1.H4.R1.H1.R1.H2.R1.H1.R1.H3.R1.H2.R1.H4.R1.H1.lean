import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s25785 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1376296) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 7231844335302459260950) (lf 15235113123) (lf 15235113123)) (lf 12175328519692063694914) (lf 131407344877774)) (node (node (lf 1433759) (lf 112162400469046) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 7969930276531855818784) (lf 58827831877675) (lf 58827831877675)) (lf 6107619411) (lf 3227913)) (node (node (lf 7822230220957885309060) (lf 666609718516678668) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550840499) (lf 8781650092559614853200) (lf 12550840499) (lf 12550840499)) (lf 104576584816600607743361050) (lf 3162443)) (node (node (lf 981871590655615122) (lf 7305577262904345001996) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911309487) (lf 57731273252903) (lf 94568200896536))) (node (node (node (lf 1409392645) (lf 7822257251347178405932) (lf 1409392645) (lf 1409392645)) (node (lf 810742502202294404) (lf 7969849206241004863510) (lf 810742502202294404) (lf 810742502202294404)) (lf 44535388921925) (lf 1657385143260282928)) (node (node (lf 10805715085) (lf 117661435084876) (lf 10805715085) (lf 10805715085)) (node (lf 1417261) (lf 7674638261661448142890) (lf 1417261) (lf 1417261)) (lf 102762974726248130400518164) (lf 3277079)) (node (node (lf 118209782210711) (lf 936857582399258694) (lf 118209782210711) (lf 118209782210711)) (lf 4228309031) (lf 761885) (lf 3490139)) (node (node (lf 87971467575444) (lf 8781343810401557757964) (lf 87971467575444) (lf 87971467575444)) (lf 5033730115) (lf 135805726941383) (lf 112160387203096))) (node (node (node (lf 1188972293469052932) (lf 8043735273822407524396) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 100617059377319) (lf 6125039693076896153626) (lf 100617059377319) (lf 100617059377319)) (lf 114362968211596) (lf 958565)) (node (node (lf 14161191059) (lf 1867876) (lf 14161191059) (lf 14161191059)) (node (lf 4228243499) (lf 7969930285327948841008) (lf 4228243499) (lf 4228243499)) (lf 119311441748167) (lf 3326247)) (node (node (lf 1677893641) (lf 7674521149379438624776) (lf 1677893641) (lf 1677893641)) (lf 450613) (lf 6376071201) (lf 3457387)) (node (node (lf 10805829783) (lf 8781541968785162420236) (lf 10805829783) (lf 10805829783)) (lf 117111747289283) (lf 15638241449) (lf 7895963154052764991516))) (node (node (node (lf 112710479093893) (lf 1474612) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288670217) (lf 7674638256163890004000) (lf 3288670217) (lf 3288670217)) (lf 13893198023) (lf 16510681304)) (node (node (lf 117110136283283) (lf 8634058127770183745620) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288703017) (lf 8191327250706466537534) (lf 3288703017) (lf 3288703017)) (lf 9076770979996205891734) (lf 3277119)) (node (node (lf 972861642219094152) (lf 8191210127429340741640) (lf 972861642219094152) (lf 972861642219094152)) (lf 102816351084699) (lf 15504007331) (lf 3416479)) (node (node (lf 725166411895472272) (lf 6494019607249497178132) (lf 725166411895472272) (lf 725166411895472272)) (lf 1468229559387799623) (lf 1071985919098699946) (lf 1277980)))) (node (node (node (node (lf 548883) (lf 116559507521576) (lf 548883) (lf 548883)) (node (lf 12148121763) (lf 8191075027137100775446) (lf 12148121763) (lf 12148121763)) (lf 120410282221763) (lf 131407076245678)) (node (node (lf 1187857) (lf 128655075131446) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 8560262115688654241824) (lf 102816082665643) (lf 102816082665643)) (lf 14295916691) (lf 3178765)) (node (node (lf 47832447000599) (lf 720657312494387220) (lf 47832447000599) (lf 47832447000599)) (lf 12282388643) (lf 120410684874907) (lf 3342667)) (node (node (lf 1286173) (lf 8191020978444014092300) (lf 1286173) (lf 1286173)) (lf 105015844192414) (lf 131407277777123) (lf 7822230218754297856024))) (node (node (node (lf 1122437) (lf 112161729380396) (lf 1122437) (lf 1122437)) (node (lf 1026919682631024772) (lf 7453367393773962166294) (lf 1026919682631024772) (lf 1026919682631024772)) (lf 44535388872717) (lf 1007667)) (node (node (lf 11879456905) (lf 1671244) (lf 11879456905) (lf 11879456905)) (node (lf 11068532865973856059404) (lf 8560226092389193351210) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 118761551708356) (lf 3195163)) (node (node (lf 963870386419859607) (lf 5682227753418909384712) (lf 963870386419859607) (lf 963870386419859607)) (lf 105015642841255) (lf 1826911) (lf 3408225)) (node (node (lf 1302559) (lf 7969714092754625363980) (lf 1302559) (lf 1302559)) (lf 13624713411) (lf 9076870068535266394310) (lf 125354526933016))) (node (node (node (lf 83572548509828) (lf 8412697176895033917484) (lf 83572548509828) (lf 83572548509828)) (node (lf 127005875364007) (lf 7305703371390492999706) (lf 127005875364007) (lf 127005875364007)) (lf 6376005711) (lf 7986798647)) (node (node (lf 12013756563) (lf 8043735291414593568844) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 8781623053369664536624) (lf 7449600047) (lf 7449600047)) (lf 119311441649815) (lf 3309867)) (node (node (lf 5972893705) (lf 5903651732698609958920) (lf 5972893705) (lf 5972893705)) (lf 434201) (lf 1585318752055656480) (lf 3408241)) (node (node (lf 12819095707) (lf 5903633724897170210836) (lf 12819095707) (lf 12819095707)) (lf 117111747289221) (lf 61030076604459) (lf 6862963500321660567580))) (node (node (node (lf 918828891648401540) (lf 8043744285419708792884) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879653543) (lf 7231979448788838760480) (lf 11879653543) (lf 11879653543)) (lf 16040714439) (lf 1007725)) (node (node (lf 99516071190661) (lf 126458065109076) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318524526761) (lf 8781541999571487998020) (lf 97318524526761) (lf 97318524526761)) (lf 5973401685) (lf 3440961)) (node (node (lf 50031738724379) (lf 7674755336560062316552) (lf 50031738724379) (lf 50031738724379)) (lf 102816283967642) (lf 1876069) (lf 3539325)) (node (node (lf 88521290481808) (lf 7305703368091958116372) (lf 88521290481808) (lf 88521290481808)) (lf 127008023044291) (lf 7315742765) (lf 7896161312436369653788)))) (node (node (node (node (lf 1597573) (lf 125355600674856) (lf 1597573) (lf 1597573)) (node (lf 11611218053) (lf 8191102048734865047574) (lf 11611218053) (lf 11611218053)) (lf 129207314800843) (lf 7449944113)) (node (node (lf 5435957261) (lf 126456320278586) (lf 5435957261) (lf 5435957261)) (node (lf 102816082649251) (lf 8560081975002093977638) (lf 102816082649251) (lf 102816082649251)) (lf 14698569923) (lf 3211535)) (node (node (lf 10256777044239291973655) (lf 999887086058979360) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 1482805) (lf 120410617757850) (lf 3391829)) (node (node (lf 18143888187405) (lf 6493929530858903093260) (lf 18143888187405) (lf 18143888187405)) (lf 516145) (lf 131407277777095) (lf 100065759117336))) (node (node (node (lf 13221601413) (lf 125355869110316) (lf 13221601413) (lf 13221601413)) (node (lf 56628540203047) (lf 8781541974282720559126) (lf 56628540203047) (lf 56628540203047)) (lf 114912724082885) (lf 111830139851395718072385586)) (node (node (lf 14027202705) (lf 1736788) (lf 14027202705) (lf 14027202705)) (node (lf 11879686285) (lf 8191210149419573297200) (lf 11879686285) (lf 11879686285)) (lf 118761551593620) (lf 3326235)) (node (node (lf 1677910037) (lf 7674476113383164837896) (lf 1677910037) (lf 1677910037)) (lf 135802505322663) (lf 122610245099679) (lf 3424613)) (node (node (lf 6375612447) (lf 6494019602851450667020) (lf 6375612447) (lf 6375612447)) (lf 14161600707) (lf 9076870068535266164902) (lf 112160387203096))) (node (node (node (lf 1155085) (lf 125355869110316) (lf 1155085) (lf 1155085)) (node (lf 1035927981531652258) (lf 8781541976481743814682) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 7449731147) (lf 2023607)) (node (node (lf 29139004497941) (lf 117661435084876) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 7969885257028256448574) (lf 16040468655) (lf 16040468655)) (lf 118211661586583) (lf 3424565)) (node (node (lf 88520954929289) (lf 8560009900915381501960) (lf 88520954929289) (lf 88520954929289)) (lf 33539064422427) (lf 7181475939) (lf 3359091)) (node (node (lf 14966841503) (lf 7010456383720266088468) (lf 14966841503) (lf 14966841503)) (lf 954875284410613892) (lf 131407411962059) (lf 98966515908636))) (node (node (node (lf 647185) (lf 128654940913716) (lf 647185) (lf 647185)) (node (lf 128104984289447) (lf 8560145022098342395936) (lf 128104984289447) (lf 128104984289447)) (lf 14027440332) (lf 14020074998952721350716)) (node (node (lf 117108525670533) (lf 126458199326806) (lf 117108525670533) (lf 117108525670533)) (node (lf 797232803100295312) (lf 8781650085962545086532) (lf 797232803100295312) (lf 797232803100295312)) (lf 119311441764505) (lf 3195205)) (node (node (lf 102815008792731) (lf 5534689831825006821388) (lf 102815008792731) (lf 102815008792731)) (lf 499765) (lf 13134604257418583777348) (lf 85772107743256)) (node (node (lf 1368227) (lf 8781505944386189901844) (lf 1368227) (lf 1368227)) (lf 126458200121538) (lf 7315693645) (lf 119857237147676)))) (node (node (node (node (lf 106663500726404) (lf 100067101294636) (lf 106663500726404) (lf 106663500726404)) (node (lf 15369314437) (lf 7305703369191469744150) (lf 15369314437) (lf 15369314437)) (lf 1053962173398221003) (lf 7315529777)) (node (node (lf 3288604689) (lf 8412670162993851039802) (lf 3288604689) (lf 3288604689)) (node (lf 1053937981860438178) (lf 8781650069469870669862) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 51132995510293) (lf 3326223)) (node (node (lf 118208171548823) (lf 936839990213214246) (lf 118208171548823) (lf 118208171548823)) (lf 12148170901) (lf 6241869901) (lf 3539285)) (node (node (lf 88521223397517) (lf 8191029985643268849676) (lf 88521223397517) (lf 88521223397517)) (lf 401441) (lf 128108608413863) (lf 8412535036313332006936))) (node (node (node (lf 1122313) (lf 8043699245025388494892) (lf 1122313) (lf 1122313)) (node (lf 10847144912193109426215) (lf 8560226081394077073430) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 936861435992506508) (lf 1859795)) (node (node (lf 1812127763) (lf 125358956118106) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 7969885249331675054128) (lf 3288719399) (lf 3288719399)) (lf 48934106488855) (lf 3211559)) (node (node (lf 1677910025) (lf 7674512142180183867400) (lf 1677910025) (lf 1677910025)) (lf 1107989974220161190) (lf 122610177917086) (lf 3309929)) (node (node (lf 4228112407) (lf 7305703363693911605260) (lf 4228112407) (lf 4228112407)) (lf 8338874188302428700867) (lf 7047274537) (lf 8412697165899917639704))) (node (node (node (lf 9887797121270329483268) (lf 112162266251316) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 57727649128487) (lf 8781415878990712094752) (lf 57727649128487) (lf 57727649128487)) (lf 14027448523) (lf 2023657)) (node (node (lf 99516071190675) (lf 125358016593996) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226791) (lf 7969930293024530235454) (lf 12819226791) (lf 12819226791)) (lf 135804116066455) (lf 3359035)) (node (node (lf 119307280490633) (lf 7969786148149640167432) (lf 119307280490633) (lf 119307280490633)) (lf 94905178124558541550665754) (lf 15369789635) (lf 3187075)) (node (node (lf 270365) (lf 7231844334202947633172) (lf 270365) (lf 270365)) (lf 1630279) (lf 130857656139978) (lf 98966515908636))) (node (node (node (lf 1216014783430770704) (lf 119858981978166) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 15637749897) (lf 8781532972581023940640) (lf 15637749897) (lf 15637749897)) (lf 14027423888) (lf 3350935)) (node (node (lf 7822122132367603810436) (lf 128657491050586) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466419) (lf 8781623065464292442182) (lf 1466419) (lf 1466419)) (lf 1794139) (lf 3227975)) (node (node (lf 120409073885339) (lf 6272559594774731063308) (lf 120409073885339) (lf 120409073885339)) (lf 4094009373) (lf 127558718603460) (lf 6715371531134182948888)) (node (node (lf 11476983971) (lf 8781587009179482718228) (lf 11476983971) (lf 11476983971)) (lf 58829979623499) (lf 7449960551) (lf 98967321215016))))) (node (node (node (node (node (lf 286725) (lf 8633995053186144632872) (lf 286725) (lf 286725)) (node (lf 11611218083) (lf 7305631311597431685142) (lf 11611218083) (lf 11611218083)) (lf 113813212455107) (lf 131407344877742)) (node (node (lf 1695903) (lf 119858981978166) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 8191291205416773091360) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14430150867) (lf 3260681)) (node (node (lf 1237015) (lf 666609718919331852) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 8781650096957661364312) (lf 12148170915) (lf 12148170915)) (lf 122610245066955) (lf 3195211)) (node (node (lf 981886983952629915) (lf 7453151215494289850380) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015911309471) (lf 56631493189671) (lf 7822194189957278826520))) (node (node (node (lf 4630618117) (lf 8412553061706957799468) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682631073954) (lf 8191210135125922136086) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 44535388921869) (lf 1657384043480219696)) (node (node (lf 11879456909) (lf 119860458373196) (lf 11879456909) (lf 11879456909)) (node (lf 33538393350187) (lf 7969786166841337839658) (lf 33538393350187) (lf 33538393350187)) (lf 119311307530437) (lf 3293463)) (node (node (lf 819742003801809042) (lf 972891876976427088) (lf 819742003801809042) (lf 819742003801809042)) (lf 4228309015) (lf 6241820749) (lf 3539291)) (node (node (lf 87971467575436) (lf 6125039685380314759180) (lf 87971467575436) (lf 87971467575436)) (lf 5033746499) (lf 135805726941351) (lf 116558433779736))) (node (node (node (lf 1188972293469110281) (lf 8412670155297269645356) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 127005338443943) (lf 6493974574551758274586) (lf 127005338443943) (lf 127005338443943)) (lf 1695823) (lf 958549)) (node (node (lf 10403111059) (lf 128658296356966) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 8191291214212866113584) (lf 7449468971) (lf 7449468971)) (lf 119311441748119) (lf 3162411)) (node (node (lf 2214797321) (lf 7969669054559328321544) (lf 2214797321) (lf 2214797321)) (lf 450601) (lf 6376005665) (lf 3260783)) (node (node (lf 12819112095) (lf 8781587004781436207116) (lf 12819112095) (lf 12819112095)) (lf 125907840311491) (lf 128108541542568) (lf 8043537106642709839900))) (node (node (node (lf 112711552966797) (lf 112162266251316) (lf 112711552966797) (lf 112711552966797)) (node (lf 7046832169) (lf 7969786161343779700768) (lf 7046832169) (lf 7046832169)) (lf 14966972619) (lf 1007723)) (node (node (lf 86321931657349) (lf 119860995244116) (lf 86321931657349) (lf 86321931657349)) (node (lf 3288703017) (lf 8560289153779092930622) (lf 3288703017) (lf 3288703017)) (lf 9076798002144061472918) (lf 3309887)) (node (node (lf 972865490711134344) (lf 8781505937789120135176) (lf 972865490711134344) (lf 972865490711134344)) (lf 104466155454634) (lf 15772442819) (lf 3441021)) (node (node (lf 725166411895472272) (lf 8781415872393642328084) (lf 725166411895472272) (lf 725166411895472272)) (lf 12027736550504854511682) (lf 893035) (lf 7822338307344378200092)))) (node (node (node (node (lf 548899) (lf 8043744278822639026216) (lf 548899) (lf 548899)) (node (lf 15369347235) (lf 8560009908611962896406) (lf 15369347235) (lf 15369347235)) (lf 129206375243971) (lf 1076488969238724782)) (node (node (lf 1140957193) (lf 112162668904506) (lf 1140957193) (lf 1140957193)) (node (lf 129204361732267) (lf 8781623044573571514400) (lf 129204361732267) (lf 129204361732267)) (lf 14698602707) (lf 3195149)) (node (node (lf 10256632915856673923090) (lf 936831194120192022) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12282388627) (lf 122060489244874) (lf 3457357)) (node (node (lf 18143888236565) (lf 8559955859918876213260) (lf 18143888236565) (lf 18143888236565)) (lf 105015844126878) (lf 128108608643271) (lf 8043591147639215128600))) (node (node (node (lf 13221568645) (lf 116559775957036) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682631073924) (lf 7674728322658879438870) (lf 1026919682631073924) (lf 1026919682631073924)) (lf 100344827939109294114947140) (lf 811091)) (node (node (lf 14026940553) (lf 125358553464916) (lf 14026940553) (lf 14026940553)) (node (lf 11068532865974057410572) (lf 8781623050071129653290) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 118761551708308) (lf 3244315)) (node (node (lf 963870386419851410) (lf 5903588682303826657288) (lf 963870386419851410) (lf 963870386419851410)) (lf 105015642841239) (lf 6376087639) (lf 3490145)) (node (node (lf 2214846491) (lf 8191075021639542636556) (lf 2214846491) (lf 2214846491)) (lf 14161584323) (lf 9076870068535266394278) (lf 126454038577176))) (node (node (node (lf 92368641532036) (lf 8634058105779951190060) (lf 92368641532036) (lf 92368641532036)) (node (lf 819750800968704162) (lf 7969786158045244817434) (lf 819750800968704162) (lf 819750800968704162)) (lf 7449747535) (lf 7986667575)) (node (node (lf 14161240211) (lf 116561923440716) (lf 14161240211) (lf 14161240211)) (node (lf 11879702699) (lf 8781650074967428808752) (lf 11879702699) (lf 11879702699)) (lf 135804250415255) (lf 3440941)) (node (node (lf 88520954929301) (lf 7010483398720960593928) (lf 88520954929301) (lf 88520954929301)) (lf 335897) (lf 1585317652275527712) (lf 3457393)) (node (node (lf 14966579355) (lf 6493929535256949604372) (lf 14966579355) (lf 14966579355)) (lf 125907840311429) (lf 109412288176133265261609034) (lf 94568469331996))) (node (node (node (lf 918828892453707908) (lf 117659824472116) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11342766217) (lf 7674701306558673305632) (lf 11342766217) (lf 11342766217)) (lf 16040845519) (lf 1007709)) (node (node (lf 117108257235077) (lf 128657088397396) (lf 117108257235077) (lf 117108257235077)) (node (lf 97318390276241) (lf 8781587035567761784900) (lf 97318390276241) (lf 97318390276241)) (lf 5973401625) (lf 3522881)) (node (node (lf 10404224882845128286226) (lf 8191327221019652587528) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 499771) (lf 107598678076773038304280644) (lf 3383707)) (node (node (lf 88521156264080) (lf 7674638249566820237332) (lf 88521156264080) (lf 88521156264080)) (lf 127008023109831) (lf 893029) (lf 8043735265026314502172)))) (node (node (node (node (lf 1335443) (lf 6862999537914772619308) (lf 1335443) (lf 1335443)) (node (lf 15369347241) (lf 6494019608349008805910) (lf 15369347241) (lf 15369347241)) (lf 129207314768067) (lf 7449747505)) (node (node (lf 2214731785) (lf 1523770) (lf 2214731785) (lf 2214731785)) (node (lf 129205167055019) (lf 7969849215037097885734) (lf 129205167055019) (lf 129205167055019)) (lf 14698569875) (lf 3244303)) (node (node (lf 10256777044239291965458) (lf 1044923082332766240) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3557187605) (lf 999919527894007962) (lf 3424597)) (node (node (lf 85837127663781805736280084) (lf 7231799293808627335180) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 516129) (lf 131407277777063) (lf 7527091320773662916632))) (node (node (node (lf 1220741) (lf 126455380754476) (lf 1220741) (lf 1220741)) (node (lf 10846928735012546469922) (lf 7674755344256643710998) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 114912724082829) (lf 2023651)) (node (node (lf 7674638256168252833928) (lf 125358687682646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 96768634470540) (lf 8781505959779352690736) (lf 96768634470540) (lf 96768634470540)) (lf 1761367) (lf 3440925)) (node (node (lf 18143619768329) (lf 5534689829625983565832) (lf 18143619768329) (lf 18143619768329)) (lf 135802505322647) (lf 122610177982670) (lf 3457381)) (node (node (lf 2080595991) (lf 8781415867995595816972) (lf 2080595991) (lf 2080595991)) (lf 15235342531) (lf 9076870067985174806694) (lf 8043735262827291246616))) (node (node (node (lf 42334217805837) (lf 128654404042796) (lf 42334217805837) (lf 42334217805837)) (node (lf 1384489) (lf 8560226083593100328986) (lf 1384489) (lf 1384489)) (lf 6375989319) (lf 16577781975)) (node (node (lf 46731190542357) (lf 8634058123372137234508) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745452199) (lf 8191246185913173721150) (lf 11745452199) (lf 11745452199)) (lf 135804653068487) (lf 3473717)) (node (node (lf 119307817394327) (lf 6494001586253917896712) (lf 119307817394327) (lf 119307817394327)) (lf 34638576050203) (lf 7181492323) (lf 3473779)) (node (node (lf 1318945) (lf 6125039689778361270292) (lf 1318945) (lf 1318945)) (lf 1026932878448541828) (lf 131407411962027) (lf 7822230220953321111580))) (node (node (node (lf 385055) (lf 102266795671606) (lf 385055) (lf 385055)) (node (lf 128104447402121) (lf 8781505950983259668512) (lf 128104447402121) (lf 128104447402121)) (lf 114912791199888) (lf 3187075)) (node (node (lf 117110136348821) (lf 128657222615126) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318457409680) (lf 8191291226307494019142) (lf 97318457409680) (lf 97318457409680)) (lf 14564384921) (lf 3227973)) (node (node (lf 120407194837147) (lf 5682263784414951669772) (lf 120407194837147) (lf 120407194837147)) (lf 499757) (lf 15638241507) (lf 7822122132363240767512)) (node (node (lf 1400995) (lf 8781532965983954173972) (lf 1400995) (lf 1400995)) (lf 126458200178887) (lf 7315693613) (lf 125354795368476)))) (node (node (node (node (lf 1089541) (lf 100067101294636) (lf 1089541) (lf 1089541)) (node (lf 15369412781) (lf 7674638250666331865110) (lf 15369412781) (lf 15369412781)) (lf 1053962173263995074) (lf 7047094321)) (node (node (lf 5436088337) (lf 119859250413626) (lf 5436088337) (lf 5436088337)) (node (lf 1053944579064430763) (lf 7010555475006696325162) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 102762974726248130400632900) (lf 3162391)) (node (node (lf 118209782161559) (lf 855777395541000234) (lf 118209782161559) (lf 118209782161559)) (lf 12148162708) (lf 6241869853) (lf 3359067)) (node (node (lf 86322065875085) (lf 8781325796003048243212) (lf 86322065875085) (lf 86322065875085)) (lf 1441185969645944864) (lf 131407143526599) (lf 8486322012608304431128))) (node (node (node (lf 9740061028098951421956) (lf 8412634126500250615852) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 10847144912193109418018) (lf 8781587010278994346006) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 936861435992506508) (lf 1859763)) (node (node (lf 10134659219) (lf 126458467762266) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 8191246178216592326704) (lf 4228259887) (lf 4228259887)) (lf 52232641470535) (lf 3227943)) (node (node (lf 48929945346057) (lf 7969660047360073564168) (lf 48929945346057) (lf 48929945346057)) (lf 1107989974220161174) (lf 122609909481630) (lf 3342697)) (node (node (lf 6375596055) (lf 7969786150348663422988) (lf 6375596055) (lf 6375596055)) (lf 1613893) (lf 1621353597059760168) (lf 119856968712216))) (node (node (node (lf 95118293082253) (lf 116560312827956) (lf 95118293082253) (lf 95118293082253)) (node (lf 2751782921) (lf 7010555469509138186272) (lf 2751782921) (lf 2751782921)) (lf 14027448519) (lf 2023641)) (node (node (lf 117108257235091) (lf 128656551526476) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 8191291221909447508030) (lf 16040452263) (lf 16040452263)) (lf 9076798002144061571270) (lf 3522875)) (node (node (lf 119307817394313) (lf 8560081958509419560968) (lf 119307817394313) (lf 119307817394313)) (lf 105015911276715) (lf 15369789603) (lf 3219847)) (node (node (lf 270361) (lf 7674566191972782178324) (lf 270361) (lf 270361)) (lf 1468220762757849154) (lf 130857656139946) (lf 100066027552796))) (node (node (node (lf 1302673) (lf 125356540198966) (lf 1302673) (lf 1302673)) (node (lf 128104984289417) (lf 7674737335355692335136) (lf 128104984289417) (lf 128104984289417)) (lf 1728595) (lf 3482023)) (node (node (lf 7822230220957885309074) (lf 126459138850916) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3691421747) (lf 8781650089261079969866) (lf 3691421747) (lf 3691421747)) (lf 52232909840411) (lf 3260743)) (node (node (lf 120409073901723) (lf 6493920523659648335884) (lf 120409073901723) (lf 120409073901723)) (lf 1564735) (lf 1892455) (lf 92369177608216)) (node (node (lf 12013854883) (lf 8781650059574266019860) (lf 12013854883) (lf 12013854883)) (lf 12175256455500821782594) (lf 13503516619794991923246) (lf 116559507521576))))) (node (node (node (node (node (lf 548869) (lf 112161460944936) (lf 548869) (lf 548869)) (node (lf 12148088995) (lf 7674566193072293806102) (lf 12148088995) (lf 12148088995)) (lf 120410416455883) (lf 1076488969238724782)) (node (node (lf 1695919) (lf 125356540198966) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 8781587015776552484896) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14698586323) (lf 3293449)) (node (node (lf 30238650343447) (lf 855760903269236748) (lf 30238650343447) (lf 30238650343447)) (lf 12148170899) (lf 122610245066907) (lf 3244363)) (node (node (lf 981886983818403986) (lf 7674512144379207122956) (lf 981886983818403986) (lf 981886983818403986)) (lf 860289795624386718) (lf 61029808136231) (lf 8633850929201975492632))) (node (node (node (lf 9463472261) (lf 8633913990591875072044) (lf 9463472261) (lf 9463472261)) (node (lf 1026915284316078212) (lf 8560145016600784257046) (lf 1026915284316078212) (lf 1026915284316078212)) (lf 42336231399437) (lf 1007715)) (node (node (lf 14026940557) (lf 126457528238156) (lf 14026940557) (lf 14026940557)) (node (lf 11068532865974057410602) (lf 8781505956480817807402) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 117112149942421) (lf 3326231)) (node (node (lf 963857191877664914) (lf 999913474740699216) (lf 963857191877664914) (lf 963857191877664914)) (lf 3691307031) (lf 6241820701) (lf 3277151)) (node (node (lf 86321998758028) (lf 6493974566855176880140) (lf 86321998758028) (lf 86321998758028)) (lf 5570617411) (lf 131407143297191) (lf 117657945423896))) (node (node (node (lf 92919001325701) (lf 116559775957036) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005875314855) (lf 7010483408616565243930) (lf 127005875314855) (lf 127005875314855)) (lf 5436465227) (lf 958517)) (node (node (lf 12013723795) (lf 1884262) (lf 12013723795) (lf 12013723795)) (node (lf 4228243495) (lf 8781587024572645507120) (lf 4228243495) (lf 4228243495)) (lf 122610110881991) (lf 3195179)) (node (node (lf 48930482233353) (lf 8191029983444245594120) (lf 48930482233353) (lf 48930482233353)) (lf 450585) (lf 5973352481) (lf 3285391)) (node (node (lf 14966595743) (lf 8191327223218675843084) (lf 14966595743) (lf 14966595743)) (lf 125908377182403) (lf 1925227) (lf 92369446043676))) (node (node (node (lf 774704907479523460) (lf 8043735278220454035508) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 57727649128457) (lf 8191147090228696973344) (lf 57727649128457) (lf 57727649128457)) (lf 16040714443) (lf 1007707)) (node (node (lf 99516339658901) (lf 8634103163766457532500) (lf 99516339658901) (lf 99516339658901)) (node (lf 401453) (lf 8781650082664010203198) (lf 401453) (lf 401453)) (lf 9076798001593970114710) (lf 3350935)) (node (node (lf 972865490711117960) (lf 7453367386077380771848) (lf 972865490711117960) (lf 972865490711117960)) (lf 104466155454618) (lf 15772442787) (lf 3473789)) (node (node (lf 88521290514584) (lf 7010555462912068419604) (lf 88521290514584) (lf 88521290514584)) (lf 118211393151171) (lf 7315742821) (lf 8043699236229295472668)))) (node (node (node (node (lf 1204357) (lf 8486484150990983086120) (lf 1204357) (lf 1204357)) (node (lf 15369412771) (lf 8781370837496880168982) (lf 15369412771) (lf 15369412771)) (lf 129207314784459) (lf 7449976913)) (node (node (lf 2214731789) (lf 119859250413626) (lf 2214731789) (lf 2214731789)) (node (lf 102815948431523) (lf 8781650066171335786528) (lf 102815948431523) (lf 102815948431523)) (lf 14430134467) (lf 3244301)) (node (node (lf 10256777031044749778962) (lf 792721503602212896) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12550824099) (lf 122060489244826) (lf 3490125)) (node (node (lf 18143888236557) (lf 8781316788803793485836) (lf 18143888236557) (lf 18143888236557)) (lf 105015575691422) (lf 128108608643239) (lf 8412526029114077249560))) (node (node (node (lf 10000375941) (lf 117659287601196) (lf 10000375941) (lf 10000375941)) (node (lf 56628003282983) (lf 8781532967083465801750) (lf 56628003282983) (lf 56628003282983)) (lf 100344827939109294114947084) (lf 811059)) (node (node (lf 11879587985) (lf 126458065109076) (lf 11879587985) (lf 11879587985)) (node (lf 11879686315) (lf 7674701315354766327856) (lf 11879686315) (lf 11879686315)) (lf 972894631594852500) (lf 3277083)) (node (node (lf 1253401) (lf 7231754255613330292744) (lf 1253401) (lf 1253401)) (lf 100617327796375) (lf 12913148743045081579550) (lf 3514795)) (node (node (lf 2214846487) (lf 8781370831999322030092) (lf 2214846487) (lf 2214846487)) (lf 15235326147) (lf 8781695141208057757862) (lf 128653061865496))) (node (node (node (lf 92369178402948) (lf 119858310889516) (lf 92369178402948) (lf 92369178402948)) (node (lf 1035923583082487970) (lf 7969876230037792391194) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 5302214727) (lf 2023655)) (node (node (lf 7748434236364146507923) (lf 8043744298613848326220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 8781695110963702595632) (lf 11879702695) (lf 11879702695)) (lf 122609976631495) (lf 3457325)) (node (node (lf 84122774184073) (lf 7969714090555602108424) (lf 84122774184073) (lf 84122774184073)) (lf 1405152774043533336) (lf 1859683) (lf 3482023)) (node (node (lf 12819095703) (lf 7674521155976508391444) (lf 12819095703) (lf 12819095703)) (lf 125908377182341) (lf 109412288176133265261609002) (lf 7822194192156302082076))) (node (node (node (lf 253969) (lf 119858847760436) (lf 253969) (lf 253969)) (node (lf 15637749927) (lf 7969849211738563002400) (lf 15637749927) (lf 15637749927)) (lf 1712209) (lf 1007677)) (node (node (lf 117110136316053) (lf 119861129461846) (lf 117110136316053) (lf 117110136316053)) (node (lf 797232803100295312) (lf 8191327254005001420868) (lf 797232803100295312) (lf 797232803100295312)) (lf 5973385241) (lf 3547567)) (node (node (lf 10404368998033204142098) (lf 8781623031379431981064) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4094124077) (lf 13134604257418583777378) (lf 6198808653873847435288)) (node (node (lf 1335331) (lf 7969786154746709934100) (lf 1335331) (lf 1335331)) (lf 117661570228418) (lf 893005) (lf 116558702215196)))) (node (node (node (node (lf 1597587) (lf 7822230229749414133804) (lf 1597587) (lf 1597587)) (node (lf 12148088965) (lf 8781415873493153955862) (lf 12148088965) (lf 12148088965)) (lf 981897982156300482) (lf 7315726417)) (node (node (lf 3288473609) (lf 112162668904506) (lf 3288473609) (lf 3288473609)) (node (lf 129205167022243) (lf 8191210143922015158310) (lf 129205167022243) (lf 129205167022243)) (lf 8043744303020015894674) (lf 3260687)) (node (node (lf 100615582834835) (lf 1044923082735419424) (lf 100615582834835) (lf 100615582834835)) (lf 4094074901) (lf 761947) (lf 3473749)) (node (node (lf 85837127663780156267462668) (lf 7453160222693544607756) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 4228259873) (lf 135805324288199) (lf 7822239225953552613400))) (node (node (node (lf 13221666949) (lf 128654404042796) (lf 13221666949) (lf 13221666949)) (node (lf 10847144907794660253730) (lf 8781559988681230073878) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 112713566560397) (lf 2023635)) (node (node (lf 1204243) (lf 128657222615126) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 7969876242132420296752) (lf 1433647) (lf 1433647)) (lf 52232775721031) (lf 3473693)) (node (node (lf 2214797335) (lf 5682263782215928414216) (lf 2214797335) (lf 2214797335)) (lf 135801968320663) (lf 1004422578034032798) (lf 3506533)) (node (node (lf 4228112411) (lf 7010555458514021908492) (lf 4228112411) (lf 4228112411)) (lf 14161633475) (lf 1908841) (lf 116558433779736))) (node (node (node (lf 9887652997286160605188) (lf 8412535051706494795828) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3288670247) (lf 8191327230915257237530) (lf 3288670247) (lf 3288670247)) (lf 7449731143) (lf 16577781943)) (node (node (lf 46732801155093) (lf 119860458373196) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226795) (lf 8781541996272953114686) (lf 12819226795) (lf 12819226795)) (lf 122609976533143) (lf 3522869)) (node (node (lf 119307280507017) (lf 7969741112153366380552) (lf 119307280507017) (lf 119307280507017)) (lf 32439015923739) (lf 15504023779) (lf 3252619)) (node (node (lf 2214830105) (lf 6493974571253223391252) (lf 2214830105) (lf 2214830105)) (lf 1026937276495052932) (lf 131407411765419) (lf 7896017197248293535772))) (node (node (node (lf 647199) (lf 112162400469046) (lf 647199) (lf 647199)) (node (lf 11879653513) (lf 7969876233336327274528) (lf 11879653513) (lf 11879653513)) (lf 114912791199888) (lf 3252619)) (node (node (lf 117110136283269) (lf 125358956118106) (lf 117110136283269) (lf 117110136283269)) (node (lf 97318457376912) (lf 8781587036667273412678) (lf 97318457376912) (lf 97318457376912)) (lf 14564368537) (lf 3162439)) (node (node (lf 102814874558611) (lf 5903624713299868942348) (lf 102814874558611) (lf 102814874558611)) (lf 499741) (lf 15369789637) (lf 8043483061248158040088)) (node (node (lf 1466531) (lf 8781541973183208931348) (lf 1466531) (lf 1466531)) (lf 1035945575865442498) (lf 7315497005) (lf 6862999535715749363752)))) (node (node (node (node (lf 872488965) (lf 102266124582956) (lf 872488965) (lf 872488965)) (node (lf 15369347205) (lf 7969786155846221561878) (lf 15369347205) (lf 15369347205)) (lf 1053962173398212802) (lf 1657385143260479568)) (node (node (lf 5436219409) (lf 128655343566906) (lf 5436219409) (lf 5436219409)) (node (lf 1053944578930204834) (lf 7231916403891613597738) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 102762974726248130400632852) (lf 3211543)) (node (node (lf 100615985488019) (lf 936845487771353136) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 761941) (lf 3391835)) (node (node (lf 88521223348365) (lf 6125012663782550487052) (lf 88521223348365) (lf 88521223348365)) (lf 1597507) (lf 131407143526567) (lf 100065759117336))) (node (node (node (lf 1188963496839159812) (lf 8633995055385167888428) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 100616656707747) (lf 8191327228716233981974) (lf 100616656707747) (lf 100616656707747)) (lf 114362968260748) (lf 1728691)) (node (node (lf 10403094675) (lf 1785946) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 8781541988576371720240) (lf 7449485359) (lf 7449485359)) (lf 52232641372183) (lf 3260711)) (node (node (lf 5972893719) (lf 5903633718300100444168) (lf 5972893719) (lf 5972893719)) (lf 1107986125593821334) (lf 1004422578034032798) (lf 3359083)) (node (node (lf 6375858207) (lf 8781442889593360089100) (lf 6375858207) (lf 6375858207)) (lf 55531042086981) (lf 15638257893) (lf 125354526933016))) (node (node (node (lf 112710479126669) (lf 117659824472116) (lf 112710479126669) (lf 112710479126669)) (node (lf 7046766631) (lf 7231916398394055458848) (lf 7046766631) (lf 7046766631)) (lf 14966989007) (lf 16577798361)) (node (node (lf 99516339626131) (lf 117661971955796) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 8560226103384309628990) (lf 16040583343) (lf 16040583343)) (lf 8191327264458147414166) (lf 3162431)) (node (node (lf 720660063086346376) (lf 8781442887394336833544) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015911276699) (lf 15772475619) (lf 3375485)) (node (node (lf 88521357631641) (lf 8560009907512451268628) (lf 88521357631641) (lf 88521357631641)) (lf 1468229558850871362) (lf 130857655943338) (lf 8043618171436002656284))) (node (node (node (lf 1433745) (lf 126456051843126) (lf 1433745) (lf 1433745)) (node (lf 1044931881915957384) (lf 7969885240535582031904) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 5839167571) (lf 3178761)) (node (node (lf 7822230218758660702340) (lf 128658162139236) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959873587) (lf 8781623070961850581072) (lf 3959873587) (lf 3959873587)) (lf 104576584825608357357961290) (lf 3293511)) (node (node (lf 120409073868947) (lf 7010429357724455305228) (lf 120409073868947) (lf 120409073868947)) (lf 4228341815) (lf 61029942616135) (lf 92369177608216)) (node (node (lf 15235080355) (lf 6493974572352735019030) (lf 15235080355) (lf 15235080355)) (lf 12175328513094859710530) (lf 131407411994831) (lf 117659019165736))))) (node (node (node (node (node (lf 286739) (lf 8043735271623384268840) (lf 286739) (lf 286739)) (node (lf 15369314467) (lf 7969714098252183502870) (lf 15369314467) (lf 15369314467)) (lf 129206509478091) (lf 131407344681134)) (node (node (lf 113261375897744) (lf 126456051843126) (lf 113261375897744) (lf 113261375897744)) (node (lf 10994736881380318601250) (lf 8191327234213792120864) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 14295916739) (lf 3326217)) (node (node (lf 47830836387863) (lf 936825696562053132) (lf 47830836387863) (lf 47830836387863)) (lf 12550856883) (lf 122610245001371) (lf 3260747)) (node (node (lf 981886983952621714) (lf 7969660049559096819724) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015844192430) (lf 65427854647335) (lf 94568200896536))) (node (node (node (lf 10000343173) (lf 102266124582956) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682362589316) (lf 8781505945485701529622) (lf 1026919682362589316) (lf 1026919682362589316)) (lf 59928820162629) (lf 1007699)) (node (node (lf 10805715081) (lf 128656551526476) (lf 10805715081) (lf 10805715081)) (node (lf 90673421238059478307651596) (lf 8781541985277836836906) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 119311307415701) (lf 3162395)) (node (node (lf 963870386017198226) (lf 5460866824533992112136) (lf 963870386017198226) (lf 963870386017198226)) (lf 34638307581975) (lf 6241755165) (lf 3318163)) (node (node (lf 87971467526284) (lf 7010483400919983849484) (lf 87971467526284) (lf 87971467526284)) (lf 13356277955) (lf 135805189808295) (lf 119856968712216))) (node (node (node (lf 756688309946753156) (lf 117659287601196) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 127005875298467) (lf 6494019610548032061466) (lf 127005875298467) (lf 127005875298467)) (lf 5436465223) (lf 7986798679)) (node (node (lf 14161207443) (lf 1917034) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 8191327243009885143088) (lf 7449468967) (lf 7449468967)) (lf 122610110881943) (lf 3260715)) (node (node (lf 5972959257) (lf 8559964864919107715080) (lf 5972959257) (lf 5972959257)) (lf 434217) (lf 1585318752055656528) (lf 3309935)) (node (node (lf 10671579287) (lf 8781623033578455236620) (lf 10671579287) (lf 10671579287)) (lf 125908377247941) (lf 59930564976683) (lf 6641602571436743295004))) (node (node (node (lf 918820095555379332) (lf 116560312827956) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7046766601) (lf 8781442900588476366880) (lf 7046766601) (lf 7046766601)) (lf 14966972615) (lf 1007675)) (node (node (lf 117108525703317) (lf 125358553464916) (lf 117108525703317) (lf 117108525703317)) (node (lf 401449) (lf 8781695118660283990078) (lf 401449) (lf 401449)) (lf 1777753) (lf 3408193)) (node (node (lf 1269787) (lf 7674728314962298044424) (lf 1269787) (lf 1269787)) (lf 104466155389082) (lf 8634112179769926238370) (lf 3506557)) (node (node (lf 88521290514576) (lf 7231916391796985692180) (lf 88521290514576) (lf 88521290514576)) (lf 127007486173379) (lf 7315742797) (lf 8633995046589074866204)))) (node (node (node (node (lf 1335429) (lf 8634058103580927934504) (lf 1335429) (lf 1335429)) (node (lf 12148121769) (lf 7969741119849947774998) (lf 12148121769) (lf 12148121769)) (lf 120410416439491) (lf 7449944145)) (node (node (lf 3288473613) (lf 125356808634426) (lf 3288473613) (lf 3288473613)) (node (lf 129205167038635) (lf 7969786164642314584102) (lf 129205167038635) (lf 129205167038635)) (lf 14430134419) (lf 3162383)) (node (node (lf 10256777044238889312274) (lf 936836691678330912) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 12550824083) (lf 122060489179290) (lf 3375445)) (node (node (lf 15944730714125) (lf 5903633720499123699724) (lf 15944730714125) (lf 15944730714125)) (lf 860289795624386718) (lf 135805726957799) (lf 98966247473176))) (node (node (node (lf 1155205) (lf 119858310889516) (lf 1155205) (lf 1155205)) (node (lf 56628540153895) (lf 7969885235038023893014) (lf 56628540153895) (lf 56628540153895)) (lf 100344827939109294114897932) (lf 679987)) (node (node (lf 14027071633) (lf 128657088397396) (lf 14027071633) (lf 14027071633)) (node (lf 11611234445) (lf 7969849220534656024624) (lf 11611234445) (lf 11611234445)) (lf 117112082825364) (lf 3293467)) (node (node (lf 18143619768341) (lf 7453115184498247565320) (lf 18143619768341) (lf 18143619768341)) (lf 105015642742935) (lf 122610245099727) (lf 3391845)) (node (node (lf 4228128799) (lf 8191102043237306908684) (lf 4228128799) (lf 4228128799)) (lf 13624729795) (lf 9076843046387410583718) (lf 1245208))) (node (node (node (lf 92369178460297) (lf 8634103141776224976940) (lf 92369178460297) (lf 92369178460297)) (node (lf 1035927981128999074) (lf 8781532969282489057306) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 6375989323) (lf 2023639)) (node (node (lf 1220629) (lf 8486466156383682871372) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 8781532989073698357310) (lf 12819243183) (lf 12819243183)) (lf 122609976631447) (lf 3522861)) (node (node (lf 119307280507029) (lf 8191075019440519381000) (lf 119307280507029) (lf 119307280507029)) (lf 1531963) (lf 6913040483) (lf 3506545)) (node (node (lf 14966579351) (lf 6125012668180596998164) (lf 14966579351) (lf 14966579351)) (lf 1026937276964839618) (lf 109412288167125515646877738) (lf 6862999529118679597084))) (node (node (node (lf 385041) (lf 125356405981236) (lf 385041) (lf 385041)) (node (lf 97318121824393) (lf 8191210140623480274976) (lf 97318121824393) (lf 97318121824393)) (lf 663629) (lf 761917)) (node (node (lf 99516339626117) (lf 125358687682646) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318457409704) (lf 8781623064364780814404) (lf 97318457409704) (lf 97318457409704)) (lf 14564384981) (lf 3178821)) (node (node (lf 10404369013426501148690) (lf 8781650052977196253192) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4094124061) (lf 13134604257418382426180) (lf 6346382606463792283672)) (node (node (lf 2886000675) (lf 8781442893991406600212) (lf 2886000675) (lf 2886000675)) (lf 126457663250626) (lf 892973) (lf 8043744272225569259548)))) (node (node (node (node (lf 1597603) (lf 98967589650476) (lf 1597603) (lf 1597603)) (node (lf 15369412777) (lf 7231916392896497319958) (lf 15369412777) (lf 15369412777)) (lf 1053955576194228418) (lf 7315726385)) (node (node (lf 5435957257) (lf 8043735281518988918842) (lf 5435957257) (lf 5435957257)) (node (lf 837765199746654370) (lf 8191327237512327004198) (lf 837765199746654370) (lf 837765199746654370)) (lf 48933972254741) (lf 3293455)) (node (node (lf 100615985504407) (lf 1071944680097038368) (lf 100615985504407) (lf 100615985504407)) (lf 11363716799950764785684) (lf 6241869909) (lf 3490133)) (node (node (lf 88521223397525) (lf 7674521151578461880332) (lf 88521223397525) (lf 88521223397525)) (lf 499761) (lf 135805324288167) (lf 7896026202248525037592))) (node (node (node (lf 1613957) (lf 1409068) (lf 1613957) (lf 1613957)) (node (lf 10847144912192706764834) (lf 8191291199919214952470) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 114362968260804) (lf 2023603)) (node (node (lf 1543675923) (lf 1753174) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 7453376415266868084784) (lf 3288719403) (lf 3288719403)) (lf 52232775720983) (lf 3162407)) (node (node (lf 48930482233367) (lf 5903624711100845686792) (lf 48930482233367) (lf 48930482233367)) (lf 855784546461073558) (lf 122610177982622) (lf 3539301)) (node (node (lf 6375596059) (lf 7231916387398939181068) (lf 6375596059) (lf 6375596059)) (lf 15235375299) (lf 7047274597) (lf 117657945423896))) (node (node (node (lf 9887797112474236461060) (lf 102266661453876) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 26940786663433) (lf 6494019613846566944800) (lf 26940786663433) (lf 26940786663433)) (lf 7449862223) (lf 16577650871)) (node (node (lf 46732801187861) (lf 8634103159368411021388) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 8781560010671462629438) (lf 16040452267) (lf 16040452267)) (lf 135804653068439) (lf 3277113)) (node (node (lf 119307817394325) (lf 8560036922513145774088) (lf 119307817394325) (lf 119307817394325)) (lf 94905178124558541550665770) (lf 15772459235) (lf 3449251)) (node (node (lf 2214830097) (lf 7010483405318030360596) (lf 2214830097) (lf 2214830097)) (lf 1026937276964839556) (lf 129207851638955) (lf 8043591149838238384156))) (node (node (node (lf 647215) (lf 116560447045686) (lf 647215) (lf 647215)) (node (lf 15637815465) (lf 8191237162221244547104) (lf 15637815465) (lf 15637815465)) (lf 14027440272) (lf 3318163)) (node (node (lf 6641530511650192507012) (lf 126458467762266) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318323159184) (lf 8191327255104513048646) (lf 97318323159184) (lf 97318323159184)) (lf 119311374647448) (lf 3211591)) (node (node (lf 120407060603027) (lf 6124985642184786214924) (lf 120407060603027) (lf 120407060603027)) (lf 4094074925) (lf 15638241477) (lf 85772107743256)) (node (node (lf 1859747) (lf 7674755343157132083220) (lf 1859747) (lf 1859747)) (lf 1663051) (lf 1957999) (lf 7822230227550390878248)))) (node (node (node (node (lf 4630585349) (lf 7527109346167288709164) (lf 4630585349) (lf 4630585349)) (node (lf 15369412741) (lf 8781442895090918227990) (lf 15369412741) (lf 15369412741)) (lf 1679437) (lf 1657385143260479536)) (node (node (lf 9731940489) (lf 116561923440716) (lf 9731940489) (lf 9731940489)) (node (lf 1053944579064422562) (lf 7305703380186586021930) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 102762974726246480931749908) (lf 3227927)) (node (node (lf 118209782145171) (lf 936856482887630916) (lf 118209782145171) (lf 118209782145171)) (lf 3691405351) (lf 761933) (lf 3473755)) (node (node (lf 720662262378037388) (lf 7010456379322219577356) (lf 720662262378037388) (lf 720662262378037388)) (lf 4765294659) (lf 127008828350631) (lf 102264782405656))) (node (node (node (lf 1188972292932182020) (lf 112161729380396) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 127004935774371) (lf 8560262110191096102934) (lf 127004935774371) (lf 127004935774371)) (lf 112713499443340) (lf 135255098540210)) (node (node (lf 12013707411) (lf 128658162139236) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 7969903263730184568880) (lf 3154468903) (lf 3154468903)) (lf 122610110882003) (lf 3309863)) (node (node (lf 2214797333) (lf 7010438362724686807048) (lf 2214797333) (lf 2214797333)) (lf 1107989974220062870) (lf 6376071249) (lf 3441003)) (node (node (lf 10805829787) (lf 8781505939988143390732) (lf 10805829787) (lf 10805829787)) (lf 11953940561512599404548) (lf 15638257833) (lf 128653061865496))) (node (node (node (lf 112711552868493) (lf 126455917625396) (lf 112711552868493) (lf 112711552868493)) (node (lf 57727112241161) (lf 7305703374689027883040) (lf 57727112241161) (lf 57727112241161)) (lf 16040730831) (lf 1908953)) (node (node (lf 117108525670547) (lf 8412697198885266473044) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 8781587032269226901566) (lf 1450033) (lf 1450033)) (lf 9076798002144061571222) (lf 3244351)) (node (node (lf 972865490711134356) (lf 7969849198544423469064) (lf 972865490711134356) (lf 972865490711134356)) (lf 105015911211163) (lf 15504007363) (lf 3391869)) (node (node (lf 88521223381137) (lf 8781370836397368541204) (lf 88521223381137) (lf 88521223381137)) (lf 1468229559387742274) (lf 129207784521898) (lf 102265050841116))) (node (node (node (lf 1695889) (lf 1490998) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 8781541979780278698016) (lf 1400875) (lf 1400875)) (lf 6107603027) (lf 3211529)) (node (node (lf 7822230220957683957892) (lf 128658296356966) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282405043) (lf 8560289163674697580624) (lf 12282405043) (lf 12282405043)) (lf 104576584825608357357961242) (lf 3342663)) (node (node (lf 837756402579759250) (lf 7231790286609372577804) (lf 837756402579759250) (lf 837756402579759250)) (lf 11732412989545260630046) (lf 61029942616103) (lf 6641602569237720039448)) (node (node (lf 12013887651) (lf 7010483406417541988374) (lf 12013887651) (lf 12013887651)) (lf 12175328519692063703115) (lf 131407411994799) (lf 125355600674856))))))
set_option maxRecDepth 524288 in
private def p25785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd5e33383568a03199428047458cca2c3a1acc66706b1126e321849a8e830dcc58245718c8215c22b5c6410ad515b6320856c8e631d5c398472d8ec21d7a380c75917c91bb63ac87008dd71bb437546db8dda1b6a36ac6ed0da91b3e37686ce8e571cb439547218e5a1c8238bc72d0e2d1c36396870c8e7b1d343a0470b8e9a1c2a399c74d0e651cee3b5873c8dcb1b9439d47278e4e1d1a39cc7270e711c963a287248daf1d1436b46f18eb61bc2338c7690ce11d963b386708ebf1d7c338475d8eba19c23b1c7650ce11d4e3b186708c631d4c3184b9d81722e7227fc66509fd30c60578b3496870ebc5a14c2f81562cb2616c025013e0122615c1c102962e5a614c56300311b363a686cc984f155c2ef4bd1836a0c9c5e84be3802a0fba3aac2570ea92f6629c853b1713122c28846e38e4e1b8a3aac09517c51afe5ec86be8dbf0c9434246bb858a06d41a98b8906fe1aec3aa86de8e131b9438446a78eb21a9a097c0b7025e042a612c1cb18392cbe0148b2e98470704043469583e2089203cc69500f130860588c1f88b6021a60ec0b1119b1174043469f897a2332349c27b00951a3e03c868f0d261d643aa867d0d3e00ec0858253063a092a60dc6f50cf9306633b8bf0982f1aa437b4c1587462fa233cc67900f1304e15f8b889823149c3624c0f8162302a606c6f70e071d6c3814c0b8596021a604c3210475301e12d8c0580f21a3c3ac867d007e000c1154ba580f22e9408646f980f21a3c34987590eaa19f437c8c03807a300600283da97ff0cbc1c74bfd859a021a5fcc1b517f12fee193868497f302e45fbc32716352fd62fc88c697e701fc17a4be7812a11345f34bf1888a2fbe1d183dc97db2fb403c4b8f971e01e25f6c6930d0200fa34cc69900f12fae099810c97d317242004be784ca19d25f2c68f00f108ae115823497c704e43424be18266024c12b82b90d092ebe00f803c972b01ec04082f48d0b1a1439386bf0466001c0018b948d0b1a143518bae8cf319e411c46e18e8a1b825efc2a105d92f765d386aa8d931c9c3644bdb839e131c09246f38eaa1bca37fc6e50dfd2f6639386ae97af07cc11046918d2201e25eac1f104412f4e0458055007a1a043464bd18172042a141c353050513fe28a84810a5613fa5e7c2cf07152f36166824a975b01ec5d64bcb859a2e0238ec7610e391a5e34b80788e231d843884bc9848a0ce25e3c15100992f1622f8086978711ac29c4b8580f62e12361c7590d852e8e0f7858504752e7e3aa86ba8d031d543404b1b80f22e9408946d98ed61b623a8c0af03d11a2e3ad868a8d8b18c43388b1b0ea11ade3ad86c48cf32e8c35d46778dfe01e433c86988ce71adc35f86730cee19f437e8b9e97831a4c03c467580f21a3c34986730cea19f437c8b9f973e00fa5dfc07907ba1a4c5dec7550df12eee35f87270df92ee60f78234976f0e8c25e83e2976b04e45c34bb381722e82591c02916452ec604a8261027201e434786930ce619d433e869f175f00ec000810a965b00a45964bad804e011a5d5c459010d2ea65d2807897432e8403c4ba78eaa1a7a5d2c69f17471d543494ba18d2a2d3c0854b9f800a0f7234dc7590d352e1e01d8079170e19f2356c7450d592e465c886b6973b06cc0854b9b8eb21ada354c75b0d511bd63ac86f4973301e4354875b0d212e3e5c78696972f02ec09146a18d421d1435e4b95821600ec5c9c69b17231d6433e4b8f84662e3633b86be97170b6419e422b8d7e01e433b86968447088c007822a971307bc1194b878eb21a3a5c2c02d00c92e0e16c8b8183e2092a3a5c2d90cf707c412643898cf61d2a1c3c02b164507f61c48081070d07ee0fd81fd0c7d2dfe08d833c83270174220416982d2064a5bec0e516f70bfc18d4b7983a20e2c042853a96ef2d1400c4b73890613bc5b94b7581ca2dc25b9c0f309552dc6180831a89e3120c27880e709552dbe18080ed06351ace35987138eae1c4a5b6c0c90c7d1c3e387871b8ed61c6a5b5c0ad05d92da61b28367061a0a62368c7570da12d9e00980150acd2d9610082d705312d8e16a829696c30b4c14c4479881a10da238c47100fe11e25afc00d002a0f425aec1f503e60da25adc36506d207cc5acc2d505312d5e26a84cd0199138e1d784e296ab11841d7841c8dbb1d6436e41e380fe020c0f14b5387de194c1f64b518df62d3e3a286a0969b0fbc2cac58b0b2a18fa5a5c5eb169319042b88b478ce21cc43ab8762968b07d40fb863e968711841f64b4188d6021a59fc0c109292cf60e28534967719343304b39814e07040a881e2966f029c0ad804883d702ec07c41e583d601ec0f24b3588ba11da599c2f5166302040f34b2f815209d40254b2d84f2012a595c0d904120062594c2d10c11138e230841489bb138c31a84dc964f117423b807b0a712c861d48b20964b116c29bc3a707dd14ce29b80830a652c8e055804a964310c422c8414963f116c1f64519843e083400c44fd8a3219941fc85e709fa2c76338871b16371dac3ae4b1983f20a5a397c7610e5d0a9633285190bea0a9458bc6710d9a1d343b24b158c7a18d40e381c906752c4e332851907f21402588c5a516112c3e28a84fe961b032c0c04b0b890e122400c4b0983f20b4c1284b078a2a1994295848109f910ae2f6851f08552c1617285ef0549) (q (ReplayFast.packedGroup 6 0x4d44994d9d927a04c449b49c98286050409c89c8994f16bc65385b09b3705e40d04d998aaa16ba601c6830df6300a6cbc5d50bae16a26cac2b904551b7e09c86de8ce719cc11a4d93819202fc0d04d91853e0c1c1b24d8f858e08d2379c6f30e0936362cc8d4097ff0b645ff4d8b886a36261d484149b0f14140c34d8583f6092a6c1c4fb02dd36060de82c906fd35fe0d980b9022535f60dd86969af712346bcc3b70c7d35de0a581249aeb0afc11d4d73806a0f4a6b8c0c709a204aa6b7c1b9022535b623285d1076e105a6b5c7630e7a172a6b4c4831acf195c31f4d658aa215aa6b1c48b0a161cfc2724d6183863452217c379085d357e206843e99d715e401b8cea8517155c14585da885f17d402987630e1610ba6aec40708792cce28f8b330855356e2fc85530b952a5603182b2945700c403549978ad2170a324c6490aa61b124c9ca2b132e10844c94a2b8846109451549af94460c9454a499993320c944d74d599a2e15226abc717093535561e984ae8da715b439986d29aa7033c0d24d518aa215b26a7c4ed1a9b11fc24e4cc7890a14422c4c5890c7d29163b187330ad50db666385cc86af199c1b68356934f1d8c1c48620933f267c6a689d7031e269a4cfc99f1489333e667875293a333a424d499f93a206444cf4d4d831606344be4d4b85a607e41264d49859a07c4134824c8db300c403443578bd20a043ae86d906ad351e0ff82010c7d351631f820106d1350e38e87290a9135060f8826d049934fe22683a307c630342004d3d88a20e8c2c283e29a7716141f04d3981722e9269bccf3083934d616281bd178104ee09d811095db2bb429f854514ed2bb6576854314e934ce0e4835f02fd34c605681c3010d34be05681c5010d2a4623483f292b70b2c15681f3052d255e4ab895b04b62a42696c0a7009d255e131825504c2255a695c5eb19f134a62458cd09a4f15442b74d25806e318a691c423084225fa656ccad07b534864c3813b12e1347e05780a11309347601980fc9a3716941284d1980fa07a268bc72b0ec9345616a80869a2702dc05c89729a2300dc00c4d0f8abe343632a863e9a1711542be83dc9a13021403f8d07849a003c0254d058992340e0e380c3025534062628cff88ce0fca39fc4610e7d2ea60d68ba902211ad61af8b62832b149c1bc8053085e1ad40ca42f7814601a2177c2f700fa0bba67ec063034d33ee013804a941f0c8c5074cf98a9e15b267bc47d09d2127267ac0e5063533ce245850c820302f40bf40fb8202003407d4cf18c7215e2677c2d5071933b624284a88e7f0ebc1f743d78e621cfa1e7c3cf00220f5a675c3a907a133a638b876499cf12142554ce58cae139266dc2ff19b5338e32b833a99c318e42bc803707560f4266fc48309553376206851099b7195c08d833a99b30a3c1b44cd78aae176266ac40d0a15334e394854699a305e42864ccf8e261272666c2d5071510b623785ed0859332e07884ae9993156c2ac8018998f1cec3ae4cc5890a142a280c5170a01330e14785da99830a3c1b14cbf86020d8a65ec1f30531173e2a885ce8a0311fc28046b58e161ad265dc0a1010d32e60068220996f00c40334cb586a60dfa659c68b0ded32c61ee8c1b007d26d615e82c913691a2623381bf099a141429a408d838a02bc4664055897a1d6c5a88112804300840468055025e1a6c344405583220152047c55d0bb10166047842500460162657c01f07ba32b660d803c9957071c061817e995314145864ca78aba181a652c27705e1328e191810a99430324180817e993f15dc1e94c9d824604ac263816499370244011842900b132660bf81830196142a5c7c2c5036a2e3a64bc565185132562cd85a10c7d324e16782f299230ecc1d8863e991f1bfc1ed4bd1864e2f443508232991b096c6094c8b97ca0f42644c45b07dd321e23483ee990b02c417a46c3857e1b0a641c46707e932060e6808698ff073c0914c7d8aae15e263dc321182531e62a7856e98ef13e40b74c7586a606d40b54c7387160e34638c30706d131be16781d1183931660e88c5898db1824303855d0bbd31ae1cf83da98d302ec0954c678af60fba632c0290095318e5f283d498c311ac6234c5f874e0fb262ec31d0471316e199832b0c7d316616e8b4098af1a8411c4c55864a2e7202bc42900ad314e26a83ec98a3116c2394c4f874e13141f64c4d802e0f4a600c7010d3219f437f8c0098972d141124c01980200fa624c4bd0225311e16e8608988b2d741104c438bbe155c2b2822897f30e9c1fa46c383de2e6c361823317f20a1a620cb45045130fe1cf83dc972f07345cb4c3d8dd619c261dc469010d30e616e838a986f004c062831b045130d61928c130d422e72619c09f0095306605c81ab0d1a1a245d386a7021605ac5fcc31d069e0e125f5c3a707a92f961d683ab0c7d2e4e01d8b9317392f8616e838c976f1d94395854696671c343b24b2b80520122587c13317390cfe092865706710cde19b8637067d2c1611c8bbb07b91dae01380488ed3113460c476781d22caa3b0c4570a591d7e1628bf88eb7113c5db4759815a2cca097c1ad025d1d5e0d68bea8e9b06b45f04747888e0f722e7c6630b9d173633185cc8b97198c2e5456f8c8215ba215c46f08550c5e32283168943190c250449f8c86127a24ec6430939) (ReplayFast.packedGroup 6 0x20f62f685ef107939162418e449d6f197c2bc484f8bde17ac4274ccb878e12bc31d855b076e2d6420e80bd0106116466581809d6b048c2724eb381ce12c2758c04b02c539162778e449c27384c1b14eaf8caa158431f4ead871a2da2755c3731d053aa628a886c9997332c00c83a90882066c2574b5986d22d641b24ea78a2a14843eb4ea58a2a147c46a4ea386f60d9a6b9c4851ae53a86329863e9ae712a467383a91ae53a7e183838106c53a7624280371cb11b1632288e70d8a211274dc3071d33194431f48418a2a210274bc5150a421faa6abcd570e693a561ba83730f8d2c761b88b1c914f0ef44534e93819e0c5a748c47f13a1235e12288d68d8b0ddc734431386261b12747c3730ec93a3640d884702121e1a745c64f0c7d3a26069878e9d0f014c4cc4e0d8cc638322e7c27f0b9d39d673a87349c1b148c7064e8586921ed2741c1db1a2d3a060bc850d1cff18f45ad4e7d8c762d6a73bc3071c3f195419e45098a1218fa4e8c64313a1384e5b0870c9c1f00bc0354e0d8bce190c73b4d79876a35e2702c5e51cf907fe7068e0f1c0a2d8470981791a52068c0428083081e006428681a516d207fc31a8d771c3d235e32a870c8be3235c2f985f11079235e42785f511ad39f62f485e71075383600980151c191f8e28e85210a3e1f8a73dc02f00cd39e617c83169cef1d8c1de87331a4d39d638b84a09ce70edc2b34e71892605f42864ce999d21282737c3af08c2105a736c63d06c939ae1b4836303920602734c6630aa217942b6cb470ad935ae33185510bca35aa733c3b501960062732c43108b212a424384850839390603e807f1c81398e58584a909560ea4730c0df0031397e36a83169cbb107422c84409cb7020c1c6485786e20dac42b4ccb8792332a07bc4a9095e13d405e80f69cb300cc2574e578106048a669c1c907151c7638e8cd29cab004c0c34e53868e2042728c48d0031173e2f285ce9c9f07740434e4d876e1072725c4771c9302bc0d1452786e2149a723c7530da20c5a722c64f09b5390e38b87349c830a7c00b841c8fa30dc43e84e3f8c7218cc26d4e3d877615e271dc1c701860602316c6d10c5a0c5a71cc0af08ed38de2de85551c6936ae2de8daa9c6b19342d44e33858a1b7a718c0d701aa1dda3d2c4ed0f4938be00c830f1c5b123c31f470f88fe1404387849a9c5702ec19e4e29891e047c6724df59bea058a713c2fb0c9130f61b88c3d0735389604081e89c4717e44744e2187da16ca70fc33d071938761e584409bdb139c33043d787ae15b23e8c3750fa1360e274885c93af07e4169829e93ab27541c889d68f4b13a43d247cf85ae181a293c37506d61f3a217c527085d327e01b8c9e993b073c64e4c37817630da601c09718051b7e12d86de832b17d40ca40558376015265ac2c119692f461628bd08eab0ae43aa476b81561daa3b4c0970ed10dbe2f28dec82d30dbc0b44d4f8a2e353a69dc1b71b05024622a8d3a80af024402b4c5181623142698c2cf1a61386e0e2853a994b02c46524ca38372328a141c2c105052fa62288be8982b113460a4761837a1d825d1c2c317452f4e00e8bd297ab09ac5ea4ddd806e377270cc15b1a5937260e58dc89b73072c6dc4d77838235da693c5e51a4d2ffe0e68bfe9ab7178c6ad4d2b8b6e34aa68dc2db1a35385e0e88be099ef147467b469381521a4a6c3c1cb1b0d30ce0128c329953072c6544b658ba62d9258cc2d3163138167028e0f00d1385601782289c27106420b8017076a334414e4e1182a6078a707c00f0022383614c8085082d382e2c286729c1305e42874e078a1a18f41b44e0580fa01fc14c8017082d380e16b8086989f119c6274b1788de151a3a7c1791bb10a9e58b82a68e1b0c1c19c46f18e1a1d3a11bc6f1046d380631d85ae9bff04cc2d84dfd812a19ca5c8c239172200ea6fdc63d06792f560148bd49bf30c041b24bcb84d22f2a6fbc39f07bd37d60948c6902c937ce23282d70baa1812339c6f10ce537c623581d10a7135d60f78d749bdf00cc07f4ded877a349a6f5c5e30bda17ac46b493b9392250c098893a9bd3028c15882f297eb2fd44624de78caa15542d44de581520bd26f1c369055a2d6a6c3c0cb1b0d378635081109bbf009c05d814d01f1377613b82ad0aee376e0f982249bb312142864dd7839604020b4c51b02d1375631f8be51ba7158400c4dd1874e2c7a6e7c369071d37362c88c8696c307e45b04dcb858a0c8433c4dc988c6141c29c4dc78ac6102c2ec4dc5815a07a2301c1f104a1180630080850c05370e5ee816e9b8300c4032456b8be215aa6dfc37105f61b126c7c5851b1d36f628b847f0935345e68b854a9b7713e429a4db98a0e06026dbc1ad01322e926dacb5107c536ce0dd8db1897a04326d7c5790c7212ba6d6c3270e9936ae2aa85789b53025412b82b90e022e9433e800100752ee60f7822a92d30afc5dc493192d210944984d4d8a2e35326d3c6390c6613826d2c7030d7116c61628bfa8b5b16c431985ac9a731a6c0854cb1881a17624a4c327058a2ea249bc063088124d61d183fa925706cc69c4929925224dc493818d126924a6494892b031e2522494c191031624a2378c00b000632c233fc01f007a0efc378867e9b4719f437a83da9b4317ac6ac4d9f88fa126a657c39f195d24f609e893c9267))) (q (ReplayFast.packedGroup 6 0x1e3642a83450f1910e623684388d971cc436549a79d8a2d6238ac179198d1c3e1b88ec68b9f0fe41de8dbd0e1e1c540b3873d0b9e0da23ffc7a906961ffa2f8ce050be112565ac836900261252474cc9107e9125600b84951a8d232e3208e68910f137c27084670a71179e2bc803704410bee03f853a843f0bec430821f02f2179a2f4c6630bd23a3a41cc08308e520d618083730eba1c6c7698b12905f190c2768eaa8f4f0dec13f8cbe8de3123428c464985ca0dcc4d346218c42353a20cc463083117d6246863e8523188424e421f85f621841488301043e17d432c831b0ae608342bb8b5b033618fc733843e8beb1bc445886f10bce059c46482910b7a16d432188c7105e3b9a2f3c30116b50a462f38ee318d20f0c14882fb10c10a46148830106d205d428c45e791521bc445886490bce17d441a46498da21bc420f88c905f621841808b5b02ce192432187a7105f0dcc41b47a7918e1d7438d8b128c931bc4471841f10721bc417d886116ea23243688643105e1e9c276837303b63b22310c0cf06350bee18882fa87d73ba401881a485f71bc447482fb02f239f477042fb86e223a417d83eb0ab70d0443f42fb918e1b4432286f10ab620f4464872d0eba1d2439d8bd71196188441e847f05f60d0444342fb8c8a1d7439d864905f63112324c75d0e761924622cef711012f5e3788ee502ce2f5a310c8d511ee213423785f90c412f5e46488bd0da220f43b2872111622c4c454455b918e156c37888db0da222f43228515116211fc43f8e271189156e47488db18d20eec77186d10de23114471851d0ab62f5a622c515116231147484c699dc6156c2bc4c458ca237b25ebc6510af23a6c1dd847b1bda27421f5c64d0de20fac2aa8e9b0de233821f5c5551dc615e41e18c691dbe0a447598bd703e20e041f548e986e2170470e8ef502f23a047758ccb19de18f42888463082e004462248cb9196238c4748ef787f2356a773c663107a1d94390872d0e923bdc77c8ee69c3b170477a81791d0231140308e1d1862068a677c36919de0d9277dc4e9116d3ac60e18eb09deb231c2de85c10b6a1bc446d8ef5106e198c322851d0e5a1d2477cc2e517ea187a77ac6451dea3bde42286630e5a1d2447485f905ca187a77ac515068e201a775c1791dc93b1600780131d893b961838b5a9dc33b847754e7d9cfa0f2c7724ef385960d8a778cee91ddf00bc0d24eed88c6105a775cceb19c21442464c51d11911d1623f87449dd306840d280a100d13b9e41f884d162711fc58948c98a3e14544644d0d8aaa3432425c51f113d1b4633186d09073212c2f385e910713b96770857907862d747594e1d80c238721f5c6530b5e16ac5aa83eb18d93b8e0088061079639725ebcbd704420c341b1455b8ab615647594ee18c76156c5ac4ec581fa3b1276fc2071d653b76231853a8e1f145c3874c699d66004c24a8c689db73a0c1b14ed98a3a14544714ed788ee10da148ccbd05223aca76ac46f10b13b4e0b38b5a8aa7154c2fc85cc9da316bc2d482430c0d1bc63788ecf86023b36079831a8de31bc44304ecb90da14ac4354ec786e6205a762ce6106ca070c0d04eb99d060d92759ce83003205d45ac4ae195c22b6c2a28a6e95c3150429f8a6a95b329b456c854315c13a0e186830f0031395e5aa84191cae1392730c1a1034a02840f44e5d9cba10fa3a7c36316ca18fa378c6f1090a1d3c0bc851108c6332c29d8e65078e0ea420b4c69861a156c31f46f18de2236e2f18eb88de31bc445e8645118e31a433283c70776236c295848109fa22a2634c377106d236e76283c71d662342378cc691d4a1bc446a8e6511da11bc37487bb09d623e43318645109a0ddc74146f18c8a1bc427384a90962120c07388db1cc20ddc42384eb0f0d398627384a9090611ec45b852b09d613f43d848db91e613ac3df46f18de20ddc429883f1cca11bc1fc871d108d1bc633286450eca1cac46d86650c8a398476386f11d9311bc68b4ec79cca2342730c6650eba1c6c2958b0709fe35641fc816703a606840ed80e70f61236e46d8e6508de23cc295854698d331a41888e61087d1bc673286f101ce076c3db4e6180c23982762c3f916651c76295871d160d20f62f1883c9cc33984378857903362d742e0822091a716f4330484b909617d44694bc98caa2f22730c6390ab6156473084ae9d670f341e2848309de337c06f8eb30c9e0064186863e9d67156c00c4e8d8ca213d43304e7d9cfa15e2678c45f08ed1bc625884af0cbe33c230ec6f10c39399624184ef0951398e2d785ab1aa711a41f64c6998d2118c6e48539199702040e88b6898d31d3c5aa8d531c8a332c20c841b0106116400b8011076a0edc1d48e63095e3a6c27a8c69109a211c746883f0a5611bc51b4d538e9e2d5446386630c8a0fdc1bb85e91c8a332c20c84651c6e3a946a94ccb878e332c2bc865f1cca12a42588441033639fa751c27f1d45354e3b1875d0e7a1c6c6ad88f7160e23c2665c63919951ba627a8eb28d970b9436586e90e820aac13f805106c6069c1bd81d307351b4633288f8855319143a987630da21b3418b82a900a2354a761c4f31d8316fc59d4ebf83a6068275ec5b50cc13aee2e086609d231994748462185ca1882709c3070ca2384a470c51d0a2a23826eac019061a375275cc5ef10a5) (q (ReplayFast.packedGroup 6 0x18245948c47095201f404082b306ce012c29c81990336136c68181650c4224ec0ff878e8d9b155c14785df0bb6018c10e8a9508160b44109820b05ea02b400c817503451b161b4836302e22f82324c28f060e343c62383628c431e94458461f99a23824248841686ef0ddc5a445e98ca616aa2e7ccbd197d17362708c7f09b514be0bc85108a0301f403d838c89ff15442e544fd965609f2278c47d101513ae2468d7b0771125603f853c88730ef4451414b8b6e17e40a544198832395a202c06903450f5e329863f06df157c6e9423f8ac208fc2d743419d5e0062154c17906c90a9e1e084ae854b081410a80188547195c5bf4291877a39d41b7427f891a343a0a5c5f30c8239a40a587490e5e354210fc4f70cc1018610f8061118103f6279866080c3087c07e85f100c21b4414882a904fe19042f886d1054620fc429881707f20dc459983bb077a399442242a3918e145432086d10be20dcc3b187330c9e349c1dd88a906de399420284f3054d09fe320827f107e214c42382a3102d09fe28a864105ca0dcc338875d0d9e1c6c1eb843910e223cc27f82a50682059c13f8c71111110e617285150c820dcc3ae871b07f22c1c5998e0d10d60eec46e86e906821edc0ed884087af218c46884ff0e820d040b3827f18e22202154c06111790a8e240852b06e213f2148c641043e03f42f8806105462dcc4648b7316ea0c0432086d107ae0aa441f88530f0e0a4442242a986e61cb433886e70d9e0aa40ed87b10f7e20d43da43d796ea21343dd81db0a5d0a8e5ba821f01fa17c403086d11d4a0a8c1eb883f10a6211c3c3846f07f213ac38e43d786021b441b98ed30ef10a8e476884d0f7623541b981db09d63b22148c4ed0b9d03f6148821f109e03f403086d105460f5c2788bd709e6193c47e885110de191421c85f911f60d1c33085bf102110e61b9872d0e920b9475e861e87af0a8c148821f05571ef41a4886e85470a4410f884f01fa01843688b7516e62f5c15188e711fa2dd4180864310a21ef42f487170c410a8e5eb88490f72237c1b981db0c8612520a5c5510c3e0a8c1eb814a8523087c42780fd00c20a4441b84f109e62dd4320864f109e1b441b982e5117a1454338875d0ec61b3c36a871b0e660a9c430874105560d04695827f00a217340b387450a0214a421c88ff11120c1c08d8b7f0cc2166426e443987ee0b941b986410ce21b3c15580510e821d8c3998d270b920eec21c86488b9b0da40d282f91d250a9e43388eb1d7a1b12148c8370522018410f884f01fa173428a86410da20dcc39686710ea61d2436a8713054e05d436684050f5e353c06a88608d9b193c24184ef1cca337c07883c11baa3be4365c5b7118910167428866854f101406786cb054e353c3d746cb8c9e120c73280f110aa3512153c405019e219c73c89a68523018410f884f01fa17343688b73106e0c0428a864106e61cb4338875d0dce1b3c38d82a903a6076c3da847f05221d140b38369034609fc02882a6852319043a987130a820a422e6c6410da221343dd81db0a5e0d24436452f86e62dcc471851d092b1cb433886e70d9e0aa207ec0fd02ce0184368821f092a214447788f506e613fc28a871f0e461c8436686eb0eca19144378b750552076c3de4495892a2dd432080fd02ce0184368852f108e213440b8515163a13fa297c3730a5e147428a88e311f2039c37488830aa20eec31e86cb0add14be1b986410da21d7438d88bd09fe22da24ac0fd0c82059c03086d10f4e1e342978371092a14542e644958da21d7438d834105ca1254420cc3d06f60d24709879c8f4f211c426878709d6145427f852b03b6350a3c6c3010c820dcc3bc851d0a2a3b3447147798ec61cb43ae86cd0dce1c6c154849583b61eec27f87b685530b941cd87a70e8103f610f884f055203f4030821f16ea1b44437885111ea191417285150682221418386511c2612541bd80e71d7e30f2154c21f198e0aa2325c51d10810aa632080fd16ea0184368877906e21e341bd8e1306ca0d9c31e82f904fe192c154851d0a2a238c441c0e7103713d4255464b8c821b4440d8847109a120432585151b7e1544429478d9dca0dc436883410c82220c40d851505ca1d8c61e86cd03a60aac02881a28ef31b447638871102e21ac75482e50bd21cb438b86e70ef206940d0805103a60a9c751839a8ef3033c0738cf710cd03f610f877916b60c1c18080fc8ef3087c6638b5b0602101406782f900c21b443bc852f8f1e21ac275852e880b06842028e608ef30dc432085cd0a2a391a2e6c3490f7514be3208ecb1d8e1e3c75481db1b41101604081c316d103f607e878c83ff0d241a083470ef1052e2a885cc81fb0d243de406182f201840ff864f1a52122c298852f0a223514737841706020c1c187801107523ab47748e6500fa03f403484f30346052c27041ff82f2359431a863d09262d641b4800f16c23ba40ff8ccb0a7633bc03f8069067a35dc0d1406182f210143278d29091614c428884091a8a0c1c74180611d5a311468c81a29a8b35145ac440582f239fc20241ff82f207fc2874d6582f233442888ccb1db9213e2f1884e998f17944274c698cc62d1c6b24c4581c601840d242a786e60b94153440582f214446688405199614ea5ebc51d0a2a237a589c51d0a2a219242ac3c11d05) (ReplayFast.packedGroup 6 0x199c44947cb86e60dd43e549c9939204fc6ce4ea389e614ca74bcceb079d3a5628f8ec89ad719046b54e938c6e18ec2d44e91848a09f2521c6510cc1063e4d2818f1485268e0c789a29d1f181c71b4e018c6e3802742c2450b5e18ec19c4c178eb6305c69d4e81802a39fe24889338a2224cc28547f18a421fc2187c557002a0a3c1878cc3184e0da4232817d0829028e051806688eb141c59e44338866029422c84749cfb19f401d4c6998360102377c6f50ddd29162a78a448bcb17946344ca9851e0a54112474f86c232a43a745b38b663614194863e9cf313145a14d8585b2361273ac0bf003139b624284ab1baf14446eb850a989b003c6264bd797ae0062639c46b18e538262068e089113072c4444e69812e024c53046f38cae046c270409f87420ff437983be804b009404f4db9806a12a2284c50906d10d9e147836706c618ec0648db90bbd1e2632186450f1126761908df6831706440c5899c9bef0b1411c4bbb84722eec6fb471d8c6a1c72733c581058a2c12705c26b03e20cbc16c824a911b115470543f98502222c1fc888c93a7116c1f949cf92ee273c0c689d2928709940214147826a050c0a38942995b095c6564d479a8e0a5a730c1c906be326272bc3ad07a50d660068e5685fb0bf41ac4933839605fa09fc13f03a627244994e5f8aea384a72bc01507a52b860148579044d2b665708ad89cab07e4169824a8bcf030c2f34e4f88c20ebc1fa4e4785fe00cc18d4e2d8cee0f74713c00b04551dde0ed81d90eed2fce1688bf31651389622b85fa9c3b046c0b14e13806e08a2706c5211ab1381e12180869c0b1e9400c80d9063537f62af83e90b5d23b617f88ed108937b60798b7a9bab18e42868511076e3bb26e9c63d0c6e137a6dfc4130a15368601b884a9b270ae46fe48038bda200a144c293051201826c8c1bf015e2eaa127c1fb049d362e2cc85369b0708845b88b629aef09ac5c04c8d864a32326b3c0ab03a2233214dc44d07460f6a100c29b052e08042ec4d6583660432624c1bb18911e1e05587868f9f17543e74d518aae176a38cce5f0e31353e04a803e9a870c1c19e4d1982f239b200ec08b003a2e4a58bc51f162d343e2e2860494230c8c1908a108a4b14942504cfd8c7618cc19e4ce585ae351c6c84cdf8b4a1de2665cb7b044d32d60da8cb48eab0c943aa4cc780c610fa27fc5e509fd32f628e8e9699770dc474a4cb9817635da656c6bd0d0600ec0018234980704cc6018b4f0eae00240008cac8d6700a45bb451b860a0c6a24ec0af17890e6e1b982e5073505a628d847f01a61274359816898e70b446974c7180fa01fc3034c458102020c3034c3d823e138440b84de97af1e343d84b7f822a0cf25bac24119a52da631a86370199027e04f8068966f15641e2857896672cdc0d3471b8e362abc1cc8a6c91a301ec0ef88d08a2f145c7484b1d8c7618cc19d4b078b4618fa532c1d10715269e324815c92af093419b495380fa389249dc1bf030d23fe185818682ef05dc00c48fd803205d475c48f9891a0ee2479c307054517d632b85f491db07c415148e785fe343a409c36b1025227633386631139226e33286671135237e3298e2c91bb395414b48d1830e068a444c1d106c922165c4850f1103117429d48718ab20f0c2bc45e98b5a17a45a1486d8916359a176c08505d921ae16582d10bb520e603d88388bcf071c09242ed80fe0bb202bc02300ad07d631d81f50bcd218e0e380c3024521560e4818690a7004c65c484b87520062424c085052d0a162e48284908f03cc257863d0635202e19e8339039a0492028c55700a11bc640587b10de1125603d8494908b046c1518ce310830b6412648359dba144240bc46707dd204625e892a86af14741ab480b85fe359a19fc33f066d05de249817710163bb4288480b8a1a05dc00c47f98caa1efe3c6863e8f7b1e9467a47bb874e1e923dcc33d018e18fa3dbc07d00f60e2a3d8c6571c591e9e06e80188f4b0c0c18280188f1b0c243c6479f81060fba265c4cb098618fa028c0510bb51e3618580188f0f1174239477985b60932216c42d1cc11d1628e884a8e83195c247830b0c7d1c8e6c1885a8e43018c21e471f82360cda38ec63d06711c6e1c8839314c51b9e1be879e8dab0d243fc46cf8f7614ac3db46cd8d9a0e441cc8a6e8d9b2ac41c98a6482e705cc28841218242339212ec95704ce098c12e8952817f02fc060863e8d8b01fc04181e88cb3077c727464983860e2a2ffc1a501fa3472216c1c5034103f60d18157034901462ab80510416084c2bc80370bbe0ea4232842d0c9203f42ab864d0bfe18fc00c80bf1b2603240d2850d038a32ea07ec5570bbe01442bc80370426082c21683a90c9211943048081003205dc286853b0c9e18fc05f80fd1cc110b61d48465082a362c54a82d105ea02b400c8cfd017a068a028c5771b56155c2ef84650c12087410585570bbe11942fb808105a2014420980190cbe05dc24986590a1a373431f853b018a1382028c2b300a22a542bb821b0426155c2ef83f7082a0ed42da865f09522324430842d0c3b0d1c402442d88de17b430e842c8c93124c00c41ff8aae0a3c2ed81ff02f2381c1b382dd03a231ca26dc46f114507fe2ab828f0bb6177c23286cd082a0ed41d485790c92086c109801109c61b1431b8dab0cbe)))) (q (q (ReplayFast.packedGroup 6 0x359c4bf800f13120e7c12684bd0af636d40884c35814e3c344ba4bbb814e3c4a5b5c32312e105461378f44814f3d34015c0a70056261c0ad8b2a805738645dd825312ee3d0c4c580a71ea625fc015898508be05444c0839f16d625e46b082d712fa0234611898912e2114c1938e6696d73864015898508be2eec12980a716d60b44696897a96d725dc22f8f55093900ae70c8bbb04a625dc7a1898b014e00ac4c0846916d625e461a80871eab308c0e181bf12e225f44b983270d7530d670c82dd05a23d144be4151814e30d44b88151165530d60538b2b12ee38645b5897908d22eec129812d1a5a25ec61a82d112e606fc7914f5389ce38645dd8f4313163d4c4c2802b13020e9c7608c869ea738640538cf09e8f18444bd4e19931a3d0c4c58bbb0c2209d44bd4bbb9776263470c8ee1965e25ea70ccf431de92eee4bb8f5312f62eec4c084691a5b029c7a38ee1010d2eee7a1898b04b238644c382b9005616044c2838712fe34b40a8897109720c945dd4f5385a2029c17a4f5185a20bd27a7c0a718c93d36053802904d6012a62bcc5702213d2e39f89829e930fbc1d3897e9e8f070c76f4b6b88d2029c6b082d712fa3d1413a82ad16d53d161c8897a9e87029c5964f418c26263279fc1b9064e2f0458d8b9f000e08ea79ec2b5059a0b3c4bb897d03de0c9c6bfc23b0d4235fa79dc98d00fa112c22b8985166a262279cc971036625cc2bd84b303de261c79c897d059e25ec16e898d0ca6021427083e9168a00640648b4d1de93ce615a807d03720c9c11d86bd169e044409d812d0092249a79bc971065e25f26a9c0b1130a111422384490896260c4c08989131a0ebc26a8d529e6b04b4099812312e13c2625984bd1e1138a616c8013019238a431f87b10ca60942714c01500260b642ce8251190e31847144f338dea1a6c799831d065e25c409c81109e672c4458489811c8315ec1f04d8789aa2622627c1d10baa144429e4b6d8dbe25da269c35f1b0e119c0e88d15189e260c5a185071c82134c0c385d716d9313e1af846703a2345404482d5088a1a643848545130e313c262897f1a460fb41d083fd002e3cc62e2829e9e5f15144c34f2d89663cbc796857f185e262a797c6bd169e0c940884f2d858e0c9411c4f2b800e08d2794c25316453c9e2cc8d0907dd3c9611b857b0c113c8e05480869dff0c741978eff12e13c861c9897c9e3f150c4c24f1d93123c744ba8543130a02c47644f1d9a3e054c78dc53f130d3c6629a89889837099c1ee8c1b00853c5e1608bc0972301c403a8447088a11242258981130626244c68e4f18e61d544bd432b8656249c03880770886046c096831d172226142238445089626044c1898d18be393c4bf857b0b4a2ebc4bb867d04b62e6c11c4b918656249c03880770886046c08b812d17223c5c4c04b91863a317c4e983ed12fe15ec32a8c91003e0cb44bb825b1721303e15c82bf12f6303c4bc4f1788a614ec4c4432b8236054478b89851e2625f419583331e32260422a8bc705ba263278ccc91163d3c5e08d8447088a260478acb4313053c4e1c989749a232f946884f118076006c0f8801f00322f944bf4bdb825a05245ed89869e1f06a40d681ab12e225cc0aa84c701860492786cec901522cb2785c35f0f6d3c2609589709e0b3b244ba4ee583e209ac1264bc788a63b944c44b41812e00fa015c02b12fe0e7c5a0402b814e00ac5a0800b0746260c7848f0508ca2f1c2c0897705b6021c0e28f06978f029c22383e1096612e425a8971131207040a88bc70bce021c6398c5904a625cc16d897b12fa06d44bb809d1b292d065a08f098c1e26325a0c0a7088e3c141ee83db0b0212e425a897712e2262416d81c116813c1605386fb0dfa2d3c5c68f091e163c144bd4f0b814e0b446398d31010e308c4c4897d037e25c4689832318913c262358f078a7e2622782c53f1312071404382b505ae0b6c4bc897703de160412c82349e07099c0204705874630543828bbd1a153c0616582f49dff04d45ce4efd87423aac4bf4ef98d3208ac384800b08013bde6178ef58c22262a776c25904ae262c4938613185e2612775c09d058e095c4464ee781563162772c4471ace261216fc9850af60ae401c82df180a111c2258449130226344c4875512ea02cc62c897d1b5a25c426a8b428eab15ec0e284670b4a16444bb898b05720964770808d010e261405389271dc61d544c14ee3888a30123aac467038a3b8404380a7124e16944bb8b4309aa1d544b84ee185ba3b7e1c8897c97f725c46908bfa9dbb31844be81b51b9225ca64fcc9f13153b4e13586949d9b184c4bd4ec9873225ea763c39912e93b1622d8476929b183c308898512f60b3c610458f8b0a0e7c22a83e28b13163c2c4493d80b6069a40acb7b006603e23e6c4cd09a607ea373c6e70f391f1e3e3894d0272281a3e3c14912791ed63ec87b48f07136431f477f8f1a338a3b7c76f0efe1f3406a87c68eff034406988148edf1e0c3b780d70efd27de76289f7084a2612762c4290842260a67dccfb02bd3afe0d684b902213af600883ee9d6702dc5d04ead806a03fa755c02b00953a260bd8df894232e9433b800907b526be50889ae9c630da40e483628fb338c474487d883eb07d4111476d83b61db21adc63f06b6177a3b6c1d90ed93aa6064817e9b3b) (q (ReplayFast.packedGroup 6 0x25f404b84bd0ebd001e25b897b000e16c6597892689832eec49344b7800e35844934007809e25dc260897d039a07240e3897112e6001c5a78c54800f001c4c584c112fa07444c481c312ea024c40889810b6206a425b80788b63115c227898d0b62260a25bc04f12ee020415f82b9096d2046260897d039225cc0e18975012607444c481cd12e2071c003898b009e25dc0d4808108a612f46d4881112f60afc0a88978898313044b881c11e2516c61d78dcc8b370e544ba44c19ee6013c4bb8327058a06a42608b9512ea024c36f44c1809e25dc3518b8d04b6013c4bb8327000e262c0d480810b62304c04a84b792f225ec0a8c2ad1949001e027897704be001c0498975038206fc0e1897112e625f41938f73172a2f445a780030d060102003c007009e25dc12f81a902a226042c08e2d058a25f40e38b811a5905467b98150838f070c0e68975026625c20a8c04f12ee097c0e38989000e06a40418e7d131a05444c384b7175e00ec4bf801b0006317c1d38b250ca613042bd859b0c7e08ac6ca8e83057e1a9e4bd895b12f112de02789770cfa1a0434d8d3512fa07340e4897118aa25ca0a8c04f12ee097c0e38989008619f4340869b1a6a25f40e681c912e225cc25b8d131ac9001e027897704be05444c68071038e26242298981000e19f42278983007e007c4bf84311071071e02789770352073c0e881c512e237fc4be415180e201dc02789770352115c73c8989039e07445fd897c800f2e6c353869b00ee013c4bb81510af625a411a823912f207b400381c712e20c9c4be81c303a225d44c48757089e12cc78a41c78352020c04081c7039e25cc4c4844f13060ebc2ea8b0f853e10741a78c7682a31a6c038804f12ee06a4587897d02a226240e781c512e237fe6ff8974961f070c0e681c903a225d44b88d1313121d5c22784b31c9e260a0a8c44f1e95013e0a8804f12ea029c0e08f71124d013e0278f6102860546587869b02a225f47908f129e4f020c03d84769e4307045b58b949b63026404a826392ea029c4934151961e1a6c131804f039a34b44b8898102a226340f88d1a9a5b06a40e681c903a225c46898db113112c3e027867d161e04ee09d8926961f013c587826d13152c3e0278b0f1a0f09a44bd4b0f812a250a131c04f04c6249c134826d12f6262c04a8b0f0cfa250a587c263009e249c134897b063a2c3a5cac1c1037e25c45ce8972961f1a6c76f82f1838607340e48975161e25c2131c04f0277029c6968974809f013c0e08975039a3c82027cf771eda013a08ec5990499013e4b8804f0352249c7b982f10126098c4c3811d02762e065a7868300851dee09c89268b2f04d44ba42f192ea070c4be81c5131206fc4b9804f03e21dec4c6845705923d8c04a8b9484c7249c027813304c626340f8877a84c7249c0998093035239e47b6826300022e8415e82c31e4225ec7af897884c73dcc02781a901263db45c98b8712e60b240e4897c823b261c25b8f7a809f0204129804f023a35dc129804f023a098c7938970809f094c03d812d05e2013c49342f19ede098e12982f104c6249c09c811c870f1a9437f83e085e3094c03d80810496003c178812d008e3dcc49342f184a60204125800f00f6012c08e426385e215ec129807b04c6164c2cc898d13020e1c096804e870f115403d8eab12fe0c7405389750b2e26141c38bbb12f9165e22a839f01363dac1ee897d0df607240e88b4f1a2631244c4426393163d0c131897a85e3094c03d80811a0d0b8e22a898c823b02047bc898b1a823de44c58927035201ec040857b0b2616642cb898d130211545c08971039a071c0e0897d12e625d41648093195e1a444bf86b7023a092c72a81ed12f20a0c15082e305e225ea08ec247065a04746884b819ef2262c2c9898d0b32260422a8b811ef6260425e857b03520c740888f7f8d4a1bfc7ae4f7984ce249a3bdccdf13023de43bd4f7d96a204427bcc0810496045c4b88f79097a3dee4c481d1038a3c844ba4f798102092c08b8971063a09342bd81a902221a945a786ff0d063ddc4938041000a0f7a7bbc0a71e863c127bac7250df53dce0a1897503823dc609c89709edf25c40e0814312e939e622a845708a226044c48e7913052e565ca897a9ebb12f41f0415182a2070c4ba8f5d02663d86696892682a325f40a88f609ecb3d944ba4f61924e04e4493897d05923c844ba81bf038a25cc4c4845704d23d8c04a897a9ebb34b40f881d11312115c0e489731a2606a40418081124e024c7b088111eba26027b6c31d170302045c04f6b83520b2422a8ba9097a26240e58d1317412c3e58789729ed30e544be4f678f620fb27b2c39512f53d8e05c81a906462e827b0c2c305920af44bc897d12f63d7e5e5838312b53d76495868f0966007c7adcc5f12fd39f6163857f04561c040018e7c9e8f021c1678f4698d315f463483e09eb3012c4934f5788d20fd27aac57b0c053d4e5e5897a9e8b3d144be807700de0ad40588bfd1842117c22c8981131a260c2be83a31e86249c5e58f4d865e25c409c8c1a9e8b0aec164897b131a02c422f8bfc846f097c2c082369e8702a41378c649e4f029c786c9751d930cbc7904e67815a308a70cc32f1dbd36d61398f269acf09bc7664d61814e3b1a696c26f1d910e1e16c80ab014e25d40d683870096) (ReplayFast.packedGroup 6 0xc742b0807300de0ad405a8013049a094c6a4897b057625f41978971027604e45c0810a811f0b044c083350ac201dc03782b5002617dc16482bd12fa25ec269898307462f2c1978971011e09341378271124e262c09c857d1835134e164897d056a001c1c68335058625e42eb82bd12f60b244be85f7058226042b0807700de0cbc19889711a9215ec2d484d3186a249a269c139195e37744bf42c1866a158416089830c16263416484d312f9182e00a80131a3616942e8830b1291134e15a80070582260c23080870a020b044c18461066a0b0c4bc85d7002a0c2c7b342c18ac2134c18582c112fa0cbc3058b07131a0b0c15e86a6960f00542d28f57091e38a406642c186160cd42b0801505920b044c689790b4a174c4a4c7b11ead228e1af8972907302ac60f460b8ac22dc41fb80150c1626342d28c868c170cd400680130bee0b0c66b8979051e08a2269c3f7066a158415a801304a2346c04743358ac20cd44c682c3057a25e44bd82ad16c10cd62b082b5016a004c305846908d611944c08989130620e4128831d066a25c425e8c4916a20a6a19ac0130ac20ad441c82510186031c19a832f12fa339426948398c1611a44c0846513060e8c23589890ac201dc05a8015001a15ec1ee86f70d5220e41a78e831a761a4c06589729073182c2bd8465130611ac4c484691302158415a80b50026001c14f8979058225f41c78bff063a1ac602a89708c17158403b806f056a00540068013000e021c305829f12f20adc160897b12fa3c8c056892712ea18142bd85930b3a16944c5898117960c743fc832f1e9a050c13380cb12e200145c989728c170ad42b08015001a3a0c30586050d271674583460b802a0d3c2b082b5016a001c06384930196123c4b8841d12e6260c305857b0b4a260460b8f188ac300540068977058a0ae415f897d12f625e43588e8306be378c4bb82bf12f20b144be86b106be00540068e830d260b1c4c68013000e174c2b089891072123c71784d7019920e662784930a7915864bb82c512fa0ae44bd86931a6225d42b08f1e8d6325dc00382c512fa0afc66689788d2725dc162897d056a001c1c582c7131a11944c1846913020e8c2358989057e25e415c897b058a25f403b80b5002a00341a78e8306be25cc27d8d3b0d621c2420085c51bc51586163898d000e117c607430988ca174469b41ed8bee07b400b8013001e001c2bd856110720c741848eaf0caa091c26885ab12ee049434982c7047604b44938b9b0cfa2c7c4c28097175e25fc2bb8c4d168610f241cc013000e04ac6b886531689204616384bd0b0a35fa3c3c44b08aa2614610898089a70b044bc40098372025c33e86f500121c0416282bb12ee25ec2698d488b170e4c056897489a715ec2d28747130113060dc8097000a000408586a5174e352437f857b0e8e26042d2898d06bb112c1648bc085e307bc04b825b06422e3c6098973173e34d478b8989037225c40618bdb00850a1612b8d4e84f70b445e24151814e249c4bb825b0bee0f642d689770af6029c4938455029208c44ce896912fa25e4167815084631b045cd86ff0cfa0f740028040845b054c3a841c584f609bc2d641c385860a12027c04f0386262c00886931ac225ea0e1c04f075e260c0088467014e25d400381c3130a025c22281c51a023c3c2bd81c701522ff47918c0b009625dc15a897904a62ee20e3c9850c3625ea0e2c985014e3cbc4ba41c3809e0e9c1d7843f0f0d013e23380a712ea001c40b83ed098a261c02789770a8a26140558e071645013e23383ed09aa25c426684b3102e15ec0538975000e013c4c281c7012e070c4c5858b0b222d344c682c712563cfc0e2897312fa094c014835d00961fe403e838e8387071c027898508ce029c4ba80070386071415a82b91e4625ea0e2c8170af6119c1f684b309aa25c40d681c512fa025c5dc892b12f2134c4b941c7809e2614053897508ce0fb426a8971035a12cc40b857b00ee112c4c68dcd1316070c1928c56838b0c9c6f08df683870964770404f814e25d423383ed09aa25c40d684b3102e15ec00380ab009e2634773897d064e021c08882d70d4625e40d4cb8d1ae9013e053897512e206b47948f2c805737344c54007800e261401584491ef500ae0158975009e249c1cc8ee08233010c33e869b18a9013e0158975000e2614027897702320b144be81d1038904660038985012e046402789770352301a0dfc4c912e100ae0038985012e013c4bb81a9005607040e1892712e238cc4be4097812e026c13141198af6071c49380a712ea06fc4c08007130a013c4bb808300f60fbc1f9873f00220e9c1d884b3130610ec0248d23025a04644b8894912fa07240e889730a26262427d88a2838f15ec0df8981009e25dc0d48083038e0fbc1d3897f003e096c5f641c7809e25dc1628231045a25f40e38b8105e112de12d8672837f001c4c281bf12e207044ba81cf038b150c4c441bf800e2614223804f12ee06a40df89750136071425e898903a2072c4be8d13058a0c9c5d0812d0266249c03d8b2a838b001c4c281bf12ea026c22381c512fa07244b984b7026a24aa25bc04f12ee0ae44bd8007130a06fc4ba84470136300c2d841c5800e26140df8975088e026c60184c0837f001c4c28447009e25dc01581bf038a070c49389731312))) (q (q (ReplayFast.packedGroup 6 0x21c044813b12ee030c4b9808f089a38b40d58975014e19cc493416d800e026409d897702da2634776897b1e4608aa0b6c0c5018e026409d89770d8e262c2c4860882a30ccc6e74099827625dc0618973011e02d44808903088602641ff897902a20cd44c085b1131a11ac2328989130606dc27d83a300f22f0434c86ad177a1c2469d816d0ba60a6c20083fb06a20d542c1858704e90cd60a88253027625dc04c83ff12f2110c03f80c312e6023c233846108d226244c1898d036e13ec34c870917d23bf4115c25b124d054609d897701320ffc4bc81ef0886030c4b980c7011e05444c0846708c211a44c48513130626340db84fb0b921a6411585610e1215fc40783350b82262a0a8c13b12ee02641ff897903de110c0618973011e02d4480890302a2263423584651312260c0db84fb074601e45e0869904561ab45de87090b06161c69d816d053610041fd835106aa09d625d85c7182105460f78443018625cc0478d8f0b0a1b045dc86ff036e174c4c483a308c6260a04cc13b12ee030c4b980c7000e025c1608985131a116c22e84591302262428989830b0a13ec2d88099124e0254049897b12ea08b44c38151117502664b98097130a11644c1845d131213ec22d898d013230bc2d64099814e25d404c897b12ee025c4c2845b1302161413a880c87ff110c09d8977018625cc04783ff036e06ac4c4897508d6119c053898d1302249c2c284b687ff110c03f813b12ee030c4b9808f00f21a5c5e086990d5a2e345de870904de26341ff8461130216142e9800b1b1e094c77682f512f5174e22183dc87ff030c4b9808f088604ec4bb80790d5a1a64384826f131a2f045de80b50026260c2b0829f069e34ec1ff456193062634221808f0d321c245e08bbd0b8a335c19a84fb07ff262423389810b0a2fba19ac443002a003420083ff0742107c1e9897e84df110c05a801308d211ac23289811312260c27d8d3b074609ba0ebc0c312e6031404780b500260dec0da81d7058215843568335088611a423584650d3226044c489830e1213ec69d83a306a617dc20043358ac21ab40eb82c1018625cc0da837b027625dc06380c5011e004c00386a70af632542c4898113161b1c3828979066a174c2e285d51312260c22984fb1df11c160da808f016a00540f78353177225a40b7844d0d7213e44c186b7083a171414346c7800e096412f897b1e46249a2e9c3350ba6175431f851109ae14f2353c60903ad0c267ab83090f0517f626a8f568ac3075c16080c312e606d406380c5011e005403c8561131217f422384451302260c26a8c951c9d17f600a80c5018e075c0618973036a023c1608079000e110c04385611312261468f8c1d1ec915862298981192a321a160c0070112025c043845f1309075e0618973036a0dec09d8977018a023c05a8013000e26341608089012e021c4c2845b08ba11644c089891306161427d8561096a261c0eb87430e0e389460a85f78b8a0cd44bc41d7812e261422e898908b2260c27d86ad02da06240eb8e1112e9158669e8f750ec10b064c680c312e606d409d8977011e15842fb869717822e345de82c1096617f44c0858507c6002c60445fd802a13542648989130e14fc64489848583030c4b9808f036a04ec4bb85f70d2e1c9c00a85fd13120b042c283f113010b060478e250b8a0b022fec13b12ee030c4b981b50bee005464189810b0a372c2d8ceed04b616c44bd45f7818a030c22b845508a226244c0898316ae393a2b0c98d018600542bd85610ca60b042fb844b08aa261458f89808bef17142bd898d12e606d404786970e4e17ea160c0c312e60dec09d8977018a004c19a897906420b022b0c57b131a030c4b981b506f604ec4bb80c7018a023c00680130c7e15742aa833512f207bc1a9856105060a842d38bb904a608922d3c0c50186005422b844b08aa26244c2898116ae2c7a2b0c08f016a1b1c35b86ad0d2205bc22a845109f226045aa8982866b0d9414f42c19aea1af43708cb48277001c09d8115065e25f41c8839312f637144ba42b59a3e02c478241c788aa094c6b389271d9a09c433a857d131504ee06380c50026094409d8981038b167c2d3863e8277031c062801304a21a4c4c6857b0496030c4b9808f0276071449382b5038e06dc4c4845d130a2f2c76642b588aa02d40098097012a26144bd845908ba09c44c1898913160e8c27d83dd0e0a1bdc4bc86a90e0634ec137c401069e3cc20e3c693038a249c4c6845504a615ec33a41c587b2029c0e28f048277031c062801304a21a4c4c6824b000e021c09d89271ace02ac4c2413b800e021c04480c7018a004c1288693131a115412582530af6030c4b9808f0cea001c04381b7035626244ba8d1f1a5e3b32047c013056a1584047898d027609440e38971018a031c34941c7856a001c19a808f131a004c2b0813b04a217f404385931316092c160898100e602d42fb81c7124e04e4086c0071b661a9c08641c784de02ac0e347b1800e312408986a7931212cc29d45f7856a004c2b0813b04a2092c129857b0582260403b806f0d4a2d3c37f868307ba001401f8d77124d134e4c28d1f016202ac4ba897b124e04cc4a1413b811e26341608981066a158403b80b5000e0c74185813b0af616742fe86930f62031c24989710a7a26247bf8c488277) (ReplayFast.packedGroup 6 0x4341368128821b14b44c28167066a0b641a8809912e206cc0278981016a001c2c9845f093a262c043897509a602ac33e89270d3604cc086452d848a059c19a82d906a215ec04c89710366013c4c0808f088e071c34c898d0dfe3d7470b8988872b2f2c04c89710366023c0b3833505b20d440278981072a26142238079169e02d4003831d1dfe2e84289c975025a37121cac167066a0b640278099000e02c413d812904e232121a8c57b009e260404c8971016a004c0038089012e36c41608087130a25ec094845d08b209c45e6898913060c7402a43358132059c5b4801306a2262c19a8db107290cd61a8898b0132059c5b48013066a0e564bd8271179a0c2c19d4335813225c42bd897d06a2262c2c9898d018a013c4c084550366023c34b8727097625e40b5834f066a275a0b5c09912e206cc05a808f174204b434886a9072a05ac4ba818903c912ee04c8971036602d40478ba1025a1a443548c7503120e540f2897486a325f40b3804f1302026400385b502520b6c1a88443088e021c4c28d1f016225d47b4897a86a3026402781670b6a04a416d82c10af625c40d98981011e1a5c34c86e30dfe03141ee83a3130632d41bf8979069e17544eb412996d23a4c2d486390199013e0278129018a25f2094c12906a225dc2cc898b0b4a2634003894c87ff0264192897086ab0b3c16a897b12f236c412b8bb886a302644b88325009d0cce12d8976861302644b88007061104a600a812907dd0c2663780b112fa2ff4193897684b3184c630898c82770d7c4bc4129809e0c7404c897100260214128832512ed013e0278467131202644b884430376116c4c28097016a023c5d0812d00fe0034024877a809f02644b8808f002a003400383ed07de12cc2bd804f130a04a449380a7107202ac4ba804b009206b41298243025a315c4bb4129825225ec00a83ed091e12cc1f7809912e202d409d84c5131206ec0898b4f027236c42bd809912e2023c6568977038a1694064898d12e6115c495413b825225ec6d8801507de15ec1f6848f16a6026404784df1a4209645a78683195a25dc2cc8943131504a60278985000e04ec0588c2104f63cea027c01507de15ec1f6809912e2023c04b8309131213144c3804f124e0ccc12c8d2112f61a8c5a78129171a1a0c4bb803d000608ea027c0a7009e04dc4ba4333802a0fb41848989098a026404782590d462d3c6908b8d0d060b8414389768613025c00a83ed096602644b8808f016a06ec2248b1a85c336c45d7894312fe362c4c54129800e04ec1668c210f0e04a44c24283850600fa143c257050a0a0e001823284b302644b880b509661314690810e83af097c33c413b813225c405a801502760b3416782cb12ee25f44bc83ed07de12cc2bd8d6f036b1a846ba413b813225c404780b5000e021c7918089015a249c4ba8133035a2e82094c445131a260c2d2860b0c09031604c8b6a81871abc36486ab173e07bc193828305c208ca04cc08f016a005406180c5018e25cc04c81b50252263416882dd05ae25ec4be89791b620d4c0eb813b130217f44c48309130634ec2278b9882770264094898d05a225ec16d897704aa0b744be82d712f231ec04c8129131a0b6c4bb80c312e60b744be82d712f20d4c0f782d112f636c40da8085011e02d400a86b9173e1adc3548bc1050e05bc22685c50275075e04c8129131a0b6c4bb82d712f207bc168897b1b620b744be8085018625cc06380c5011e15ec64a85891302262c12c87050d7e08d2094c099025225ec16782cb059a25f44bc897703ae1ae4199857b064235d2199c1d70d720264094897b059a25dc167897d059625e4199898106422e8a199c099010a2f8a0ebc0c312e60264094897b059e25f4165897906a60b344bb81ef036a021404780b5002a1adc354828702de17142e4813b89f210744c14129813204a44bb82d91dbd04a604c807d001a04a412982571eb104a66d8813b1312115c0948927036f184c77b8984825306d40478bc1177a1a5c5c68007036e26042c28d8f0cf2002c001831d07c62e1c259812d025106de0da808f013202146028bed0af605b600f8f488277005409d844b08aa26140b68980827736c40da8099018e031404780150d2e2e3409d897d036a0264042801518a626042c28dca8277021403e82d512f207bc6c7813b130106d604c808500fa030c4b980c7018a00540db81ab036a26244ba897d18b2029c69882d9131a249c4bd897702762604775815188ee261209dc0071e8e13544c5859507e902660038099010e04ec4ba8d1f02a226347338ecc827705444c685a7027505b626a8b1e8277030c4b981ab0666075c4c18151131a05b40038099010e022409d8977011e02d400a801300f21a5c3568727177217ec4bc85c5161d0cce199898101320054633433382a226340b680070132021c044813b12ee030c4b9808f0b0a115419943358b8a17ea0ebc151131a05b40038099010e022409d8977018625cc047845103ae26042c28333866625d40d58e2c8667022413ac0a7111a249a0ebc099002a0fb40a8898d08a2001c04c80870112030c4b980c5011e12cc5ab8989036e13ec03c87250a59054604c8609000e030c06280c703ae25f41998151130615ec64a8275130105462e885d502a218fa199c0990c0d09d60b680070132)) (q (ReplayFast.packedGroup 6 0x4a403c8977009e260404c8971011e161479f8d3f12fa172416a8978821f02140948055131202644b880b500da025c6d8898512f60c2416882cb022626344bc869d0e06043a094c07912ee01544c4804f1302001c2598129012e36c4062898512f6021418482d1059614d44c689790b0a35d46d2810e8253013c4c0809912e212cc03c897700aa26240478129035a25d405381e1124e263412d888c825302644b8807912ee0c9404c8971096601544c4808f016a04a44c681e10b2e2e82094c07912ee013c4c0808f0b0a2f045de8b9f0251041e096804d124d01e603c82cd12f60b644be81070b35043e0618973009e260427c8507182a260a083c07905a625e404782cd12f636c404c897105b225f40dc86990e120b6c4c6808500aa26240618973009e260408384b3036a2cf44c184f91829041e03c82cd12f636c404c897105b225f40dc807d011e02d40038ba5025a07a203cc0551312030c4b980cb019202644b8808f016a004c00380c500f2041c4c6869308d60944043831d163606e44be8e2904761252083c07902d601544c480c5009e260404c8971016a004c1318927020e15ec1f086fb0dfe2d3c34381c704960c7409c810e838f02644b8825302eb04e402141079a923b3203cc16b00aa262406280c312e6013c4c0809912e2023c00984b302ea041c03c898d04c6249c0998975036a260c3b481c70af6093203cc09912e205d4083810900aa2624062804f1302023c05a846b00f22d3c3d8417582d601544c480c5018625cc06580c9013225c404780b5002605d449380a712ea06b4131898d0d26094418e8ba084c73d0c7664175809e260404c8971096605ac02a8989018a030c4b9808f016a004c0038175037225f4299823b82fa0e2a0f0c46b1c3506d6231847482eb2e8434c868f063a1bfc00282510af61d1a0b5c055131203140618973009e260404c8971011e02d400a8013000e2614046845d12ea021c0d680ab124e04cc0b584b30a6a13e4283898307461a44380868f0e0619f400f83fb09a625fc20f8c9e82d702644b8808f016a2e92062c0070112025c043845d130901560b5897700aa0c740628db11ea503160618973018a015418e801302d625dc16c825101960324349898d0af6092c04c89710376013c4c084bd011e02d45d28699038e1bfc4c2875b130604d46c8897480ab05ac4bb80c505b202644b881bb009e260425e808f016a2c6c0278981002636c4160805512f606d44c640c582d625dc02789810026001c4be80c502ea022404b8db1130a25ec13d82cd131a01540dac57d0af6262c138824c82eb25f40278981016a02644b880c5037612f40478b1a82d70ffc0b5897b009e26040ba898d0b0a06d404c8971037612f404780b500aa2c6a0dac04f130202644b880b505960b3c4bc897d064e06d4624417582d625ec04c89710376013c4c084bd018625cc04780b5000e0b441608ba5163608ec096831d064e25d44be80ad070a05d40f0423b82d625ec16882c1013225c40dd804f130212f404780b5036d05ae04c89710376013c4c084bd011e02d46d8816b124e029c4ba81b7826a2e920b5cdb1013225c404781bb0dbd043633b8e2707c5030e06181b7131a04344bb809912e206cc047800705a20b040b58f230dbe249a0b5c1b7131a02644b881b3009e2604047844308ca11ac34c898313121bfc1d184bd07b5030e04c8971021a25dc192897b018604344bb804f130202644b8800702d625f411d8443088e2f1c0438d1f124e1d344ba423b92f636c40db898d013225c40d9804f1302023c05a8007163612cc25e898902df11ac29d416b818636c40db898d021a25dc04c89710366013c4c0808f0026001c0b786910ebe12ec0b586a90e0612cc25e8979069e2624137829f0b8a17544c183a31b7610020b7c04f130202644b880070886111c04389850156347c4938dad12e9030e6d881b7131a04344bb809912e206cc0278981011e02d400382dd05ae25f44bc832706a6030c25d816f08a613e45e18988836f04344bb809912e206cc0278981011e161422a8263064625ec6d881b70476249c193835512f90c8e1318085009e260408689770b0a02644b881b3016a001c16582cf12f225f40f78f3d06a60c9c40884b31746262435c86a91b7605ba131c04f130204344bb8585013225c4131832500a9098e04c8971021a25dc192823b809e260422a809912e206cc04786990dfe1a5c5c6810d12ee1614094c23b00160f7202ac04f130202644b880b5000e022404b8087130a117422c898900aa260a086c04f130202644b880b50026001c08681290112025c6d8898512f60b345fe827b183a09441268459131a262418e82711306262c2be8054825304a404c897104c60b4c16c82cd12f225f44bd83230975098e131898d013225c40d9808f02ce04340948079169e013c4c080b50026001c128824d063a0c2c0e38b1b189203344c284b31312124c22e853484c702644b881b3011e04340948079169e013c4c080b500260b6c128831d1892262423587b08253013c4c0800708aa114c223898d1312261416d849d183a3c12086c167009e260404c8013000e0cd416c8351072a25ec086824b063a0c2c0668493091e04a42218453010e12544c44129813225c40d9808f016a2e845d8813504c504360b38099009e) (ReplayFast.packedGroup 6 0x110c04c89811d2605b44c2845908ba3d144c189891796044c49383a31a161bfc34380070caa05ac0f686750082024c289416d8226249c0238bcb03e21954688897f0186007c37f8687168102661668007013100fe01f8230816b07ec126403f80aa26340898927000e0b1c01c8c0b010e25e40478969173619f401f898108aa19ca01fc113124e05b401f4039858e044c4938007010a110c01c867313020266610860f130900e60898927008e001c05a809900721bf40968b8d18ba048a02ac00700aa0b444c28087012e110c234846508d626044c1898917e21bf45de8b8d045a35240f48976846335244bb422d800e01544c28113124e11944c1846913022fc437f86870dfa2e345de846b1312110c04b82d103d225dc2d181ed025200fa0f6c113124e011c000801f12fe2f2c0f88d11063a0cb435841e98226249c0038d35046e25f418e838c838f361c4b841b78096342475e41b5888e06b409b84b91421044e6b08ee08187111c61f40a7930225dc15c8097088601fc02380070c262634232846b130626241d180a71c5a1a5c3808bc10b022e3433e8bbd13160f6c784831d05062cb449340a7808e001c0d881bb12ea25c405380c3124e0a6c37e86ff171a1a1c0218283025a044a0d4c4691e8105ae0dd81bd1e6d04166a48d0108ce25ec08283f5096613543e689711a420b8433e86810d3605ac128831d022206e412c897c82d7025c16c82db12fa26340dc835c820b005c08282530ef23d02082c3a712fe007c1d7898308ce025c01f8613131a0b6c082412984ce262c2c98d48823b32744c44113863a048a087c46d04ae0ae46d8857b1dc60b7c4c1410d931616444c6410792e206e45fd41058cfa1bb4222853712fe348c1d0861307fa343c4c640c587661762038c07108da33c468f8f0480e3117c037c0b108ed00e60498975007236c44bd8097130a01c40378089000e023c13d8c21183a02644c6898113121bf42be8b8d0e72030c1338c690b76006c0018569046a25dc0f8826919962f2a061c047000e12cc25a812502a6261a05acdb112f6025c4c280070072023c05a8c1d131102d67b889711b6225ec04b8985000e00e40478c211302026437d86ff169e1a1c6d980011e05023e4938db112f6025c4c28089010a0b4416682cb131a25dc4bc857f04be25a436086ff011e260468583a3073e260c4bf843108e5023e4938db112f60b344bb825f05a226342bf82cb12f225a45cd867d0d821b9435e87250dc21b5c167897d012e2614061806d025a0c84047834d0b76010418885690036007c11380b512fd01b60238007024a048c25984d5063a26246c087610d760d3c27c806c818725c46d8897b059a25dc12f82d1131a15fc165897912d22e6c33e86bd169e0b3c4be813919460004020408f924e024c4ba808f12ee0c846d8897b012e2614038808904a6001c13d898d0afe267435e86c117361b5c37f86e50cfa0264174822d130e0524020834d0b7608c400d801f062215a44c0897f045202d60f68b248133001c0448097130a36c44bd827b131a3084043898108b2342c1d18982811f36c4683408d859a092c1978971027202344c0824d0af6001c1cf808f131a1e1c6578097190a2612047c57b000e164c4c5808f00aa2612047c097088e3d32046c2cd000e337c08e898d129a262a03cc45105b2350437a857b0b322fbc4c0406d830e25ca02ac0b104f5013e003804f05a23072027c97512f63da44ba892700da25dc221804f1b92260c22689810b4a311a027c007088614ec259804f026601c40238d1312e601541a78757071e2d3c19483310d060984788406d80e201d403b86de80ab01d4221853b1be212cc27c8dc30ead013e16d82dd12ee36b44be4047809e26040618973008e114c22689891b92260a023c0c312e602644b8808f016a001c02a8989025201b4023898d08d6021c03c89851a3e3094055897512f6249c0998db680f301b402a8989018a04a404c8971011e02d403c8975035a06da03cc08d00da011c4c6805513120314094807912ee013c4c0809912e2023c0538c73124e25ec60081070dfa1bfc5c68687050e04140214107809e260403c8977008e263402a898918e625ec04680a7124e364c2bd808f025201b40628c0105363b744c1408d808e263403c897700aa2624129808d12ea029c639892704ae25ea046c06d00aa26240628129009e260404c8971011e02d400681ad1806041c5d2404780aa262403680c50252030c4b9804f130202644b8808f016a0034046897b184a26140868253021e25d40d68c03124e02a4023812d1749043e086825300da02344bd80ad05e9043603680551312013c4c0807912ee16140628129013225c4047810d035a09d44ba408d809e260403c89770b0a01544c4806d018a04a404c8971011e3bb408681ad12ea029c04689271dd62612036c12900f225dc0278981013225c4047810f00da05ac4c685851e7e25f416782d512f625e4776861312d2261436086ff1a7a163c4c18b2112fd01b6042812900f225dc02a8989009e260404c8971016a01b404b8db1130a25ec18482d10596044c4c689790d4616140d4416b825201e44bb809912e2023c05a81b4821f04a403c8977013225c404780b5021e05ac4c681b585ba25f40dc8bf682d7043c061897300aa2624283898309f2))))) (q (q (q (ReplayFast.packedGroup 6 0x44c49381430085001601f8005130213544c484c9130e002c29f8984801725ec00180af1d8d00164bd804112ee0ae4089892704ae00fc25980050cfa1bd45cd808f00f208d400583de811f00fc25980050cfa1bd414d898312f601044bb82b90226249c0018257173601f402380071202240c4c2844718d6364c1ed897f0b0e160c00583a5046636840f98979063e0c84318897d0e7a356c36140058226249c4bd804112ee095c0018089008e001c002808f02450016089892712f601044bb8257007e12cc0018089063a00144c484c70351001615c8113124e095c0018453012e06c44ba8d1f16820a1c0028c8f0d81025e001808902263004493404192f6010400380471c32048a020c97b007e000c03e811b0082260426884d903f6094468d85991dea2632020c03f023604b4001808900fa044c49380410cfa07c4125806d84a6010a020c6f5007e046c25980411312000c03e8f5508a61bd41f04041807e12cc001807d0226011c26784d7193a07ec68f8251088e390201fc047000e0494001807f0a763c7201cc58b0007011c003806d1302027c4c281090006119c4c481b1037625d44b88039012e3c6a01cc10900da26040018467131206ec0a889708007044c493803f12ee04240018971037225f40038d1512f205ac33e8b9b1919000e087809f130a02640368981007200fc4bb82b90226249c12b8047000e04ac18e816b0cfa2e6c6098233047225e4001857b1c9e2fe4043898312fe0b5c020898c82d7043c04f898500da26040898927007200fc4bb8257020e3d6a087c06d1302044c4938039007e25dc12b8db1000e043c4be8d1512f205ac2bd8969173619f40b684c90353261c0a4804282db044c4938039007e25dc12b809f130a001c0368981021e25f468a897902d615ec4b48b9b0cfa041c4bf810912e206ec4c484cd098a021c01b8f3882d7043c4be8109013e261401c815112e206ec12c898882a3027c4c2806d1302132426a8f07130d043e084806d130206e40de81c6821304244bc809f130a00e4003810f010e0b5c7a0410f813e26140368981035200e2084c09f130a02640368981007200fc4bb82b90226249c12b8db117722f042bd8681020e25fc1d38c871e81041e00f8b40814f06b44ba409f80da3b144c04099813204244c24099814e262401c803f12ee0ae46d88113124e095c04c809f020e25f42258c59131904260038109131a11444c18f3b175504260538989007200fc4bb82b91b62044c49382570132027c0838c5912f9029e01c803f12ee0ae46d88113124e095c04c809f020e25f4003844908ae113c4c2898d13060b745d5409f8886027c4c4844902a1027e73c898d013225c403a806d130200e46d88113098a027c4c2804f0eaa2a4204fc113124e01d40368981007200fc4bb84451306043c727409980da26040238007013e0264092409f80da26040238007065604ac04cc4d51312112422b80711309025e0a9812480f31614038406d80da261401c803f12ee0ae4089892704ae36c4446807180e22632036c3d9007200fc4bb8113124e095c0038eeb014e26340368e0312f101b601f89770226249c01c82570572111c6d886730af63bac4c683d9014e01b44be82dd00f2025c6408970812f06ec630898880f300fc4bb81ef088e044c49380390572095c6d88047000e1c045e08c010cfa2e7c2598043046604b4084807880db00fc4bb81ef088e044c49380390572095c6d88047000e01b43808bc1180219f45cf84b3008608cc096832700f304944b8406d888e044c4938039007e25dc15c82571b62011c00381b912e201b411986c1173619f41428043000a04b409284b3191d01b601f832112ed00fe01f82d912fa0e4401c403f8072044c4938007007e26145d5898300f22604130806c80f300fc4c28007183d01b601f8985000e01b4466898880db113401f8985007236c4089892700da262c038898d057a01e433a857b1a8101e60898927008e001c0b581bd037625f44b88079024619f4047c12d008501b601c8007010e117c308898c807f00fc4c5861b007100fe01c8d410b263d0201cc97b0072262c04b803f12ee16646a4403f8226249c12d808f130a25ec01f8113124e001c04c897912d21ae45cd86b70cfa01b404382d1059e26344be844b05e101b60f7806d12f6025c042846108d2260c4c68bdf038502660368f0112f501b64bd803900d9023e047897a812f025c047c08f08ed025e4c08985088e044c4938097011e00fc0038bfd12ee027c04c8978813f0b2c15682f281330afc25b4093822608aa047c03900da021417a406d84ee262a01fc039131609dc01f404188da27dc1d08b410bf219f437683fc807f00fc4bb857b1ea226342c289810e7e01044c28c51164a10fa020cf010081015679a89748083025c01c898b1ea2263401f89770b0a26042bd873f130611441638113124e25e40f7804112fe0e9c29b83f1102e0bb44c482a1038614fc36489871afa06fa020c5c908da114400f89f7132e027a01fc57b1a9100e601c857b046200e4003857f0b0226344c082d1187500e6089892704ce01544c685b50226249c003803f008225dc2d682c70072302c0438979011e0b3c4b4897d0d7a2e6c37087250cfa010c096806d12e234840dc83271cf2075a020c03f00aa26342da800717fa) (q (ReplayFast.packedGroup 6 0x18ec3198338800f13ec34f400585a20bca001c6010c1211942ef4001800a0c7401589771796044c00380010012000a002c113000e00040018005001325ec05982bd00e1001601589770002044c49380471a9200244be800512f20b0c4c68bcb03e209a42d1832900a90016004897d005625dc005800512e2044c493800712ea04cc0018089008e07e401c89731726006c13482ad1b05002600180b1130a00ac4bb800b000a25c40898927000e25d4099800100ee01cc04482c90982263401d867d001234e201ccd33127a1ad2015c0070002011c16282bf12fa25e40158973034e34ca015c00512e2000c0058113124e001c4ba813301120462005c113124e0ccc0008113124e002c4be82bb059225ec094898c800f000400180ad12f60ae415d897712fa001c005c0390085001e0008003015a25ec15d897d056e25e415e898d057225dc03b8073000a25c40898927000e2604005867d1e6612cc25e81e11311002e0018113124e00144b8808902e9001e00082bb12fa0adc4bc82bd131a0ae44bb807700e600144b88003011201fc0898927008e16945888329066223a409c84b31e223ccc33e4001800a25c400180890226249c0058075000e00040468d1e800f023c4bd8113124e095c00389768003002c089808f000602cc015898312ea01b44c0800512e2249c03c8977000219f434d8b9b16861cfc259857b1e561d5a015c00512e2044c228844f009d00064ba807912ee00144b88113124e04cc0478003016625ec015800b00da2604044803b007e00044bf8b251ba215ec2598cad169e1d5a03cc08f12f600ac005806d130207c468d80791319001e003800a811f002c03a800512e2000c0448113124e02c44c2808d811a2db2015c00b00da260403a800512e2000c044807f00fa044c493831d011e25dc048844b088a26344c183af012602b44ba81330d0a1b1c015409380160c740478977012211244c4846d00da260403a800512e2000c0448113124e25ec059825717221a142628d20812300144b880030226249c4c28d1f016225d43a6897a811f000c04682b51309023603689810226249c224844b131226342d2810480f3000c2258d1f1d8d01b600289710006044c223845508a6261468f804f931a013c4c4400783e2000c03e8113124e094c126800712f609944c58d8d0b260b8c4c04007800601f400380b10f0e26144c684470b4a260201cc00300fa07c4129824d0caa044c493804706523444130897f011a25ea005c113124e011c005806d12ee00e4129804306520cc4130897b03e2015601e808d12fd010e1298b82807300144b88113124e04e400289710072029c01c80430cfa1bd4002897103762624005806d12ee015403c83290662023c4c080031a3e011c01e897f073e0f6c2598ecd03c22632047c0031a3e00144b881bb131206cc4b98113124e041434481c480f3000c68f800b00da25dc02a897b170609b430d898a80db044c493800512e204e4036897b0126002c0028971000601f40898927000e01e40d981bb035a25cc4c489751a3e010c33e8b9b011e2604775898d1c2e0c741c58c130275023e001800512e206b44ba8d1f03762624005861b0c26043412c4043800602240898043124d01e604980398072000a036c00512e2000c0448113124e02b44ba81ad0dbd01560028971000602b44ba81ad0073022408989270e0219f4021400b800a25c400180890226249c4be81b900aa25ec0568975026600e44bb8327001500e602a897b00722f2a02ac0390226249c036825700aa07c44bb406d800602240898927000a25c44be81b917822e7c380867d00da25dc193828680db00e4002897112fa06e400180890e0219f401f897f00da006c0f8800300fa044c493804704a2092c2bd801910960e9c4c1826d13022f9c4c5406d800a25c44be81b90226249c0018089176900fe0898927003e00fa02ac00300fa044c493825304ae092c4bb403f800602240898927008e001c083803b1a3e015201cc97d000a25c40dc8113124e0c7401c8bb112f500f60f88d1080171c045d0867d000200f2002c0030226249c00280ad12ea050c04b800b1736000c002803f011201fc03e8113124e01b418e865700f225dc048825305d6304c0478979060e0264163898d16ca18fc79284d11301026603c897700162e6c036831d0122094c609897900060014047803f0cae025c056897501121c0438681ab1145024603c89770226249c12d8090812f000c6a98004812301e44bb806d063a002c5cd86dd000600140568975182625e4047834f012225f40d782c506fd024601f811b00060014056897506be067c3b6408f80f225dc0058b9b00da0c74609897912b6001203cc06d000600140568f0c80db01b403c897680db001c023812300060014056803f022601b400586f50006001405689750162261401f84b30112044c4938047088e024414d83e1131a260c2bd8df312f20afc37c81b1023901e65e5800480db059426489808017000c00280ad12ea00fc0448113124e011c003867d001625dc6a4865300f2261c26181fb011e2f3479a806c811f000c00280ad12ea002c764897680f300fc0018113124e001400589771a92194c33e80ad12ea02240238145175e25fc5e581f100830cb4688400b8cfa044c493825b0006001405689750112) (ReplayFast.packedGroup 6 0x270c0ac802113f1044603b8073025a0442013ca67026e0f8a003c059005209ac025807d1dca01340f8824b00e615ec096831d000e12e41984007857a0164014826b009601f4772804d03e2092c19983f10542163432a831d015601fc03d8b2f1e9e30cc16483290b660d4c1c78341071a009c1d283ab06aa10ec1af853d000d0d061358029009607c403e8ee5009a092c1ae833285930af416489b514b62abc010815913c90166135804d165e016416482bd06820fd47058155155d0fd61358029009601f4772804d03e2092c1998b2f143a0d760ac83dc8683016415e802904d6012c0558b2f1e9e139c1ae82bd059209ac014804b01562cbc7a78e0b155a151452d405984d62cbc7a78059143e299c705839315650166135804d054201dc7a782bb07ea0164705839914e501661358029009601f4772804d03e2092c199858d0caa15ec0558f4f186628ec4cd8a27065216cc0af8027074a0e741d58a350682016451643f582aa0e6450643f1854209ac014804d03e2092c18e8b2f1e9e30cc1c383f107b60f840aa8a8b07322b221f8c3f105860af452b89b1154600840ac89e087e30f8c15b8aab136629640ac802113c50f8e56489bd14ce056401089ee87c32cbc1ed83e0870f09ac014804b00fa3b940f8824b0af601340968b2f070e0f6c1ef83e1942a0adc50f43df84d600a4025807d1dca07c4125804d029a0f762de8cca87b72cbc16482c3057a284c7058a9a870f01dc0398111863a12e41c3811086570cac55e82c3153d0cae15b82bd154d098e13180b9173a0cac34e8ae913821a2c64d426394a2293c13189a087430e842d94331866204420dac1bb097a3df40da43d9835a06e453543a58c7e0ed401343a3811e0d8c0c343558bb20d521d0cb1506a6043a003cab9156a2b1c55f8ac11496108400343958cae13846d3863d071d0e161cf838481272bfc0498b00871f17d45eb438d9376298c01089ec84c712e4131438588aa2efa1bfc65506f30bfc19d435d943627f42a28a1c869b0d340e1435593ae0aca1a9c63f06a3124c2488018869f00a4113855515c10d361da88e682a3264c0a88995085228ca1a0c68d177a0f74517854514050cd601089e886570cac08543338caa07c46f385a9044e157c0e1433188aa0e1a09bc137065712e41c34327829a02ec5d68124864700fc2328cc284e70a3c159418f87260dec1c8818f13a906de1398db50b32005c0db807d0499098e1318cb31935022e045888c850f0a1c3ef431f8a5622da188c5630aca09ba187c4270842172a125c04b00fa092a013c0271ce90c265b88b7b03f90bc60fe8e8319dd032606482670f490bb631f831b01823442175c2ff16f618fc2528c62853700dc0f882271caa0bfc5bd8d1101c2318a132c265181a0a6a174c6370c7616aa171c43d1b8210da0b4c1d509da05a2170c185030638ec065801501060b7e1f784e485b319042f242d586921dd2169c46f0c450b2e1f78120858b17b42f588d881a31f643da87ed01a2219a07fc015002203fa160c63b0c72047c06642b58f1a0ad215fc2030422006215ccb5f1d590ad632b8b8b0efd027e04f87b301ae1e2a14fcaf114f2150c57542918a421fb2143c37d0fb50a161428a610c222a12142c61b0c1e299a141c1d91c1909ee32186450fed09d603e87b712ad09c62638cab19e50326064818484df036c0758018836b114c7ae409b813606d209bc1371d7d099e2048e8084cb113449a4263888e31aa059c6530165097e0148ed2800b02c4002425983ee397a04ac0951cd1095e3298dfc833b11943e7410d833a0432128c30b0f7108ee29182908473003461b42379686374421e42358bb2177c2348e02846700cc5bb423186be01ec03e885511ba02f449e41c5858e0712116c6351bf508ae0f38df481ab153c02385b71c8603520fdc6ff018507e6242888283df190c66741ed88d6181a0f4c3790bde1d4a0f1c6551d0906c60d88b0906c5078606b852483af00c421e41cb8a2a21320e3cca317ba31d20e2c4550b0a2c120e1ce0501d22dea0dfc6410c8622aa0dec5df0bb20b5c30441b389c202ec2e640b586760cf416c80b483630b6412841af83920e320d5c2ff0de106a65bd80e90d29068600485aa808f13a4023402b8aae00e46af81f3005e0abc015419f86e60dac3e441758c8633a20b6c17f030a072c285416b92ce108c4b24151932628a20a3cc9107d9003e007801301f1051601a8c62828310346588479087a18ec09dc03118c504ce5a084471b4504c60d1802d034104ae0198eee809f0a0402741298182394208ec48709120a9208cc28f061e07fc735411385fe239c1a0410f817a0602086c0a1005a019a084c017052e0a7416b8dc6820f05643b5410580260034112404d8052013206ac3bd0ad5034e1e484ae8167157c1f485a8814f0bfc15140a586ea0dac3ee409f81321fac06888648133034c06a87d6812f025c4e681411281025e09881391271024e3088ac28123183430c86151599023e18388fe811b02142ed841c80f301e45048139129d01e60a18135128901d60f1853a80e30204126406d81622cd202ac1470f8d013e2f18552808f11f41de85230935010e0e8853a807f0a3c2ef403b9abe0f0400c8565052a00e620685de8057019403e80a508f20a6200dc437087e002e05280648013))) (q (ReplayFast.packedGroup 6 0x6b40e88663118e199445e8d9d026e103401c835f0a222f64442863508d6050201cc40d007217742ae8c60835b198c4638665117a36740d688a908e211bc49281bb090a37646628e7102f60d7c0f08d730aae354474d8be083c313bc27a88b71686049449084bd121506ee6ce8665117a198c46381ad08e222a42378925116204dc2ab81b509ce13a42a088b7121e122c3278d2909be070474d850103cd06d6454846f036a248a0dcc03f106d06de40088c51b3a3a6c127887f045e24620dac663118e155c33288bd0cbe33ac670850a835b33547048639035904de46088b1115211c41e78136825711ac1af8bd880af05e40958cd101de015a09bc46f026d06b620680391cc2143a0c8c3511b7e0062095c30102f238240958cd91dd1060e21588a482d70364152414d840a0a942b18352826f0ef448f412f9276069a088c3c10951042e1af8182820703bc3d340c38176049205bc16b1259026e4a381431415022e09c813512a101de163808a80e711f40f740598a3a20ba02bc63d06a20a541b4404d8c7e0d846a3404b8bb2177c16b8d46805311bc4454023878e36ba003c4f30c9e3aea000c02903e209ac025824b009a01f403f8ee5000206dc2cf8007074e1e341c783ec800f19541a782ff1922070a000c1f1005209ac125804b00fa3b9432a804d00f600042c9859d00460bfc5be83530c7e2c34003805706d20bb46388c7d1951015e014804b06fe01ec61c4007805207c4135824b0046001c0264023965e09ac014804b00fe000403e8ee50b2607c4125865500f63d3c0268c3304422cec303815909e624f4159828f1b2e14ec64c8ccd0045009e0f080d70e31008e3f08021831e267a003c14d16f500060f8802904d6092c025807d1dca19542bd804d025a02ac03f807b1e9e30cc199858d000e009c00084e707be0e54010805700b2008c2a28a008047008c2a2898e80b30c7404d81b509ce14ec4d5802315d9015e27383950af604b418e807f00f6015c50281b50a762a0a02bc4e7072a04b4044807f00f60c742a0853b146e2c0425c84551751008601481f104d6092c025800109ce01f4772804d06660f7c1ca80ab00fe01ec7a7802114f6150429d8af2804309ac5978f4f004229fc3098a5e80431514000c26b009a2cbc7a780010042056455c839914f90086014826b03e2092c026804b00fa3b941ee8332800309ac014804b00fa3b9402681f104960ccc7a78b2f011202ac18e86550b1a001c01380210002015c096805913b62a1405b8455174206ec1ec8a8306520d4c1c7849480b309ac026812d03e200a4125831d009602ac0448b2f035a0e6456289eb08aa3aca02bc15915820e64540402783e215dc175822680030084003802904d6012c03e8ee5009a07c4125857b01122cbc7a78c33004e016402b80c30df62d3c0008159073226a2000c31d000204bc30989ac80af07c4135802904960134025807d1dca111c19985bd00ad01660f8826b186600a4125804d1e9e2cbc025808900fa3b942bd80070042009c22383330b1a1954096831d004601640ac807313b202dc5d081b9037629a453b83290b6612fc1a9849480e7111c0d68ba1016e184c4f940598c262bba02bc0210206001c1358029009601f4772804d03e2092c199858d0caa04b418e80891e9e089c66582ff16fa0dfc0ac83a114ea29340d68bb28047030c01186f70ad21a2c34a82a11935009e014802702b22b245318ab5035a0e12013c12d063a332c2b48027000226944db81fb025d009e223802314ba279c0d68eb2804300a4135804b00fa3b9402681f104960ccc2bd80ab165e3d3c6198027004201644fe8991143628740ac8ccb139615dc0c88a1700ae32cc06140238852008c1cf80c30dde0efa02cc26b0052012c03e8ee5009a07c4125833306ba00841358f4f0732281a013cb2f04d601340138a1902aa2ae2013c26b1e9e00841cc8a02804309ac0268b2f1e9e382c0aa871a800f09ac014804b00fa3b9402681f104960ccc2c6831d165e3d3c61980070656009c150807300420164705815515a20aec55c402180ee0af44e08af914fe00840ac89f480ef2ae452f89b902b20cd2039cb2f000e0cac1358029009601f4772804d03e2092c199858d004e02ac03f807b1866042c2de81f109ce040c1ca832b054201dc03983330b1a19542bd812d063a089c14d82ff16fa0d341a9863f161a14f4088826315e9044615e8a49156e2aec27d88bc8217001c014826b009601f4772804d03e2092c1998b2f0b7a332c0a6805994620af450c400784d600a4025807d1dca01340f8824b06661634003810b004e0e1c02c4027805207c4135824b009601f4772865517aa0bfc1a9804d16fa01ec58c80270c7e2c341b24059965e09ac02683db07c2055402c410b805207c4135804b00fa3b94026824b0666163432a800717aa0bfc1a98b7d04be15dc09680ab00f62cbc7a78c3302060dfc2d98b0d004e0e1c08582c3057a291c4d88aa114ae2a740c68c1900ad042e02c815916f5016656482b71555009e1358029009607c41258bd505fe097c03e8ee50caa360c5b083a519ad001e03b8073005209ac025807d1dca01340f8824b066615ec096831d01562cbc7a78c33054201640038027022204dc1cc8a8b02b2332c4ef8577016e29e408581fb83f61a9209bcafd150a) (q (ReplayFast.packedGroup 6 0x22e045809a87e317bc3c243ed802a004407c43e386020d4a18fc31f11790f0625380d38782034a1f0c63b07710f7e43e85b710f50f7644c8281108507ae18d803303d507a6695873103d10f6e45a84e9115d0df6650837c861b039c137828d861a0a341ecc3691c62043a078c8710a31034e069831a81bf03c406f8cc887af24dc4258720856f0adc07c437386d60dcc40f43878a2a1f92069c63d01a507261c38cba83430b340d0410b8392042a1b6c5eb18f10a9e24382a6838f198c1b640b98172071a1dfc37306d62082147c37306d62092080c283082e020c080828e874b0bfc32a8245067a047c13f82a48743038415243038a2a1fc2069c30303e2034c3d2439f8c96147447082810a2a225a1c6c4031da10e1e030836683db31140f68eb486b701841ad43859c0a004c15242f78abe23e2144c2b105ed05ae0b58b7082e3178c40140879bf232fc0b88289010d05ee0bd851086ff180c13e418b939e062c4d18a4086fb040418d4103842a081408143758c7a0c142e641cd83a2073426e41038f4a040c18d436786e20dcc40941af8602173c0d78b5a86c30ef4217435f91ea14ac477435d8f4a07c418d424f8906142c288824f0a623aa21adc36b06e6208a1aac07d048613f20dac30116e2081410a80d906de06d21a7c36f0b550d3603f82f286830b4413e43358cb2069a199c5551b320e9c73143318a3a14843e940b58c7602d2163c48f058d0cae2a68e3c863b0d4428543178cae16d42ab8c7d05d6084c10382fb1b4234441d5830700950bee103821900310bb64e88866814b31c46784027893636f4052802685d7155c3a0401d938a25ac51e801d14a906364e28a55031a2a1a173c11f01690a2e126877905150b263248336804f11fc23e88690c5e11fc23e80270fdd0b1e32b8c3c858739ec15942bd91ee14ac478415f82c23d3c0af42bb80fe020c0f342b796ce02fa154c81505372d9c3a0429380c2158c1c74225802e0044112429189061392147cdd908c60a0a100c2010bb90a0e2428dd684d71fcc428805311b1098e03d807f0a71097e03d82fa806300c40d3424f890a18fa125cb0b0ff108be0a9833c83e303d40f84227844e12ac25483c104dd089e2438b0b04de0f24258413b886e04ec21e419f86ea067a110cdb9095507ee1ba828283af12140eb41f181c200620d0c655059e0b440d041e186162dfa0ebce9d188107562f68e9482270d4408941bb822a00620dcc251101506de3b38b7a836b04a475041ad891a0f5a0d2c301042a2d6c5b88195817a03e20a8c51d05210506237889e826f224c1be887e826300dc585412f81da2dea095c07d166102de0a88139016e24c42108429125d035e09781a480eb35cc662406d839a1392026c36b06e6207201fc439117100ee64b8cc280730d2442d402b93a21d4c31587310add00166ce8665117a198c4638039000a1214015803b007e013420985071d7101362428557007601341b38c2719ae144414a82930e9e11ac0be80190c1216841e283b8809b05e438a84131d7100fe0028665117a12140158663118e00ec01c8d9d1ce20644186829506c500ee1e68e588057199445e8005090a00e433188c71b3a00ac2068cd519ba1c540be83670076013464b802d01a500ee01d83c91abd00ae33288bd000a00e433188c71b3a22a4238846f005600fc0bc8715055210442098d7309de3a0c70d8130807f22a433288bd000a121401c8663118e36741b387e1106e014c483806b145600b4257402b88e222a42378665117a00142428d9d1ce2142c6ec89251ae605ec0f040058072198c4638665117a3674002855700da10342ef803f052a00ac1e583c306a200640be8cdc80db198c463800500723674454847108de01b403a83670fc220dc0298e0f120d01d633188c70aae199445e8d9d007e0aa42818ceb0c6e17042de81b680db11c4454846f000a22c433288bd1b3a24940da84ed09d215043d788b7121e34a4003875910020b9c48e40058072199445e8d9d026e001403a88b1118204dc0028d9d0cc6231c01c8665117a103401f83670fc218a433486250cda01342ae88c50b6e01b443080d70da60c5a036cd9d0cca22f433188c7026e001401c840d007e0d9c026863319ba20dc3f08cbf0e9e05040ec82e5186201b4486404d99ba10342ef8cb105260134235864d0c1100fe68c852e800b198c4638665117a10346ce8e7119aa382428786390fc205ec2ef8cb1007e0a54149883703220764172800503ae11e2002c49d000a243203ac63d0a0a0d9201cc663118e199445e8d9d035a07440958485007222a4238819508de155c03a8ce7095200d41e28e830c7e193c326853b18c2104466b403980720d7c66e41958cca22f40958485035a074433188c71b3a22a4238846f00ea35cc67384a90e2a1444067803507761f840b3817d192e06540dc40758cc6231c33288bd1b3a13bc27a853b0f5e104438a87e100ea0754487412b835a074433188c70cca22f46ce81bb0aae07c42068039025632c20f8c663118e06ec2ab88b1035a199445e8d9d115211c423781f1124613b427487af116e122c32780071d3636140db835b1c2e16f42f441f1915211bc2388663118e06ec2ab88b1035a14a433288bd0cd6189c2738b170e521c4424d83bb18fa36ac2e0865d18c206dc28185d88377) (ReplayFast.packedGroup 6 0xa92045c285011502a6208835f150e04d451e408b922a093a03ac081089e0dfa036c51d0ee501660e0841a80ab0154510813912bd015609e8149127d0076107801d00ea069403a801d00b201b418d863700aa09e43304055842a1e9418286370c7a07f40f2866104ee015438d862106ea1eec1d7816d003601ac083405583fa079402a8c9d02463c9c09b8ad880db01b459580a904f207f40f286610c9e01e6310871a80db07f40f2808b00aa1b9c10b8ec1042a03e45b380bf0c9e18843bb8a6c80b301d400e80bd063601645958c2d00f60df40fe81e50399016610a87a5060a18ec31e8205042e01e4064843900b2019403d812300d901660f2810700b22722083c1fd03ca1b9c22b405989ee048c622810700b2052a083c5bf016501e610b84f7079e01b43278078817b00740fe81e5017a2cac08380a918e204dc3f081d908a502f603a806d01170c640f54075803a022c1808b71035e081410b821501c207c4040808516160a5c05e811119da01d4688864f0a7502f605e865b1af102f666284ef0a75022e00e8205042e0854585835d002a02f4595827900f6048c1be808b1d8201ec0f286610c9e05a2045c0bd165601ec1be8205042a0d7400a8123003a31c40008279165e30b4585821703fa07940a1831b05d213bc12f842f030a063c0454143802a01ec0918c7100fe079418c81430c9a13bc0b4c25f085e052c0fe81370115050e00a812303fa07946488d79069e0a0c5ec8291026e052c045c45106be022a05ec205042a0d7400a8b0b003a07940a180bd06360a9c2568ce70c6e01ac0c283a71392173409340bd840a0854585821703ca0c640b48055017905a600a81270c9e32440bd4143840a0854036835d002a13bc09340bd9d82052a045ca23026a29ba03cc271099210641dc406d83fa0794036401d841e0072036c1370f5e01b40a18135127d01b64ff8139129501663f0834502d221ca00ec21500b201b418d807901f2030405e8cdd002a07ac10b820505ae0794129808b1d8206cc6778365036201ec4448b8503222cac3108055003906ce760821501f2030400a8201047205ee32781b2811703e406080bd19ba005427b864f0846095c10084e5164e098c032844080db0c043d281090889016603c87e3042e085410281e500b23b040bd806d0c42022c3d28019063602f411c8cef00f62cac02a81bf03d108e631081e503fa04dc5108a6d026a1eba045c06b03ca005407c831b16e20c2431e808b08660612036c217042a01e402c817b1d82081432782390f4a006418d848f017a095c10081b280b3085c215821500d601e43f1820509ee01b411c87a5084606fc0f48345000a016440c425799de020c44482de849f19042b6420187de321c39f8085040108e610a8217040a079400a856301f22dc411c8b2b04f2000403e8257000508e60df800508e2272421484170f021ea43d083610ee101b627b81e510c607ac11c84c906020c64091806d039b04dc4cf87e083230bc43cf81cc82f707ac11c863d0c6e18ec18087a5024e112c1ba408b93922cbc38d4079840a08541ae8563002a2c2c10b824f01160c045b8863f00f22cac03d825f03220a5a03cc0150ac62c2c03c841302f6064429d846b0bb101e600a812703ca14cc14b808101062e1403c864d0d9e06c43048dc70801022e2b18215042e08140458b2b04f2000403e844d0c9a16bc5a1804a889b158c001408b888e005409381e501160a9c4e4806b0309111e00a8432811707f400a81270ac6079418c84470c7e14cc03c86e7089901e6326853300f201541af865d0115093e102821506ba158c585824f06023a2a227c08100f60bca14bc18119dd0a1e4318b9706c9093e1ae801503ca115418d82a70c6e01ac143824f030a2724595807d00f601fc14b8539089d093e2b18413049d061637381fd03ca061422bc99f0ee10a1e1ae831b002a2c2c63f8e450f761324256418f831e0a1a22ac35d0ac62c2c18c8e8a80b3096c02c88768523048c29c829088a7296c539861314d51146512813514e1113e31d863705220ebc1f486090bc11136367877714dd0c961f988490649112e1d7804a8893257409c8a1e888f104c14144458c7610c43d2443984ce0062001c297000510ce209893280db18dc31e81d100d910c620585de885f20d4286442b8bde17b42f5883a86bf0af42db835e8853050404b87a282d321dc0b48878884f029463882e284b711bc43a418b8f461ea411d87a0826724a412d818a803f007c099441b9856146c09144198832005420d44238aba06b646f81ad003110766c481bc86470c8c62343c18782211a069c0f301a504c61e78c4d01e604c4255405d88e22d0c22d843f00ba11da201cf2708e2005420484330806061c725441788de1e82208ca89026a28fa206c03707520d721fac95b07e90c965a1832488031e043c887a11d0e1dc20e2c533063e2bdc4b58b03152e096c0e2414b8f5a1dc43d487ab0f0214840a543ff88160e121fec635077107a600287ab0ee21ea40f4878085af0f3c1ea83a91b8e00542b185df05ae0a5c07c8b70864b2a442f0401d863e28f454b83250039000e00185da87f70b5c14b432180060c821fac3211852000a190cc970bb500d601a83d484c3098412a825b12b109864aa8261151d026e04d83250642288204dca0f1525)))) (q (q (ReplayFast.packedGroup 6 0x230201fc0590ac61764083801d0752211c01f84e70cc218dc3278cf50c4100fe08380590ac6029400e83a9108e104c464889b00ea083c10b88c911360054012804d007e033c06b4075842e211c0088015041e013403a803f030e033c774410780b2158c05283a9042e104c2da801d108e232444d81bf058a083c0268142807f0b140df88b10eca1c5c01f40a58b7e38d202cc01d00b202740838103074e06441d380a5086d041e00e810300b2005c68d801d08d2041c30086070b223b04168835504fa083c072815a820f0ecc04e8469037a0ec41d9809d0b42083c02540c98c6e012a04ec3af020501660838059003a085c06486010b7e193476083c1034a00dc1ea801d00b2041c06486010b7e19340d28037047e3b041e0857b03fa00541ce83ab075a3b442d780a5010a110c23583d7030a142c0d7812d1d86000409b831f15b625845698ae31562027460d41af83da13da0d2c601086e040c22f855f1da1032610b8191006e034c1ea8017075a083c0644191998e063e081817b8ac60424218410780b20074081840b081218042df864d020d016610b8059003a05ec10a8cf50c7a18ec44183cf07721ef20c2c04b18e20bca0bdc21700b200740c2817b006e0f3c1e9835901e604745b983ad041e0c6c774863702da069c36c804b18e105ee08180150022063c760866102f60ff20c7c84701360bdc27b4185841e16fc0c1821700b200740c28037079e0d6436c80f3023a2dcc774816d034d061610b842b0b7e16d400e8847000a1d1402681491181060e03e807f0c1105b6362893b1c36142a04dc84709ee026c18d821501ba05ec0b6810282f7325c300409b8c7a18ec04d415b804a056c0d3409b8772040a02ac09b00aa1e72056c0ad05b60d02056c609069a0dfa02cc01d08ca040c00a801100b2083c072817b1d8202b20bdc01d00b233d4072820f0206004400a84651ada13cc0bd8ee91a06060c30486010102104c0c341838c6e00547688e010826000449d815c82f7016400e820f01ca040c008801508ca16fc056c6090c0201f4209806901ad0166107801d02060ea4423846503fa016427b80ac82730d6c1df828f04760dca091c641027101666b6801d020601641d4816c80b30074081863700b20dd41d4884708ca07f4056c6211d82182459489530e35016602c801d1b920c642164059803a040c1d4884709ee18dc00e8103076a004400a84e510c60164091807b0809014e71188ea803b060c0568053003a05ac107817b030a005418082970922142c29d808508d6371c0d7418580a600740c1816b041e020404181af0ac6061432681bc830b014c00e816b041e02b40c1830116e22e145f28f27087505ee029801d042a05ac056820f0c9e05ea0c1c0ad00a600740b58015041e0c0410a83ff081206bc040829682f70c046bc8be5003505a633288e2828722c44608b4702f500fe002856303de05d46a6847b0772104c01f40ad803a014c107816b002e2dc410b8b6f0602050c0d88169015a0ecc39f8c910c9e0fcc042807f010608d40d740ad879e10ac3f180cf015a056433086350c66193c1dc83f71162190c00287cb0ec61d94399870b0e2e23040bd818518f2060a0c2c3bd19ee16dc467417b82f615c2056c42b00ea09f400281bf0f961d944588717030a1984327822b015a37d20c2c00509ce13cc25081ef08fa22841de88b282d3083c10b85b516de10ac3f18b71019e00140df87cb0ec61d943998717116205a4315849f118205ee69583bd114905b632784ea82d3001412788c0828700740298217041e10ac5b787e316e2033c0b58017060208540da855f0c9a3b041f1863f09ce11ec00281bf063e1f2c39681ef0e5205042a34053841e014a09aca7307322aca027c8bf111e013c41840bf9196231a035c8cb1692229c4574053842e2304029801d042a02fc0358143026a3b0410b884f113a067c32087530e622fd44638d271ad60eec1fb801a828732f413383848273190c48d83dd11c904d6029801d017e01ac09c860109e607f41028215026a14cc09b813d863e2fd45724139842e16fc3268205042a381409a855f020e006c5f584271c69041e2af8b55071901ae10b80530be202fc44e819f03fa383c0358ec108e2180409b810711b211bc5fa8ade820f18041e787e30c821d8c39e8bf5118e26fc56784ff119610942db88a480d7014c7078217017e07f409b806b0c02041c47d88bf0bf209ac4df41078c02067c3f1813708e20f3c2f8889d03fa19043b18bf5118e1cf456f8acf0aa20c3c454406b842e230432685bf033e02fc10b80530fc6139c00e84f3042a08142f8889d0c821d943958e05002a050c73f855f1cde103c7684053803a041c00e813d027204dc0fe801100d6014c7608217017e1f8c460842b033e1b2c0a4c6410ea61cc467c88c48273007409c813d840a08547024139803a13cc09b8217017e0f3c3f180170022158c035847102720c9409e841309220ee209ec8c103fa014c21584e7033e19043b2872b028504e62b18011002e07f42df864d027214cc18f813d15c62b6c2d7861b04d22ac20a1c31f162e22a209ec56316860ec40254139802a104c1a88932826b099c70240538cce24143ef889500a6209a083c215040a0ffc06485631c0903262ef83fb0bb102fe00e80ed063618f440d40bd888e) (q (ReplayFast.packedGroup 6 0xf6403b8087003a0334059838f04d209b42a68b650ac60d743e5842b0fc611c40f2877701162302043c20f0f9600b41808b71040a083c03b821500d61f8c10b804680d703845858c971d360072016c06b003a0bfc328809b005a04040438131001e09040f58215015a338a04dc01d0ca2085c03582ff01820404102821506a2026c1a940c1803a194403582ff0202030410a80d3824e03640a640c1890a111c1d040a5847a0904069402d803a195c03582ff0202038407a80a5005901ae035801d042e030407280c1003a085c09182a900d504c600e82ff03d60cf2060c10102460074035865705fe083c05983ed042a033407c81eb048203046718a6504021392091c06b0906007417f821709de08846b48e571cc901ae09b8123003a083c10b85f10ca2226c0cf87e3026219842da806a826300740918101026e049c29982ff0ca218040ab814f067a09a4098831f17ea0e6456541378246040407681e50eee04c62998601063e2fd454641238202048c00e820f040a085409380d90262090458c8c97064104c606c865105fe0ce45b181c3192e35e42ef41278ca20bfc0f5833d04da13dc52140038006021420e4123820203d400e80e1192e0bfc1028b0b1d31043e13e844f179e0cfa080cb7b0039019631c85631aa900b60808d790505002e72e802d0016019421b807f1c9904263db8338820f35ec09d40e5840a336c053811b04820004324815d0536034e32b82ff042a336c08d8a65071e04a400c83b309c902b61a880ac819b085410282ff0cae0e3c19e8563023e0a92059c2ff19b6029c08d80b30482005406c848f019a05ac66940c587063a2205ec241015902ce10a82ff014e08f4058cc97071d02b66698a650a1902a664886f2813b036404e40a5840a0d4405e409d822a07840008160813739cc6eb408799b6029c1208a6519a633ca03ccd731cd901de5ac810f00d3020414c8e30806b129c01a405d8162324c77982f2808f06fc002842b0ea61c4c45888c11152011c45b403587da00d202ccd790031015e10080570ac60c9202bc73f04020ecc1f281bc80870d44286403f83161eb200fc0d700d201ec0c3401d803a007c0818301041e018401f8217040a33d45b88ecf0086015c03b80790362016404385331b8e0a1c1b2805d032e1884054408782f21244209851080f33b0403bc057003e00741808cf51d9e13da02ec5330d9e26bc3cb87950f361e4c06a879880b3140464984fc80af007c180801d0206015610780610ac60172021c01f003a0c041078061020600fc6e3856316e233d4143839d042a0814767825304ee09e4136805500ba13dc31080590a0201a403c83f30086015c03b4079810a396a03bc533038a0c7c4cc8af7152e2c0c03b896a80bb1234745405986ca065c38d403f803a007c0818301041e01842b18215040a33d4767803f00aa060c59580ac80ab3b040d684f6807f007400f8301041e01845b885bf030601541b28087007e066c22f8d5c80ab311c16e8e5a807f007400f8ecf042e0f3c2df818304ee040c180820f00c2158c5b88cf506ca0d8c0438197033a11a404d88f900f1007e00e801f020500960128b32803f016400e803f1b8e01741078109003e21c404e80d3026e2fd40fe8ae7118207f409188b100aa16dc67a88c3112220cc17c8356813b016401f801d003e017409b88711182371c5fa81fd10e2211c1078ae700aa33d431b866109e6029404e89d3086d02960848aa51b8e06441fb8409009a231c1cf8d6a80ab16dc1ef83450f55007e01f801f0786230402c803f1b8e0074107801f01a60eec2da88c7009a22c428e82d8803f085c4608059007e371c02e813703fa007c5fa8ace803f007c1d8801d013a016402e803f1b8e04dc0fe805519fe142c09e405583fa04dc00f8059007e371c00e820f00ba211c2da864f19222fd402688b1063202fc24c89f0803f07f400e8847007e01646e3820f026e017410b85b5083e005400f819119ea09e41368055014a230202ac12709ee188402a40a583fa12cc5fa804d15aa2b5c05f851504c9007e00e805900ba00fc6e38137073a07f4129840908060294259827917ea258c56a8acf003e2b7a052c05903fa14cc09e405d80b216fc059803f003a157c052809d074e017421b403f818a00fc1d38217003a211c04e83b1002e01640728137041e37ac44e847103fa0a74091874517ea01340c2867115be144436d825b02ce0bf401440e5807e0ecc00e809d00b21762062c03f018a007402c83e707d20e9c42383b30022193476085ab09ee090c10780e50cb23ba40008d0502b90316107801d00b200fc04e83a7108e03143a2801d042e211c2da8deb113a0134035c06b118100fe10b801d00b2050c098803f075a02941d58011002a0f3c079820f07d62dcc441816d034e009436c828900fa0dfa01fc131028600fc00b8059003a211c0c8820f19ea0a7410b81a5020e198431a86330771041e0fe84f7096604dc5fa8107030a23044588ad5159e13e41de8264834b157c0524131803a085c0d2865f0261069601f801d042e16d4423820f00eb1d140268074832318f41f0418583fa11c45fa810715be2b3c55288b11182229c21083f91051050e1078059076e029410b801d0752211c1fb803f020f04dc0fe8745009a2fd445888c11ad6229c5674075817e) (ReplayFast.packedGroup 6 0x1f8c1274047814a01e413e844f008e19440438307067a08bc0a781a6810f2f3c19b814f02a6069a03cc5690856006c00e85b50cba16fc03c803b19f21ccc3a28087060e0cf4117814f1b361c3c0a480b50cca2352043c64106ce1d8c33380b5111501e6273870f00f20c1c19e822f010e053c6cd40878ae21cd438b88c9010e2d2203ccd9d0e8a2d2201dc8a5077a22b200dc01b011a00ec06d84f5017e0afa01dc0cd00360234075856900760c1c27a865101ce0a341868b0b17ca12a201dc569019a006c04680df007637ac00e86410a4e227427a8e8d00f216d406287630e66035c24384a90776038201dc0db01d60c4406b80c9060e3304191803a8193121c00e85270192031427a8e8d0b6a12a41dd85eb11362d2206bc0db057d023600d881b0912121c15f401b81ae03342b48107021203ac27a8651017e089c3c6823d06720cf408b8e3b009a2d740fb81f3094a0e2c61c808d0035042606680d7020e007465d830309ea194474684b10956089c2da83bb0c7a08f419e8e3b16962d7444d4107803a15a432881d681bf13d476040d78ad210ac066801d1976190427a8e8d1d8216d406f80cf01d6039c06280050ec61ccc67c80d710bd039e242807919da395c74d40df89ea3b0474685b50ad210ac00e8cbb19ce206c25886390c7a121c1dd8c4d07a601140b28161057638ec20a81bd16b222747528b4881a7121421740cd819a080c1088b0b110503362f580cd0b6a3a32066c0cd003a15a408380d303f200741b3889b0dd20eec0e58b4881a7018437480e7054e0f2406980df0702101c21a8334820f039c44186350c7a122427a86e914860eec01e82790ae21c740b2873706f6074c375839a819b15a400e80cd0dd1031629080c481af190406b40bb9c3e02ec40541038be60dda053c0a7020300740d440f9823633ec70e40f58caa1e3419c833b048e06ea055cc3318ca02ac22040c18cae0304728888681070ad404140f3848a31b45e782e91791020e1c58a6501060b2a077c74b067901ee03d81171d61039604282dd1c4101b6290806c81c317ac2b840df845207cc62140d78ea618b412740d391fa0a5476d40cd989a384a064c485088d031628f83868183005416340bf890e0442026c04d188102de118810a816b0ef445840b38c660784664409f90960c72018c0e3006102662508dbd0132027c3ba40b18c6602a408a8cc8815b18e406f84ae815318e405a40a582b2056a04dc1cf1bb1022e2f185ed0fcd021e313849b02d101de754842e80eb178c1f8402f80b6392200fcef101ae00bc00f406b803a23b2032c33d029e2dea02accc906a5013e265833c809b00746254047805e0a22016c02d0fd212043f5403588fe13c2016c47f08fa1fba00ec02d006a0e9400e4035805a1934760801d05fe091470f8b7b0176053c405402d80ca00d4081802d06020152016c035005a01940818011002e2dcc3278217003a0bfc0238a4304da041c1c78c91067238fc3db8b34808f01943278035005a0074107818f042e2dec0818b7d05fe1234008801516e6139c0278145008e043c1208269020e35ec2368f270ea210fc1c5819b0a22180444e884f037e2fd402681351db20e4c68b4047842e0194327803516e600b4081801d05fe083c0c7848d0b6a09b419e8339098e316c6bd854d0a16213c0df8bf5009a231c76c80bf038e223c1408830806b0194327804706022dc410282150252007401a816b09e602a201ac04700ca193c180820516e20854094863f00d6083c10b802d02620adc0ca826d06d219842eb80350035011e032801d0202011c05380d90149011e00e82ff020201ac032864f026209041078217042a03e42478047053501ae032802d09de120c070811105490196032801d05fe37b40354065842e00b400e820f05fe1944080806500ea085406c8145040a00fa03ac01d0202049c032c65105fe083c01680e101ea03b4405823d04da1984253803e80b309b4521405786a21024288850b02e6066c440843c808f003c32b80f901760cec1c581d100ae048201fc059003500b6016803f06022dc47678103041e33d4102821501ba00741498064807f00b4023801d041e085c6f6803f148616d403a403f805a007410782ff16fa2dec6f680ef01ba081403280470ca2013c01f8177091621b46bd850b1baa197c263810f16ea338a01fc01d005a2df45bd820f042e37b402380cf09ce04e401f404f80020424024403f919217c444e81bf007e1d743b1873b0e66013c0ed8d2b1d2a2292027c04f11f5011e0168047003a0bfc5bd80ef01ba08140584047805a011c00e82ff00d72df45bd80dd00cb13dc3288a4304da202a023c02d01e6211c08e8217040a083c10a831b081a0194064402d805a0c045b8820f040a085c10a807706a200740238657071e01ac5ad85671922021c0ca84f30de5021e016801d008e195c1808205042e01ac14d8d111cc901ae0168301003a08541028047071e195c03b814d02fa0da42eb8b88808f01ac3f1820f042e1f2c023406b805a01dc035801d018a2dc45b780c3005a2dbc03b8301041e2d6c0be82a5003a383c10b86010ca22f9419e8d79000209a4238814b17ea02dc22482e5107d01ae035801d005a085403b8b7106021944069406b805a081410a806b16e101de0168b710602083c10a8217040a))) (q (q (ReplayFast.packedGroup 6 0xe9c17d40038b82081c2ab8003060e00da005c045017e07942e08a43040e002c183802309de00dc07d8557005200ac03a806c805302fc0058651060e17041038023006e155c31c8d4500d2290c277802f01f6139c65d81e50eee155c2ac863900a600e40c086d11c76003468b8d5908da14a427283ef16aa01fc02482e30149008e00580bf0b82290c01484f7060e170432880a70c72155c6a2883d078e00cc0114029817e170452184f700160c1c05f85c11486139c65d8651166e029c31c85571a8a00a401cc17d05f500a63688028801702fc2e08a4303ca002c27780fb007200ac03680750007000c245804a80eb076c03a406d93ba0c5c46d40398eee00e2025c5c1040e19442ab82eb18fa36840254039817e1704521800b09de00bc07d84e719760794328803904e2358c29485490e56014c3b280d11211014e489831700a500e605f85c11486002c277802f09ce081c65d81e50ca2226c00180530eca345c03687170af200dc1dd80b50071014e300864300a6245a036c89b005e356429482e100d900de2bc8037071d01b607d855905820bea01cc417013200e2001c5c1040e19442ab82eb18fa344405a8002801702fc2e08a43197601b400584f6805717bc3b7400b8b822cdc0538557005620f41e3800b004501b62e08a43017a13da017c02f00d902f62e08a4309ce029c2ab889d005600a60148ea70a2a148416a40298eee14cc0f280290c8a3b2c488402b8c7200ac58e80bd19f9029e2e08a43014e15e2014cd590a520754014831f078e008c2428dd9006700cc07b40c380120aaa05fc009118102ee5fa831f1596095454c40778c7a01da05bc6430c8a219a05ac3c307961e32053c651079a128c1e287be814b272420b409d864e0cda04dc86b07e9025e124832f134d01be32a80ba80cb0bfc0378b7b041200ea02cc5150a3a201a026c3471625005e76a80968013013402c8065036e2dec07480d9025e2df4328809d0cc2005c17f80090ad2170c13f811311623bec04d409d80ca016402681b7002e2dec07480d90ca2002427384f3029e021c0898b7d013717ac3208005063e07ec3f0408d810e053c2e18660810f0bfc077837880b3011c02c407b868e216a03cc4e90ff9011e1a38860808b011c022407186d60dc43fa40658ad2013403880a700ca2df4097815080cb0134038856900ca01340388059010e0024177856900f216d40978b7d05fe194404e810116f608941198339067a03a459f863900f6377c6ed80e504c20e2c28485df07b61f2c46540878ad201e400485c280cb0bfc328806480f30bfc328866100cb04040324073868e1c8a038c5690012088a037c2ff020a017e405874b0cf60cec040812480b30024400404d801220041a587ae808f0d2c1a3878e808b1b543be400f801e00ee01d88411c56202a01dc33b067201c406140138026003400a8741049613da017c349066100ae2f3809b01a50026004801d0f5e0d24430402990b20d243d04009801200a400e804c805300ac00483bb0052007438788570fa2331c49b84591e4e11dc0378e390a7600bc54a8179016e0c7c36640098012011c00285eb0c8214743b187331a56231200dc47d062601ca004c02b077600a400d801d0ad2195412281e11d8616fc022803b00b218e42af8cfd00121acc08b8bcf1d21016673185af002e385402e404584220afc1b785af16860f9c02f805c805700740158045009b013442b40458056006c014801d0ad2011402c807906da1cd438b801d010e0dc439140878cde367c250831510b901e600e8078808b194400e82450b7e07840228211057e0dbc2d78b4307ce0ec462f8e9b198e149a022c01d00760d9a015c01b0052011c015851d0bd60112015c651048a3b0c2df81e10056084415f836f0b5e2d0c1f3805d18be017e02f8ed680bb2d0c11b843e805716fc76084e71d86091432886410ad200ec02e884f0a3a00aa02ec55d02f6398a023c01b116100ee2df8ec1048a194418388d71cee0e040aa8e911bd201746928440805700ac31286271aae15ba014c01b005222c41de88a8805300ec00e85eb0052011c03c85b706da1cbc3a48397014901e61b8885e80b30dc4433404d89e6016447940478ca200741228ec10b7e1f4442b83071cee08bc0a78155034e0ac47484029803600ec0148745008b00145a4804709ce0232014c65108e215a41e782451d863b042df81e109ce1d14108836f069e16bc2348147060e01143338029123d0116320802b116100ee00d804500b200ea023c5b5148500ee2b48ec10076046c32b82a3045a374c37988170022013201dc569085600743208047007616dc00287450e1e1d8c1c480a505ca20b441580d51051011e2b4842b003a1c3c521801d0b6a011a022c01b008a09142b4842b003a021c01d854f0b6e01e2052c2d31151021e273870f0e8a023203cc745000a1c3c12740478c8200143a28a451066040c42f40458ad210ac00d804709e6021c32880450fc6007465d84e70c8200143b1873300f202342db803a811b190400287630e6600ac2b7854f115901e603c8570808b02340228155045a0132046c1e104fa113c0d082f300fe02341838147194d023603f81a112b61edc0bf80f30e3a078c21784e2810f006c2df85b5008e1f8c00e8cbb0ad210ac03c8005169101e6002803b0a9e) (ReplayFast.packedGroup 6 0xca41d38e37002a002c17a82b111a1005604f817302dd002e27a8ea3060e11c4273812d002a002c15780fd12760082005c0151136002c238818900a2311405b83a3003e215c18f8ac30c2e2eda00ac46f0c3a3b52003c55500c621c407e801901961fe2000c025000600140068001000e15e410e80b0800f000401286510cc213d40028003001a082c0178ce1002200540148007059e0bd40ef87b7006202cc74d400780520054001800d000a00041058025005e194433084f516be0eec67084e7002208742ba8e9b18b61edc5bc8c65013e09740058855113601c401385ff03a60abc0ae8051019e05c40ba800680530054001800d00020094328866100220cdc0aa8153029e069c158825d10010056001800d000a00041058025005e194433084f516be0eec273812d002206246a5824d10821de46a4803d0102021474f821d065a14ec04f818708e2005400f8029057a024a014c5b91001007e51c8aa914a602e456e401589b6024442b8517028100060008025025a000c002801103120034150865f0aee00541678bf305ea32146f2807f03be016c0c987b704be07fc30f8bf5063e00d4580854515190056006800100060014008865f0aee00546198f4f18ca0acc78581a2802b00340128003000a004410588410dd200aa000c025025a000c0028011031200341508651005a1ba4105821d0ae6007c00a865f000200cc5f982ad0562014401440019866000404e81a680670034002802500221ba4001821d0056001400180110ca2082c0068025003e05940b18117006611c41ce812d00120a2c1268779065a02141a98d790a762fd418f829f12de2bec5808421012a19fa019c063198e015c0d1808f1af1005600a8573043a082c3748651025a062415081dd1e9e197c019870d00562fcc158809b00532fd4014803592da2f4c4e3402980e600a2019c20b0516352c12687791a92021454a82b31c7214ec0cc810d00860c7c5fa8b0113f62bc45818497028100b62bb8004805301e43fd402780e209ec0ea8804802f00043db871e8023000c002820b000a004432a88d3002e13cc0124017800a004432a88d3002e001400885550caa0094001800d09ce36ac2de83bb06660874000802919c20ae45af8c8b1d2e3a6c196893302ba074c3f1802d0a961ca43888027000d00b623788a8805319546d585bd06660004124821d0aaa0f0c05a87f9003203d41a98b3f0196031c04b8cd906d2057415782bb00ba3a3a00bc005004a005c0014011804a000c002800d002e0044422830b1bde008e08d84f302bd0086010839907262ab2010ca61072229aa008c0290ca2000c00680050046198401a80210e1a0c1c1c0801118663794139821d0ae62cb4300835304be02ec4004011800600340028029002219440118661006a0084183833d0e1a0e0401281e108e2005c0968009043a15cc6f7801f06a605941ce8d790a66046418f82bb184618045fa896f15e22bec5808089084219fa010c0250ca2000c00680050052008c01a81e1002e37bc0af8003000a00340128017005219440118661006a07846f78117195600b46198b39165a2cbc12f87b70e3a10bc01080330d9900b60b28759005720040398260804719440068023060e00ac016833c8057352c4208362804700340128651004600440018005002e00b40548579043a007c07f815d00562cb201acd4b049a01f416682c2805b009408a80110006001410e8cc91d6d008e0958153006e09346a140118ca2001400885770cc100460018005004a005c0148b5f0ca200441838d108023000c0068005004a005c01482b9006e00440ae82751d5500460128003000a005c0148011022e2d7c3288003000a087403b8054802332ac0128155001a00dc29384e70006001400b802916be0ae41dd87e30ca2226c0118011007200d40168041014632dc03e824d0aee0972020c041026500b63f1802d01160d1c176403591360eec01a403980460eac1d480050ab200446558003001a009400b802905720a2c20e8cd718b601fc5f980670aee097401087c48047000c0068005004a194410e8022806b05c4404803513a100de0958153049a0b22014c003001a001401280290cbe00ba019c033068e1f5429587d680671f0429587c2805f1944438821d003d00a63288029002e087400f80ff02be02ac08b816503ce02bc0508440803f1e3400f4029878602d41e5801e802f005c014402b80021edc19b402989ea206c25483c504dd00960068044803718e42ac801a8033082c10e801880471e34105801f803204540f088410675006e32b878d05ce006200bc21d161500160068009000900360018213017d000e00180471001002e0268058800f01ec40440059ca621ba001c003017e170474680050a3a22c2002c003017e170474680b7000a1c3c328866109ce008c00388c5116220dc43088b708fa17bc32389d10656006a001c0450016194406185c10046198410384e7005200ac00181c900c22274006802f0af200dc10c8d1d016a009441e801f013e14a4263874508e200cc32280170f1100ce6ac8bb7027e105a017c55905f500360068015023e123c041877e8057002c06180290ca2170410f4029814e0964056400b8ca202fc00585bd0aaa19846d5802310a607d401e804f0371008e32885bd1b5615541228d9904a2)) (q (ReplayFast.packedGroup 3 0x34446d54003800200740018b7d05fe2dec06e865100bd000e00080030436000c0008005003a194400382ff001e03a406c820d010e01540a78cb91c7614cc3308577007e383c18f87e111623bec0c640078ca20bfc00e812f16f6083401d400596f60002001c0010006194400e808d16f5000e00e865100c900060008657001a000c33084f30089000e00080050006004400685bd004a13cc08d820b004621140718307072a1cfc0038b89032e387400b80f8800f046c4228dd30182098c0ee80f88003001400085550caa00940018011001a36ac2de88d30416087419984f50492001c6758c8b07a22d7c6708307065a) (ReplayFast.packedGroup 2 0xc43080010ab5000e000887f003a0d0c4004001800a000c00080bf0aaa06aa002c001000a000c00e8e47041a006c0d54005800600040358001003a00243ff40038002000c05f8005000e036407682ff1a1a16f40788ce0800f000400180bf05fe001403782470aaa195417f88d30026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25785 : (runProg 6 (evenMask 217) (s25785,get4 s25785 0) p25785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h63 h64 h82 h94 h96 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u3 := (R (R (R (R Z4509 u36 36) u63 63) u100 100) u127 127)
  have u67 := (R (R (R (R Z4510 u36 36) u63 63) u100 100) u127 127)
  have u5 := (R (R (R (R Z4511 u36 36) u63 63) u100 100) u127 127)
  have u69 := (R (R (R (R Z4512 u36 36) u63 63) u100 100) u127 127)
  have u48 := (R (R (R (R (R Z5692 u36 36) u63 63) u100 100) u112 112) u127 127)
  have u56 := (R (R (R (R (R Z5706 u36 36) u63 63) u100 100) u120 120) u127 127)
  have good : Claims4 f s25785 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5137 u36 36) u63 63) u100 100) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z7194,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1897 u5 5),(R (R Z2872 u120 120) u127 127)⟩,⟨⟨(R u71 Z330 71),(R (R Z5463 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1032,Z7479,Z1032,Z1032⟩,(R u57 Z2095 57),Z3353⟩,⟨⟨Z492,Z6029,Z492,Z492⟩,⟨(R u121 Z1268 121),Z7847,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2320,Z3661⟩,⟨⟨(R Z647 u69 69),Z6894,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1590,Z2623,(R (R Z4772 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5225,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z911 82),Z7261,(R u82 Z911 82),(R u82 Z911 82)⟩,Z1925,(R (R u56 Z2902 56) u64 64)⟩,⟨⟨(R u71 Z362 71),(R (R Z5654 u36 36) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1076,Z7638,Z1076,Z1076⟩,Z2162,Z3427⟩,⟨⟨Z538,Z6635,Z538,Z538⟩,(R u28 Z1346 28),(R u62 (R u48 Z2364 48) 62),Z3739⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z6931,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u1 Z1666 1),Z2656,(R (R Z4838 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z5269,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,⟨Z948,Z7294,Z948,Z948⟩,(R (R Z1976 u110 110) u118 118),(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5697 u36 36) u63 63) u100 100) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1143 7),Z7723,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2217,Z3506⟩,⟨⟨(R u28 Z560 28),Z6759,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u32 (R u28 Z1395 28) 32),(R u48 Z2461 48),Z3806⟩,⟨⟨(R u71 Z736 71),Z7021,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1743,(R u124 Z2707 124),Z4912⟩⟩,⟨⟨⟨Z291,(R (R (R (R Z5362 u36 36) u63 63) u100 100) u127 127),Z291,Z291⟩,⟨(R u28 Z987 28),Z7439,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u71 Z2016 71),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩,⟨⟨Z476,Z5764,Z476,Z476⟩,⟨(R u32 Z1193 32),Z7791,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2239,Z3610⟩,⟨⟨(R Z596 u92 92),Z6853,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1490,(R u121 Z2548 121),Z3875⟩,⟨⟨(R Z805 u96 96),Z7107,(R Z805 u96 96),(R Z805 u96 96)⟩,(R (R Z1790 u3 3) u36 36),(R Z2771 u125 125),(R (R (R (R Z5001 u36 36) u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5156 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z895 82),Z7199,(R u82 Z895 82),(R u82 Z895 82)⟩,Z1902,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z334,(R (R Z5505 u63 63) u127 127),Z334,Z334⟩,⟨Z1051,Z7484,Z1051,Z1051⟩,(R u121 Z2119 121),Z3372⟩,⟨⟨Z503,Z6111,Z503,Z503⟩,(R u121 Z1276 121),Z2339,Z3670⟩,⟨⟨Z652,Z6898,Z652,Z652⟩,(R (R Z1602 u96 96) u127 127),Z2640,Z4789⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z5247 u36 36) u100 100),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z915 82),Z7266,(R u82 Z915 82),(R u82 Z915 82)⟩,Z1937,(R u57 Z2944 57)⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z5662 u36 36) u63 63) u100 100) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1101 u18 18),Z7680,(R Z1101 u18 18),(R Z1101 u18 18)⟩,(R (R Z2183 u110 110) u122 122),Z3443⟩,⟨⟨(R Z544 u67 67),Z6715,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1378,Z2401,Z3759⟩,⟨⟨Z705,Z6942,Z705,Z705⟩,(R u65 Z1692 65),Z2660,(R (R Z4843 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z5286,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z961,Z7346,Z961,Z961⟩,(R u7 Z1986 7),(R u57 Z3033 57)⟩,⟨⟨(R u65 Z430 65),Z5709,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1149 7),Z7729,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2224,Z3524⟩,⟨⟨(R u28 Z566 28),Z6764,(R u28 Z566 28),(R u28 Z566 28)⟩,(R u32 (R u28 Z1406 28) 32),(R (R u48 Z2477 48) u64 64),Z3827⟩,⟨⟨(R u71 Z745 71),Z7038,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1756,Z2735,Z4923⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5382,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u82 Z997 82),Z7453,(R u82 Z997 82),(R u82 Z997 82)⟩,(R u71 Z2022 71),(R u62 Z3181 62)⟩,⟨⟨Z480,(R (R Z5782 u63 63) u127 127),Z480,Z480⟩,⟨Z1209,Z7802,Z1209,Z1209⟩,(R u48 Z2243 48),Z3616⟩,⟨⟨Z609,Z6869,Z609,Z609⟩,(R (R Z1498 u94 94) u125 125),Z2560,Z3879⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z7121,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,Z1805,(R u62 Z2781 62),Z5012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5182 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z902 82),Z7224,(R u82 Z902 82),(R u82 Z902 82)⟩,Z1911,(R u56 Z2885 56)⟩,⟨⟨(R u7 Z338 7),(R (R Z5527 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1060,Z7586,Z1060,Z1060⟩,(R u121 Z2126 121),Z3384⟩,⟨⟨(R Z518 u3 3),Z6337,(R Z518 u3 3),(R Z518 u3 3)⟩,Z1288,(R (R Z2346 u110 110) u125 125),Z3708⟩,⟨⟨Z663,Z6906,Z663,Z663⟩,(R u32 (R u28 Z1611 28) 32),Z2645,(R (R Z4801 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5252 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z935,Z7277,Z935,Z935⟩,Z1951,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z370 71),(R (R (R (R Z5671 u36 36) u63 63) u100 100) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u82 Z1114 82),Z7702,(R u82 Z1114 82),(R u82 Z1114 82)⟩,(R (R Z2188 u110 110) u122 122),Z3449⟩,⟨⟨(R u28 Z549 28),Z6726,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1385,Z2440,Z3778⟩,⟨⟨(R u7 Z714 7),Z6971,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u65 Z1700 65),Z2664,(R (R Z4858 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z5302 u63 63) u127 127),Z247,Z247⟩,⟨(R Z969 u67 67),Z7382,(R Z969 u67 67),(R Z969 u67 67)⟩,(R u7 Z1993 7),(R u124 (R u121 Z3048 121) 124)⟩,⟨⟨Z452,(R (R Z5724 u63 63) u127 127),Z452,Z452⟩,⟨(R u71 Z1165 71),Z7778,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2230,Z3566⟩,⟨⟨Z577,Z6791,Z577,Z577⟩,Z1455,(R u57 Z2512 57),Z3833⟩,⟨⟨(R u71 Z751 71),Z7059,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1760 u100 100),Z2757,(R (R Z4940 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5414 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1003,Z7459,Z1003,Z1003⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z484,(R (R Z5810 u63 63) u127 127),Z484,Z484⟩,⟨(R Z1231 u120 120),Z7816,(R Z1231 u120 120),(R Z1231 u120 120)⟩,Z2272,Z3633⟩,⟨⟨Z628,Z6884,Z628,Z628⟩,(R u62 (R u32 Z1513 32) 62),(R Z2586 u18 18),(R (R Z4739 u36 36) u100 100)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z7144,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,(R (R Z1815 u67 67) u100 100),(R u62 Z2789 62),(R (R Z5035 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5210 u36 36) u100 100),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u82 Z906 82),Z7241,(R u82 Z906 82),(R u82 Z906 82)⟩,(R Z1921 u69 69),(R u56 Z2894 56)⟩,⟨⟨(R u7 Z342 7),Z5545,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1072 u69 69),Z7631,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2154,Z3390⟩,⟨⟨Z526,Z6431,Z526,Z526⟩,(R u82 Z1322 82),(R u62 Z2356 62),Z3715⟩,⟨⟨Z680,Z6914,Z680,Z680⟩,(R u32 (R u28 Z1623 28) 32),Z2649,Z4807⟩⟩,⟨⟨⟨Z141,Z5260,Z141,Z141⟩,⟨(R Z942 u3 3),Z7285,(R Z942 u3 3),(R Z942 u3 3)⟩,(R Z1972 u110 110),(R u121 Z2961 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z5681 u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),Z7714,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2198,Z3500⟩,⟨⟨(R u28 Z554 28),Z6743,(R u28 Z554 28),(R u28 Z554 28)⟩,(R Z1389 u92 92),(R (R Z2451 u112 112) u127 127),Z3799⟩,⟨⟨(R u7 Z722 7),Z6985,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1706,(R u56 Z2673 56),Z4877⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5352 u36 36) u100 100),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z977,Z7433,Z977,Z977⟩,(R u71 Z2007 71),(R u128 (R u124 Z3102 124) 128)⟩,⟨⟨Z469,(R (R Z5742 u63 63) u127 127),Z469,Z469⟩,⟨(R u71 Z1172 71),Z7787,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2235,Z3589⟩,⟨⟨Z587,Z6835,Z587,Z587⟩,Z1470,(R u121 Z2541 121),Z3866⟩,⟨⟨(R u48 (R u32 Z774 32) 48),Z7074,(R u48 (R u32 Z774 32) 48),(R u48 (R u32 Z774 32) 48)⟩,Z1765,(R (R Z2766 u118 118) u125 125),(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5446 u36 36) u100 100),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u82 Z1012 82),Z7467,(R u82 Z1012 82),(R u82 Z1012 82)⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3328⟩,⟨⟨Z488,(R (R Z5834 u63 63) u127 127),Z488,Z488⟩,⟨Z1235,Z7829,Z1235,Z1235⟩,Z2295,Z3645⟩,⟨⟨Z635,Z6889,Z635,Z635⟩,(R u62 Z1520 62),(R (R Z2607 u118 118) u122 122),Z4753⟩,⟨⟨(R u65 Z849 65),Z7166,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1879,(R u56 Z2826 56),(R (R Z5087 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5144,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z891 82),Z7195,(R u82 Z891 82),(R u82 Z891 82)⟩,Z1898,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨(R u71 Z331 71),(R (R Z5487 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1044 u5 5),Z7480,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u121 Z2112 121),Z3355⟩,⟨⟨Z493,Z6031,Z493,Z493⟩,⟨(R u121 Z1270 121),Z7850,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2332,Z3663⟩,⟨⟨(R Z649 u69 69),Z6895,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1591,Z2629,Z4774⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5229,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z912 82),Z7262,(R u82 Z912 82),(R u82 Z912 82)⟩,Z1928,(R (R u56 Z2904 56) u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R Z5655 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1078,Z7639,Z1078,Z1078⟩,Z2164,Z3428⟩,⟨⟨(R Z540 u67 67),Z6675,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u28 Z1347 28),(R u62 Z2365 62),Z3741⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6933,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u1 Z1672 1),Z2657,(R (R Z4839 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),Z5271,(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨Z950,Z7296,Z950,Z950⟩,Z1977,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z424 65),(R (R Z5698 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1145 7),Z7724,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2219,Z3517⟩,⟨⟨(R u28 Z563 28),Z6760,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u32 (R u28 Z1399 28) 32),(R u48 Z2463 48),Z3822⟩,⟨⟨(R u71 Z739 71),Z7030,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1744,(R (R Z2715 u100 100) u120 120),Z4913⟩⟩,⟨⟨⟨Z293,(R (R Z5372 u63 63) u127 127),Z293,Z293⟩,⟨(R u28 Z988 28),Z7440,(R u28 Z988 28),(R u28 Z988 28)⟩,(R u71 Z2018 71),(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z477,(R (R Z5767 u63 63) u127 127),Z477,Z477⟩,⟨(R u56 Z1195 56),Z7794,(R u56 Z1195 56),(R u56 Z1195 56)⟩,Z2240,Z3611⟩,⟨⟨(R Z597 u92 92),Z6855,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1495 u94 94) u125 125),(R u121 Z2550 121),Z3876⟩,⟨⟨(R Z806 u112 112),Z7117,(R Z806 u112 112),(R Z806 u112 112)⟩,(R Z1791 u3 3),(R u62 (R u56 Z2774 56) 62),Z5002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5157,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z897 82),Z7200,(R u82 Z897 82),(R u82 Z897 82)⟩,Z1903,(R Z2877 u127 127)⟩,⟨⟨(R u7 Z335 7),(R (R Z5521 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1053,Z7485,Z1053,Z1053⟩,(R u121 Z2121 121),Z3373⟩,⟨⟨(R Z514 u3 3),Z6215,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u121 Z1277 121),(R (R Z2342 u110 110) u125 125),Z3675⟩,⟨⟨Z653,Z6899,Z653,Z653⟩,(R (R Z1603 u96 96) u127 127),Z2642,Z4791⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5248 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z916 82),Z7267,(R u82 Z916 82),(R u82 Z916 82)⟩,Z1945,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z367 71),(R (R Z5666 u36 36) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1102 u18 18),Z7684,(R Z1102 u18 18),(R Z1102 u18 18)⟩,(R (R Z2185 u110 110) u122 122),Z3445⟩,⟨⟨(R Z545 u67 67),Z6716,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1379,(R u48 Z2402 48),Z3762⟩,⟨⟨(R u7 Z707 7),Z6943,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u65 Z1694 65),Z2661,(R (R Z4844 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z5288,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R Z964 u67 67),Z7349,(R Z964 u67 67),(R Z964 u67 67)⟩,(R u7 Z1987 7),(R u57 Z3034 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z5716 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1158 71),Z7731,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2225,Z3530⟩,⟨⟨Z573,Z6784,Z573,Z573⟩,(R u32 (R u28 Z1411 28) 32),(R (R u48 Z2480 48) u64 64),Z3829⟩,⟨⟨(R u71 Z746 71),Z7042,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1757,Z2740,(R (R Z4925 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5389 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u82 Z999 82),Z7456,(R u82 Z999 82),(R u82 Z999 82)⟩,(R u71 Z2023 71),(R u62 Z3182 62)⟩,⟨⟨Z481,(R (R Z5785 u63 63) u127 127),Z481,Z481⟩,⟨Z1220,Z7811,Z1220,Z1220⟩,(R u48 Z2249 48),Z3619⟩,⟨⟨(R Z620 u5 5),Z6878,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u62 (R u32 Z1504 32) 62),Z2581,Z3881⟩,⟨⟨(R (R Z810 u96 96) u112 112),Z7123,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,Z1808,(R u62 (R u56 Z2783 56) 62),Z5013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5194,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z903 82),Z7227,(R u82 Z903 82),(R u82 Z903 82)⟩,Z1914,(R u56 Z2888 56)⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z5531 u36 36) u63 63) u100 100) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1064,Z7601,Z1064,Z1064⟩,(R u121 Z2128 121),Z3385⟩,⟨⟨(R Z519 u3 3),Z6341,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u28 Z1291 28),(R Z2347 u125 125),Z3710⟩,⟨⟨Z675,Z6909,Z675,Z675⟩,(R u32 (R u28 Z1612 28) 32),Z2646,Z4802⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z5253 u36 36) u100 100),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z938 u3 3),Z7278,(R Z938 u3 3),(R Z938 u3 3)⟩,Z1954,(R u121 Z2955 121)⟩,⟨⟨Z386,(R (R Z5674 u36 36) u100 100),Z386,Z386⟩,⟨(R (R Z1126 u94 94) u118 118),Z7704,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2189,Z3454⟩,⟨⟨Z551,Z6731,Z551,Z551⟩,Z1386,(R (R Z2448 u112 112) u127 127),Z3780⟩,⟨⟨(R u7 Z716 7),Z6981,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u65 Z1701 65),Z2665,Z4860⟩⟩,⟨⟨⟨Z267,(R (R Z5309 u63 63) u127 127),Z267,Z267⟩,⟨Z970,Z7390,Z970,Z970⟩,(R u7 Z1995 7),(R u121 Z3058 121)⟩,⟨⟨Z453,Z5728,Z453,Z453⟩,⟨(R u71 Z1167 71),Z7779,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2232,Z3568⟩,⟨⟨Z579,Z6807,Z579,Z579⟩,Z1461,(R u57 Z2518 57),Z3839⟩,⟨⟨Z758,Z7069,Z758,Z758⟩,(R Z1761 u100 100),Z2758,Z4942⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5419 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1006,Z7460,Z1006,Z1006⟩,(R (R Z2078 u100 100) u112 112),Z3318⟩,⟨⟨Z485,(R (R Z5813 u63 63) u127 127),Z485,Z485⟩,⟨(R (R Z1232 u96 96) u120 120),Z7824,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R u124 Z2278 124),Z3635⟩,⟨⟨Z629,Z6885,Z629,Z629⟩,(R u62 (R u32 Z1515 32) 62),(R u82 Z2590 82),Z4741⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z7151,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,(R (R Z1816 u67 67) u100 100),(R u62 Z2790 62),(R (R Z5046 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5221 u63 63) u127 127),Z35,Z35⟩,⟨(R u82 Z908 82),Z7243,(R u82 Z908 82),(R u82 Z908 82)⟩,(R Z1922 u69 69),(R u56 Z2897 56)⟩,⟨⟨(R u7 Z343 7),(R (R Z5565 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1073 u69 69),Z7634,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2157,Z3422⟩,⟨⟨Z529,Z6457,Z529,Z529⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u62 Z2358 62),Z3733⟩,⟨⟨Z683,Z6916,Z683,Z683⟩,(R (R u32 Z1630 32) u64 64),Z2651,Z4808⟩⟩,⟨⟨⟨(R Z162 u3 3),Z5262,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R Z943 u3 3),Z7286,(R Z943 u3 3),(R Z943 u3 3)⟩,(R Z1973 u118 118),(R u121 Z2962 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z5682 u36 36) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),Z7715,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2200,Z3501⟩,⟨⟨Z555,Z6744,Z555,Z555⟩,(R Z1390 u92 92),(R (R Z2452 u112 112) u127 127),Z3800⟩,⟨⟨(R u7 Z723 7),Z6988,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1712,(R (R Z2690 u36 36) u60 60),(R (R Z4882 u63 63) u127 127)⟩⟩,⟨⟨⟨Z287,(R (R Z5353 u36 36) u100 100),Z287,Z287⟩,⟨(R u28 Z978 28),Z7435,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u71 Z2010 71),(R u128 (R u124 Z3103 124) 128)⟩,⟨⟨Z470,(R (R Z5749 u63 63) u127 127),Z470,Z470⟩,⟨(R u71 Z1174 71),Z7788,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2236,Z3596⟩,⟨⟨Z590,Z6837,Z590,Z590⟩,Z1484,(R u121 Z2542 121),Z3868⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z7077,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,(R (R Z1787 u3 3) u36 36),(R (R Z2767 u118 118) u125 125),(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5448 u36 36) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1015,Z7469,Z1015,Z1015⟩,Z2083,Z3335⟩,⟨⟨Z489,(R (R Z5856 u63 63) u127 127),Z489,Z489⟩,⟨(R u57 Z1239 57),Z7841,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2310,Z3647⟩,⟨⟨Z641,Z6890,Z641,Z641⟩,Z1553,Z2613,(R (R Z4756 u36 36) u100 100)⟩,⟨⟨(R u65 Z851 65),Z7171,(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z1893 u5 5),(R Z2851 u63 63),(R (R Z5128 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5147 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z892 82),Z7197,(R u82 Z892 82),(R u82 Z892 82)⟩,Z1899,(R Z2874 u120 120)⟩,⟨⟨(R u71 Z332 71),(R (R Z5498 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1046 u5 5),Z7482,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u121 Z2115 121),Z3357⟩,⟨⟨Z499,Z6067,Z499,Z499⟩,(R u121 Z1271 121),Z2334,Z3665⟩,⟨⟨(R Z650 u69 69),Z6896,(R Z650 u69 69),(R Z650 u69 69)⟩,(R Z1600 u96 96),Z2632,Z4780⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5231,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z913 82),Z7263,(R u82 Z913 82),(R u82 Z913 82)⟩,Z1931,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z5658 u36 36) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1098 u18 18),Z7659,(R Z1098 u18 18),(R Z1098 u18 18)⟩,Z2171,Z3430⟩,⟨⟨(R Z541 u67 67),Z6679,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u28 Z1349 28),(R u62 Z2367 62),Z3754⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6935,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u1 Z1674 1),Z2658,(R (R Z4840 u36 36) u100 100)⟩⟩,⟨⟨⟨Z181,(R (R Z5276 u63 63) u127 127),Z181,Z181⟩,⟨Z952,Z7298,Z952,Z952⟩,(R u7 Z1981 7),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5701 u36 36) u63 63) u100 100) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1146 7),Z7726,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2220,Z3519⟩,⟨⟨Z564,Z6761,Z564,Z564⟩,(R u32 (R u28 Z1400 28) 32),(R u48 Z2472 48),Z3823⟩,⟨⟨(R u71 Z740 71),Z7031,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1746,Z2719,(R (R Z4920 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5374,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z989,Z7441,Z989,Z989⟩,(R u71 Z2019 71),(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z478,Z5775,Z478,Z478⟩,⟨(R u56 (R u32 Z1197 32) 56),Z7795,(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,Z2241,Z3613⟩,⟨⟨(R Z598 u92 92),Z6857,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1496 u94 94) u125 125),(R u121 Z2551 121),Z3877⟩,⟨⟨(R (R Z807 u96 96) u112 112),Z7119,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,Z1802,(R u62 Z2777 62),Z5004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5167,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z899 82),Z7201,(R u82 Z899 82),(R u82 Z899 82)⟩,Z1905,(R u56 Z2881 56)⟩,⟨⟨(R u7 Z336 7),(R (R Z5524 u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1054,Z7487,Z1054,Z1054⟩,(R u121 Z2123 121),Z3375⟩,⟨⟨(R Z515 u3 3),Z6307,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u121 Z1279 121),(R (R Z2344 u110 110) u125 125),Z3677⟩,⟨⟨Z654,Z6900,Z654,Z654⟩,(R (R Z1604 u96 96) u127 127),Z2643,Z4793⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5249 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z924,Z7271,Z924,Z924⟩,Z1948,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z368 71),(R (R Z5667 u36 36) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u82 Z1103 82),Z7700,(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R Z2186 u122 122),Z3446⟩,⟨⟨Z546,Z6723,Z546,Z546⟩,Z1381,(R Z2427 u63 63),Z3763⟩,⟨⟨(R u7 Z710 7),Z6945,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u65 Z1695 65),Z2662,(R (R Z4845 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R (R Z5291 u63 63) u127 127),(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨(R Z966 u67 67),Z7373,(R Z966 u67 67),(R Z966 u67 67)⟩,(R u7 Z1990 7),(R u124 (R u121 Z3046 121) 124)⟩,⟨⟨Z436,Z5717,Z436,Z436⟩,⟨(R u71 Z1161 71),Z7732,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2226,Z3531⟩,⟨⟨Z574,Z6789,Z574,Z574⟩,(R (R u28 Z1418 28) u60 60),Z2507,Z3830⟩,⟨⟨(R u71 Z748 71),Z7048,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1758,Z2741,Z4927⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5396 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u82 Z1000 82),Z7457,(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z2030,(R u62 Z3183 62)⟩,⟨⟨Z482,(R (R Z5795 u63 63) u127 127),Z482,Z482⟩,⟨(R Z1229 u96 96),Z7812,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u48 Z2255 48),Z3620⟩,⟨⟨(R Z621 u5 5),Z6880,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u62 Z1509 62),(R Z2582 u18 18),Z4733⟩,⟨⟨Z811,Z7124,Z811,Z811⟩,(R (R Z1813 u67 67) u100 100),(R u62 (R u56 Z2786 56) 62),(R (R Z5020 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5198,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z904 82),Z7237,(R u82 Z904 82),(R u82 Z904 82)⟩,(R Z1919 u69 69),(R u56 Z2890 56)⟩,⟨⟨(R u7 Z340 7),(R (R Z5541 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1067,Z7602,Z1067,Z1067⟩,Z2131,Z3386⟩,⟨⟨Z522,Z6343,Z522,Z522⟩,(R u28 Z1300 28),(R u62 (R u48 Z2351 48) 62),Z3712⟩,⟨⟨Z677,Z6911,Z677,Z677⟩,(R u32 Z1614 32),Z2647,Z4803⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5254 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z940 u3 3),Z7282,(R Z940 u3 3),(R Z940 u3 3)⟩,Z1957,(R u121 Z2956 121)⟩,⟨⟨Z387,(R (R Z5676 u36 36) u100 100),Z387,Z387⟩,⟨Z1129,Z7708,Z1129,Z1129⟩,Z2194,Z3455⟩,⟨⟨(R u28 Z552 28),Z6732,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1387,(R Z2449 u112 112),Z3782⟩,⟨⟨(R u7 Z719 7),Z6983,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u65 Z1703 65),Z2666,(R (R Z4867 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5321,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u28 Z975 28),Z7392,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u7 Z1996 7),(R u121 Z3059 121)⟩,⟨⟨Z456,(R (R Z5731 u63 63) u127 127),Z456,Z456⟩,⟨(R u71 Z1169 71),Z7781,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2233,Z3570⟩,⟨⟨Z581,Z6814,Z581,Z581⟩,Z1464,(R u121 Z2535 121),Z3854⟩,⟨⟨(R u48 Z771 48),Z7071,(R u48 Z771 48),(R u48 Z771 48)⟩,(R Z1762 u100 100),Z2761,Z4943⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5443 u36 36) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u82 Z1008 82),Z7464,(R u82 Z1008 82),(R u82 Z1008 82)⟩,(R (R Z2079 u100 100) u120 120),Z3322⟩,⟨⟨Z486,(R (R Z5827 u63 63) u127 127),Z486,Z486⟩,⟨(R (R Z1233 u96 96) u120 120),Z7826,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,(R u124 Z2284 124),Z3642⟩,⟨⟨Z631,Z6886,Z631,Z631⟩,(R u62 (R u32 Z1516 32) 62),(R u82 Z2596 82),Z4743⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z7157,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,(R Z1817 u67 67),(R u62 Z2792 62),Z5074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5223 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z909 82),Z7244,(R u82 Z909 82),(R u82 Z909 82)⟩,(R Z1923 u69 69),(R (R u56 Z2899 56) u64 64)⟩,⟨⟨(R u7 Z344 7),(R (R Z5583 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1074 u69 69),Z7635,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2159,Z3424⟩,⟨⟨Z531,Z6515,Z531,Z531⟩,Z1341,(R u62 (R u48 Z2360 48) 62),Z3735⟩,⟨⟨Z689,Z6919,Z689,Z689⟩,Z1659,Z2652,(R (R Z4812 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z5264,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z945,Z7287,Z945,Z945⟩,(R (R Z1974 u110 110) u118 118),(R u121 Z2963 121)⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z5686 u36 36) u63 63) u100 100) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),Z7717,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2207,Z3503⟩,⟨⟨(R u28 Z556 28),Z6749,(R u28 Z556 28),(R u28 Z556 28)⟩,(R Z1391 u92 92),(R Z2453 u127 127),Z3801⟩,⟨⟨(R u7 Z725 7),Z6991,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1729,(R u124 Z2694 124),(R (R Z4893 u63 63) u127 127)⟩⟩,⟨⟨⟨Z288,(R (R Z5354 u36 36) u100 100),Z288,Z288⟩,⟨(R u28 Z979 28),Z7436,(R u28 Z979 28),(R u28 Z979 28)⟩,(R u71 Z2012 71),(R u124 Z3105 124)⟩,⟨⟨Z472,(R (R Z5760 u63 63) u127 127),Z472,Z472⟩,⟨(R u71 Z1175 71),Z7789,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2237,Z3606⟩,⟨⟨(R Z593 u92 92),Z6838,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1485,(R u121 Z2544 121),Z3873⟩,⟨⟨Z785,Z7080,Z785,Z785⟩,(R (R Z1788 u3 3) u36 36),(R (R Z2769 u118 118) u125 125),Z4971⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5449 u36 36) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1021 u92 92),Z7470,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u57 Z2086 57),Z3351⟩,⟨⟨Z490,(R (R Z5859 u63 63) u127 127),Z490,Z490⟩,⟨(R u57 Z1248 57),Z7845,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2316,Z3649⟩,⟨⟨Z644,Z6892,Z644,Z644⟩,(R u32 Z1554 32),Z2619,(R (R Z4767 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),Z7191,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z1894 u5 5),Z2863,(R (R Z5129 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5149,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z894 82),Z7198,(R u82 Z894 82),(R u82 Z894 82)⟩,Z1900,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5502 u63 63) u127 127),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1049 u5 5),Z7483,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u121 Z2117 121),Z3359⟩,⟨⟨Z500,Z6083,Z500,Z500⟩,(R u121 Z1274 121),Z2336,Z3666⟩,⟨⟨(R Z651 u69 69),Z6897,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1601 u96 96) u127 127),Z2633,(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5234 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z914 82),Z7264,(R u82 Z914 82),(R u82 Z914 82)⟩,Z1936,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z365 71),(R (R Z5659 u36 36) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1100,Z7672,Z1100,Z1100⟩,Z2177,Z3441⟩,⟨⟨(R Z543 u67 67),Z6713,(R Z543 u67 67),(R Z543 u67 67)⟩,Z1358,(R u62 Z2368 62),Z3756⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6937,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u65 Z1689 65),Z2659,(R (R Z4841 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z5284 u63 63) u127 127),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z958,Z7332,Z958,Z958⟩,(R u7 Z1984 7),(R u57 Z3032 57)⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5704 u36 36) u63 63) u100 100) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1148 7),Z7727,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2222,Z3522⟩,⟨⟨(R u28 Z565 28),Z6762,(R u28 Z565 28),(R u28 Z565 28)⟩,(R u32 (R u28 Z1405 28) 32),(R (R u48 Z2475 48) u64 64),Z3824⟩,⟨⟨(R u71 Z742 71),Z7033,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1755,Z2729,Z4921⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5381 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u28 Z990 28),Z7443,(R u28 Z990 28),(R u28 Z990 28)⟩,(R u71 Z2021 71),(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z479,(R (R Z5778 u63 63) u127 127),Z479,Z479⟩,⟨(R u56 (R u32 Z1200 32) 56),Z7796,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,Z2242,Z3615⟩,⟨⟨Z599,Z6858,Z599,Z599⟩,(R (R Z1497 u94 94) u125 125),Z2556,Z3878⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z7120,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,Z1803,(R u62 Z2780 62),Z5008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5168,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z901 82),Z7223,(R u82 Z901 82),(R u82 Z901 82)⟩,Z1908,(R u56 Z2884 56)⟩,⟨⟨(R u7 Z337 7),(R (R Z5526 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1058,Z7584,Z1058,Z1058⟩,(R u121 Z2125 121),Z3382⟩,⟨⟨(R Z517 u3 3),Z6331,(R Z517 u3 3),(R Z517 u3 3)⟩,(R u121 Z1280 121),(R (R Z2345 u110 110) u125 125),Z3707⟩,⟨⟨Z657,Z6902,Z657,Z657⟩,(R Z1605 u127 127),Z2644,(R (R Z4798 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5250 u36 36) u100 100),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z926,Z7274,Z926,Z926⟩,Z1950,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z369 71),(R (R Z5668 u36 36) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u82 Z1108 82),Z7701,(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R (R Z2187 u110 110) u122 122),Z3447⟩,⟨⟨Z547,Z6725,Z547,Z547⟩,Z1384,Z2438,Z3776⟩,⟨⟨(R u7 Z713 7),Z6968,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u65 Z1698 65),Z2663,(R (R (R (R Z4848 u36 36) u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z5299,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R Z967 u67 67),Z7376,(R Z967 u67 67),(R Z967 u67 67)⟩,(R u7 Z1992 7),(R u124 (R u121 Z3047 121) 124)⟩,⟨⟨Z440,Z5720,Z440,Z440⟩,⟨(R u71 Z1163 71),Z7775,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2228,Z3534⟩,⟨⟨Z576,Z6790,Z576,Z576⟩,Z1447,(R u57 Z2509 57),Z3831⟩,⟨⟨(R u71 Z749 71),Z7055,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1759 u100 100),Z2744,Z4938⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5407 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1002,Z7458,Z1002,Z1002⟩,(R u56 (R u48 Z2044 48) 56),(R u62 Z3193 62)⟩,⟨⟨Z483,(R (R Z5806 u63 63) u127 127),Z483,Z483⟩,⟨(R (R Z1230 u96 96) u120 120),Z7814,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,(R u124 Z2271 124),Z3632⟩,⟨⟨(R Z625 u5 5),Z6882,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u62 Z1510 62),(R Z2585 u18 18),Z4734⟩,⟨⟨(R u1 Z823 1),Z7127,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z1814 u67 67) u100 100),(R u62 (R u56 Z2787 56) 62),Z5021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5207 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z905 82),Z7240,(R u82 Z905 82),(R u82 Z905 82)⟩,(R Z1920 u69 69),(R u56 Z2891 56)⟩,⟨⟨(R u7 Z341 7),Z5543,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1070 u69 69),Z7627,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2151,Z3388⟩,⟨⟨Z525,Z6345,Z525,Z525⟩,(R Z1313 u18 18),(R u62 Z2354 62),Z3713⟩,⟨⟨Z679,Z6912,Z679,Z679⟩,(R u32 (R u28 Z1617 28) 32),Z2648,Z4804⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R (R Z5257 u36 36) u63 63) u100 100) u127 127),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z941 u3 3),Z7284,(R Z941 u3 3),(R Z941 u3 3)⟩,(R (R Z1971 u110 110) u118 118),(R u121 Z2957 121)⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5679 u36 36) u63 63) u100 100) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1132 7),Z7712,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2196,Z3498⟩,⟨⟨Z553,Z6733,Z553,Z553⟩,(R Z1388 u92 92),(R (R Z2450 u112 112) u127 127),Z3783⟩,⟨⟨(R u7 Z720 7),Z6984,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u65 Z1704 65),(R u56 Z2667 56),(R (R Z4875 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5328 u36 36) u100 100),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z976,Z7423,Z976,Z976⟩,(R u7 Z1997 7),(R u121 Z3060 121)⟩,⟨⟨Z459,Z5739,Z459,Z459⟩,⟨(R u71 Z1171 71),Z7786,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2234,Z3585⟩,⟨⟨Z585,Z6816,Z585,Z585⟩,Z1469,(R u121 Z2538 121),Z3861⟩,⟨⟨(R u48 Z773 48),Z7073,(R u48 Z773 48),(R u48 Z773 48)⟩,(R Z1764 u100 100),Z2764,Z4944⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5444 u36 36) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u82 Z1009 82),Z7465,(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3326⟩,⟨⟨Z487,(R (R Z5831 u63 63) u127 127),Z487,Z487⟩,⟨(R (R Z1234 u96 96) u120 120),Z7827,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,(R (R Z2290 u100 100) u112 112),Z3644⟩,⟨⟨Z632,Z6888,Z632,Z632⟩,(R u62 Z1518 62),(R u82 Z2602 82),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z7158,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,Z1871,Z2825,Z5078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5224,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z910 82),Z7247,(R u82 Z910 82),(R u82 Z910 82)⟩,Z1924,(R (R u56 Z2900 56) u64 64)⟩,⟨⟨(R u71 Z361 71),(R (R Z5653 u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1075 u69 69),Z7636,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2161,Z3425⟩,⟨⟨Z535,Z6611,Z535,Z535⟩,(R u28 Z1343 28),(R u62 (R u48 Z2362 48) 62),Z3738⟩,⟨⟨(R Z699 u94 94),Z6923,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u1 Z1663 1),Z2655,(R (R Z4825 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R Z5267 u63 63) u127 127),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z947,Z7288,Z947,Z947⟩,(R (R Z1975 u110 110) u118 118),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z421 65),(R (R Z5694 u36 36) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),Z7719,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2216,Z3505⟩,⟨⟨(R u28 Z558 28),Z6755,(R u28 Z558 28),(R u28 Z558 28)⟩,(R Z1392 u92 92),(R u48 Z2459 48),Z3805⟩,⟨⟨(R u71 Z733 71),Z7008,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1735 u36 36),(R u124 Z2701 124),(R (R Z4900 u63 63) u127 127)⟩⟩,⟨⟨⟨Z289,(R (R Z5358 u36 36) u100 100),Z289,Z289⟩,⟨Z980,Z7437,Z980,Z980⟩,(R u71 Z2013 71),(R u128 (R u124 Z3114 124) 128)⟩,⟨⟨Z473,Z5762,Z473,Z473⟩,⟨Z1182,Z7790,Z1182,Z1182⟩,Z2238,Z3609⟩,⟨⟨(R Z595 u92 92),Z6852,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1487,(R u121 Z2547 121),Z3874⟩,⟨⟨Z795,Z7081,Z795,Z795⟩,(R (R Z1789 u3 3) u36 36),(R (R Z2770 u118 118) u125 125),(R (R Z4978 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R (R (R Z5453 u36 36) u63 63) u100 100) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1023,Z7473,Z1023,Z1023⟩,(R u57 Z2089 57),Z3352⟩,⟨⟨Z491,(R (R Z5865 u63 63) u127 127),Z491,Z491⟩,⟨(R u121 Z1265 121),Z7846,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2318,Z3651⟩,⟨⟨(R Z646 u69 69),Z6893,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1579 u63 63),Z2620,Z4768⟩,⟨⟨(R u65 Z854 65),Z7193,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1895 u5 5),Z2864,(R (R Z5132 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25785 ok25785)
