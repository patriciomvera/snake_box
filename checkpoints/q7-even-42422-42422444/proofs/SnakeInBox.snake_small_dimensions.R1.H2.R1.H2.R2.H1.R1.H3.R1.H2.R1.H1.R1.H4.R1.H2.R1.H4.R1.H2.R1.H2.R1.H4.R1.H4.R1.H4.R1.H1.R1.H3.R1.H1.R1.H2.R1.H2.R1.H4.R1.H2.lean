import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s34210 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309867) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 1116978477951549468) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 134701181108260) (lf 5033746499) (lf 5033746499)) (node (lf 14832853197) (lf 792716004769005590) (lf 14832853197) (lf 14832853197))) (node (node (lf 112709673787525) (lf 3244383) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055082509) (lf 9150395803058917769260) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286981) (lf 6124994649384040972300) (lf 5973286981) (lf 5973286981)) (node (lf 1108012517094375590) (lf 6494001599448057430048) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1220629) (lf 810742500255236140) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 100064014630966) (lf 12282405043) (lf 12282405043)) (node (lf 6376005711) (lf 5682272796012252938260) (lf 6376005711) (lf 6376005711)) (node (lf 16040911055) (lf 7969786164642314584102) (lf 16040911055) (lf 16040911055))) (node (node (lf 10477894764999764770828) (lf 116554675683339) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 66524279119913) (lf 1026940568519573594) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311307415701) (lf 7969822183543728963604) (lf 119311307415701) (lf 119311307415701)) (node (lf 1810621) (lf 8781623057767711047736) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1138823) (lf 3522869) (lf 1138823) (lf 1138823)) (node (lf 1026915284114751620) (lf 100062001020968) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926090784102505085681668) (lf 134701986414640) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610177917086) (lf 7453367393773962166294) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 647215) (lf 3342697) (lf 647215) (lf 647215)) (node (lf 130303739076749) (lf 94566456492076) (lf 130303739076749) (lf 130303739076749)) (node (lf 99739700883462732043010058) (lf 7305604284502109274124) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500738633) (lf 891800694129475616) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7822230220957683957892) (lf 98965106982964) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447603) (lf 8855464078357723643962) (lf 103916265447603) (lf 103916265447603)) (node (lf 16040714439) (lf 5903651739295679725588) (lf 16040714439) (lf 16040714439)) (node (lf 132507124760752) (lf 7674737338654227218470) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 103914386137229) (lf 9329164384) (lf 103914386137229) (lf 103914386137229)) (node (lf 102816351084699) (lf 9150621013826612281444) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967005335) (lf 7969930269934786052116) (lf 14967005335) (lf 14967005335)) (node (lf 3350935) (lf 8781623064364780814404) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 954875276826345512) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8412670172896167502018) (lf 1103492972668338246) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 7969930271034297679894) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 9150485879449511854132) (lf 7449468967) (lf 7449468967)) (node (lf 44535388921869) (lf 7453232280287582666764) (lf 44535388921869) (lf 44535388921869)) (node (lf 15235375275) (lf 7010528450110397169700) (lf 15235375275) (lf 15235375275))) (node (node (lf 270357) (lf 100064887291958) (lf 270357) (lf 270357)) (node (lf 34638307581975) (lf 109959619280968) (lf 34638307581975) (lf 34638307581975)) (node (lf 132505178579145) (lf 7453205263087864905748) (lf 132505178579145) (lf 132505178579145)) (node (lf 1859795) (lf 972870984980430890) (lf 1859795) (lf 1859795))) (node (node (lf 6375596055) (lf 1080949679992406044) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 1103478675661520916) (lf 1564735) (lf 1564735)) (node (lf 66526426865737) (lf 720658410730946582) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 972888577166475338) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598057) (lf 3244369) (lf 598057) (lf 598057)) (node (lf 1400875) (lf 126450683084840) (lf 1400875) (lf 1400875)) (node (lf 13893165251) (lf 6051198665889813790732) (lf 13893165251) (lf 13893165251)) (node (lf 61029942616135) (lf 6493992588950267789338) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14027202705) (lf 98965106622504) (lf 14027202705) (lf 14027202705)) (node (lf 91882494582086001678942224) (lf 9150611980239078457396) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510062301381) (lf 7453340366678639755276) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 7453376408669798318116) (lf 1957999) (lf 1957999))) (node (node (lf 120407060603027) (lf 109957605818379) (lf 120407060603027) (lf 120407060603027)) (node (lf 135802505322647) (lf 112158642536524) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794259) (lf 6494001592850987663380) (lf 1794259) (lf 1794259)) (node (lf 2023655) (lf 855785091249979448) (lf 2023655) (lf 2023655))) (node (node (lf 10625756950164884652048) (lf 8412553052910864777244) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12819341473) (lf 134700510019610) (lf 12819341473) (lf 12819341473)) (node (lf 1558295504352788506) (lf 7674593214670058078230) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490077)))) (node (node (node (node (lf 155659) (lf 3506477) (lf 155659) (lf 155659)) (node (lf 55528357437477) (lf 1116987273641295912) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235326147) (lf 1103489671985922086) (lf 15235326147) (lf 15235326147)) (node (lf 14832738461) (lf 7305739397988488773654) (lf 14832738461) (lf 14832738461))) (node (node (lf 95118293049477) (lf 3342687) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 837764095133827116) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047159881) (lf 7010438364923710062604) (lf 7047159881) (lf 7047159881)) (node (lf 66527500755045) (lf 7969786161343779700768) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46732801187861) (lf 94564442800139) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550856883) (lf 1116992771602710582) (lf 12550856883) (lf 12550856883)) (node (lf 7449731147) (lf 6272568606372032331796) (lf 7449731147) (lf 7449731147)) (node (lf 62129856913489) (lf 7305739406784581795878) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1279039888305586188) (lf 119853210615819) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 136901614297269) (lf 119855223930970) (lf 136901614297269) (lf 136901614297269)) (node (lf 9002984002601856041108) (lf 8191210134026410508308) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826438225983) (lf 7969876249829001691198) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1204363) (lf 3391803) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 954865381221548072) (lf 1368103) (lf 1368103)) (node (lf 117111747289283) (lf 1103500668310323256) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944728738332016672) (lf 8781532967083465801750) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1302673) (lf 3285391) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486540) (lf 1026915281496997932) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 113813212455107) (lf 6125039685380314759180) (lf 113813212455107) (lf 113813212455107)) (node (lf 66528037642281) (lf 936836690403262496) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 100615985488019) (lf 98964502642699) (lf 100615985488019) (lf 100615985488019)) (node (lf 103916265447589) (lf 8486421118188385828936) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750412361) (lf 7010456383720266088468) (lf 53331750412361) (lf 53331750412361)) (node (lf 974899) (lf 7969786166841337839658) (lf 974899) (lf 974899))) (node (node (lf 8117414157133615939724) (lf 1117024658043895920) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 846779546229620890) (lf 1117018060370149476) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16577716375) (lf 999880488116797460) (lf 16577716375) (lf 16577716375)) (node (lf 3260681) (lf 909835983359918150) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000375941) (lf 3260743) (lf 10000375941) (lf 10000375941)) (node (lf 3288670247) (lf 1117004865827602472) (lf 3288670247) (lf 3288670247)) (node (lf 8412670172895966150788) (lf 1103512763877933126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134550210374361710628) (lf 8781623039076013375510) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 5435957261) (lf 810733704162213916) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 9150503893848021368884) (lf 12819243183) (lf 12819243183)) (node (lf 12248998395249496195084) (lf 7969759128750899150860) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 129757540335786) (lf 6789194542823244169252) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 729121) (lf 954865384912748602) (lf 729121) (lf 729121)) (node (lf 101717107957927) (lf 1026930674659786824) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080978823360118984) (lf 720657311219318804) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2040053) (lf 828759095439196208) (lf 2040053) (lf 2040053))) (node (node (lf 12819112095) (lf 7822194192156302082076) (lf 12819112095) (lf 12819112095)) (node (lf 11732696719070564040734) (lf 1103500665894404116) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6510288969) (lf 6789140491931134230550) (lf 6510288969) (lf 6510288969)) (node (lf 3211543) (lf 999917871512141912) (lf 3211543) (lf 3211543)))) (node (node (node (lf 352267) (lf 3375445) (lf 352267) (lf 352267)) (node (lf 102816082665643) (lf 1035953265466703912) (lf 102816082665643) (lf 102816082665643)) (node (lf 1646665) (lf 6789068428839538032652) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 7969759136447480545306) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812111379) (lf 102263909990440) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 1116991672091082804) (lf 11879702701) (lf 11879702701)) (node (lf 130306155323533) (lf 7453376395475658784780) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574767) (lf 8781541981979301953572) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 120409073901723) (lf 1117002667811340360) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361651925142) (lf 1080976069211586636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569875) (lf 8191102047635353419796) (lf 14698569875) (lf 14698569875)) (node (lf 8121032761) (lf 882806689014251576) (lf 8121032761) (lf 8121032761))) (node (node (lf 1335331) (lf 900805693824106524) (lf 1335331) (lf 1335331)) (node (lf 12685090993) (lf 1103486373048336416) (lf 12685090993) (lf 12685090993)) (node (lf 121510733439179) (lf 8781397859094644441110) (lf 121510733439179) (lf 121510733439179)) (lf 3326241)))) (node (node (node (node (lf 548883) (lf 3244337) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 954862082686615592) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161633475) (lf 1103490771766001706) (lf 14161633475) (lf 14161633475)) (node (lf 69825498701903) (lf 828744801788035094) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 7526974222789667537028) (lf 3391845) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 9150485875051465343020) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013061) (lf 7969669056758351577100) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129454243913) (lf 7969822190140798730272) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 99516339626117) (lf 819754097556504628) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824083) (lf 8486421110491804434490) (lf 12550824083) (lf 12550824083)) (node (lf 14027448523) (lf 7231799298206673846292) (lf 14027448523) (lf 14027448523)) (node (lf 62129454063665) (lf 8191183122324250886182) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 86322065875085) (lf 126450683084811) (lf 86322065875085) (lf 86322065875085)) (node (lf 1531963) (lf 1117018059967332448) (lf 1531963) (lf 1531963)) (node (lf 14564352151) (lf 882786897804951572) (lf 14564352151) (lf 14564352151)) (node (lf 991345) (lf 7453376426261984362564) (lf 991345) (lf 991345)))) (node (node (node (lf 1597587) (lf 3211583) (lf 1597587) (lf 1597587)) (node (lf 10847144912192706764834) (lf 918844280247222312) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 125907840344261) (lf 1103490773108179006) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876195) (lf 8191246163922941165590) (lf 1876195) (lf 1876195))) (node (node (lf 1433739) (lf 3359091) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 1116987274044571692) (lf 3288719403) (lf 3288719403)) (node (lf 13758980291) (lf 7969714092754625363980) (lf 13758980291) (lf 13758980291)) (node (lf 16040960227) (lf 6494001601647080685604) (lf 16040960227) (lf 16040960227))) (node (node (lf 819742003734659206) (lf 954863185889493046) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9002857885867424759956) (lf 954873080621727816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62128917192777) (lf 8781343814799604269076) (lf 62128917192777) (lf 62128917192777)) (node (lf 1666396739890462770) (lf 828755796904312874) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214846491) (lf 136348771008632) (lf 2214846491) (lf 2214846491)) (node (lf 12685107373) (lf 1117024657439916144) (lf 12685107373) (lf 12685107373)) (node (lf 1108007568621060246) (lf 6272613643467817746454) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3195149) (lf 8781587036667273412678) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 13221666949) (lf 13221666949)) (node (lf 3288670245) (lf 1035944469373550632) (lf 3288670245) (lf 3288670245)) (node (lf 1468229558448218178) (lf 134704133898320) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 125909316706469) (lf 6051252716781923729434) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 3288604689) (lf 900805692213133323) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 8412670159695316156468) (lf 16040452267) (lf 16040452267)) (node (lf 114912724082885) (lf 792710507210866700) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941709) (lf 7010591500505180471332) (lf 1941709) (lf 1941709))) (node (node (lf 50031738724379) (lf 102263910547514) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802505339063) (lf 9150666034429723279432) (lf 135802505339063) (lf 135802505339063)) (node (lf 1080978823360086160) (lf 6493992585651732906004) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8523817079) (lf 8781541988576371720240) (lf 8523817079) (lf 8523817079))) (node (node (lf 14966579355) (lf 8412526031313100505116) (lf 14966579355) (lf 14966579355)) (node (lf 12819325087) (lf 1103483073842315286) (lf 12819325087) (lf 12819325087)) (node (lf 16711885013) (lf 7453223278585886048278) (lf 16711885013) (lf 16711885013)) (lf 3326231))) (node (node (node (lf 1400971) (lf 3490133) (lf 1400971) (lf 1400971)) (node (lf 12550774955) (lf 1080990361923141672) (lf 12550774955) (lf 12550774955)) (node (lf 4899528773) (lf 7453151215494289850380) (lf 4899528773) (lf 4899528773)) (node (lf 127008828350631) (lf 7674737332057157451802) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 12013707411) (lf 116557561364520) (lf 12013707411) (lf 12013707411)) (node (lf 16174686381) (lf 918834385984782390) (lf 16174686381) (lf 16174686381)) (node (lf 8117504253868195217548) (lf 8781541968785162420236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584177088541343790) (lf 8191291207615796346916) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 8043618172539944263818) (lf 954875276826345483) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515577) (lf 116556689047636) (lf 1515577) (lf 1515577)) (node (lf 1531270608053633044) (lf 7231889370199221420052) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905708437688) (lf 891813888269008952) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 11208532131) (lf 8043735265026314502172) (lf 11208532131) (lf 11208532131)) (node (lf 104466222612656) (lf 1103473179177041956) (lf 104466222612656) (lf 104466222612656)) (node (lf 122610245001371) (lf 7305676347593705472022) (lf 122610245001371) (lf 122610245001371)) (lf 3260711)))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 1138821) (lf 1138821)) (node (lf 125905692565637) (lf 1116991671687872552) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 1103489672657010736) (lf 46734412161093) (lf 46734412161093)) (node (lf 12913288357932668928030) (lf 7969849206241004863510) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 253969) (lf 3539301) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 9150539918246993887276) (lf 97318390243469) (lf 97318390243469)) (node (lf 118760746303684) (lf 6125012663782550487052) (lf 118760746303684) (lf 118760746303684)) (node (lf 57731273269289) (lf 7969876233336327274528) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 810733704834072708) (lf 918833285130780683) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1387139475112869908) (lf 9150539925943575281722) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 13893198023) (lf 7969669061156398088212) (lf 13893198023) (lf 13893198023)) (node (lf 132507057660081) (lf 8191210143922015158310) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 103914654638229) (lf 136347495694347) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399648939) (lf 1117024657037197408) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577667271) (lf 891794097059708948) (lf 16577667271) (lf 16577667271)) (node (lf 3195139) (lf 8781541999571487998020) (lf 3195139) (lf 3195139)))) (node (node (node (lf 106501) (lf 3326271) (lf 106501) (lf 106501)) (node (lf 127005875364007) (lf 1035937872303685672) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377247941) (lf 1103490773510832196) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 7969903249436533407766) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433759) (lf 3473785) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 9150422829054728552500) (lf 3154468903) (lf 3154468903)) (node (lf 14698504387) (lf 8781388846397831544844) (lf 14698504387) (lf 14698504387)) (node (lf 15906463915) (lf 7969741127546529169444) (lf 15906463915) (lf 15906463915))) (node (node (lf 3825475607) (lf 100062001020939) (lf 3825475607) (lf 3825475607)) (node (lf 1499191) (lf 1026930672914923592) (lf 1499191) (lf 1499191)) (node (lf 101553901350691461298454544) (lf 6789122476433113088020) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007219) (lf 7969885246033140170794) (lf 2007219) (lf 2007219))) (node (node (lf 2080595991) (lf 900805692213231644) (lf 2080595991) (lf 2080595991)) (node (lf 1548445) (lf 1103490769752735756) (lf 1548445) (lf 1548445)) (node (lf 1777753) (lf 7305631311597431685142) (lf 1777753) (lf 1777753)) (node (lf 3326221) (lf 1071965570348154950) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1368199) (lf 3490125) (lf 1368199) (lf 1368199)) (node (lf 3825606697) (lf 1035947767908483112) (lf 3825606697) (lf 3825606697)) (node (lf 127007083520195) (lf 134706147213416) (lf 127007083520195) (lf 127007083520195)) (node (lf 1099004218327990436) (lf 7305631313796454940698) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 11879456909) (lf 981870486713761803) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 1026919677798645812) (lf 1450033) (lf 1450033)) (node (lf 121509793849541) (lf 7453313345080875483148) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177901) (lf 828752498369429540) (lf 16175177901) (lf 16175177901))) (node (node (lf 87421711769747) (lf 981894678989979720) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642841239) (lf 954875279644983372) (lf 105015642841239) (lf 105015642841239)) (node (lf 1745107) (lf 7453223277486374420500) (lf 1745107) (lf 1745107)) (node (lf 7986798647) (lf 8781623053369664536624) (lf 7986798647) (lf 7986798647))) (node (node (lf 8191210140627843104918) (lf 819740900531290140) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911309471) (lf 1103500666028621846) (lf 105015911309471) (lf 105015911309471)) (node (lf 1794139) (lf 8781388851895389683734) (lf 1794139) (lf 1794139)) (lf 3277083))) (node (node (node (lf 80999653353768227677749252) (lf 3473755) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 131949851967528) (lf 1417261) (lf 1417261)) (node (lf 5973286983) (lf 666609717644263436) (lf 5973286983) (lf 5973286983)) (node (lf 135805189808295) (lf 7231862355198526914592) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161207443) (lf 9328918568) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 954863185017077814) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 7969930265536739541004) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194319) (lf 6789167522324991524902) (lf 16175194319) (lf 16175194319))) (node (node (lf 18143888236565) (lf 1080976068271767563) (lf 18143888236565) (lf 18143888236565)) (node (lf 3825655849) (lf 1035944470984310868) (lf 3825655849) (lf 3825655849)) (node (lf 121510330785941) (lf 7969786154746709934100) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007261) (lf 909828286778523704) (lf 2007261) (lf 2007261))) (node (node (lf 11476983971) (lf 954848891365916700) (lf 11476983971) (lf 11476983971)) (node (lf 103366442483872) (lf 1103490771363348516) (lf 103366442483872) (lf 103366442483872)) (node (lf 999920078253801626) (lf 8781415873493153955862) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162411))))) (node (node (node (node (node (lf 155653) (lf 3375405) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 837764092583575592) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 1103512761596231716) (lf 13356277955) (lf 13356277955)) (node (lf 14832853149) (lf 8781442895090918227990) (lf 14832853149) (lf 14832853149))) (node (node (lf 95118293082253) (lf 3277151) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351106279510458404) (lf 810742499382820908) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7047028805) (lf 6272568601973985820684) (lf 7047028805) (lf 7047028805)) (node (lf 1108016365720617126) (lf 6789149504627947126816) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3557007381) (lf 918828887084204043) (lf 3557007381) (lf 3557007381)) (node (lf 12550840499) (lf 1026920779055136822) (lf 12550840499) (lf 12550840499)) (node (lf 7449747535) (lf 5903633724897170210836) (lf 7449747535) (lf 7449747535)) (node (lf 16040911023) (lf 792724800862027814) (lf 16040911023) (lf 16040911023))) (node (node (lf 1279039888305635348) (lf 116557561462868) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8120639541) (lf 1035947767908532314) (lf 8120639541) (lf 8120639541)) (node (lf 121510330671253) (lf 828743702276407316) (lf 121510330671253) (lf 121510330671253)) (node (lf 134156258083004) (lf 999900279326097464) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (node (lf 1026919682161262724) (lf 1026920777309929512) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 112713432342723) (lf 1103489673193881656) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690018385) (lf 7674728322658879438870) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9961593105864873607178) (lf 3162479) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 6936768500368374268044) (lf 8486529189186280128556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12175202411205714526218) (lf 7453178237092054122508) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500738601) (lf 8781541979780278698016) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 954862087519248516) (lf 98962489376779) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101716973740197) (lf 1035930177333149754) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040845519) (lf 6051225691885624573972) (lf 16040845519) (lf 16040845519)) (node (lf 132506990543024) (lf 891803992664358950) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 121506572181645) (lf 1080989262411497483) (lf 121506572181645) (lf 121506572181645)) (node (lf 855787295844221098) (lf 1035953267077333092) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14161600663) (lf 936830093333495828) (lf 14161600663) (lf 14161600663)) (node (lf 3178761) (lf 7674755370644922777670) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 112156629106728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7822338331541218279556) (lf 1103496271203270726) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139018789) (lf 936831192845123606) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 139277) (lf 3383707) (lf 139277) (lf 139277)) (node (lf 7449600047) (lf 900818889976905780) (lf 7449600047) (lf 7449600047)) (node (lf 42336231399437) (lf 747674510937079820) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857723248842) (lf 7453250307880231714852) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 466965) (lf 900822189384204346) (lf 466965) (lf 466965)) (node (lf 93696104730989123407855654) (lf 8486529204579442917448) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912724066449) (lf 7674566191972782178324) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859763) (lf 8781623050071129653290) (lf 1859763) (lf 1859763))) (node (node (lf 6375858207) (lf 1116978477548240924) (lf 6375858207) (lf 6375858207)) (node (lf 69823216705591) (lf 1103483073708097556) (lf 69823216705591) (lf 69823216705591)) (node (lf 5973385289) (lf 8781370837496880168982) (lf 5973385289) (lf 5973385289)) (node (lf 3293455) (lf 8781623067663315697738) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1188989886728896516) (lf 3260753) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 90067113590792198824411146) (lf 131948912312360) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15503777987) (lf 6124985642184786214924) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616103) (lf 7453223280784909303834) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 936845490254913676) (lf 98965375057960) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11216124826914795126800) (lf 1026919679543509044) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 130306155323589) (lf 7969849200743446724620) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574823) (lf 7674737337554715590692) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 120409073885339) (lf 109960491696200) (lf 120409073885339) (lf 120409073885339)) (node (lf 135801968320663) (lf 9150611993433217990732) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728707) (lf 6789149498030877360148) (lf 1728707) (lf 1728707)) (node (lf 16577781943) (lf 7305793459875714990136) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805829789) (lf 9150422815860589019164) (lf 10805829789) (lf 10805829789)) (node (lf 12819308721) (lf 1103472079396962336) (lf 12819308721) (lf 12819308721)) (node (lf 122610379350227) (lf 7969741119849947774998) (lf 122610379350227) (lf 122610379350227)) (lf 3522845)))) (node (node (node (node (lf 286731) (lf 3522861) (lf 286731) (lf 286731)) (node (lf 55528894308389) (lf 94566456066088) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 134701315325990) (lf 13624729795) (lf 13624729795)) (node (lf 995415378645057692) (lf 7674674279463350894614) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 112710479093893) (lf 3408225) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292621) (lf 9150422824656682041388) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614661) (lf 7305586270103599759372) (lf 114912455614661) (lf 114912455614661)) (node (lf 57731273498697) (lf 792721502327144480) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 99516339626131) (lf 94567328907308) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388643) (lf 900822186498523194) (lf 12282388643) (lf 12282388643)) (node (lf 6375989319) (lf 6493929535256949604372) (lf 6375989319) (lf 6375989319)) (node (lf 62129856913457) (lf 7453313359374526644262) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88521223397525) (lf 119856096346202) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622839) (lf 1035947769519194202) (lf 16711622839) (lf 16711622839)) (node (lf 9003002017000365523092) (lf 855765300040679444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040505) (lf 7453376422963449479230) (lf 1040505) (lf 1040505)))) (node (node (node (lf 1335435) (lf 3440955) (lf 1335435) (lf 1335435)) (node (lf 56628540153895) (lf 102261024309288) (lf 56628540153895) (lf 56628540153895)) (node (lf 125907840311491) (lf 1103503966845255736) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 7453376400973216923670) (lf 1859683) (lf 1859683))) (node (node (lf 1433745) (lf 3309935) (lf 1433745) (lf 1433745)) (node (lf 8707709974640019669132) (lf 1035922480751755308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 120410416455883) (lf 7010483400919983849484) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129453998121) (lf 972865487422292000) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10671546515) (lf 837769595577647158) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447573) (lf 9150503904843137646664) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750395977) (lf 7231817312605183361044) (lf 53331750395977) (lf 53331750395977)) (node (lf 811091) (lf 7010591503803715354666) (lf 811091) (lf 811091))) (node (node (lf 8117414155484147122316) (lf 131949851967499) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 855786745484361882) (lf 9150666050922397696102) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16577519767) (lf 7674539171474529533974) (lf 16577519767) (lf 16577519767)) (node (lf 3293449) (lf 8781560015069509140550) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128487) (lf 112158642372648) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172896167501956) (lf 1103500669518282826) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1603336999258325028) (lf 999881587628425238) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 270353) (lf 819740903416971292) (lf 270353) (lf 270353)) (node (lf 16040468655) (lf 918833288486420532) (lf 16040468655) (lf 16040468655)) (node (lf 1495239061920104460) (lf 8191120057635816423436) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 130857051963562) (lf 7010555471708161441828) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 729145) (lf 981886979388424203) (lf 729145) (lf 729145)) (node (lf 101717107957911) (lf 8855473093253559795784) (lf 101717107957911) (lf 101717107957911)) (node (lf 941365585509941392) (lf 8781370836397368541204) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007269) (lf 7674728336952530599984) (lf 2007269) (lf 2007269))) (node (node (lf 14966595743) (lf 8412490002516081475612) (lf 14966595743) (lf 14966595743)) (node (lf 96114251522628260181950494) (lf 1103469879702585366) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 8120967257) (lf 7010501420816051503126) (lf 8120967257) (lf 8120967257)) (node (lf 3227927) (lf 1071975465952804952) (lf 3227927) (lf 3227927)))) (node (node (node (lf 614411) (lf 3391829) (lf 614411) (lf 614411)) (node (lf 11745468587) (lf 1080989262411497512) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 7010429357724455305228) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214755541699262988326) (lf 828747000811290650) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1812127763) (lf 109960223064104) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849709) (lf 900819987475267638) (lf 132503030849709) (lf 132503030849709)) (node (lf 121509793800333) (lf 7674737324360576057356) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291535) (lf 7969903257133114802212) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 120409073868947) (lf 1117002668079775816) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076626847213796245654) (lf 1117004866230616140) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 747678908983590932) (lf 1744981) (lf 1744981)) (node (lf 13872496543862660726840) (lf 7453376419664914595896) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2617548835) (lf 9150485866255372320796) (lf 2617548835) (lf 2617548835)) (node (lf 12685090977) (lf 1103489671583268896) (lf 12685090977) (lf 12685090977)) (node (lf 121510733373595) (lf 6494019608349008805910) (lf 121510733373595) (lf 121510733373595)) (lf 3162407)))) (node (node (node (node (lf 548899) (lf 3260721) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 98962489376808) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235375299) (lf 1103500667370799146) (lf 15235375299) (lf 15235375299)) (node (lf 69825498701855) (lf 8781478923887937257494) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 7527046280383705464964) (lf 3424613) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 900814491930394668) (lf 103915460059277) (lf 103915460059277)) (node (lf 972891882211819716) (lf 675616916899020812) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 62129454243881) (lf 828750299346173984) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 117108525670533) (lf 837768496066019380) (lf 117108525670533) (lf 117108525670533)) (node (lf 6863008549520194945170) (lf 9150503897146556252218) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027448519) (lf 7305586274501646270484) (lf 14027448519) (lf 14027448519)) (node (lf 132507192107217) (lf 828753597881057318) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 121506572230805) (lf 131948912312331) (lf 121506572230805) (lf 121506572230805)) (node (lf 34638576050203) (lf 125352782102624) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967054535) (lf 7674737328758622568468) (lf 14967054535) (lf 14967054535)) (node (lf 991329) (lf 7674737355146901635140) (lf 991329) (lf 991329)))) (node (node (node (lf 1597603) (lf 3244351) (lf 1597603) (lf 1597603)) (node (lf 10847144912193109426215) (lf 954873077803057192) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 125908377215173) (lf 1103500668712976446) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789635) (lf 891795196571336726) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695883) (lf 3252619) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 8412535051706494795828) (lf 3288719399) (lf 3288719399)) (node (lf 14698520779) (lf 6125057699778824273932) (lf 14698520779) (lf 14698520779)) (node (lf 16040960203) (lf 6789149506826970382372) (lf 16040960203) (lf 16040960203))) (node (node (lf 2214780949) (lf 981884780365135883) (lf 2214780949) (lf 2214780949)) (node (lf 9002839869819446395028) (lf 981894676372734024) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750363153) (lf 6051252713483388846100) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023669) (lf 7969876238833885413418) (lf 2023669) (lf 2023669))) (node (node (lf 2214846487) (lf 774704900767809564) (lf 2214846487) (lf 2214846487)) (node (lf 12685107357) (lf 1103463281961631756) (lf 12685107357) (lf 12685107357)) (node (lf 1108004269683425430) (lf 6493974572352735019030) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3244301) (lf 972886378143219782) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3244363) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128485) (lf 1117009263874179112) (lf 57727649128485) (lf 57727649128485)) (node (lf 1468229558850879559) (lf 134704670769240) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 130307497435301) (lf 6125039693076896153626) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5436088337) (lf 918820090991050763) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 8855392017465150701620) (lf 12819226791) (lf 12819226791)) (node (lf 121510062301387) (lf 7010591487311040937996) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941677) (lf 7231952429390097743908) (lf 1941677) (lf 1941677))) (node (node (lf 85231410240267290920763402) (lf 954873081225707592) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 101717107859607) (lf 1080973870188331080) (lf 101717107859607) (lf 101717107859607)) (node (lf 1080978823225868432) (lf 6789140490831622602772) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8121147495) (lf 7969903263730184568880) (lf 8121147495) (lf 8121147495))) (node (node (lf 12819095703) (lf 8855247889082935050268) (lf 12819095703) (lf 12819095703)) (node (lf 12819292335) (lf 1103489670912180246) (lf 12819292335) (lf 12819292335)) (node (lf 16711885001) (lf 7674584207470803320854) (lf 16711885001) (lf 16711885001)) (lf 3162395))) (node (node (node (lf 1663115) (lf 3539285) (lf 1663115) (lf 1663115)) (node (lf 12550791339) (lf 1117019159478976552) (lf 12550791339) (lf 12550791339)) (node (lf 57729796874311) (lf 7674512144379207122956) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726941383) (lf 972862188887408666) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14161191059) (lf 119856096297000) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 9150503894947532996662) (lf 132503030833297) (lf 132503030833297)) (node (lf 8707800064226900869260) (lf 7969903243938975268876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110621361578709332299202606) (lf 936838889426518052) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 8043618171440365453450) (lf 981896874993221643) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 31339772813353) (lf 8486529211176512684116) (lf 31339772813353) (lf 31339772813353)) (node (lf 1531272257522401300) (lf 7969759133148945661972) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1121531563521802424) (lf 8781541992974418231352) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11476967587) (lf 8412670146501176623132) (lf 11476967587) (lf 11476967587)) (node (lf 104466222612640) (lf 1103483074781839396) (lf 104466222612640) (lf 104466222612640)) (node (lf 120410684874907) (lf 7453250300183650320406) (lf 120410684874907) (lf 120410684874907)) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 125906229436549) (lf 98964502642728) (lf 125906229436549) (lf 125906229436549)) (node (lf 55530505183301) (lf 1103490772168654896) (lf 55530505183301) (lf 55530505183301)) (node (lf 12913288357382577569822) (lf 8191210135125922136086) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 647185) (lf 3359079) (lf 647185) (lf 647185)) (node (lf 130304007577765) (lf 954857687458938924) (lf 130304007577765) (lf 130304007577765)) (node (lf 118761216090310) (lf 6272586616372495335436) (lf 118761216090310) (lf 118761216090310)) (node (lf 66528037642341) (lf 882793494874718240) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 954848892909928580) (lf 954862082686615563) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11363446580124630417428) (lf 954865384040333370) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14966972619) (lf 8191029990041315360788) (lf 14966972619) (lf 14966972619)) (node (lf 132507124990160) (lf 7305793449980110340134) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 121506840682645) (lf 136348770959456) (lf 121506840682645) (lf 121506840682645)) (node (lf 105015911276715) (lf 131949851967584) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564253847) (lf 8781541973183208931348) (lf 14564253847) (lf 14564253847)) (node (lf 3219847) (lf 7969930296323065118788) (lf 3219847) (lf 3219847)))) (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (node (lf 819750800901554310) (lf 1080973869248479272) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111747289221) (lf 1103500669115629636) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 8191264178321450680342) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695903) (lf 3539321) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 837768495193604148) (lf 4228243499) (lf 4228243499)) (node (lf 8043708269824413548682) (lf 6272640659568023879692) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040878283) (lf 8191102056431446442020) (lf 16040878283) (lf 16040878283))) (node (node (lf 5972959255) (lf 100064887046198) (lf 5972959255) (lf 5972959255)) (node (lf 34638441930791) (lf 1035937872303882312) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858317001) (lf 7010483405318030360596) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023651) (lf 8781541985277836836906) (lf 2023651) (lf 2023651))) (node (node (lf 4228112411) (lf 954848888546983964) (lf 4228112411) (lf 4228112411)) (node (lf 12685058221) (lf 1103500665357533196) (lf 12685058221) (lf 12685058221)) (node (lf 53332287332425) (lf 7453205264187376533526) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162383) (lf 7969930299621600002122) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1630343) (lf 3539277) (lf 1630343) (lf 1630343)) (node (lf 7046832169) (lf 1117012562409111592) (lf 7046832169) (lf 7046832169)) (node (lf 13893181639) (lf 5534689831825006821388) (lf 13893181639) (lf 13893181639)) (node (lf 9003074083391570215076) (lf 7969714100451206758426) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14026940557) (lf 85768349646859) (lf 14026940557) (lf 14026940557)) (node (lf 26941189365801) (lf 1116991671688233012) (lf 26941189365801) (lf 26941189365801)) (node (lf 130305886871749) (lf 7674674273965792755724) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 7453340379872779288612) (lf 15906676941) (lf 15906676941))) (node (node (lf 102815008792731) (lf 981894675969933323) (lf 102815008792731) (lf 102815008792731)) (node (lf 100617327796375) (lf 981896875395989580) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698586323) (lf 8191093040436098662420) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 7674701319752812838968) (lf 16712130791) (lf 16712130791))) (node (node (lf 1318945) (lf 9150404801462079504412) (lf 1318945) (lf 1318945)) (node (lf 860289795624386718) (lf 134700241584150) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 52232909840411) (lf 6494001593950499291158) (lf 52232909840411) (lf 52232909840411)) (lf 3293467))) (node (node (node (lf 81000833945388945089052676) (lf 3539291) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 136347898544168) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047028807) (lf 8781316788803793485836) (lf 7047028807) (lf 7047028807)) (node (lf 1108016365720846534) (lf 7305649331493499338784) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 12013756563) (lf 126452897726504) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 981884780768084022) (lf 3691421747) (lf 3691421747)) (node (lf 1695823) (lf 972854492306014220) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 8781415882289246978086) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143888236557) (lf 1117004865827602443) (lf 18143888236557) (lf 18143888236557)) (node (lf 66524279136297) (lf 9150666041026793046100) (lf 66524279136297) (lf 66524279136297)) (node (lf 117112149942421) (lf 792714905257377812) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007229) (lf 7969930289725995352120) (lf 2007229) (lf 2007229))) (node (node (lf 12013854883) (lf 981870487116922908) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 1103496268921569316) (lf 1597507) (lf 1597507)) (node (lf 990912328639266970) (lf 7305703369191469744150) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195179))))) (node (node (node (node (node (lf 286725) (lf 3440941) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 918828887084204072) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 1103478676869480486) (lf 13624713411) (lf 13624713411)) (node (lf 14832804045) (lf 7010591492808599076886) (lf 14832804045) (lf 14832804045))) (node (node (lf 112710479126669) (lf 3293535) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351104630041640972) (lf 819749696624312364) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5973352521) (lf 6493929530858903093260) (lf 5973352521) (lf 5973352521)) (node (lf 9076870067985174806694) (lf 7674593220167616217120) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5704491029) (lf 954857688331354156) (lf 5704491029) (lf 5704491029)) (node (lf 12148170915) (lf 1035927978309894198) (lf 12148170915) (lf 12148170915)) (node (lf 5302214727) (lf 6051207677487115059220) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317645164718) (lf 7010591501604692099110) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1279039888305635340) (lf 116556688949259) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8120639529) (lf 1080983764853325914) (lf 8120639529) (lf 8120639529)) (node (lf 9003002018649834406084) (lf 7305766418486741418004) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523735103) (lf 1071957873766760504) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1335431) (lf 3408183) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 1116992771199516712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853827) (lf 1103490772705525816) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510338129) (lf 7969876227838769135638) (lf 6510338129) (lf 6510338129))) (node (node (lf 1187979) (lf 3244399) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488486564) (lf 8855464070661142249516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12175256455500821782538) (lf 7969687071156861091852) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 57731139051561) (lf 7969903254934091546656) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1237015) (lf 1026919680415924276) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 1116994970625966138) (lf 101716973740181) (lf 101716973740181)) (node (lf 8781650092566125297862) (lf 6125012668180596998164) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974947) (lf 936839988938145830) (lf 974947) (lf 974947))) (node (node (lf 6936696433977169445004) (lf 1117019160485757030) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 855787295844221082) (lf 9150666049822886068324) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16577716423) (lf 972858890352525332) (lf 16577716423) (lf 16577716423)) (node (lf 3211529) (lf 7969903275824812474438) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 1026932871938015272) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412634141899923931268) (lf 1103500669249847366) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1603338648727339076) (lf 8781587010278994346006) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 2214731789) (lf 85771235426332) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 918833286473154612) (lf 11879702699) (lf 11879702699)) (node (lf 44535388872717) (lf 7305676342096147333132) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857723248810) (lf 7969759141945038684196) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 729109) (lf 918836587893719098) (lf 729109) (lf 729109)) (node (lf 93696104730989123407855638) (lf 8855464086054305038408) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178579089) (lf 7969714097152671875092) (lf 132505178579089) (lf 132505178579089)) (node (lf 1728691) (lf 7305739412282139934768) (lf 1728691) (lf 1728691))) (node (node (lf 10805829787) (lf 85770363011100) (lf 10805829787) (lf 10805829787)) (node (lf 11732412989545260630046) (lf 1103489670777962516) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8120901717) (lf 6272631657866327261206) (lf 8120901717) (lf 8120901717)) (node (lf 3326223) (lf 972891875701358672) (lf 3326223) (lf 3326223)))) (node (node (node (lf 106507) (lf 3293521) (lf 106507) (lf 106507)) (node (lf 10994466657705893576714) (lf 136347495694376) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15503843527) (lf 6272559594774731063308) (lf 15503843527) (lf 15503843527)) (node (lf 57731273252903) (lf 6789149501329412243482) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1204243) (lf 100064618266664) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795094032) (lf 9150666023434607001652) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 114912724033677) (lf 7674728317161321299980) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856897103) (lf 7969885242734605287460) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 102815008776339) (lf 1026930675263766600) (lf 102815008776339) (lf 102815008776339)) (node (lf 7010591510958326464662) (lf 1035940072937799756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728659) (lf 7010510426915794632724) (lf 1728659) (lf 1728659)) (node (lf 2023607) (lf 7453367412465659838520) (lf 2023607) (lf 2023607))) (node (node (lf 10805813393) (lf 837755301054070812) (lf 10805813393) (lf 10805813393)) (node (lf 12819308705) (lf 1103478676466827296) (lf 12819308705) (lf 12819308705)) (node (lf 122610379350219) (lf 8191102048734865047574) (lf 122610379350219) (lf 122610379350219)) (lf 3178785)))) (node (node (node (node (lf 548875) (lf 3178801) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 819754091852234792) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 1103478677137915946) (lf 14161600707) (lf 14161600707)) (node (lf 1826911) (lf 7969822184643240591382) (lf 1826911) (lf 1826911))) (node (node (lf 112711552966797) (lf 3514795) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577771) (lf 837764097147093036) (lf 130304007577771) (lf 130304007577771)) (node (lf 119310502125765) (lf 7453160222693544607756) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731273498665) (lf 7231952427191074488352) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 117108525670547) (lf 1080958476085461003) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 9150485882748046737466) (lf 12282388627) (lf 12282388627)) (node (lf 7449731143) (lf 6789077440436839301140) (lf 7449731143) (lf 7449731143)) (node (lf 62129856716849) (lf 7674674288259443916838) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88521223397517) (lf 1080983764853276683) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622837) (lf 1117012562812010586) (lf 16711622837) (lf 16711622837)) (node (lf 14967054547) (lf 7305793440084505690132) (lf 14967054547) (lf 14967054547)) (node (lf 1040497) (lf 7674737351848366751806) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1597579) (lf 3506491) (lf 1597579) (lf 1597579)) (node (lf 10846928735012546469922) (lf 1116994970222805032) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 125908377182403) (lf 134702523285560) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 7674737329858134196246) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695889) (lf 3342703) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488437388) (lf 9150666019036560490540) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893214411) (lf 7231844329804901122060) (lf 13893214411) (lf 13893214411)) (node (lf 66527500509225) (lf 8781623044573571514400) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12282159251) (lf 900819990092513334) (lf 12282159251) (lf 12282159251)) (node (lf 101716973625493) (lf 954873078608461896) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843418185) (lf 7305604288900155785236) (lf 62127843418185) (lf 62127843418185)) (node (lf 811059) (lf 7305739408983605051434) (lf 811059) (lf 811059))) (node (node (lf 8117414157133615890572) (lf 136348502573176) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1548475) (lf 1080990362862747750) (lf 1548475) (lf 1548475)) (node (lf 1108007568621060294) (lf 693636812966674454) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3326217) (lf 7969930297422576746566) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 13221601413) (lf 13221601413)) (node (lf 3825541159) (lf 116554675683368) (lf 3825541159) (lf 3825541159)) (node (lf 1468216364308684866) (lf 134703731245130) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1603338648727093284) (lf 8781650060673777647638) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 401425) (lf 837755301926486044) (lf 401425) (lf 401425)) (node (lf 11745452199) (lf 8043735278220454035508) (lf 11745452199) (lf 11745452199)) (node (lf 1495237412451287052) (lf 765688909446594572) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974509) (lf 7969786163542802956324) (lf 1974509) (lf 1974509))) (node (node (lf 1269787) (lf 102263910301754) (lf 1269787) (lf 1269787)) (node (lf 105015777091751) (lf 9150620998433449492552) (lf 105015777091751) (lf 105015777091751)) (node (lf 8855378520966094717072) (lf 6125057704176870785044) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007253) (lf 7453376415266868084784) (lf 2007253) (lf 2007253))) (node (node (lf 10671579287) (lf 774704906270769180) (lf 10671579287) (lf 10671579287)) (node (lf 12819325111) (lf 1103472078725873686) (lf 12819325111) (lf 12819325111)) (node (lf 8120901705) (lf 7231862349700968775702) (lf 8120901705) (lf 8120901705)) (lf 3277079))) (node (node (node (lf 1155211) (lf 3424597) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 1117018059967332392) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933166964805) (lf 7231790286609372577804) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143526599) (lf 7305793443383040573466) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10134659219) (lf 112159514787880) (lf 10134659219) (lf 10134659219)) (node (lf 16174686383) (lf 9150485880549023481910) (lf 16174686383) (lf 16174686383)) (node (lf 130305886822541) (lf 7969885229540465754124) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438291503) (lf 8781559996377811468324) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6862900449933387776138) (lf 109960223506504) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653869361651826838) (lf 1035944469373648980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1531272257522516036) (lf 6494019607249497178132) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905775325369) (lf 7674737348549831868472) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2885984291) (lf 900805695837372444) (lf 2885984291) (lf 2885984291)) (node (lf 12685025441) (lf 1103500666699710496) (lf 12685025441) (lf 12685025441)) (node (lf 122610245066955) (lf 6789167513528898502678) (lf 122610245066955) (lf 122610245066955)) (lf 3211559)))) (node (node (node (node (lf 9518817198302440800260) (lf 3309873) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 99517413499013) (lf 1026919677798285352) (lf 99517413499013) (lf 99517413499013)) (node (lf 8338874188302428700867) (lf 134701583761450) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12913153249393756454942) (lf 7305766419586253045782) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 7527046286980976582794) (lf 3457381) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739125901) (lf 918828890439909420) (lf 130303739125901) (lf 130303739125901)) (node (lf 972891882211819716) (lf 8781325796003048243212) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 66527500755017) (lf 7305793446681575456800) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117110136348821) (lf 900818890580885556) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 918836587021303866) (lf 1482805) (lf 1482805)) (node (lf 14966989007) (lf 7453160227091591118868) (lf 14966989007) (lf 14966989007)) (node (lf 132507192107185) (lf 8781478932684030279718) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 121506572230797) (lf 131950724382816) (lf 121506572230797) (lf 121506572230797)) (node (lf 1414164371814629402) (lf 1117019159478976608) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16577716441) (lf 7969885233938512265236) (lf 16577716441) (lf 16577716441)) (node (lf 925793) (lf 7969885260326791331908) (lf 925793) (lf 925793)))) (node (node (node (lf 7158066364012550996100) (lf 3277119) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109418018) (lf 109957605818408) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 117111478853765) (lf 1103503967247908926) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789603) (lf 8781541974282720559126) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302663) (lf 3408249) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 9150404814656219037748) (lf 4228259887) (lf 4228259887)) (node (lf 120410416439491) (lf 7969732107153134878732) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040960171) (lf 7010510435711887654948) (lf 16040960171) (lf 16040960171))) (node (node (lf 188437) (lf 981884783653765174) (lf 188437) (lf 188437)) (node (lf 9002857884217955877012) (lf 9150566955237920948296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 101553310987325458780586000) (lf 6125039689778361270292) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007267) (lf 7453376411968333201450) (lf 2007267) (lf 2007267))) (node (node (lf 4228128799) (lf 810733698323644444) (lf 4228128799) (lf 4228128799)) (node (lf 1548469) (lf 1103464381473275916) (lf 1548469) (lf 1548469)) (node (lf 1108007568620961942) (lf 6789122477532624715798) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3260685) (lf 8781623065464292442182) (lf 3260685) (lf 3260685)))) (node (node (node (lf 882795696851353733) (lf 3342667) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3825541157) (lf 116556688949288) (lf 3825541157) (lf 3825541157)) (node (lf 1468229558850871362) (lf 1103512765085892696) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1099008066820260036) (lf 7010483408616565243930) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 5436219409) (lf 954848888546885643) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 9150539922645040398388) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323595) (lf 7231952416195958210572) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175177957) (lf 7305739405685070168100) (lf 16175177957) (lf 16175177957))) (node (node (lf 85232590831888008332066826) (lf 954873077803057163) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802102669479) (lf 1117002667207360584) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728595) (lf 7010501419716539875348) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 7969930285327948841008) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966579351) (lf 9150395794262824747036) (lf 14966579351) (lf 14966579351)) (node (lf 12819292319) (lf 1103492969447112726) (lf 12819292319) (lf 12819292319)) (node (lf 136903762026697) (lf 7969732112650693017622) (lf 136903762026697) (lf 136903762026697)) (lf 3195163))) (node (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 12550758563) (lf 126452293746728) (lf 12550758563) (lf 12550758563)) (node (lf 5436416071) (lf 7969660049559096819724) (lf 5436416071) (lf 5436416071)) (node (lf 135805726941351) (lf 6125057710773940551712) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10403111059) (lf 9060483112) (lf 10403111059) (lf 10403111059)) (node (lf 16174686353) (lf 954863183003811894) (lf 16174686353) (lf 16174686353)) (node (lf 8707854109071898132620) (lf 909804097522712588) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503584176538181550126) (lf 972867686445547556) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 8043618172539877081226) (lf 1026932871938015243) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825655861) (lf 9150611997831264501844) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530437) (lf 6789194534027151147028) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905573990584) (lf 7674755362948341383224) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 12013838499) (lf 8855392004271011168284) (lf 12013838499) (lf 12013838499)) (node (lf 104466222547104) (lf 1103486373316771876) (lf 104466222547104) (lf 104466222547104)) (node (lf 999920078253867210) (lf 7674611229068567592982) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 1335429) (lf 1335429)) (node (lf 810742502000967812) (lf 837769590141796392) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55531042054213) (lf 1103500667773452336) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967070927) (lf 855766399552307222) (lf 14967070927) (lf 14967070927))) (node (node (lf 385055) (lf 3457383) (lf 385055) (lf 385055)) (node (lf 130304007577741) (lf 1026915279752134700) (lf 130304007577741) (lf 130304007577741)) (node (lf 118761216090308) (lf 7010456379322219577356) (lf 118761216090308) (lf 118761216090308)) (node (lf 62129454227529) (lf 7674737335355692335136) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 954862087519248530) (lf 954862086377865268) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1387137825643986964) (lf 1116994970223116346) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16040714443) (lf 675621314945531924) (lf 16040714443) (lf 16040714443)) (node (lf 132507124990128) (lf 7674728331454972461094) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 103914654638221) (lf 9060728928) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911276699) (lf 136347898544224) (lf 105015911276699) (lf 105015911276699)) (node (lf 16577667223) (lf 7969903248337021779988) (lf 16577667223) (lf 16577667223)) (node (lf 3252619) (lf 936856481612562500) (lf 3252619) (lf 3252619)))) (node (node (node (lf 303109) (lf 3547567) (lf 303109) (lf 303109)) (node (lf 1035923583015338118) (lf 1117002666804314152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907840311429) (lf 1103503967650562116) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859779) (lf 909809595080851478) (lf 1859779) (lf 1859779))) (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 7822320306140008218676) (lf 7449468971) (lf 7449468971)) (node (lf 1679437) (lf 6494001588452941152268) (lf 1679437) (lf 1679437)) (node (lf 16040878251) (lf 747687705076613156) (lf 16040878251) (lf 16040878251))) (node (node (lf 466967) (lf 1035927978913873974) (lf 466967) (lf 466967)) (node (lf 34638441930775) (lf 1080973869248675912) (lf 34638441930775) (lf 34638441930775)) (node (lf 132505178595533) (lf 7231844334202947633172) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023635) (lf 7969903260431649685546) (lf 2023635) (lf 2023635))) (node (node (lf 6375596059) (lf 85768349745180) (lf 6375596059) (lf 6375596059)) (node (lf 12685058205) (lf 134699570495500) (lf 12685058205) (lf 12685058205)) (node (lf 66526963769429) (lf 7674566193072293806102) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211535) (lf 8191291228506517274698) (lf 3211535) (lf 3211535)))) (node (node (node (lf 335889) (lf 3178833) (lf 335889) (lf 335889)) (node (lf 7046897705) (lf 119855223881768) (lf 7046897705) (lf 7046897705)) (node (lf 127007486189767) (lf 5682263784414951669772) (lf 127007486189767) (lf 127007486189767)) (node (lf 1099008066820014244) (lf 720660609754202138) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 11879587985) (lf 1080949679992307723) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672361) (lf 98964503003188) (lf 62125695672361) (lf 62125695672361)) (node (lf 112713566560397) (lf 7969822179145682452492) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 8781505953182282924068) (lf 15906676909) (lf 15906676909))) (node (node (lf 120407194837147) (lf 981894679258415176) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642742935) (lf 1035940071327137868) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916739) (lf 738671709728833556) (lf 14295916739) (lf 14295916739)) (node (lf 2040055) (lf 7969849224932702535736) (lf 2040055) (lf 2040055))) (node (node (lf 6509830173) (lf 819740902544556060) (lf 6509830173) (lf 6509830173)) (node (lf 12819341497) (lf 1103512760656707606) (lf 12819341497) (lf 12819341497)) (node (lf 1558297154224275482) (lf 6789149499130388987926) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326235))) (node (node (node (lf 81000834017446539126980612) (lf 3162463) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 7822230229749414133804) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933703852101) (lf 5903633720499123699724) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108016365720846502) (lf 8191093047033168429088) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14161240211) (lf 8456044555) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 981884782781349942) (lf 3959857203) (lf 3959857203)) (node (lf 5436465227) (lf 8781623033578455236620) (lf 5436465227) (lf 5436465227)) (node (lf 132507192058063) (lf 6789194543922755797030) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 15944730714125) (lf 981901273039798283) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639543) (lf 1080980467258097748) (lf 8120639543) (lf 8120639543)) (node (lf 121510599237829) (lf 7305739396888977145876) (lf 121510599237829) (lf 121510599237829)) (node (lf 1941725) (lf 936849884542795832) (lf 1941725) (lf 1941725))) (node (node (lf 15235080355) (lf 1116978477548699676) (lf 15235080355) (lf 15235080355)) (node (lf 4765294659) (lf 1103500666968145956) (lf 4765294659) (lf 4765294659)) (node (lf 999919527894007962) (lf 7453277321781414592534) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244331))))) (node (node (node (node (node (lf 548869) (lf 3457325) (lf 548869) (lf 548869)) (node (lf 29140078370853) (lf 94564442800168) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161584323) (lf 1103483074916057126) (lf 14161584323) (lf 14161584323)) (node (lf 14832803997) (lf 7231952421693516349462) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552868493) (lf 3318163) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351106279510409228) (lf 9150404810258172526636) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7047094345) (lf 6789077436038792790028) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243941) (lf 747685506053357600) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5704687637) (lf 981879286095626284) (lf 5704687637) (lf 5704687637)) (node (lf 12148170899) (lf 1080963974583681078) (lf 12148170899) (lf 12148170899)) (node (lf 6375989323) (lf 6124994653782087483412) (lf 6375989323) (lf 6375989323)) (node (lf 1974385) (lf 7231952430489609371686) (lf 1974385) (lf 1974385))) (node (node (lf 1279038238836817932) (lf 116557561708628) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12416639157) (lf 1117012562409160794) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834406036) (lf 7969849205141493235732) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523604031) (lf 7305793463174249873470) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 1026919682631049348) (lf 100064014286888) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125907571876035) (lf 1103496270263746616) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332689952801) (lf 882787997316579350) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1187975) (lf 3260783) (lf 1187975) (lf 1187975)) (node (lf 8707655931444491223180) (lf 9150611975841031946284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12175256455500754599946) (lf 6051252709085342334988) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642313) (lf 7969930276531855818784) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1252030385236402194) (lf 1080962874132037643) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 99517816152213) (lf 918844281589432392) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712209) (lf 6789095454835348815892) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 972868785957175334) (lf 974931) (lf 974931))) (node (node (lf 8117414157133615939732) (lf 126452293746699) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855787295844155546) (lf 1080989263351119972) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14966907031) (lf 8781623037976501747732) (lf 14966907031) (lf 14966907031)) (node (lf 3227913) (lf 8191264204709729747014) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 4630683653) (lf 4630683653)) (node (lf 2751782949) (lf 1080976068271767592) (lf 2751782949) (lf 2751782949)) (node (lf 8412670170696942895236) (lf 134703462809670) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1603338648727339044) (lf 972859989864153110) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 3288473613) (lf 810733698323546123) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 8486421107193269551156) (lf 11879702695) (lf 11879702695)) (node (lf 1495239061920104516) (lf 7453250294686092181516) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 130857723052202) (lf 8191120070829955956772) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 466977) (lf 954865381221548043) (lf 466977) (lf 466977)) (node (lf 105015777091763) (lf 9150611991234194735176) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178546321) (lf 8191075026037589147668) (lf 132505178546321) (lf 132505178546321)) (node (lf 1108019663920054450) (lf 7969822198936891752496) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10805829783) (lf 6641602571436743295004) (lf 10805829783) (lf 10805829783)) (node (lf 11732696719070832476190) (lf 1103490770289606676) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 66526963769417) (lf 6493992586751244533782) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162391) (lf 8781623070961850581072) (lf 3162391) (lf 3162391)))) (node (node (node (lf 221195) (lf 3342673) (lf 221195) (lf 221195)) (node (lf 10994520702000933650442) (lf 8456503336) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8486430125394151096454) (lf 6493920523659648335884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 7453250302382673575962) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1543675923) (lf 100059182333963) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914660876304) (lf 1080962875072053300) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 121510062301325) (lf 7969876222341210996748) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856897071) (lf 8191246171619522560036) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 120407194820755) (lf 1035937874518523976) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653869361651925158) (lf 9150666036628746534988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569923) (lf 7969741118750436147220) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 7674728341350577111096) (lf 2039929) (lf 2039929))) (node (node (lf 88521290514576) (lf 8043681221830785957916) (lf 88521290514576) (lf 88521290514576)) (node (lf 12819243169) (lf 1103483074513403936) (lf 12819243169) (lf 12819243169)) (node (lf 122610379350171) (lf 747680008495218710) (lf 122610379350171) (lf 122610379350171)) (lf 3277089)))) (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 837768490630152232) (lf 99517413499043) (lf 99517413499043)) (node (lf 15235342531) (lf 1103489672254357546) (lf 15235342531) (lf 15235342531)) (node (lf 69825498701915) (lf 8191183113528157863958) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 6346382602072256233604) (lf 3375461) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460059301) (lf 900814489917128748) (lf 103915460059301) (lf 103915460059301)) (node (lf 119311039013063) (lf 7674521151578461880332) (lf 119311039013063) (lf 119311039013063)) (node (lf 66528037642343) (lf 7305739403486046912544) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117110136283283) (lf 94567329153068) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824099) (lf 918836585008037946) (lf 12550824099) (lf 12550824099)) (node (lf 7449862223) (lf 7010438369321756573716) (lf 7449862223) (lf 7449862223)) (node (lf 7584161873) (lf 7969822193439333613606) (lf 7584161873) (lf 7584161873))) (node (node (lf 121506840682651) (lf 125351037239307) (lf 121506840682651) (lf 121506840682651)) (node (lf 136351858475188) (lf 1035953265466703968) (lf 136351858475188) (lf 136351858475188)) (node (lf 14564352199) (lf 7969876226739257507860) (lf 14564352199) (lf 14564352199)) (node (lf 1040481) (lf 972881980096708670) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 10847144907794660253730) (lf 102263037575208) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 117111747322053) (lf 1103489673596534846) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504023779) (lf 7969885235038023893014) (lf 15504023779) (lf 15504023779))) (node (node (lf 1302667) (lf 3482023) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 1080958477025542188) (lf 1433647) (lf 1433647)) (node (lf 120410282221763) (lf 7305631306099873546252) (lf 120410282221763) (lf 120410282221763)) (node (lf 108807751488355205353373736) (lf 6272640672762163413028) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12282224791) (lf 954863182198259723) (lf 12282224791) (lf 12282224791)) (node (lf 9002857885867424759972) (lf 9150539933640156676168) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192781) (lf 7969687075554907602964) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 7969822195638356869162) (lf 679987) (lf 679987))) (node (node (lf 1302559) (lf 136347898544139) (lf 1302559) (lf 1302559)) (node (lf 12685107381) (lf 1117019159881777254) (lf 12685107381) (lf 12685107381)) (node (lf 999917878626533526) (lf 6125039690877872898070) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3178765) (lf 936857581124190278) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 11074183301) (lf 11074183301)) (node (lf 7046766631) (lf 1026937269984591912) (lf 7046766631) (lf 7046766631)) (node (lf 12027736546106405347394) (lf 1103500669920936016) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 130307497681061) (lf 1071939182069088278) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 663569) (lf 900805696441352220) (lf 663569) (lf 663569)) (node (lf 12819226795) (lf 954862083492184116) (lf 12819226795) (lf 12819226795)) (node (lf 1495239061920055308) (lf 7969786150348663422988) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1941733) (lf 792723701350400036) (lf 1941733) (lf 1941733))) (node (node (lf 50029859676187) (lf 1080966172666970123) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015777091735) (lf 1035937873914544200) (lf 105015777091735) (lf 105015777091735)) (node (lf 1080978823360118928) (lf 6272631656766815633428) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2007221) (lf 7969885249331675054128) (lf 2007221) (lf 2007221))) (node (node (lf 12819095707) (lf 8043591149838238384156) (lf 12819095707) (lf 12819095707)) (node (lf 12819325103) (lf 1103475377260806166) (lf 12819325103) (lf 12819325103)) (node (lf 14564368585) (lf 7305649325995941199894) (lf 14564368585) (lf 14564368585)) (lf 3293463))) (node (node (node (lf 1269899) (lf 3473749) (lf 1269899) (lf 1269899)) (node (lf 11611234467) (lf 125352782102568) (lf 11611234467) (lf 11611234467)) (node (lf 57729259987013) (lf 7305577262904345001996) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526567) (lf 7453376403172240179226) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10403094675) (lf 116557292929064) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 900819989488533558) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898132676) (lf 891789699013197836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503521126143398363182) (lf 7969930278730879074340) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 8043492070650799079562) (lf 109960491941960) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653868811560468630) (lf 1117009263874277460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1531272257522515988) (lf 6789167512429386874900) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905708437720) (lf 7969885253729721565240) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2886000675) (lf 918820094346887196) (lf 2886000675) (lf 2886000675)) (node (lf 12416589985) (lf 134700912672800) (lf 12416589985) (lf 12416589985)) (node (lf 122610245066907) (lf 7010528442413815775254) (lf 122610245066907) (lf 122610245066907)) (lf 3227943)))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 1080962874132037672) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 1103486374122078256) (lf 1613893) (lf 1613893)) (node (lf 105785658228184424664121374) (lf 7674701301061115166742) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 7527046286980775231620) (lf 3506533) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915728511141) (lf 8412670155297269645356) (lf 103915728511141) (lf 103915728511141)) (node (lf 114362699792580) (lf 6051225687487578062860) (lf 114362699792580) (lf 114362699792580)) (node (lf 66527500754985) (lf 7674728328156437577760) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117110136283269) (lf 900818886352863243) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387139475112869924) (lf 954865382027067450) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16040730831) (lf 7674521155976508391444) (lf 16040730831) (lf 16040730831)) (node (lf 132507191877809) (lf 7969849215037097885734) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88521223348365) (lf 136348502524000) (lf 88521223348365) (lf 88521223348365)) (node (lf 1414162721943142426) (lf 126452293746784) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967054487) (lf 8191246162823429537812) (lf 14967054487) (lf 14967054487)) (node (lf 3187075) (lf 891820485338775620) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3309887) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 1026930672914726952) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907571875973) (lf 134702925938750) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892579) (lf 7674755344256643710998) (lf 1892579) (lf 1892579))) (node (node (lf 1695879) (lf 3449251) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 819754096684089396) (lf 7449485359) (lf 7449485359)) (node (lf 14698537163) (lf 738667311682322444) (lf 14698537163) (lf 14698537163)) (node (lf 15906660555) (lf 7674593222366639472676) (lf 15906660555) (lf 15906660555))) (node (node (lf 270359) (lf 100064618610742) (lf 270359) (lf 270359)) (node (lf 9002857885867424645268) (lf 981894678385999944) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 101553901283135817486237712) (lf 6493974571253223391252) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007251) (lf 7674737340853250474026) (lf 2007251) (lf 2007251))) (node (node (lf 6375612447) (lf 837755296490520604) (lf 6375612447) (lf 6375612447)) (node (lf 1548461) (lf 1103478675124649996) (lf 1548461) (lf 1548461)) (node (lf 1108007568218308758) (lf 7231844335302459260950) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3293453) (lf 8781650087062056714310) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1237127) (lf 3457357) (lf 1237127) (lf 1237127)) (node (lf 7046766629) (lf 119853210615848) (lf 7046766629) (lf 7046766629)) (node (lf 13490512067) (lf 134705073422430) (lf 13490512067) (lf 13490512067)) (node (lf 1099008066820260004) (lf 7231844337501482516506) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10805715085) (lf 954848892238331932) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 954862085505450036) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082829) (lf 7305739392490930634764) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177933) (lf 7969822192339821985828) (lf 16175177933) (lf 16175177933))) (node (node (lf 85232590957989897410068490) (lf 954873081494143048) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642841255) (lf 9150539935839179931724) (lf 105015642841255) (lf 105015642841255)) (node (lf 6107603027) (lf 7231862348601457147924) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 972874283515314224) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966841503) (lf 810733703289798684) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309487) (lf 1103496267982045206) (lf 105015911309487) (lf 105015911309487)) (node (lf 136354006204616) (lf 8191093041535610290198) (lf 136354006204616) (lf 136354006204616)) (lf 3244315))) (node (node (node (lf 42334217805837) (lf 3440987) (lf 42334217805837) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 1117024657037197352) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57730333745223) (lf 8191020978444014092300) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143297191) (lf 7010501426313609642016) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013723795) (lf 6442778635) (lf 12013723795) (lf 12013723795)) (node (lf 1080961229026328720) (lf 9150539923744552026166) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8707854107422429315212) (lf 8781559983183671934988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 8781623046772594769956) (lf 16175194343) (lf 16175194343))) (node (node (lf 1286173) (lf 1080976069815566412) (lf 1286173) (lf 1286173)) (node (lf 66524279136309) (lf 1026937271729553492) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311307530389) (lf 7231916391796985692180) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007277) (lf 7969903268128231079992) (lf 2007277) (lf 2007277))) (node (node (lf 15235063971) (lf 9150539909450900865052) (lf 15235063971) (lf 15235063971)) (node (lf 104465954111648) (lf 1103489671851704356) (lf 104465954111648) (lf 104465954111648)) (node (lf 999920078253867162) (lf 7969759134248457289750) (lf 999920078253867162) (lf 999920078253867162)) (lf 3408169)))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 1597573) (lf 1597573)) (node (lf 1026919682631049378) (lf 900819985864507432) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55531042086981) (lf 1103503966308384816) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070879) (lf 7305793441184017317910) (lf 14967070879) (lf 14967070879))) (node (node (lf 647199) (lf 3309929) (lf 647199) (lf 647199)) (node (lf 103915460010125) (lf 1116987273641721900) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 7231817308207136849932) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 7969885240535582031904) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 954862087049461892) (lf 981883680853491723) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1387139475112755220) (lf 102263037886522) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14966972615) (lf 8781325800401094754324) (lf 14966972615) (lf 14966972615)) (node (lf 1085498367919390896) (lf 7969876236634862157862) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 121506840682637) (lf 8456503307) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015911211163) (lf 8855473108646722584676) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967005383) (lf 909808495569223700) (lf 14967005383) (lf 14967005383)) (node (lf 3318163) (lf 972885278631592004) (lf 3318163) (lf 3318163)))) (node (node (node (lf 565253) (lf 3195205) (lf 565253) (lf 565253)) (node (lf 1035927981061849222) (lf 109959619084328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377182341) (lf 134703328591940) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859747) (lf 8781559988681230073878) (lf 1859747) (lf 1859747))) (node (node (lf 7600842271574581133446) (lf 3219847) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 900818887963639860) (lf 4228243495) (lf 4228243495)) (node (lf 44535388921925) (lf 6789149493632830849036) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040681643) (lf 8781397866791225835556) (lf 16040681643) (lf 16040681643))) (node (node (lf 729111) (lf 100064014286859) (lf 729111) (lf 729111)) (node (lf 31339772698647) (lf 1117002666804510792) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178595529) (lf 7305631310497920057364) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023603) (lf 7969930282029413957674) (lf 2023603) (lf 2023603))) (node (node (lf 4228112407) (lf 1026906483658653724) (lf 4228112407) (lf 4228112407)) (node (lf 12684992669) (lf 1103472078591655956) (lf 12684992669) (lf 12684992669)) (node (lf 6510288981) (lf 7969714098252183502870) (lf 6510288981) (lf 6510288981)) (node (lf 3244303) (lf 8191327257303536304202) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598033) (lf 3211601) (lf 598033) (lf 598033)) (node (lf 89464347826477860678582308) (lf 125351037239336) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15503794375) (lf 5903624713299868942348) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 6272631660065350516762) (lf 1892455) (lf 1892455))) (node (node (lf 14027071633) (lf 85770362912779) (lf 14027071633) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 8855464075059188760628) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121509793849485) (lf 828739304229896204) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906480301) (lf 7674728330355460833316) (lf 15906480301) (lf 15906480301))) (node (node (lf 102814874558611) (lf 109960223260744) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802505322663) (lf 1117004865827766348) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295916691) (lf 8781388850795878055956) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 8191210153817619808312) (lf 16712130743) (lf 16712130743))) (node (node (lf 53328528777233) (lf 837755299040804892) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819341489) (lf 1103478676064174106) (lf 12819341489) (lf 12819341489)) (node (lf 1558297154224209946) (lf 7010510428015306260502) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3440925))) (node (node (node (lf 95117487743109) (lf 3211615) (lf 95117487743109) (lf 95117487743109)) (node (lf 24741897609229) (lf 810742497369554988) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416069) (lf 6051207673089068548108) (lf 5436416069) (lf 5436416069)) (node (lf 1071983720075411622) (lf 8781388857392947822624) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7748434236364146507923) (lf 9329164328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 1116992771199860790) (lf 3959873587) (lf 3959873587)) (node (lf 5436465223) (lf 1071933684510949388) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058031) (lf 7674638259462424887334) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143888187405) (lf 981901276328181844) (lf 18143888187405) (lf 18143888187405)) (node (lf 3825639465) (lf 1117009264277127252) (lf 3825639465) (lf 3825639465)) (node (lf 121510599237781) (lf 7674674278363839266836) (lf 121510599237781) (lf 121510599237781)) (node (lf 1941693) (lf 972878681561825336) (lf 1941693) (lf 1941693))) (node (node (lf 12013887651) (lf 85770363469852) (lf 12013887651) (lf 12013887651)) (node (lf 5033730115) (lf 1103503965503078436) (lf 5033730115) (lf 5033730115)) (node (lf 14832853205) (lf 7969786155846221561878) (lf 14832853205) (lf 14832853205)) (lf 3260715))))))
set_option maxRecDepth 524288 in
private def p34210 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f3a14fc29f0f05452616b90c2a28f071c843c057210d451631e8034a2871b443c14807915e201a8a0c6cd0e4544fe1db82a4a27b05dc0f3513b844244e636d8782a26f015c0e38130834b0ee40d251358ba640123ecc06903760e4c3ec8152a0ff1b7c27747f98ff20992459c48f0aa11f663ec8266906f18843ffc5610bf51f663ff87d89067221c41b47ef8f020fc21e5c2bf03760e4c83f83cb0fde22cc419485590762152899c7af0fa722f43e9513180ca031c140804300f144be02c81c706a604c2896c1c7017d44ae0f882208ff7117c2d947c18ff6099a051c7c1014544a60708513017d449e07091258a2a02fa891c7eb00f9448623a911f8e1a14da88ec78914e9446e03490a0a233210c3d151179fd60fd288ac6250a711ef605188510f79444e20084a68fe71fcc0515111857241fa887c0e1221544364228851917e2142885c071058a02fa3ddc0a30f7622f43d18063000a089a884c2f3017d441e06e81e68c371e2430d510580b20b1c05f510388fe14d2880c1bb00ce03ac87fc341214143f601c807ca1df033428290eea03b0924172901d20fd204627e840108ea113a3d3c7a71166204417247bf8f7e028a87dc85d0a6d43e606c87228f7f1efc87bd0b900c51f163e280a2a1eb1e241e550f38b02175a7fac6271fe943c685c8860a1df096c23d879ca1db1eec0514227844e08ba803c04f200d43ae85c8810a1d3189c29c50e7835e0f223f9c7f304650f263c483c8906b22a441a50e58f961f5a400c8871001438e0f982a8a1c303b4840484d907621323f5c7eb0145437e025829121bb07cc10e50918726028c84881529feb028c29c8ff50f75436e165871aa13707c484d50d98f162e9a86bc767071d41b6076805720d9435685c87b284c70e4c13150d38f262d02837c05920dd230603482629053230441447ff91521ffa868c34d07e9433e433883b0f711ede40088870f6d427e03680d90532427a866c2c7047541be163906e8f871f0c051486b918221aa865c2fd0631425617e83948ff342543fc50c985fa0c5a863c1cf07b5431617f83c3072941e606b9078a187145c05f50c18a461882840c05703a64202847c32d04391fee051908f0ff542fe45e87f8a17b075c31050bb91661fba85cc8b30f4d428605190a1024d209e4618826a14f02ec1ed48b18ff6429c17047b1917e1ec2398c7311162223a84fc04b011d427645f87fa8fe7427c3f747eb8f7622f43d747a1818e0a04170479f909a028c3d087c48f2f1fac3f987970f3e1e8c425909c908f1efc051479d81461eec3df87970f3a1e8c423909da13a018a85bc0a3089e1efc85ac8b3108d42ce3f98887109542c60f7822ea15f100422a42e385c6028a856c07921570b7c854c7b1214f22fc40750a580e6428e28880be8f9722cc3e550a18f96427e45987be85c71f0c17188158f3e205284ec007089d41e6036819720f11f1e45e87c6a1370b4c02c834d0475426645487d8a10b42143f5509785a60daa84ac797101a0b7a849c8bd0fd51f5645f87d4908722f442150918faa423e45f87bca11b146c310508b82aa1e6e3ea879b21131ef4051417180de05c2843c0ed02611f363e688a90fe1421645e87a29163230c45850838f3e1fca840c34f0261089e3f980a30f3e1f0a10fc21f003a089a0bac06f02e941fe0f7822c82eb03d40ba507d85be41ee051880d117a1eea83cc049011d41de504878b141541d6054907381560f6a838c05905a641be0f8823aa0db074c098506b80b20b4c0f8823c95271e2c5495069803e419e019821ca0cb2ac43c68aaca0c701bc0ba50618b66075c82fc51f0c4141763a6842f0c0a1612826d04d104d1dce3a685d10ee5416e0fd81fd0e8d1dbe3a485d50edd41660a881829033230440c50578e9e0c0419850558ebe1d241c58772a0a7402401a505180960882827c7490ab2174408a85869047230c411504d9186205a825c5570add41263008782a08f151438f50458fbe21b645b886ca0871e4c54e47718e921dc2820c0df07f140fe027822090d321a443ac8c310e940f63a4876ea0770c6481cc7df103722dc40d503787ea40d617a82ed017d3f7e39a8fdea0670ee43c15031859e09da2a9c6050db610e427745498a9202b42a9502f8e9619543be8584a05b006c0188442a05707d40f983a8a05307cc1478276a04f169c2cf80fea04b1e040f381c907e1408e19380f102313fc62058ff0a04303b408c501f823200bc111501d8fd622f4406501b87620ea280cc0a9015a188280bc3b70f05405605680bb03cd404e02d876108cd4046424900f91521f32806c3af06060cba805c0b3016e00d2804c1f503ee1d1a2d7c7610b5e016c28c8466a00f0cb408c50058eba1dba801c71b0e460b2c800c523017d3ffe39d87410b613ff60e381e690fb22f443e4ffb81da046a3bac7490ee93fe628a85509fef14d44218ff5917a21727f9c2cb0e093fc60398519097516d62da873d0b5d3fbe0e581e69fcf01cc2028fe69fdb144c02d848b0806119a7f5c1cb1fd314543104fe789a2144425d4fe58ac615943a28737065e3f8e10d821300693f8639b8fdf87723f7630487829fb707e413b4fd9916a224646088909faf19dc7e74fd581fa05ba7e9c7410e7a1a0433d82d504753f462ae855f00693f3e0fc82cd04853f36296853116bd) (ReplayFast.packedGroup 6 0x269e20584669323269c3c78990a4c71b54391444b8c6a084432b44418882007c225526181b6024a92fc405088549764108316a4b71d0c32d52598bfe156c2c3525786060ea292ac86b11221914395856ca4a7156c2c55251842e0cd2927c4390b1549363b285b6a4971d941b452498866491e2ac8588a48b1d0432b865500a6101c22152438ab2161a920c3b50f050cce1808332a47f0ed4198523d8872196a91dd04d219548e6138901a905721b441552378c621b0a91ac601096617d2919c1630bed40be219902ea46318d401a522f8c1e177a916c06700d648642ab887710da15ba915c6350c6600d2914c55b0be944261759108a44f0ec43c15225822a0cd2911c109030d488617883f4a43f09c4362521d8c62195a90dc27107450e5e17e8396a433155c2f05217859e0e7c8635215909642d48418847001608ba909c06b0a122232908c06d01ae02fa907c01b043948363bf878109dd482e30085faa41301340485207865a013c11152058f622112901c25b2403100423d91ff889e449688c8062a023072c06f9124917f22fc8088126a3fb1d3c3a58222a3f700fc066825b0906018a8fcc6370d8547de3e188330789187630e85610be947d60e680f502d947ce36f84f6a3e31c2433086eea3df073409851ed81de07140c5816ca3d7087c1de91e9843e08841828330a3cf032402284c500f9462e367918aa3cb05b40b880fd0be922c613d81ed1161478e17b80bd0a99462638b8550a28b46243824fbd8c7e45127d1cfbd0a02142c7d14fbd9f7a13fc7d351e18cda19cc3a351df87da0fbc06e9079032e012414e82990122467c302874d239547763bf871aa3b7181c3c151d98682452a207c60901251036207840d0e8d475e03482bb0f821f1400991d5909a1132848c069057642428e9c11b23a30ef419747c180d20aec1c987c0a39f421411751cda246110a8e5c3ed0f0547262898466a38f047c30381a8a38b201c14150b3a16608c28e1c301065d4706280888ca37f00a409851bd80ae074c05f51bb805e04628dcc3e90f0546de86a807aa36b1eb44338538a367075409851b18da21b228d7c6310ca944b602b912ca35b1c643c151ab817a152a8d4c39305761f4c85f91a7001e099a8d3c3930376054a8d2c3d1017d468e16481d7224d468636b8fdca003075c800519f8236048c078832ea33b1c148cdc6370d9146662e7855920b9465e1fe844ca32b1be405f514983a6015c8a45193a246111a8b9c52322e5464619c8232a31f0d841ac8746a31b0acc331870b0ddd400616b9000a31718c436450b3a166114a8c4c6370d013f0e36686c89f7f3f0c2878fbea30f131403d4cf599d2199467a51858a26152a8c1c1a10f05460606d81a309ce02428bfc403088545f60198444a2f322343e287a3109a45e28bdd009044145e60318007089945de3a48782a1f7223487d5175805e08928b9c2d70e0945c644386f0a2df0e441ed516d8722054a8b5c6050f0545a605483daa2cf018c8b2d0852221458e290840308cd43f687e87fca2c31c34172515f87fa113a8aec6d30549456e16b82a78a4202fa151c2a70efe0a8a8acc5410e4522c615888b104c9455e10e81f70d91455642e8534a2a7100c222515181b61394049514f8da60aa23fcc06904f61fe28a6c0df03cd1fe60f687f8a26b0674894c19f0f05448e20484070e8d0a8602582a109da024a14fc2a1053d44860de888c86db05f41b65113877206a2122c2b3048a42b60638043050242b2881c0df0a9544060769006a1fb42ec8884831a13a20c23ecc76506cd0db607487d886cb0d9439f836ca1df08cc859844ea11701ac84547f985621fe2856c065215943b60329122a1d3035489050af80d643ba80ec2b3203916be2d785b08fb30aec3ec426380d2098a847c0cf2205409628090e8a03f0ad4172500580d6444a30dc50f0c35230e15f9100917f141c85748bd8e92401245bc609204922be3039024915b013c80f48ab80b644a2454c06521f9228e027908e82a7019c0a9407d80ca01f2132c06904c90556033815482af019c0ab407980ca01e2251c06b0945128603584a0894b01ac252407b80ca01ea133c06904cd129e03584a691431d2489a4893916e224a446c8bd21d9213e45e88a2907b22f4427482f907a20ba410c83d1041202e41e880a8fc720f43f14871911a21c242cc88d10b11f8644687e0913b22bc44e4857915e215a44ac8af1129226e461889a907720ec456489f90762282444c83b1111219e41d8866908320ec4204887910e22aa441c887113d20fe45488828fcf22a43f34015917e00523ccc8bf107d00563cc8014a2970e4c0dd82bb0789433602c90cca09f181c82747738eba1dca818c0712061408e0279022a05301c48144ff981be3fe225dc0730975025e0368096812701b404946578e96195a199c74f06650cd63a783349faf01647eb423b80b208ea121c059048508fe02c823e847b016411e424180b2090213bc07104ed3f6e0388fda8b0f1d342c3446780b6119a098c057026102460368090811f01b4047409580da025232ac74b0ca919763a5865c8cb31d2c32c465b8e96196a2c4c74d0b1116163a685848b171d342c543318e9e0cc219bc74f066d0cbe3a7832e9fab01bc7ea416f80de05ba0b6c06f02d905ce0378172a01b1d3c8064fcf80b2)) (q (ReplayFast.packedGroup 6 0x126a92fc191024549760df8126a39f1804255861ca38f10fc027865a95a303bc8314a17875a285a4f9cad10206041c4f94ad193a2041456851bf80b208f401580bea3370eb43c14f198ab23b2e3b287469d8310742b9886f10e62254410864b0e5a0c6a75ac7270e524bda757c1c9251d39860d481a70092024a6c3c62f0ca9359e32b865500a6497a6a0c7650b5934ee183810f066934de1df86df011a0aa2690c427086e00d2687c04d012d34160398071233532ae78384711e110dee1bd8adf84563c4a4c5d25d1131261e03680710dba085c1554983a39e018a4bfcf3119be09f47a44957876a0cba4a8c8cb13360d14498494d841219324a4c5d30ee9250e3ad877092833d7c70d833f1e3124ee17b83f8926b079c1f949318eba1dc2495c6d50f05249630484f4923b1b2436586cd0e09244e37b871c9223191c487c8951039242e1db806d00e20bc4976490785f6040c18c490585f60c623fdc7610ff5240637988870f8523fe699817b18c123b63c988f891af0f6c1fa4345868a266c465c7930f1626821a2c9b1016201cc00c807100561d241c6823b068a0ee48e383ef07ca232c46b891311c623fc10e890111da08248c5892491db01c447648ff87de0ee4038890515bd235e1c683b9238e0f941f7874906e2235c303878311fe2414485878f121d241600c802b237e1b7411148ff803200ac13c821d120e1e3c4a888ff00e22412483c071129a23e4482c20711db398447683931d6a092476548ed9d8237141a08eae91d31a7c32348d780da00a400c8071005601bc08f81ab0efa180c154821d11ae23cc4bf8907020e081c6828d4d0682355246bc2fb11ae252497c894c91af0bec474881f11ae21c447c89831216041c2ab82070ade04fc68248e9a1960c5c08388f1040e241246bc8d7020e1e3c4c348d7903e21c446688f1120a018410389571a0a174c65548cd8b7e412a465c93b0f1e25021a2c3451193174445e48c580e601bc2ff92f0868b00a400c838d02320dc44d8806d00e201bc46283451256232c488893105fa0c6440f88711192250c4c580b1005608ec039806f0aaa155c49a920b11da24ea464cd411a020f9468748c5918a0414081891c918b232408388d6868b0d140148019071a0464058802b047626c405780a511ae079c478895d03ba260a1a2c02900320e3408c80b1005608ec1b889b100e201bc47488cd1192231417f8319102e207c41188711286257417f8137029235041a287270add257669a8d030682092469d83e31a6d250e05280af03cd23a60148019071a04644ae894311d132ae6c3813f0682359a4c5c13f0add250e05780a5129a079c2df81dd1a8a01842e9894292bb00a400c838d023202944d880af00da01bc65581e71a02262c2e9895d02a204dc690495d91e601844ae498ba5d605444c585bf03ba3512975c13f25d534066808c5b02f6340a6c3c13f1b0d350668483931a0132ae1c692e70052006408c80af014a18040f38d41016202bc1ed8cab1341350617f80b1005608ec1b892fd0632207c43888ec99570f0c65548ed80e601b42df81dd0ae634d462f8d410986352412788eca5fb238c0ee92fb9a6a093c6a452f98aae16fc08392f78ade4bd618c92f3904221ca8e3c06d0052006403791c703493986036807100de325c72f827d1cc14bc62ad85faa5df0cb41c751bf877201b4038806f05460aac1f7877d035126c605791be9337266c3c789b0a5db1b6415452e5841249ba900c505240139560158220995701b40378c9d995632724cac7930f222652655d2e51a7605f46554c9d993a3952975c06d00de4bac69752418e9e4902975ce5b02fe3292974c55109e94b9e039806f0ffd34a63c083f8993b34a40bf8c9ca5cb05e40bd8c6aa5c705f465852e1859a07e411e52df8906095c3218a36a5bb0b1c96b4a41809a024a519ca4f1482106c51952db83fe08043a352d980d20ac43e152d783e208f296ac5050802115488684a6a5a703842a752d18a1210043338454a59f199c22952cd8c0249aa965c06b0a0e2232964c25b25563c4a963c2bf0386211a962c35902614afe02492bea58707240e38e16a583188c30c52bf81b20a2c04952bd839e0e7c0b652bb81ba4ae60e480bea56f15f42eb52b581ba4ace0e580bea5631b3436152af858a0a24956c1f304ed4aae12c824d1e054aa63c5879117594a9e3c8878b16a54a9622b8034a53f015c94f52338ac248ca951cc75027e316a950c6cb0da212ea94fc05b0b694a7606f80d718e5449627f8475224a114a94dc0392533130403d52978bb61282460c27d11813bee15b8efaa52b013c08f48c180f21edc46052938cee090a948c1b901d6054a878d0f10a6d4a3e03882cf017d4a3636886c481cf039c0758c5ca51703ec8315289802a1e92943c05300694a160f6827f11814a0e31c92818ec61d1a93fc2ef076e1b7c04382a8a4fb0ac40f6827b04c949ee2868661089d269e28c89a69a37346468d85931a2549e618083bd066149de1cf9030853b0a7493ac0d9012549ce1f9819b0f052b7e15282a9033e0a7a50bc3cd06120e8a50aca17142a286434f8ae0942b1aa434d8a14942f2b9450b86a315bd49c616483daa4df18b4323526d9122191a935c5610bed048e077816c823b048c00d811ca4d3156c2c252678d9a1e0a932c0db0a9d) (ReplayFast.packedGroup 6 0x111a5e2c581178a16047364eb78046005c3a7874d023d3a362438f969cdb009c00b84470db6110a72cc027002e111c22186db178938be2418fb28a5314a44678997133b1e2c4ce4e079c0e12142438fb29c0f3eb42448fae9b53121c6cc4d5d9aba1e0a68dc62f0cad33963a0873b0b652f160118017023e046c4d6c74f2661091605a80a700b23a5c78e81e707de065c0bb8f4b048a33924d2c78f135914a64d2852908d202dc053805b178a346c24484831b52381c6228f951f5a3a7c2a58d8926764cca703c8cf00b643cc61c8f931d2a175c6c4857f1af936a62418469119e016c02b8da921e604dc70f4da98912016c02b81371c5d346e23485c900b63ebc6c48c4700ae38cc4678fb30bae15fc6be8eb6978b26942948469119e02dc053805708e211ec23c8bc51a363e7c61f8f9d0a9636242eb86051afa04dc74d4d1b88f211ec4d2852908d2233c05b80a721e63f14629854b1b12138468d8eab1afb4cec3c14d1b88f2233c23489a508f6015c238813717892f1e1ee8782978b391c8798e26934b14a423480b7014e2f1c238847b178a368c6d48d910a96362426884e1097a367c68d88cf0f0626946aeceff2676352268dc4010a0a02dc05a865f0c42176497d8454978f14a423480b7014e016c02b8d931a262f1c6cc854b1b12120c6c684e10d071e0c99d81371a7d19fe341873b0cfd32be3029242978b009c00b874d0e96111c5e24ca19c0e04dc74649a99352120c2388f7093533d8c23d8f688a5311a4467805b08ea14a42428d5d1ede26a48798d7c935311d402d852900ae04d470449779e5a09f47a245338a6639640be8cae8a6705fc0bc8ca08a5311fc24284750a5214ac299853108d2233c02d8057268625dc68d90f31c3e04dc74a4977919e02d4053805b00b2015c013801703ce4cec0c5819b07ca25dc99f874d0f0626a42228e1f1e363e1c4618e6c92ef1d2c3c186db0daa25da9a1c48708ea016c02b9343026a38ca9a1c475090e016c6cc534180b6015c6dc81351a7d26a636b89a8a67f016c01380170bae111c7ca524f8ab21814927533d89661b0a99bc6df011a13e2995c027002e1b5c36a8444a5f7443425051ff880212824d2c793134926a63c989a8a1d7004c00291fe9e4738cc75bc1371d41239619f88e49d0b1b5432a4d97876e0bc41fc4d5d88ea11fc7b14d398c024902683c7a3108611324b3d20500f5233e45e88eb0ba6233a4b2c1411b8123ae3af838b0ee1233e45e88cf11d624c423a805b00b2015c24380611e463adc719495d871a24c2475c8bd125a23ac02c80570046005c3ae85d10ee2254c1c68915023e041c4b28d0691d7016402b8023002e1d742e8877112a623ac1c68915023e041c4b28d6b04b604dc6b083ef12b9259648a88eb002e0094115896726522594111820b049e357268dc05b00ae11d471781371d3d262e3af8389265523863ae88e0927b262c93742e1a1d60b82467c75d119d1cc617d820b0c5a49bc3ac873091c3016c02b85590b65233e81e80570ba624f42e888e12676233c6808023002e046c1de811e9a0334040a3813702823432680cd011a7204f46814d01826a050c6da48cf8ba624f4470933b00b6016402b88cf028204d46dc8dc1266e36ba467c5d3016a24f42e888e1014e4cec74285b900ae008c00b83b7075a0ee40b6808f1b2e04dc68d8d01119d365e02d8d3f1a924bec6cb5049846a1f340934e858046005c195811e91c302dc05a86210ba216543a4877111c202dc053854b1b124122470c38b071a3a1447088ea927b174449e533b816a029c99cc3b903cd362605b80a70aa235a636b854a927b1d743b885d30eba016c02b85b70e820164340893d1b1235a26cbc47b11d536260118017071a047c99c8135026e351a49ecd690046005c1f2838b071a047c02d9339026a36246d48d970682199449e533980b6015c7258e31266f11ec12788ea9ad3016402b8023002e379409e81351e2235a41c6811ea66b1e0c00b80250db61b7c1124eff80b6016402b81370282341c68986651a39346e09b81411a3a11ec68d48ef826e050468b48e191c2016c011801711de047c0838d9308f6368a75bc38b11ca0e340118017026e04d41a085d1023e35241f28d8a9d0b005c0128eb704464ca402c805700c224b44b3822b1e4a378412d81371dfe0fbc742533389c21e0a998c3bd1fb93a06127825b1d014cbe1d683f4a65b180c3c152fb80b24bea6bdcd7b049e3582779d2f321953a1602c8e85049e3aa275bc0591de6095c1278eb69de7016479282471de53a3e09b8e8e9d9309241238ec8a657016402b830106d54ca602d8059264f18bc34053258bd612ea991c6bf0d8219ea3cbc797045d4c863a0874504054c7e1d883a4a26703240de817d0bb6461c8999310a63b180c0d6446d87fa11b4226531b858208ba98cc6070b0943de29a90f710c14c5e80584669d1714842334e879d160924743531589ba4c4e20284baa62303a40be8154a61f0adc06388468bdf17bc831530da0b608ea460c39304fa4c340a98003001e2302986c7db213220043da8263000a01e2985c08f01264c261d98fdca60f176c0ab50f583860b0c87a48c185622302982c1b901d6049a981c1c10f854c061f283eb07454bfe2098746a5fb03c400e830502314bc615c8234a5d7014422284490b02))) (q (q (ReplayFast.packedGroup 6 0x34c81249a381a2407a4c9c5052009186e0e1861a931f180c4c9498d83f64dca4c3c1d12635253e304933692471a1c937490d85aa4a4a481c603246523a607a91ee91c31b5490e48a9818622a246ec30326f1202636792368bdf07442f748038ba223823c2c3bb130d177e02491808aab0b347ed41859246019c035806500d2240c36686d30d9e24344d1820d050a200c4138981129e15540c28cc719461ad41cf8cf70f0a33820c2c5550d9a240c36789a3124623a4032806b00d21b4c486820d050a200c4138981129e21d425e80671012399c76181850096183404b85df02c62632404c5550d9a240c36789a31246019403580690da6243410682851006209c4c0894f00ce1ad413a88dd1dda398c1cf8edb0f0b1e144d545558d9a240c36789a3124623a4032806b00d21b4c486820d050a202442c84cb100621d403386b9131e326c2aa860d0be2177c4c6455580ca01a466586250aa9263e35c86cd12061b3c4d1892300ca01ac03486d3121a08341428803104e26044a788750efe019c0c2860d0bbe26342f88e5f205623760258224830b01ac03288e900d22434142880910b2132c40188271302253c3f08875097a019c2aa8185131e263431285de830b019c032806911ba025c0c2804b0c4e3b1a9bfc6670f2d264e0b185f8931f1dfc3be81630bee1d141d4498180ce01a41cb497b8a4625e616880be92eb264c3c789aa92130e7c1fa490392461e542aa4805841a0a122aac8e90efa01ac03280690da61b3c484898f041a0a1440288031012206c43a8859099a105c20d841f130215542c2858b120604044cc8383063d1556033806b0aaa156c2f0898892c307c411d4903931e258420f85d5130123a636788e912ea1b5c4d18795131d23a647486d10d9a25e2474c8e90da6240a474c06500d208341428805103623a4396862d062e26443c88371128625ea474c06900ca083414288051126206c47486470d0e1a6c4c8897b0eb61dc41b8831705f623ac473497b8da225ea481c6d11205249e184836691d3082c4744923924e248a9becd41228d249e3668795124d4dee2e78584a6f30ebc1d152e58d1a4b929bbc2c704814dd6017801b04454dce1a4823ea6e307c411f536f911a4db6006844ca6d743ac11853698e861a029b3c6310d9e195a950d2a10d894d960668796a6c70c0c1d783a4a667036c04a4797a1d61e5a85ec52321794bc60f792f0a5c7013c0904e5ba6664b8c72d535d8d3a4d729b0c4751b193c7678e868f0d5228e278eca3d0d262d32703cf1d1c0d4d7e9ae8b470d5228da9aec6ab0d4e29b2518c41f083a28c22f7c0fd0bdd4d6e0f98220a6b3018453d53578ab617da091c1d102454d563a3912326a718ec01a534d87b60eb41d4531b8a3617c43104e6d81ea42024e8c6d10c7a12c436149b3936627444e3820b13952746103820913a126ce4d989bf041a26d26c4c0ed069604c26bec7610cf52f4e13882a48f330b1c11e447d809a023a236c13d1a31103e23e84c5008a032427f83fd08da211485a879910c210842df8534848b199c98d40b7814e005c207808e816b02d402b934d1afa11a4238847508f62f4c05b82451c8636243c1424580ae09142708e26848b015c72140b788d211ec23a8057016e029c2a58e42816b4d346be824500ae11d423d8e4308f61dec02b8469016a25925e9c0571cda2f4a9a8c74d269f1d242eb534d826a09129a5c6050b154d2639b87330b6d4d1e2ab856ca68b1bdc33f5341843a196a99ac4711f394cce0bf8179194944ce3a086809dbf1cf43a2836e9c6713442a54d7d88d235f47368245226602d409a805b00ae38b42438e329afb44cc02d84691dbe363405ac0b7016a029c6c481e70a9618246be4d8d9b1a11fc2418fae9dbf11a402d8e6d1dbd44ce122913302024d02899c14104893e5e30084f49dff1ec403c4edf9872120c623401580d207bc00a4eb78eca0dba74ac6072485011e02391329b3f1d042c54d5d8bae14a630285590b1509166cf85290906091402d8e95188e36646ae8ea09d2f3f84304858a9d2b14a4241824500b6015c09b8e329d1b15fc2eb4da98ec216da6cfc529090611fc122846900b636247d749a9850201f2294c2450a52016c4d48d8d9d1a3e4a4d4c05b0a5209146c680571c3e30e42348d89026e357474a46838daa361a122c68308f611d4238852908d2015c4d48d91048a0cae09b8e26848b3adc6cf82451d2e3b7c1959333065a4cd26cfceb71b123a6c6aed3331af926a602d89a88d0711ec23a84710a5211a405b80a70a963e72294cf9708d202dc0538027002e1a0c29484430b0211d423d854b1b452f161da83348a533e5c2348bc51b5214a4341846908f612f42858e6d1b463bfc27084d11b3e10049a28d5d08a94d164228e5990a2128a6d4c4750d07016c3418e591b52364a72ccf9708d2160472c5343876605ba341cf9708d2016c05b80a70a962f1402b8d1309c23bfc7368682a67f21cc410831ea6771d1439f85b6a66702d4053819b03cd4cc623a8f7aa5f712147b64f97a5f614a2717ce2f1f2a12247cb4e2f890238ba995c47108f611e47cf52fb8c1a4a7a858c1ef044d3e1e1068f63863e3d2e487864c9e3b11e423d84751f893c6e15c90b09dff02dc05384e326561532195c023002e0cac0cc81189cdb009c00b874d0e96) (ReplayFast.packedGroup 6 0x1a5c5a853f18c0617d27eec3bf0da63f723e0c1ef0f814ca6532822b17294b062b485f6804f1b4ca4980270e9609c431886d30d921b1428e949127e21cfc03992c11a6e12c4a2993fd26523fcaa49c74b0c06466a013c2710c621b4c36486c50a3a01cc3a584bb004e09c41df86d3292246941d3815b017e0ba415481950f0546961e791a4a7e301cc1df901b0746056c0b183cf017e009c9f884baa9230efc04182ef055151fe014947ea91f13543c1548d8ec219f27a5cf4b062d522e1be8ab69c3f388c23a8e1ea36716cc8d985aca913058c2fd5487841a082c50454858d421a8c34d8a3a92d302d44b45483916a1daaa40c7630cf92ace20f8ab2a8ff006408f93faa8fb2d543c68b50a8f70e341f94ab3883a2caa1c0c38106fa2aca828c1f320a151e62db845f0bad51de81a83f8a8eb118c33d5473871e0fc2a38c37f14c951be3b0874726a718e49a9546d8b8a4562a35c37d144151a63518a66a8cf10a42c554658ab2490c2c585cf28c7014c222946180660882a2fc5cf248551763518a0a85070b64141449388be124aa2dc6d709f151668678534a8af20f43d754558d121a8c53054538dae4c22a28d2f30ae117762ee8816a79708349e5544f841a0824509544d814620fc30a4ec1820e3b02a25c45f0cfd512617d8375020e0c62a23c5d1207951162e89242a8870e343b85175809e45d29e5d3cb150550fe304943ea8831d7c1c48770a87f1b5c8bb4f2584563c922a1c22b0cd114ee29d8542854f016c153543da2461112a1dc41f268e4e243264b8997121e2c5c3505f8b62417c2d95439882e3a1297bc2fb0aae4bdaa1bc2fb020e106497a54358092047aa19c2fb06ea4be2a18c2d5261950be32a8053043950b62e48b2ea85702ec2a55427a84e0a0aa14c5631fc5509e13088dca84b158c22b8414a847158c3a345dd90ea1772a10c11104360cd29ecc2fb040e4f62a0fcd210ca950760f88680a83718bca085419970e505e3c594158f262e22a09c107119940de1d99036a8171d84a05541188be35f2a07c6d51a35503636a865ca817117c340503782b6063c81b540990ae21ba940c01d0066110a874c74b0c5e4a022e1c5bf0b862cfa2e3cb710b8e2cc2567c5cb16e12af655e8ac115b616ec56a4abd959e43a42e38abc959f2afc2e08acea5d301b403980a501664ba248ac0b51229501e7e28eab0c4e3f22a02d3fd07452c1670681351b011d463a887550ea62c12a01c2c501b20bdaa00c3a5074e01c49fe53ff80de01c41d353fd861e0c4401a53fb80de01b40d553f9817a02b417b53f7882a00d2495c74b12554fd60578620a7e707941fa53818db64e029f8c74b0db64c229c5c55927154fbe024808ea7db07740c152278db2489a9d9c20d27654e2e2e8938a970f2e1c3c78b8ca7d700c400f8118a7d31d8c31d87469447012406c808e87030ddc1c08a22a7cf1d3436b860523354f963a183a2a0770bec08183752076061a9f1c7610e8d4d563b19354a7c317fc2ad8053009e162a9a0c6d526814f7e1e883a2a7bb225497253db8db21c6a9ecc373062d4f5e5aa878f167d352e87b8d4aa7ab014c2235255883e49529e9c07703114f46082856e9d83170c76053cf920a4bcc2b952f5a5ea15ca9e6c79317254e6e9cd8896a797082c50553c98d1a08ac75e52318cba195c21e923092a702d44a953c785f60c5a86dd0db0e454e5e8929396a78b1e4c56e53c38a821c6a9e0c5610b594efe1038a5ea77b1b8438f53bb86e21dc29dcc04b012d4ede3b39158a5ff104497f53b595621e3c54f53b38416281a9d8c74923354d06019801f26814ebe03b84cca1ef1e4c87b530785b24c1a892c79322494eb6410831ca7572d7c3c78b6aa753147405f53a797521e3c5c853a5875a4e8e18483cd07494d06209840526814e860258090a73f225c44c882110e20c743978570a73b036c048539b90e215ca8acd15927331e3c3c98b7ea72f28043c789fc9a972ba43c78ada9a6334c46a5817b18f54c3e288930ea4430edc910537da6fa16d29cac6ad0d2a29a25becb7d0f1a1e2c5bd4b7d96fa1e445bf5393a7264e543c6878b17314e569c98b9b0f222e729c9c78f0f2a1e4c5d853918062007c08f538f803e088a2a1c543017d4e362b18034a7171d742d6538990e2225a9c3c413080a19529c2c20103e6195a9c1c7410e7616b29c0c4311b0d4de60e680f502dd4dce45a881910d60c64397856ea6c3037c2a8533f806a0c4499bc5650e8d21a62ab921910d215b2995c565025a493287dc0d521f54c6e16190eca61f147438f504d872e413486453078a4e1c7a967c05309f14b0621e92bb8432196a949c1c5017d48de573878d0f222ba2919cb1f0f162c7290ec749202d480e17782aca3e316ec2de8b46a3df4cfc2b95187891e19fa8c0c38f07e52b9e573878b15c945665b7878b16e144963c589fea1ef1e2c56e50e98b7616f45605091819e43da460c2b51181409628292029d0f06ec84847c183761f02740ce811d0d4076032930e86f71a5c1bd4fdb81aa458278cc50125813b6e0679124917f070445f4ec98a1a47c2763c50321d13b0e066901c9ccf149c9b04bd38da62f4a4d4c0431351398e1268ec89c5f4cac7174e5f837a4c1a67bc74d1e31338628692ce999703248c34cc785924aea651c6d722b1098e15d82629357)) (q (ReplayFast.packedGroup 6 0x3a124cec33d067637924cbc75d1317262c4d288f493171e4c47a495f8e861cec1b54921a512018a47ac92111e924de2e9929e924326744cb8921016a22844af4921926e26744cb898b1241555636c82f10e39554e02d805900ae1d8ca8e874306dd486e1d8921a92430dfc490493786f224daaa8cd9f0cb5553e90f827127c9487e369921eaa9b1b542198d86aa2319dca554fdb856e3f6a7d1c60d1f453d1e3668f46a913180ca44523d8db648f25e9c3b117a526a606389a882c3180c0b0444b8dba112a939c3af2a2149a62ff9268a2770fac89d51d78376475a873c2c321cd13ce1dc927289e313cc3be84f0aa970bbc17480beaa930144816811a8c9b2244326554787761e0aaa2c0510885550e1838330aa83037c861553fa0b240e486550458aae04142b7904520b1480e16592b48107020c901553d809a01440d2553b8d8a1554342553980da01cc27b553780de01cc2fd5535825a16cca99d4e50b6154c6096836aaa5f141c2ed91feaa5b52bca62435186a21d1aa95c4650dfa35f2a94c73d0e7e03faa93c633085a1952460c0c711814fc630193f0a9df53bc32e55258e861cec1b455238cea1d1aa90c5570ae14fc69f885fb0c3a074405f551f8a22152aa8ec7630d0150b621f942caa370714831551980a2047aa8bc30d20c554560e481a4aa2700d40af9400aa1f158c20a550da97a1882a11c7652845542e77a82471e4d534610d94d0a9ff013c10e54f98daa46ba99bc42d0aba162a7a3c6f70d893cbe3b093369e5301bc03883a899bb3cbc7a3827d19b93b1603994f8999f075c1d24cb5996a3ca4667827f1d9932d665a827b0502332265accb504fa3b12960d4af1d951a56356869514e905860b092c09d97158476554fd858a0b2c36254f78c621b5468d86f729db4abc36254eb9ace2022a71c2c504ed52f6054942aa0cf18c432b94fb2979244e36a89129997014c833844292d31b5432b401787721b543a591db002d02de0228cca802f0ee436a874b0f060ee405b86d50c061824a7f81e503c6066c2eb801712160bc415494eb2a1e25a431080bf00ae016ca71846ca9d702f416894ea92d30bc4485826b2a1e25a405f4017802e542aa38d47115b52c162368b04a85f1e2ca7b51298e8607d4a174017a9fe079430486d529da0ee4a7f819b031e5434a8888e12056078c0f286090c06087431891290032005ca7e82732a1e02faa88c3030661543e36a86f9261e2022a86d3a507ca4d8c1c754fd8daa0f9c1d3936329f911b60a1846ca9ff182447083b90daa1d2ca7f821705e2365c1fa8631071e0d441a392450e8d53fea7f950b8c12540ea8188e0aa131e4c1c28a66aa0f1e3c57f950586f22992a81c6d50c62359ca6f5501839e418a907c02f241d53fe47083b929fe085c1788d9707ea0f341c754ff8b86180c47083b9016e175ca7f95012316202437c9503065a0fcc1fc83d1217a0bd494f910aaa070c0c1dc81a50662056c0af8387026253a2a80c6310c121b546b354ff8c62182430188e10daa44a4a7ed0dd29f7014c32a54f9880a00d2a7bc383070a286aa35c38528d553a6a7b8d45026e3462a10c6f1107620e2894c6310daa1b1436486f9268212ea86fc2f1055902de1dc80b70daa1d2c8ed40b7a842437c1dc86d50e9653a4894821700960ee436a874b0f060ee40368609016e024c05580a9015a0364a3b83f5070e0f6aa74d4e90daa437c1dc860903460cd43a2873f0e860c1c180865b0bae013422184032365508686f83b90daa1d2c181919b28a650840d18195066a0cc49b1821707c6498439154f7826a05046df54f59d3205046c74fa38a0e3e8aa79c38f1b2d437e3a586d50772476c86f54f194361e2c50c50df8daa437ca748609281a0134a77c4430c66195a2e1c5c70f16170a86fc6d529d2180c30490df010653b617894a8a9d7152c9ed50df80961b5410e863521bd53a61dc892aa9c3104425d50dfa1be012c10e803329c21b22a14c74b29b61d2ca629428a9a30ef4a6854e785a608f2a72c51f08cd538e2dc85b4a9c3024c05684baa9bf18c436a88090d9207cca6054dd86021f62a6dc3011d9505760ae85f6a9b31e3c51a54d7807a3b6aa6ac60f14b553467f194bb29a1534e3b194af0e8d53460858330a99f2d3c34b8a3ea99b100ca5d549b8daa53044044e63a936398c75954cb840e4322a64c36b01f21d1a76bcf471dae09ec79754c78b1a165480454c58eca4cdaa61c6570e860cbaa60c6c90df609daa5fc10b006952f631886c921ba195aa5dc305060e00d2a16c3bd085a50b2a57c30b295d45460269150a9730d2c3a34a9995222a7c2dd8a98a96f02ec23354b58b3a16443a354b38ac24fc2a4dc251293552c628b854aa95f0c3401a54ad8a2a152aa54d4a90e4552ae16a823ca953152c28b871c8e4f3d047c783931ce515b6393856ca85b0454a5345c38b8650b45b754a79a760cd41828034a94b045419b54a39e920924789415982b20692a4ec7650aca0c343a34b558c0e3f4401a810d0b0d171e5aa949d0b8d528685e862103aa3ada492c08d1249527e3b2874506cd2d565aa8b7f0b762e72a4ec5c10b7a2d02a4dce631df952661898746a92f0144221811f0602448a4b4c969016a1e2c4b652ab84ba4aaaa4ac0f101e61d1aa49c6d30f053c7612d824f1df92d2e78e8a3b1696) (q (ReplayFast.packedGroup 6 0x583c2238409080a13d401991b105264c2ab07c05127f705046c9530b88821b343a484470812101427a94c101b24c2a14bc74926ce014c9fd86cd0e464d9c14b8781248208729fdd4c726cd25b63ae88cf0c1a23d402d80570ee20dc405a896d0c1e16dc2b08958a7a315649f153c3822a0ef430393faa33b01cc0388fc29cb701cc038806f074e0eac3c087450bf5247636d891c9953155c9e84bab844255b2465ce5b175500864658020923b181421c953891f310cc87748f380e258243a18f47123923c600c802b0445238e92b8950804300844cd43578dae4f0a010c357005a00a400c802b0042228498b42f9849e096c6b04021805a0d5c058802100e60064038802b00de23ac4a1919d047622f41b8838d068a0ea4a00858f0b26174417c83e30bfa32a410e8eb111c623e447892f911e5583613f827d1aa158261d68f28ac031cfc3a1867a913f00e43578d2d113e1eb2267c077099d4bb6036807125d946761d689509ca346743634d2388f6363247fc8ff1a45329e6538e5102fa34ca758c24f04b6095c7584ca9a4ae01b400c807100560a8cb008222974b05f4654497792ee335a299c5331749580603680710dba0ec415453698e7e4da21abd60106ae02c4057807100de24743a1934d2c0d247605980b100e601c448e4357816202bc038806f2c120d5c39f876326990d5eb0480b1015e01c403783570e864d34b00c8eb13350d5eb0480b100561a041ab86812c1258043b8899aac1716042235609ac12266a9fac0b327e95826475960792a25816038806f2c070eb41d3525780e201bc1d79256ac0302c4057807100de0d349a655ff8ac217f2918c6db246157f64d391c909e957ee36d8654abf30ed469d4d9f8c0a10e46cf923cabef00d40b5940092130ec448482a8abeb18c401882710622487c8c5901b0a3a05ac25d55f380e201cc8c552bb8dba10fc95d55f184e20ec45e995ef8556036404855d1a01a49cc02795d095b32b6462855ed8ef60fe2af5c10714a54efe25686c2a76714848964ad988ea311a118c1eb048e08c253fca1315b2082453f4a9da7664efc54e55e98e5a0c5aaf3c4d701b614442a655e584e2285aaf1c7492725577e2729208abb7122c61f51f18192557c2608966972327f40848b6e957b577caed87330e6e559405f4a998e9e1d243a68abd0e962a641068b7523e22e42af0c0bb0eee145480155df8e661cdc0e581c70b612db62e58b6c93ef27dc08389d4abbb04c40178242abb71ccc39b805700b616ca4deca13021226f2aecc5470e4541ee06a907aabaf1d8c1b755d58b6e16c42e78e8aaba718dc36255d184e209d411045438eb2150aae7c6550cae0c8c02982130e8e448c2b48034ab1f563c9bb871cab9b071488355cb8e9a0efc8ed517d803a45f21abc357047557260248096ab8f0b4c1a6930cab8b0c14197552daa5a00d2901c5232405263e259898e999f07446674f038ac25382767cf030492091c7674f039d7a094478141e18c4e0782a02c59126190096019802b004a00741d99404ab871d342ff8782ab831df43c082a8aaf3181cabc55bf80964982adec0510b093d1e31b8f46ab771b6c32e537f89ae0124930537b8c0e162a877c55926f5398e37b91f89cbb01c416895409caf05fc0bc8c989a8b199415f90ee9a6b0b4c11d4d2f8a1a4dfa696c0c300c53496130814d07260e9c58c4cada556398a64fcc9f02fa05e46564c9f993e05fc72b4ba5974a31ba347c68f18c52eae63a8d2f02f635125d2cd3f02f634b2347cd2502f634d2343c68f0d0d2b860bf817d1cb91a1e5d28a6d14ee1a1c5394a7194da28641068a0894d3081c1048ae08d1f2eac5388a6b0d1e29a2538c6890d3629c25d5c6970d461aa45cf4ba597562e943498ba097571a3434f8baaab731a945d255b78492330aadac3b5065a0fe2ad9c149028e04dc70655b1a41e0462ad7c241047a0d5482d55ad807201e2ad5d495023156a60758154ab4f4b6c13b51e5839e0e7c8f255a58a364c4aad1c1371a390b7e13e82b105bd568696d90309b1702e417b4d859b0a11ec6c5559f849e19943cb559d88021414227507d803641f21cac2ff0729268e40a89a2993701a40338c9aa0f70adc83d8fdaa0fb00c42224139826604e46344c8180d20ac413d907c93db0ac4172433b99020cec643484190821ee24f3c9ed13d2183c4f3559b83aa3fa2accc1f9059a08ea5b9cb8f16e616f45d05597843e44ac1808387076a013c1985595a42a113cac9c00d0026089aaacc6cf2ab11bd628786f4a27f1b6489f55918966482aac7c2d5048156360848904ab1703341708062ab130ebc19a5587820a15caac2c63908c61a0293cc11524f1560e28d84baab031d1439f85b0aaff045492c557d8da245daa81c65529821344a81557b8c6e19f2abccfd10b0955de98786f90d8555d63c08586aadb0ed4ab65573897217d2ab8c5650b6555be1c39056aadb0e1c8e1556b80a63b12932c4d724c955a602b940101ea00d29b2c2b326c9559e3689308aacb404428985aca147071403780df2145447e06a911eaac706440b75561a0b608faaafc50508021132aaec27704021b0a1f0c3e10f05556e0e08126aab318c436253578bfe4d5aaabc0cd00c54a7e31b921ea5131cfc39e85f70f020e92819c3b30749221641988849bcb181c81949a58866) (ReplayFast.packedGroup 6 0x1c3e27f803d090e583c3d68867019e148c63b870f2229592627e83ff0945591e1f78c66a7670b549d9440d881a119a9fac4690906119c2018c6ca2b70084332866318de456c63d50db98f61c3428180d50cbe0abc05e845f21b6316c0df964518c60b3463293f525b159160df83412092211c85090bb001e08d2824c0090016412286dc46321b5590e15782c70592318c63581ef068208d43e69304a1f71c3487d564198b60d746355085a10a018ab1fc0dd2c7b04dc62f563b98d258e61f18c6aac6f04dcb1ac13118b558be421962f2c670d741a68c5b2c6304f4634562f9fae3f3c637865f2c5b114cb15c47b18f158a62d38c769feb14047fa562798e64a742478c5f029231d2b12c3e318d1426e634909b18c1588e3318c78ac4304e462d561f836a0ad4446561d80d20aec423510f85660ae4633910f18c9586e12e8c78a50f448c94356178296585ab0cc34d18d1585e2cb8c74ac2b199463c5611a53a11d4128803d2c1f033c031560787de31a2aeac0d50e2214e2858c0692161092e1258c78ab9f035416082492b6f11d4697557b804231e2a81c4d118d9531e36b871ca7bb1c2c331824b0566528c00593dd045d528e15987c327eb221c3774cd18cc6260c66853dd8fea20ec37749838002002c4c153c980d613f43dd53b58b4e4a8a9a3c5a718b53f6e63c884f909e096c7ed484f856e20344278ec8a5cf212c3d5927b000e018a23bc59718ea11dc63c52ab85ae222a948c8e918ba06c40dd8c5f21cb0f9463550db8586140c23385a70b36197c63b8c750f12070c3798f19107e229a82bc0210e121c2c6398c67059222aa81ec66707fa143422a501ba60a4394948500388e211d47cd4f23865e415c748c04f02352c762ac95d496332c642df8b1c9aef45646b8cd4b02124e5a6abcd571ae209ec6bb4dbf8b32163c3a34db59b6a3a4409e8dbe9b6b04fc0a58db49d9f2ac455085bd1535340e09f81450292340a5dacbcd04fe2ed275ed3b50f16371e3c98aa08c530ec43144c8589b246e263fcc7f04fe09ec6424c7f98fe09f46e34eb18b561d1a72cd4af249529f609789c98eca16c24e3ca7d1392041c4e34a7d8206041453e415d8c060572650cca1028e04f46db4e018726099a6f3c3fd24f5363600f8466824301240904d859cb2217a6bdc05102413346160824f0f7532f603688f105552cce0e780fe8eb71d6c51ac6f72af526f64ce8ed9048e3c4a4cec24f04ae3aca4b6d3772b323d1a12ac25504ba3af24b1c371133a2502314d01b039e0e8a2f2c5e5049e096c65e45e5ab6e33422d2d2ab1e3a528a2c6c1d10bce05c2194c2f91d020ca459982491b190ca6127825b0266376a179c107020a275a149c2930d9a1d24194875d207a1e0c2c687710a2a25b447585a50e3a555407083e305e60bb4a5684d30d861b1c3a18ccf2ab9169636687490eba1e0c28a86fb0e2e169430f85e70c02440c1fa83db11161794314488b8e861af49a646298e8e0e6c36445a59fd642f41fa43dd8e860c941918305060e105402a803486531694149875d207a1dc4194896306e216e446485270c1a23ac1ee83ad071a0ee44de8d7b0c52222c40c878f144e271452a958d143526f651a8a21149a28ac53389bd078636126bdc1dd0f1e27126b5c62125ce02fa194c75d207a1dc4366874906520fa438e86fb0dee1634ad743298eba1dc41f486cd0e3a0a4c3ae903d0ee223243a4896f0652531c1d683b7043e18c4a8142f99af60be41248d6a9b1b04cc7004b338266379a547c0fb02d9258e46486cd12c525be7588ece92c71e0459845e38d9a53f437d871c85270a4c45e42f391d6581c81a42938d9a0bcc8d782930e361bdc37c872321b625b43a4875d0ba216343b8896327ea42f495a95af0bc62cec59c88eb24420e345758a8f146a087ca2793c88bc71e3c2f1496385262ccc4b1878f12dd2cce30f86cd0e461c6c37c896d20690bce366871b0df2436c391896d0e923c8c17981d10ba202fc88480d9130e18847cb875d2c212cc692083b902390bce4b686cd0e361be486d87231e464ad42dc82f30ba21d743b886cd0e3642f420b82930dee1c8c3a485e30f1e2cec5968b3324420e348dc9347151e0a5c8338a3510de4f7459c45e396822cc459b88eb071a2bbca198ac285e71b3438d960f1e461b3438d86f90e4625b43a4857d0c02178c220875d0c3e4d9c31887710e8e573c884912885271694149847b0b4a0a4c23a896d0d9a1c6c37c90db0e4616947038d8d1e464ad475482f320060754b09c1371c850bce36687230e36169470389310eda25b437c90db1b1a3c8c95a8ea90e9202a417980d90ba2584c02881411b4536362d2829308f611d499a45a58b26169481e429392da1b3438d86f90e46381c6c68f23052640d2b09d61326ce18c4b0a94c704395856ae790c0ac27110422384051f2e1882791c019005a57cc2e8844685270a4c0ea81cb1e450a4e1498e06ac231dc422086312b9e419ab07c7ff09661aec2e8930b9ace1102149c96d0d9a1c6c37c90db0e46008495a87491b1a121c74e82930f0615f4985862103aa04dc716530b8c061804816844126ce014c0a0811b1b250a5e26c85e52b490a4e4b686cd0e361be486d872300424ad42438e9d1b1a0a4c2c093fa85271e044b686cd0e361be486d872300424ad474e82970882))))) (q (q (q (ReplayFast.packedGroup 6 0x31d43c4861b1e3217642ed8c7318e2472429d8ff0acbf03dc07a850f0a1a31dc8138c6eac431d8407c80f7176618dc3a3436381f203dc5d9962106c61d1c31b94c4a2971f0c419914a8cf319c433c8746acbb2ecca648c7b0a1a197c0338c7908f61e740de929118ee585c6345633a53a58f2a62c02f0479443eb2e94c5221e31aaa62c30d17660b0c15d8c7b18ca1af4a62510facba58cc887565da21e0abcb10c02f0475548e45f8c5aa99319bca91510f98c60ae463282bf18d658841cf80310052008c00d93fd058231ec0178bb30d7a443c63b8565267e16a407f510f98c60ae463282c118f61afc63882bf18d658841cf8c5d07220acc63380292992008c6638c5f221e31cc050809d01ca189c2ed8e5f0fba222430a562198c60acc633805f00520abca6482bf18d6008c05f82b918ca00bc1779030a993318c15c8c650566319c15f8c6b058231ec157805f176659741ed83e7061a317c1f186bd29920d84b10565d858231ec28e8c710a4231bc200852318ee0ae463282bf18d602840728391073e31742ed8e5f0fba2154253510f858231ec02f8517221d596e157805f1cda0d3c8408c5d01ca166c63784752cb631c4aaf88450faa45be8b78e5eacb7596c1f18c66acb70adc15890bf18f5594e63a814b029231a41f28c5e9feb06dc7fa56518cc60b04127822f0fea219c41d9650ac8f58fc05f563b867e0d04b1d55578a0614342848c7318de31c403988aaa187140c16188468f770924aab4233abaa31e20fec2cb2185039e84192f080bf039c02f8c730277121c63c40e780be31cc073850118ee08cc637813b0b2631d209dc05f18e6039c2808c7703aa316c0e5813b18bd039eb298c5f01ce019c62e81cd1405039e02f8c73019e07f40738c63035e31e412796470f75594e02f8c73019e07f40738c63035e07140e48c5d18d6019c15f90e70f7542fe35f8c649b0b361429a41fd8cbe08cc63780e718c606bc05d90bf03fa119c4d3840318e231b4035803f21ce1efa85fc0e72c8e318a0fec1fd046631bc0738c63035e123463c8c6d049e596c01f8c7b0f7e3516034806b217e3192119c0e718c608cc62d81d318d60afc02f8c73038e317c069847509fe35143cb90e7849e31e2859c46b232d08ce119963c9a8b039cb0a8c628467017c63984ff01ce318c0e281c918ba31ac06788c280bf31e40738c630466439c0658c5f038e316c0e48c6b1a8a31bc0668c67017602a402f81fd18f6123c8c44d458682093c332847b1a8a004c85950e78466039c631824f035e439c637866508f65654b23c2bf2ca631aa873c0e718c6093cb238c77046606bc8738c7100d607f4b298c6b258e42ecb2e859b18b5597615f8341045a003c85050e7a1ce123c0fe565b849e0b0466850e78816039c631824f0176269c809865f21ce31b401f848300c61e8c8498f1b18ca380631b86bf0cf908ce0738c63049e591c63b850718e208cc23484832cb508ce7008c7b0136591c63b850b18de08cc3d1850718e2018c0fe803f091e596e8738c6c9c03143c4528c7703aa4a8a119d0930142039c6318e010cbe3c6c1198c652cb6316c1a08c6b039258f2b2dc1d518ee141c85fc6bf18e1380685f965318d6380463b964783aa072cb2356538392074cb23ca0318bd380605080e718c6141c63889a7091e4a8c0e68c5d0d7e31940f78e00a80b1df439150e789a252f26bec2b72ca5039e07381c718be02e45d9805f03fa051c63d8c6906a6090433a940481cf039c02f8c7a8de7122463c40e798b602e4379823b067204dc09e8c5f18d207140e581c918ba039c63b8c6b1afa556a379cc5b0de6280e09b8c5a8de707c40fc8c6503f61bcc62f81c5039204f462e83ab18d631a41c983ef18ca318463382a304f6280a6bec7c90fa242744268d7d03d207c40fc8c6118ca098c13d96469afb08f4a88865f18de31e4285847b08a51bce6be8c5b038e317c05c814718d21bcc1a989609afb02e46be833900be04dc0308c7b18be1bcc0e281cb03e24b5c0738c772a22197c637955b0a161f4442684529afb02e411d81f10de526361f78c5e8de7318412b8c7883fb31d49518149038e317a02fcc7903fa317c0e38c5b254604f402f8c6883fb051c0a48c6918ea017e45286e101721bcc631805f18b60d4c11d824103fa166c6be48a58a1a143c637859318ed1bce331824f058206bc3798c5b038e317c0658cd108f6166c63746f3858204dc62f81cb039231dc635834104661fc441a90e680bf04dc62f81c918d6072c63b87890a1e04f463481252546596c067805f18e631e44c686f3114a42d4229805d147e123c637565b839231ac16181cb18ee143c0e28c5d00ce06bc3e2883b18f21bce0e48c6b0586072c63b87890a1e2634379870b2c8d263605c8bb30cbe198411e898d18de07f46df5659801a319422a865f25c1595eacc806918c9595614482f6aca71c2c172518d867208ea8adc05b004202fc94782af05a60b246328c6318ce07bc8ad822f0fea20ec8c656518582093c27d851f0a2614643798c7718e631c424380cf2792184c29c564f819e1efab26c0212c9a31acb278c652c665662b26c2b505865932b27c2b1057a59366338c7b01c2145c882536b88f6093c332936aac97583c12b825d18c231a41a9906ea22b0374896470f807a1c3c63d86611db5) (ReplayFast.packedGroup 6 0x31a462f88331117318c1a090e4906700bc11f47a986820cfc635879b98d20f94b1e400580ba316c88780e5000a13ec28f85190a2631dc6388c73038201ac06790a0800b1e6c639800500ba316c02f8bb3027a04dc6348c5f253a15442a581e707d646823cdc88b019e00c400284670cbe159402e8c5b221e03945d981c10a024284033904918ba318c07d8678800b0174419900f0f520014631879b18ce4a8c24687db83be31b23cdc02f00be1e6c16387da800b20cc80787a90f9e420c234910f13060014633809b0f350016234910f21ce0014031498384921eec002c005045920ce02e8c5b10660704445c88b18ed089e1138c7a911701742c992a29067017462d80e5024d204e12789830fe51e6e02e8c5b221e03940188813058e0b241628c6318d631940df80690f36211c0678c731066123c951483388ce197c92e87cd8f9a4bc2409c05d18b6008c014805f2c8d1f6eaab8c7b0cee08f23e0c02f23191e6e3e5812688ef4284122c339047d077e8fd8c7883631f6c41991d880bb443c0728bb301ea03dc07c8c5d00ce077c0d8805d18f60b2c16b82d118ce31ac63280cd0726091463785a718ee42fc6388e5f0a0e1e6a122c1df00ba31ec16a8c63048a0b4463281ef221e0b2c63382492c2a08ba122c1df00ba31ec16a8c6301ea317416b8c6b05a231941c981ef221e204a02ec1df08ee319c16282c718ca318c3e087ed00ba197c8738f1a80bb1f043f681df08ee319c1638c6301ea31741628c6503de06c4033910f2cbe42244458c6f00ba0912445c1df08ee319c1638c6301ea31741648c6b058a31941c980f70756409c63b8c790f12198c59147c181ea31740ef847718ce0b2463582c518ca0e4c1638c6303de443c3e0447781f203dc0178bb308ee318c4458c6f0cf204b411f488b81ca03d462e81df08ee318c1698c6b059a31941c981b1019a019c887850d014642640ab85d9106a203c16c888b078e41ec3c48c7307ee3fac63b488b81ea317407b80f9221e00bc1a9965d047d203e12d8c78894b3b241224477acbe06c406693dd18f106c60ef80bd015603d462e910f004600a404c809f037a06c40dd8c7718be31ac8008cc705a631ec6338c6304920d8c63784771a5d0d8e02f8227a2b631e20efc0f518ba089c63781df037a58a20efc0290046017c25280bf03be317c94e880f18f64454633870d0a0603041b18c6301ea3174033888b2945077e1138c6f101e31ec0ef850f2c51222e4078c7b06c6588c63141df81ea31740d8836318c6203c63d962301ea3174033910f0052008c02f84a5017e03043e18887044e31bc4078c7b03be31ac377905718f1089e4078c7b1e3200a4011805f094a02fc060836318c603d462e8067221e199c286888b18be06c490a82271d93004c22a488b818256dc94e480f80be077c63580f501f203dc5d9880f0e8e04b4445480f894a401438287071766017c07a80f701f2077c6358ec918e23c640148023017e030462e910f01ca0d841ed8391206a319c172880f0faa397c2d48c76a00b2ecc02f80f501ee03e40ef8c6b1d9231c432f91e1200a31ba764c6bb0d7e3b243a350059e3200a4011805f094a02fc06081df18d60d8c63180f518ba443c0728505200a31dc8b781b118be4a7423a8796a2df11dcaca500580ce06f43f980a3067242648b74f1986c6439c6314ec986c24d3252cc78d0c2d1296252836318c603d407c80cf0dea31cc28a85110bfa439c62e80cf18e61444638851518ee176c2898c7b0cfe318c0678c730a2631bc3338a58894b13ec0ef8c6b06c6318c07a8c5d221e12940de8c770a46147c28a8c7b18de31cc33384750f2e0934634834f2521129627d80f518ba019c88787c30f8a221c42a8f1918f6129428c851118de31cc7648c78894b03d462e8067221e13ec1b18c630f8a215478c81df18d631c463d84fb00ce443c3e28855108e42d43e18887101212942ed8c770a3e14546378c730cce1004377844f0a5a128a252c4fb0062006c25384a508020ffc25e8c6f18da111424696529e3313ec29085230a3a31bc63b8c710bb64012409c7ed0f83427413341df83be204c37a80f518ba0d8c63180f701f23c645d985a90e8e1af43e0481383be1bd407a8c5d00ce443c0dd836318c603dc07c8f190f8a2154409909901ca2ecc63b962118e2176c72f839318ca1af43a384a7080216ac637562198ba1afc3e0c7c118c93c665d98f1918ee142c2838c6f18e242fe35d8eb09e332ecc2d38c6f1e3214146384f198d7616a43a3481383be1bd407a8c5d0376019c07c80f7221e00c4011802900be028c27d80bf2c4231dc40984ff0b4e31ba409c03101ee03e40ef80f518ba06ec033910f06c6318c37a80a30052008c02f84fb017e588463b88130fe231cc8938c6704920b943838f1918de141463887050cbe3c6c85f4f1997663c62b10cbb30a02142c6378f19a3c2589c74546f5804600a402f80c1019e02fc28b8c7283bf03d462e81bb06c6318c88780e5004600a402f8c7b1e32030406780bf18e6144c28a8c6f18ee199c3c481df114e1bd20efc0cf18e6145463b851118e2176c04d9099107e055430b817703be405462f4f1998f603d462e81bb06c6318c033910f2c42597c0518847107e42d478c8c6f2c56338278cc0f518ba06ec01880230052017c2d3859b18ee)) (q (ReplayFast.packedGroup 6 0x42ec4c192a3067204c2122c1310b221674a5c41fd879231aa0d9c0cd18ce0b2c16382c518f6318c6328663049e3c6c3fa884d036631bc23d8ce08367033463382c718c6093c1658c7b0cc60b146328f1b0fe220fc41a82c918d6055c07ec00500be04c42d3833918ee1e2487a861b07960e442ec80fc82af032c62f80cd18ce316c09e96068273017c06080cf18e600840668c6703fa31ec45580bf18de1444073840118e1049e36982ac81fb418c62e40e788f649ea04cc05f00b21eac40a8021017e441416a8c6718f6033412d8d7c80bb06dc965402381c207f2002c00518de055c62e80230a16141463b898718e1008e02e8c5b004600a402f80fd18ee02640738c7b0a4602fcb1981270dea317a093c00518de091463184750052008c0738c7b01fa31dc9018c67024e58549b2412781ce31ec1228c6301fa31dc01180290dea317c901824918cd039e02e8c5b2c7a026407e8c7701ce319c02e8c5b048a318c09c910f000a31bc3339645089d039e0028c6f048a318c33380fd18ee026409c805d18b6443c0118029049606c40d98c5f2022573c6394099848a318c0028c6f00ba316c887835f013211dc63d86672c8a31ac16482cf18ce31941258fdb1e3631cc3fa884d25a240f46388fe718d9026605e824518c603f463b800518de017462d80e50132033c0668c7318ce2c8c16582c5024e31ec63287cf0cce039a23bc24518c6017462d910f01ca0b5c1688c6b18ca06fc1a0911a86bf091463180fd18ee055c62e805d18b6443c07285f118e201ac1af847718f60b5c63581bf21fd11de0ab8c5d01fa31dc2f88c710bb20914631800518de199c96a435f817a03f463b805d18b6039404c80cf019a31cc6338b23024e1f24428835e848b11dc32f805d18b609141638c67019a443c1668c6500d20b4c63581bf108e42d4002962d18dd1bd602e8a0288ef09141668c6500d2443c1638c67019a017462d82d318d606fc072802f08ed0d7e0ab8c5d000a31bc2ec85f1132631c2122c245000a31bc02e8c5b01ca00bc23a94c50cbe114c424900f04760ce492e8c6b067f04f4b0c424581fa31dc02e8c5b004600a463990112c7904e6011802900be030406780bf0a2a31ca07ec02f0272318c12282d3231a04e4631824505a6017462d81c1000a31bc0ab8c5d01fa03ec88780e5005e2eccaad87d1109a0cfc850806900d600346328c7108aa197c12186c106be1d1a19fc02f0de9091609c8c63005e091419f80cd18ce0b1c37ac7990cbe08f219fcc6b067e001463780e500ba316c122955b0fa221343e5813918c607040ab8c5d01f6443c01790a12c3a00346328455059a197c9258242867f001463780e500ba316c122955b0fa221343e5813918c60704887833f21425874b2c433f82ae317407e8bb3019a319c16395af0cbe1e62122c13918c60ce402e80050c1a055c62e80fd005e36a411f413980ba316c09c8341067e31aa09cc24518ce0014637813918f6199c37a805d18b6070488780e50f324124850433f848a319c02e8c5b067e589237ac05d18b6039416282c918ca31ac1a087cd2ab504e61228c6700ba316c0e0910f01ca0b2c37a8d45214204e41a08c5f089f0f9c6354139848a319c16586f500ba316c0e0910f01ca42842278138894b199c12581b0848b033402e8c5b03820014637910f049208d6b0a81b1a42a564c22a415782ae08d463d805d18b6008c014805f05961bd4b23823518f6017462d81b900ce0014637910f09f6147428b87c518e231cc426840108ea11320abc05d18b62ecc02f814d2a5208d463d8c6702ae06c419c824518c60d046358029004600c400d802f25564cfc1ed41b198ce055c0028c6f00ba316c011802900be243463380cd00ba316c0dc8067221e03948504157819a08d463d824518c6017462d81b9000a31bc072805f05ae0b446358c6506820e4c0d8883302ae142c2ec90c118ed08d61228c6300ba316c0dc800518de443c333850d094a1f0463380cd046a0d044458c6a8f8312940028c6f048a318c333805d18b60b14b218c64894b0014637824518c6199c02e8c5b094a03343cc963b18cd12960028c6f0a1a0914631866700ba316c0dc8067221e1f0c3e29083109a1f04633824b09491f0602e8c5b048a318cb1d8234889f0d04b1c4235800a31bc286805d18b606e488780670f8a21343e19083048a318c33387f3046a004c030844e8f330014637805d18b60394011802900be030406780bf18e614542888c77117e31c2122c02f0f820914066879918cd09160a687c11cbe00bc76482cd05a63194635824510653b263e094c49cbf0014637805d005e143463d82d504860c342b280fe93db0f9c62f483380ba316c03381b9221e452a3e0c14d000a31bc02e8c5b004600a402f883305aa1f04486c4fb09fe58cc05f47c180ba00140a6883305aa1bd462d81b900ce443c051900f0f824c12419d5292c0219ec3a080fe8f53144c63940059066318c02e8c5b0f520012445c2c9059e319c63280cd049242c2419c88b1066001419c805d18b600bc33b90cd2b3208ec63d8c7918ce3194169870b019a096c63581bf25b220544f6488b800a0ce402e8c5b005e4a8c09e8137114a31a462f8c7b121a222a591c05d18b6008c014805f2346038463591050682318a419c0050672017462d813d026e) (q (ReplayFast.packedGroup 6 0x31c428c928f017e31ac1688c7b21b602646319623132111de2528c6500e20b2463982c118de016c001805f08ee1454233928f017e31ac16890da8a2b000c066809918c60acc1608c6f0a3231c4124851f18ee4b2c40682c918e614848b08c7a894b0b246398037058231bc001809918c60acc12480cd00d242c4423865f21721174636840308ee3a2c83d8c7a88ef000c04c8c6304920b2463990b908ba31b41608c6f08d21234125445d807e11fcb0742c9806e0b04637805b0006026463182b30492033402f8513059231e401080bf05a23194034845d108e42c485c865f23f63fb4636445d85920b04637805b0a26017c63c8021017e0b5c22e42c998f20b246388c7b058231bc28980370006026463182b30492033402f915b08ba484c4068d7c88bb31ac1b1c1bf03861fca164cc7b006e0b0463780030132318c1598249019a0b246358363134e11a42478c79254633442d381c318ed0d8e32f8099058231bc0018c7b059231ac01b8c6305660924066964518b6166c2d38c7518ee070c63c848919a10b36002805f029604c41a58c6885930b046378513006e000c04c8c6304920d8a01bc037254613ec1608c6f00b6017c4528c7b059231dc280850718e631c424790a5134e1bfc2a842c98582164c6374037858231bc02d80030132318c124800500be2ecc09883390b46166c2d38c7518ee1404287850718e631ec6388c792af6102c852848905a2319488890930f461eec8fd803718da52bc9aa8fec85830b2404f82c08593000c066809918c60acc1249615106631e2160c2c900ae0b34282850b18e20b0463b42cd8006026463182b30492033411a42c1858231cc28a805f214a0b3423484712a06152a166c0030132318c1598249019a34bc63d8c7905a219946328f1b0fea424c42687a308a2001c3dd42c98006026463182b3019a0b2463d850d09490b261608c730006026463182b3049231e428b8665215e31c435f8c651e36424c3d191fb254631b42488e328583000c04c8c6305660924066847509fe58543cb42538f4e47ea04cc253059a319416a8c7b0006033463c825b0e1602644588c608133000c12982d518f631e412d8059019a00140f880992ad631b48fd82c10f5502660f8800304a60b3416a80bd01620164002809923f631b4029803508121b2a129c00304a631bc40782c884a7094c639805900be144cabd80be859358ac1298c7300b231e400180cd00be008405f851718f64b9c160c8151af9094e02c800305b2017c63c8021017e094c63c848700061c4412d852705b20b04637867708ba1c8451d42c18006213c3808c7a8007319c0018c78854f31ac1a0963484630b14b2a41fdab3241bc15541eb88ea583a0d9d63718bd04e62428623236a583a07ec05b017e00b4233400380be0084001865f117e03f4631805908ee4b74630813918de198463d80230e1d04e616387990f5103f6001802100be198c3328c7b18de0b2c153400380060164631824f11f6000c02d805900ae4da407e876302720daa0abc231007a421209cc0571116316a07ec00300b2318c127805718b603f44728c6881fb000c1f1805718b6001402f9553027a58dc4c68c688007000c127825704ba318c6308c6920de0f2c4c64003800631ec010805f03d6055c631867f058204e488580bf18ca06cc16480691e3631ac3f890bb106a20fc0fe80fd18b64a8c0df8341114a204a0fec48918ea164c45292c718ed055e0f5800318f60084002805f220a13ec2328c6f2c0227b463985110a2a59346388c7703fa41bc630890d0262055a0fec40101ce212441a806b08f60ce43e0879d02ae0d740fe49ed88f600840028bb3019e2434630906f03e21d8c9438c6d0fa200fc42687ad2c1d07ae010805f03d6318c23b82c725ba31844f6890d18de22ac3cc8c7293db001402f8bb30196055c62f912f18d257740a5876518ea16444c9d05b0479243601e920118e21444387c70f18e507ae0018c7b0042017c1608139221602fc63281b305923c6c63587f1212620d441f87a303d631bc286883283d74fd4031803f01fa31b49518403091a119a09cc2c10042017c05e84fb027220cc63788ab0a3e14646398c7718e21c2424393c92ca206f40e181ef18ba31ac632839f255e07ac630483388f61e5a09cc00500be055c09c884b2106464409840038042017c01182cb18e602fc06784fb0a4214742918c6f18e231dc408806b109642d48418003117e480401e8c6125ba20cc63148bf849e095c63192dd18c1000e02f8021004631cc28e8c710a4231bc408884d0f5a212c84190b500d6148c63b84fb090e033c4198c630cea000c031964b2c36316c634888b87de58f2001c0051766000c01f803d18da318483781f1250e0ce41ad95229067001402f92c726d631ac19c963713d91fce9a38c768fa313fc235915e8f9b06dc62f425398ce1c44066823d03e207e46308c6504a622c23e0c1c1038659023ccc6f518ee14040678bb325ba318401e87990a4231ec63c848704ae1c2403187ad10ce14e43118c750b36163c62d95af2c611e66227805f237d1bd62c993b488ef017c882844f800a017c06e8c5f2c6e0f2e0a38c6906a6280a1afc5b9000a017c0a58c6925460d4c0984243807a03040a4806318be094406e8c6683f707ec1ad824284970acc002805f2172) (ReplayFast.packedGroup 6 0x120c321889e94671d0c186830b1a423a12518c2fd1e95280e1da947a927b1a2449e49c99392350409692a493eb016ca6649d382da05cc0e885f49307260c4e98a4493e301d463f8dc5050237aa4f6c01d005e046a4e9ca331306106451b49cf8222042c9a949bd80a2464a4c6c32d2529260e5188a32924b035c04a490d821247ba47dcff1092a239e28884ba91cb141c94b48e183d613fc68348bf809e012c0d548b181e64e32452c3b70db2570a445d22b042e0b0242ac0ef02dd213e024939c906703bc0e2816e9027035c048c0490121203e80a9102901b1a5c53347f78f262d823fac261142e2c7a1aac77d0f020d5492d83348fe71d3ca5d87468fe31b24155851d262909564de824d04a91f76368933c8fb700cc13b82d113a119261058649063d1f3631f82428f3f379c286879e8f9700bc00d82208f8f38047a347c18da609c41d882aa8f771b344708053235d1ea63668e631e8e3fc499147a78dee4a7a3cec6d905e21c8a3cdc6fb23291e6693687f68c8b107c322443b88764d2a1abc6f706ad1e5e1da956d009e55ba324c90f0c911c3e31c94748e17195c3bf91c28deb117c99346f3a6860e8a30cc619020a041c4e9461993ea040c56945158a2a27c40818acc8a2b041408389ce80b301cc02c82d5275112962e28b6c894301cc28d92b288ef1dfc1f8446d88da345c0a18e0a88db04d409e8d7e88bb0c24a8b41f9960a07e409f81451a19115639e874506d1114615b90ac889f0bc41f843cb8c7a508a117c059045d0d8ead98db486bf0424779857286ab10b421f8583294d0cfe1dd830702164942166c60105931d3caa342c18dba196a153c3bd24490966a348b9284971b4c13886c8848712cc8d84235842a045c19a423381b6023a116c3b30e9a476a113c6df124907e60a5846c83bf14040e1888c83670b5c95c413b81de558a053c3b907e9001e28080c90982176c0aa87dd213221543da84a1000e01ea04cc1cf2a29017e06991c0801b0ed4ab7400b8e0a1474364400989ae0252001c4dd148100060068c5b2c7a000400180dd18ce0ad463582b118ca0adc63d82b318c60284004962f0f45002600180dd18ce00246378001056a31ac1598c63001a316cb08813d2135002600082b518d60ac463282b718f60acc631800d18b60cfc7eb4001800208d42808c7700121bd46374009801a316c00184ff2c6500161819588800300040068c5b027a1e6a000c00d18b6000c1218001000a094412481b318c207c46314005800603040068c5b18d606fc004884721761f2c0028c630682077c007925c800b0004002803d18c207c400180ab04750016000800d18b631ac0df80030182002444687a30156001402f963718be4a744b0813b18c100260008c6b001a316c00180ab014e0014034806b00163194638800918c207ccab58c6d036602643d1909303be258463141df868208b20d9c0030156092411d8c628133000c002805f08ba4a740d940098002003462d8c6b04a20024631834111cd0026b2b8001801a316c63580030132318c11981df18da58cc002806918ca07e40358c710006029cab58c610012000419c800d18b6089c633813b0f461f1c92e413b84a2000c060813b00c5077e0068c5b0006077c121d63f18cd077e0068c5b000658cc00180c103be1eac40a8c7904b61c441724233801a316c0df8003018222343d18235044e08cc3ed8c66846b003462d9633000508ce0068c5b037e000c06080a7014a00145d9822718ce04f4634834906aa08bc630803d04a204ec3df422f83e24a1a113c003001a58fc62d40998006003462d813718be08a463580c1000a017c3b288c306de317418481e502d9004e3138618801b000c0068013089e318a009d0e70006003406e8c5f01c231cc0a48c750b36165c6378c7709fe06dc1138147057e31a4b2d8c6a801b0034637859b18ea1bcc0068c6f0b4e31dc2cd8c7518ce0264631824b10c2004c63985010c4608ca009c00d18de166c63a800301be052462f400d98ce026463182b3049208d43d1884321260034b0a822f00261142006c2350f46319c04c8c63056611e463a96150b2e003463b4235800a017c0988c670132318c12480030182029c052800517660ce43b2823518ee16842cb8c7508f2090c0318c61007e0b34804928718d908d615982490006142c11381b718be4a7423a81eb1306001c8ea87f4844f000c06082348133319c00180c1000a017c098835d06a631ac63482b504b2026463782270f46585c1e58c7718be142c3e0929d08ea45e400081ea844f02646378c6700be0014098835d18d60ad400180c1108631e423d835f18ea165c63b850b0f824dba04cc59b06be31d2006c50b1086000c060845308aa11d4006929d0f9a223201bc65f08a5000e15382c118de000c28f8c7703820b2462d400386c631ac1538037058231bc02d80030132318c124805f0592316c0dc81c118ba31dc0379001044d0b261648c73006e0b04637809918c6000c2cd85a718ea31dc2428623049621841194363854e0b041b18c6e854f0b246398037058231bc02d80030132318c1598249019a001402f84a518ca11dc636803f08fe11743df87a300d6002c8498c71045a146419c928f054d11de2528c6500e20b246398037058231bc02d80030132318c15980cd00be100c23b884700d6)))) (q (q (ReplayFast.packedGroup 6 0xd29cac7471f7b015c7de538d8c02450a598c77f16614176366871e8f6f546c0d640f39026065c08c811d01e641720f6c04304fe07b403c87b704c54dbe02b8111297d4dae02b86d322aa09c412586c70e8618a4011535f846e52026b0c1471b81265e10b86dd2985262e10b82ac92b31b5c8b5495385f60c6a49bd35f066924b608a82a70e8a4dea48ac115054e1d142c348f58dae49022f7c5c5020a17ba467cd61048e3542401c11b0669015e02b898b050f0dc449840b58336365a02dc077050d015e4c5893110060e341c580b500b6015c47a88cf132e183449b85b712a624b448a856128662562398c68d0e614da608a937aa4a717fc929536589fe11329afc7450b154d761df808d26ab1b7c1565335822a0ef49bd874506613ebe36c82c897431d1c1d095a694e729cc7d78ba10d4a2d327d7c6990d1a2d1a539ca3d14da1a2c5394e679cce4cd47d7534b876a0fe29a3c79116094d0e3a1873f0e8a1a04a189600a3d3014c8f4533d8d861b2416895a6a64f1e74535502f8e761cf42ea902ea62b4bcc11f4123824603fa979c63503e2195a949c4c111512d1674981371c212a763c593cc94ff2a7453f48ff968a23fa653c06f25252d16653817f02f2325a535d2f3290a4d7c5a286ad14d54bce9798b512b7229da979d35d26be1a7c51e52e78a323c0a96cc44708861b6c68d52d58be211722f6c5ed0a36538222ec45d07570eac831405d8c4e0172968c78b1389114e2868452a5970ec41d152c98eca16cc67287451c75433e27e84c10a6a433c03e52b98192034c65850b79fa2162a71dd4232a5938c628690b69c5738ec71585071c6138ee28585051c754ace16a823a9c9717f43054b698f161e445b44dad8e8e34762b485670069324e7138e43192636b468e8e4b008e38f294cc04102fa4a6277fceff10894a96281870d0a714a8e1db83f8a53f13ac904521f8496147490f49e383ba278a0d8c66503614a762c0811ca52f07bc15c8264a52312344d352058da618fc13786c4a2ab0ec4379c271229d0eae37983aaa24342cc90291e692f701c44bd4a8f80ce448202ec4fd01a601748aa439d839e0e7454742e1819a096c17091faa4db02a405d8550a2d71d348b55265875a0e8a8dad1b51ffd497683d8a1b0412082c5414d798ac216c26b9c0011ae609f46bc50fb8a0643ea92dd60d000149465bf85bf17390d46a578350a49304c4914c1d3038e0fca912c6371b7d484e90981a4a42b06940d686032a01484e98e8174a40301a41588846a21f03842a84cc580d20194662510da21e4434aaf51a38dba468c2258d208bdf107c9cd8644824717bc091858d0b0d47fe39f87430cf911f627a847d09dd080e137863f0405476e979904aa15307742df90448f4326a485487a0a3b310c485d51d5a95e00d431f8cf6a387032477951c18a3a12ea8dfc2491305468e8d1865485e70bcc4fc810315ad46d6a728ce4a34748ac10c865ca12f112ca0f4e59816252bc72c4abb957627940848b1a9cb31d9484b8e589de7130427e90ec95ab3bcc82549f793ee04140818ad4a343352409a8dc0a32b1d0c1b451918e860c34a0f518d869616ca8c4c2bf05763be28b7ca7b0f1e2992634c57325e631a28b0c59723ea49aa4e9c9d30bf5457e07d8172a2b71e545b3514b9cc64e4a6a2c0df1a890f260e183c8a27f1d349e842df818e0b7a897c3b927e5447e281911ea2371b34abb40838772020a460c1bb1181415e1249056a21f14148ff5027891e409a882c4bf2c91095e243825699c3038467050b389fe42ca166c6df059943fe14594028e1f1d8438750518522414211ac3bb0469439e3029466a1cb0bc489f4d2d807234b2871c7612b09437e2889264a1b7173c92450498db2412285fc5ff2451204e0cb88129067062c41950bb8d9e46ba731c6cd1cc5326e0328c9a82eb07340ba50b181b6577a857d02d292d42b61d99512a14315849f8509b8d9a5302842c523294141ee18a93caa0af0b649645025819a4092829c74f29b541261db90dea07b0c2c9f450318d424e52813c513220525e636186c90a4225e2802c3ad2801400e06b92089fb7122c8c24fd7934e163c33c948c9f2b013c8294f9384fa56b27a5c04f006a046494a8225085a55e21e5c05700e207cc076804f006a40c40e9839b0796421a1e4c2c30791095e01e82572c1d3c660e7928e87bf0f7c3c14ec9891e46126f3c46f1bcd24060e18789120134be6978479200534be6978481090a3e4a697cd2f1f29397e16982409c671b64ae54e0189c246e26f5c2f51b8b1b54aec4b938db20bc45c990de9b6b181c8774da988be1d842ac85ac9afb18b42a14d458a2e06ca697c47f1f59341e2ad93e122f5113e1db844e99c3145c8c44cd18ec216ca641c7d9026131fe30f815c98f703dc1894c798c62005c63bc4311d0931d636486c318e70b443824c7180a2582a4f8c9f118fe320a637d20f25c531b631793e298d716cc07691b298d30bf418e436986d20dac169899298cf3a0c632c1371bb9318e180942898c31b3c32e48418ac248d2210c4ff0a6d01160228421108201ea62fc20d18bb224440c95e90c8d316e12187412b212ece81a80a69727087c11186d921c52db67de8fc29647107c5184b058f1629e2569c78d14f52b363b39392948b044c2c093f68e2b1c543c1489f84ae) (ReplayFast.packedGroup 6 0x55be08e8000a9b3536451f556b8f161e4c58055658f16558e3c98a668aeb1d2c3288574aabb10acafd555ba92a046a27ac08709e9555e025804f0359508e01a922b2845554e2b291b4aa9f10e4afd554b967a1ab453155478706041c2e291eeaa8302b4047422f845e2b324c5c6dd13152036019880caa6b18cc31a9476a12f1b7484b54cf817202a417b480d8062007c83486dd101951ee07082f6a083153c06f92d321a24b4c820854ea48b1d2c318949c9b5b4b84a5586c4901b0084690922b0ca9096637c9312845f08bc3c58793101a2e5a117c259045e008436a8d87281e109c92282131b5a4dbc0064dad8ec6096411791d9004228cc3a5862f0daa361c21b940f248a084c6d6954d0c161b54920524584b208bc92292cd8dee5552922c6d51b0e10dca078763043a4bcc37a51b58eca54d22bac5750e8d44a69d082a88dff1d0c37f50859fc618cc63146ffa252195a34ad5550f3a3514227467b8c6646d2337c5450a7a02fa117c22f0f161a54a67422f84b21d9c11744558f3a0edc270892a845f1a0ca0780530c5e1b543a58021045e1154a938559285911563b1874b088649142eb90e30e1e118c33785ac845f1a0c21c85d700421a0ca07805308564f943a5862f25821d8c33d86d521d2527471d822f270a4d7c84294c1142e1bfc1b595d708aa02fc1f1947a80af4c8402b4b55884a2d525b9c14d2599293e2de8a4f16e5294634486a328aa16f4528553b8066007c11055178a2e1c5c2a38ca707e9293e34b8a4eaa27544ca8b552d8f262e5a9ced39d14bd5456a8a878b2a2d54a62ac85b6aa47173c22d849aaa2f29bc34b8ba2aa2b1e2ca89c6890d4629d29cec697171d4df62e7855921de517c7f6937c98ff158463f503183c60fca51bd031273a40c451b4fe1aaba1b1a6bcc54b220603841fb4a7d86020e1cab6959706cd19ee37e84650cf5115609783d50dae1d8c53e8d792b0216d42b28fe108aa0dbc0b9867703b20fbc38e531d87724c72a81c79314fd540606d94a897270edc5c954e18d9a1bdc38d41a783ca069a12cc78b04b1536e3a6874684b31e4c12c54d3886a1272a68c74d1fa250b2975c53f0a8e02fa1ecd2eb092d0f5e1eb83d9017d5176a2e8aa8a99b1d141ad85b6a9731ddc3915477822e52e2668c2a528ee0aa2337c6770cde3344097835b1d964302a62d5bd0b0d530e3be871ca9831d042d1951ca97f014c24b54bb8d461a6c58250cb870e49e2791cf2313da04b496445dd8bba432aa5cc10f006952de11b951ca95f0ad40ef50d98f224362a53c0ed06d5528e1ea80bea9430ec4aa754978ac650fa9ebd0d327ad52362ab9451219541ce0e4907303cd521636b8d38a1a71e2c86945af8b6a16bc23189a6a9071b5c4d64b398f1e2ce2a40d59929191c063808703017d51ee2a28722a8ef012c111504785ea411a6f2c2fb12792d0e3a68de4946f28dc5a1510d8e9a181c1d992668bbb05442ee4a1f86fa0e1450f4f758da245aa7b3c559287d27a64f585cb13d13d961dd858b126e157c2ae8215041e00d26f6c1ad009a0a726e4c15b2801336630392590b0e157c0d54c87990e372413f8dec99ab176c88647b78f6e336426084bf19a933667b284c519b11ede66d8f7509863d9a0d5c7b70355265609e8e4692d726544b5547594761e4451e546fa96e421aa34c1d30b6d47a619191e8a8cf27b419a50b781b2025202bc057216d25ee02b897a994f015c65352c980ae4b226d6c0571b5938ee02b8e3aa3ab015c8ea4f9580ae3e528d1c0572345401602b900486a3015c1a84e5980ae39624bcc05712f1425e02b9096a323015c8c84d4580ae351278cc0571e313d2e02b8f4a96db015c5b64a4580ae2912519c0571465222e02b888a8943015c25048b180ae22c29a9c05726a550fe02b946e939f015c4e749c980ae27221aac05706a91fce02b87f29767015c5d9479b80ae1e6a852c05721494a1e02b9286a863015cab5402380ae008a0d9c057036550b602b94d2a853015cafb522b80ae48aa6b5c0571ad50f7602b83dca67f015c99f541f80ae5782a01c0572af1397602b8e5ca803015caa553fd80ae5502851c05721454fde02b9564a407015c90150ad80ae42b2850c05721413b1602b8ec4a583015c96053f580ae5342631c05718c5469602b91a496ab015c5aa53f380ae52ea9f8c05728594fa602b94a6a7cb015ca57453b80ae14ea9f1c05728ed4f7602b93fca7a3015ca00503780ae40da918c0572461348602b8d209d5f015c757510b80ae442a95ac05725694a3e02b928e998f015c663510980ae4422908c0572421404602b9010a003015c800512780ae449a81ac05720693f8e02b8fe29fcb015c7f240bf80ae02fa01ac05700693f4602b8fd09fa7015c7e942c98dbe0b229e4cb5116562acc9e48b3ea79b4ccc04a80d90e3d4f2e3a783bd24cd495692a9482a43b1b7c90e53c98a5e3e6a9dac3b9287d4ea617a8722995318dca9d482b87721824abe439582a232a44158394a73b1a8c3448a38946f1a5c51b539b81ee420291ac0572b2205ac91a84b30d9a0e7c5b686c7200215140408f96a38f09c49f2824aa2e710fc8e3858a968f025c687804b18c12cbe597839f2b212cbe36884b304861b1c31b9172931f48d44c787410c0212cc12191e50bf12ace5978ab3168d347602b8d1d2ae6)) (q (ReplayFast.packedGroup 6 0x597e5a88b2b0a5e2cfab2ec6070c121102b20c017088135161fc8d4507e108ee11d8d34909f1e744279048a9031d3c93348ab8efa530c38d82ed297a22aa97dc6f729023d1a7b7c3b507ea20cc9b148ff871a4f5a123c8ff048e1a3a713c57d248115763a2855d28ee0cd26c8ce27026a364251ed2fb1edd12d625a80be943f287cb2e8a3c9c3f590470f565d943e0de4576551fa0d64b741f84db99a46547c6dc8a38aa3f547c6b0565b94861e3c5255639a7e658e234ac6951b2d13de30284f6acb35964787813f1bb959660a5813d1bc5595e93983da99b7593c3df80c319b553aea7586630cca3dcaa75cf090cc23c526dccd61028e04f46dc86651b5d32866508471090635847b85347ac8601c49ad8fbd2c3653aa998d35b2c853dbe9988f6e94ef4d1c53b44759e1211d4786400b80161b12b15d62b149159561688276ac871b1436380731f79433669193d6847758ec11d4f9b8f3a41242ef8fae9e03590c7554ecd9f3e121c7cd4d35a19a34d41fa4a939526091c1248ecc95273c041288eb895232a4c5485653864a01444018446aca30144223564d9c0e4f5ab25c8cb272d1a564858694aa3f093c12e8c6694eb134ca8f4a6194c21e3c53a5077996a41da707c04f20121d1c7ca863304412d2651f878b14792ce67598cbf04fe3be24b1cb39169125064b189411c1e0d047884d61827a35824cac9951efd5186a308446a0e341bc83883f0ac8f110c2a496458806381ab21c1371c8d2abe3c8878b155d58ee05580b903cd2b4e2a4963b2c3529de5698a769ccf144c8874d8b9b16079a5a0cb3d0f1a1e545a04d239a46399ab20c47f08e238b2b1fc05100a60cda5d1c78f17450d161c3925706893f4e3a0873d1fa5478e07091e2ab3f1604214959eac7b0e1c1da93e9000a0d12b1dc0a50166154297dc47925f52d4e21c8548927702f449d4b3d96a62cf249dc0ad202a24ea97ec3b520de43344ab92fd066d55e6abc8f7d08ea3dc231cc7430c7218ecb1cd47706612d9e2958b66ac6f443c9b083f896a71e3c5a950a7817a429ab1ac0df0a9d3fee1978331009e3feab19c67106d558c680a93609ed355e47b4562f871a250ab16d22b27ca33dab15c78b14954a0e9419353285904e62808138ac531cac2b8562380e201b41554cbd8db201c465e561f876e570aaa8c6dd0e964cb299bc7810efe554249bd337126e10fc9f4561ba1f63f8c918559fa54a0cc2160c21708660b029e3d62306611ca610593c6862f0c5c394876aaabb18bc89f553588c646ce2eb91b2a99b1cfca3ec5d72b714cd699a93c3085a4fd24a7c94f1d8a089a8f5d4a5022a4cd402991eaa47b1cfcadc4d9f8e7e56e422b93f28f0b1e1419f91a2911748f448e95351b3d0b061dd8d3b11160b043a18234a7ef02f49fb52a58e8a586a33dc62f0cf5411e36b904694e71cfca6641a78772069a51bca3714e54a66064929881ab03549524f9381863e4a009c5010025078606981e0a7e34a9ca3e5231a1f648c29d3ca9d274d161e9f893c30b0d157e9e1855ea6bf18ec9af490786ea241a8e3c3b1238d507e056941ea1f718ccaae50e78aba439a522c19b0afe04722bbc57714891fc63f886c487bb1d141ee4139819e04e2692c2b721f50f061e08d24a7ef02cc9fb503791e640daa14c47b2b3d341e3a68d0691c311d447051af8db646ba068c0d12c3d017e0db805e802706dc0094157848e055a003c1bd000d396e72d9428abe31b4caf85569858e56ba0f0c1b703c12af606f8abca7ff4ffcab450678d9e419a445c7851115507e059941ea7eb4fd4ad94f699ed23dc42358f7c9d2b045474a53f1a7864fc2a3cd4791ffd1a163b087430d0a4fcab10c745064a5882224d12300a21122a1ec74f046a50f2b13c76108be15642e791b28af71d1c891857b2a8957769e182a7925a577415354a5877a5292b12d257060649cc0878f668d0b118c34256238e8a5886873961b860a51dc21d93f2ac333694b0bc1411d554e76303939cac2b084ca0e56118dea4acca0d4587822a24b49bd821b0b0d4d0e0eb9270a4eb0a6493a4da98b9e36a222cc74f00424d0c22c93f2abd3172caf44e05827e3812b06c5cf248d582e219940cac0f15043ce560182d24ea42fc8745199d4ea60b485faa2530edc36c912921c9265e1dd899682cb0c442b2812b02ca03fa72bc7392685394e2a393a8974b16c424685b68d1f1a3c72b8ba51ca557de1dc83f107e6078c81a55e98b8a2bd2af0c743060a0c1caefcd211d094e7608a945e94a32de42de8b96949f29443b38a4f2739200e0198031003e0884401539da8aa4e72aeec435084a4fcaaecc76108be173c2ac8c6b28bd573e1c1837d141956f691483f303ae16daadcc745060e46caadbcb010b7a2be2ad9c3bd23a20cdc08893f2ab5b0ef49b793f3066156560eb81d30b6905661098fe326de0562a33c0ab015202b40f283db1765240628789009d230cbc19887cb1d21507618294669fa750747e955938e56192a3f7d4c30fde1c8c6a283f88deb1d8437a5591823a354a266d4090999562689482a4ab0b042497a491581ae0aa22c3c2131fa1157e3038115266e24542c3855f1fc555f636f916aaaf7036c1544f678e9a3d9aabcc48708f63db2a80d5010e4555de06d93a0aae752f41ed46a78d4e4a9aaa5c6db1a711a9e3c986a72a95) (q (ReplayFast.packedGroup 6 0x4698866700ee2ca2549c63708550cae830847f0655232e317842a911715245494471a72e14cc2388c9f0002222c0bd8d2a85f30acc1918345071a1d3c17c85d70b86232c80a910322822a4c10d82130c621b3c6b3842b18e92a4e22093c891970e3417c85c30bae0acc1968323070e0ed43a7859f0436085c31886cf2176359c04b86c9205a170c2eb83f5257a592a2cfc4410b3e4dc451b8f271eae46fc7cf459f8ec218dc3a392fb1fa629ac2a4859f25ce3f047cf94071f8a3b3425f8b26890b23a4b25442b9e5e525c01a42f985660c8c1da842b090a18c436790bb05f2405488195c30e46291a17cc2b3064610ac24286cf2a4e24241c39371065a0e344658b4905f205047404909934e3a2c40448cb890a0acc36790bb0e9e156419186310e8e085c10d8097070e0cb41c689090b3a23a4030966711964b444e1490985660cb47138908948f4c4c63a4909a4b2381c2da94bd1fd1179609a85e5111734f42388d3e8bcb050409b8d1108e2344a242c38705660c8c21593710ab20cb41a2838d076a121439d863d11160854369943d1f7a491c7b29253148e17942cd846701fe02b405d901502e24e844844a478da6530ca5487230d7a55ea445c63d03ee1cec51b93710f96518ca328d070442491c025888b0a9217942cd8ff10b26119c05d901502de324c9f88e9905f204cc740488b8efa530ca5487230a2e02a40988621163912161c682b3064610ac51b83870ab20cb41da874f0e8e121410a888b0a924f5c49b859d00c214b249bc58922a6381a445c6d30bc6446ca5487230152036c881915511ad12162ac874708564dc4a319465248e494c6df859d090a179651b85491a464a9ca3a8aed2cbe3c945a644858efa518c3e58a37223652a439180a901b6440c0b7848505f217945709396890b58ac5a48d9108364e9a215c637227d10367668481090a3e72159c345071a0ed420682b31116175ca0e86db2b7610ac21e93f3006a0cd4076867b0cad14c63a087430e7618cc33d833528de31aa222c0bb210d0ace1c383b5088a0cd439f838d081a0d14b1085d72b72170c18284bd04762a4c29889f5009a24dc5358cfb1eae3bd479380c3050222a415990aa926f1b5c92084e10e4514c61c6840d068a0ed422283352c42175c2e193d70a6229ac7668da52c62585a298c38d081a0d141da8445066a58842eb8387060e1b5c9208d390a620fd4b1d91372b02404439145318bae4204ac090bd298511162988051088a046c01884468a630e341c383b5088a175c2e1941d04762a4c29889372c623b34a3a4937870e14c4b1d83e5071a11142eb85c3076a507411d8a93081a1b5c69c8f6f1f3641e483b4531871a11142eb85c3076a0fd4870853114d63c02298c3b507ea43841c684450bae507420683450dae490469c94c31f361c8c85e85170a8a134c7ff91a52135111620683b51ee910361a2838d070e0ed43a7840d066a1d141838305088a175c1aa93d70a62405489b9103047624dc523857d24cd291ea02858a926f29ac4b7852d8a5a368c09a8e428a630e342068345076a11142eb853106ab0d5449b4531876a103419a8387060a08ec4b7838d0a6210349eb83b5066a0fd41839081148e15245358e998a5a4182523c38d088a175c342c3b50afa5202298c3b5081a0cd41c38305047625bc1c684450bae0ed420683350e8a162c3be9253070e00149eb83f5060e4204182823b148e1a1402a95010a9229ac2984685876a0cd41839081068a1a14b1e4a47a7ae28dc74c85490a6314b4b098ea88a5b14b42958531148d14b6531852d148541864778ea89d331df439194c3297a0b5c1ed46858e7e1a1423190bd2a5111161da840d066a0c141838005071a0e1c3a784450b863a64830963b202a44dc11d95811526072c908898b20ef09dc83b5061871a10341da8335060e11142e183f507ca3e2684094e89d33170c2208e9904760fd454991371306363c09a8e249d33110439f874507ca571ca7a8a93130511161c383b5081a0cd439f83070e8a496422283f5226e56040e5905e888b1cfc3a2908120c25602206c345071a0e1c1da83251d3258ec80a9103088a175c879857f022e34ec7c4855908193e267b38240881b1d3c4b78f1f24ce103278fc76121c64d4c3f944459d320e1c8a383e5071a0ed422285c3283a552411d8c611526260c7c48e251e3e0d04512ca210f262892222ce99202a440cb1d8325068a0e341da874f0ab234ec08b8445245659a4216943f2b5e119c4b78e07169159a62c2877d0cb5111608b83b51a760c941a2838d070e1d3c7b3824112de59a42c19267088959a61c6966d27ad11168be8445047e100c4b78e0728e91036a3a8d230b32103274cc38d1d32175c08b83b51a7615fc2ac90f307ea0c941a2874f287e59ac4b792670a9251d46918e9b9f7a36fa195c32b1d353a661da83f5070e59a4a0e823b071a170c549954921c23a644c1867b0cb13a6671281371d3159a608b83b51a7615641928345071a0e1c3a7943f26ce0fd42ac966b12de59a42a494752cde381c8a98584acdf160cb36d6671d9959ae16995aeacd30fd48709267146e1df4ac7896f1e022d24b33c5cd0b922992b32d56d201a0f6a90ad21507e9598e27189ac828f3dfc0a38eaaacc33b349eb53c99d9a4a9c2a493c89d9b3b3423f84831f89) (ReplayFast.packedGroup 6 0x594957918a82cb23740b293ff0b6a40644bd880883fb091c1c683b503fa0b2436f916b0bad0b260fe874f04760cac1f78345071a0b24191832d00a61f2c11094611ece07dc51b94b5193d0b260fe824706560d141c683b521e6175cb10833483fb1d3c11d82470656136c23c83e307de0e341c383b5100609e436f82ef05924c9c8b5929f0b8607f47e28eab1f1e33ec7938fc1257206d401c82bf1de5200e195824710060cb40298caf28c1200e11d824706560ed44018335000a22ac18294e29157091c19583b5066a1d3c11d84db0e8646c226dc4db1909200e7ba965288f3138c700432ba176091c11d83ef071a0ed43a7832b05e21b7c535916b0bae170c7cf8eab019600fc4b083ef1d560f8c7c781b505de0bc413c84bd0aa2200c67084fb19f64c6c7e5432b848e0e341958479065a357223cc32b048e0e346ae823b065622ac1238345071a0e1c1da832514464334278874f0b32163c2cd8593134e36fc461847928f122ae195824704760e341da88ab11ff4fe488748ab92b2175a195c32b065a491c11d8387213e0fbc1c688ab11d2170cb2548ab84760cac19683ef071a491c365c5c329d10cae123823b071a0ed43a7832b248e0cd4002941d0e864f5ca71840d0d9646c2401c4e909ce46e2365c4d50d0b134c8dc432b871a258411d82f90a260ed43a7832b07bb46b4887432b84760c9412383b50efa134c302880319c247e48e442f9871a0be2123c24707ba0cac11d838d0e9e1a1432992b723711a161ee8247090a0cac1a2838d076a0d542eb44858b0255221eed0bb0657091c11d832b088215f492083dd0536518a1eec247065611042be92410da60e34123832b0882160411d83ef07ba166c2428a6b193d121611d8247065611042c083b5066a1cfc1ee859b22fa1d0c1c383ef1a6a15f41c6874f0e2a19f424243dd848e0cac2208581000a45f411d94e3070e0e341da83350e861cfc2be83ef1a6a41f472b8a370d0a4fe464f916102624c4c05c91450d950cae123823b07de0e341ee88ab065a0cac99393d71a46166c64f432b84760e1c455906f065a091c1ee83ef071a54ec47f8d230b32166c49b8a6b065524de51a8e8b0d9a1c6a455c3dd071a08ec1f788ab264e4f5c69182470b360d141da832b064a175c691874f1b7e34ec11a8fbc9157091c1c685d707ba0e3411d824711564fc46918a6b0b360fbc1da8d3b06560d143a78325022e3a6a461c2c7261922ae1ee88ff1a46091c11d82f5012a16642c7838705da1d3c98688ab134e0e341da85d711860cd40028743060a538c7e148c3876a1d3c2bf926691570d141c683b50bae11e669d8f1f022e01521eec23b08f20e3411d83dd065a0e1c83783ef068a0ed43a787cb23c646b438b88ab297a19fc0988485946e327a1eec23b07ba11e6178854887bb08ec0708247068a0e341da874f23c64ccc8d687171156175c53a857f07ba0cd2123c23b07c60fbc1a2838d070e1d3c12388c308f21214191832d213e41bc10d8213042e194c32888cb237214c4703893713d24abc1189363015a291c2f58c74926f381c11d838720de427c196832307c60fbc1a2838d05ea1c6c49b89e9a4ca27a4474858d0b6927a6b2585c313d21564a6d868f193a14cc0a28d0302920afc00085a91a92351c061850b285124de95793630f3623a40e885b48a63100c8b184670e364fe2242d367048d11e6461824704760d141c383b50e9e42c4593877d05660c8c10d821311963fb411d83b5070e1df4159821723c61c5c837832d01c20fbc1c694ad0b6a23a423c964b13d22b845484479ac96122423c8d9902823a82159c6571a3614c2123c23b071a091c19682b30882518c029855905e2152449b93d685670e344b08247047603841969247070e427c1f7838d0b864614a5684850b69091e11d83ef068a0e341c383b50e9e2ca419a80050e8a1cfc3a183052b724f5c69a8b33088227d49219259009a1df48af8ff1048e2d24178933c848f599c12382b296674f5c20680e123092ca611d8345071a0ed43a788c3088245f42c1947708065934593d1ad0a91230e1c688c312c310349eb48c384760e3407085c9a30a0be671793d6856717242e689fc84770be4159832d06460d141c68387076a1d3c59388c30436084c10b924f21f6232c89d963b202a170c2eb823b08ce2584b188e0716963d5c793824928e92586931866f09c240440e38fff2bf5230e1c682f9076a324c1c688c3164e0be4159832d06461d3c65793d7202a58c42068e0700a6464c201901291872c9c1f282f905660d141c68387076a1b5c391924112b258ec80a854509a6175c2e1896120223ff46538fff11864bec51b48c39eae3e3c7938fc11f92391c73980cd0a0e230a593c2f905660cb41918345071a0ed43a78b290436084c10b86db249e586c87d88cb0bae170c2b28b332c322d2c23d8b271a0e57f4aa084669a0f3a7c0a08d94964f2d2c2438b2709c242ea599cb3307e92ca61da8b2907e9327e8d081412b452ca617c838d076a2ca4649cf750bad2ca615982f9065a0c8c1a2838d195e170c59485650f961b7c5998b4994d65862599c7230e3a151429e82d722922ccc05f4b29871a0be4159832d195e170c7c44b279b4205047534b1d9c0e45fc206c40d09123b324bcc6310d9e25e22f2c5e51c3d2b860a285330d1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc40fe86d7090a288c18284a909b7472487d953a8953269c29884f0860b10f4242830502ca136a21ed39311c60bb4242830502ca0ed43b08465206a48a42548331087a1d141f985d7256a16c2254d39302ca0ed417888e30ec20c142948327095114a63b082f105da1d3c80689570e8a569c7a344ef8a2658da26dc3b512ae1d1439f8802895322ac7484485860a07f40b283b509521b5c69c848507f20fc426d851f09dd136e36b90bd1fd61c7a242c30502ca0ed42778165060a12a447185290c721cec19382f5076a175c2428fef07e6565481a851b09b518e60b28305095207f436b88e305e214a402783b511561f2c31c8ce1268d22ae193874f1fca383c3a380ed1117175c33d4639a8c24332294d4cd12ad12a61828165076a12a4277d4cd066112a618288e3095207f40b284ef2c3603b42eb85c30b92381cb18836289df0ed40b283050a520c9c53584ee8a53238c25481650e9e255c3a2873f2ac2095453b44ef8bae170c7fd899489530c140b283b509de0cc4197804f13da12a2277c76128f912a63b088b10bae31aa182c1fd02ca0ed430288f5060a238c25489a70c7213bc19885870a5113be1da84a9134e181447a8117021e586c2778467262e083c49d44ef8c0a10a4a9d846109de47cc04385508c73181447183b512ae161c95284612c6e13be36884ee8953118c31c92a5227d0c160fe8165076a238c9e381fd11c6043cb0d816503fa181447a888b060a4dc4254810f076a22acb18926d0262230cacf8362918758c465048ab9c0e567c69144a994d651d49538a1f169a2b7c57643058ab205941da900d066e255c69d895127ae045c39f8743060a56e401a959f1a46105425496369117181447a8559076a1d3c3b0888b201222ac72b8331227e045c31c82210dbe4ba2455d24f064e5572445ce5712ad2026180874f2ab63fecb1941fd82ca24c40fe48038bae467c00f94e508ce111622285b083fb07f49c945c99696167e50f8f7e88f3175c2e1888a85f3118c72b41fd83fa059449841fd82ca0ed43a782f905e207f4ab6800d0f2e0c043b284790bae3fec748867b2ab51496180874f0bae3c8a23cc76506021d3c2ac8cf7201218c411041fd85f20bd40b283b503fa02ec23c89348a3f451c2eb85b488f307f405d847905f20bd417888e302ca0ed4938851f0a320c0c4bc8e908a3f059417c81fd017649c423c83b50a3e0c0c2eb8ffb090a339426d451f82ca0be40fe80bb24e20c0c23c83b50a3612162eb8ffb0b6907f623c82f911c60bd41768165076a02fc91481fd066210f41f985d7256a560221ec1d70bae56020fec2f902ca0ed417882ed05ea238c05f922908f212140fe83f30bae27b40e292b52b024d8c74894e31fca24ac2a98e4a83fb121417c82ed05ea0bc447180bf08f210f41da874f234a075c0e7851f2bfe182c49593d7088207f228fcf030816154c80995a0890b0be4471847902ca0ed424282ed05ea02fc91483f30bae4ad42da448585da238c17a80bf0bae565223cc43d05f20bc447182ed02ca0ed43a7855925fa11e405d901507e649c4b32830324e6013c08790872c4a383c39d84850a32147c23090bf2c7221548154485890a136c29285b50afe1c5226dc5232561121628d85b5090a15fc4958a371b722d1223cc2f902ca156417a88e305da0ed405f8479066e49cc19892af0e7e136c2a983b502ca0cdc93983310e864abc7e14587ac7e27d22a9cf47134d136e91495bd256a16da23cc2f902ca0ed417882ed05ea238c05f9229087a1d3c08b810f08f20fcc0e292b526c64d5c26d85530b6a121486644db9fe2499c2bf85b488f3043c08b82f9076a0bc417682f511c602fc3a791a509b611e42a9ce6316da119c01994e288f30ed43a7847889b7073c0eb93571fe211e6933857f2b2910f617c82f5297a079c17c82f50e9e0ed459394bd02ca0fcc9389273297a421c7469185295a16d2195c79315e10b7e69687ab102a0b9416f8efa8647451caa1813085f305941da83f9202a440c8a042b3ac8a111a11dc23b03fb175c206416583fa1b440b289ad03fb059415982f906460e342eb81fc8647161c3298b4283fb0e341a28165056607f400b82f906560fbc1c3874f1d2a40b4940843d0646086c32986512862232c10b93f918e910f61da8005066a1cfcadc89f5009a54f498e921320c60744ac0432b865a4d9a17cd0bb05650b2633d8654856707f41f78165076a1d3c159965d088246e408a8dec85670e340b2823b0bae170c445816504760e342eb81fd05ea4f5c20691851c5d07f615981fd02ca0d141c683870e9e0b24191832d0436084c329865108564dc400b82f91686175a17cc5491d2a591c2e1844316960fec2018da51f8a3d5c7d98f270076092447042c9a6ce07f2159d0bb03f9091e557906483fb0e349c9816503fa59749e541fd82ca0e340fe85d7047715649b441fd82ca0e3474a81fd0b8659820fec165071a07f489785c883fb15240b28e95071a170ca5e83870e9e0f940fe82f9230a036c11d83230b3d08ee0b283b504760cd4002931d2516069211dc1651d2a0e342e18387210e398c51b8f0083fb15241c3851105f2102c2338f470d824bea0b2c23b07c60d141c68387076a1d3c123832b08f2136c0fe85532c3643ec36d954b087a585418385d711960acc19682170a62) (ReplayFast.packedGroup 6 0x24b692a876b1fb224b2169d3670f161e4c5b0956b016a232c3c585cf2aca0ed43c993a7272e2a845cb82d300ee08241158eb9196624940a48e748d5b544c35686a30d52434c30e8ba694fb4bec5354a77870a0df45134a75a5ca2a52524c78f14bd24b65bc8b77125a2952523c6f71e8e398cacc8ff10cfd287e351869b14f115e69338579272924b69728a9a8a531b4c294453b8a76126a34fc74f22f518a64e18a4900ee28222afc60122710ef625680be82df18a40b741a794a62dd434f8b7a81270ef408a86070abe27a40d580930152418c0d340938126290449649f5809649d24f6c5c5162d253e52685c5129d24b6025892c93d31f2cafc455f816a173c2af49e58d1a50ea4e9c49f23150bae36c80ab05d60b3cac482a909ce1c7a462c8c524d2172492c49d184ee4ab4a0e498b92d61daa10bc2f10db202d41dd82171bd6262c94f865c935b08fc9b895c4932f1e4c5ae4995846a0eec197820f2c7125e697593da92d71e4ca354961842624da48ec6cf26290b4e9bb824105a624724a7ca5f14862934a2a9254927703842a54937a456577a49ac7cb26612476b1d83f491ff456c5af48f596de107c5af48cbabb2589c3c08d3a918719bc39048b189b62aca277c26f09dd14ce23d85328d97175c36548ab8d8a1b1c31e84ba911700d445880ed0b611276af880490f8107ae24e845b0a9d00f601e81ea90130aec15c8f169007496c6a747db8f361b1231cc63923391ac601a84b916d919a631686688c731d04a9b461d8dee18dca0845fb87524f7c42a45c9884a51da254c9a722c61b0a093c3bb024d12164d384a9006612122cfc16701fd0c1e31f8fbd060e01c4b21456782c6180c2b384b90bf5161e8e2886e8a6318f43ed83048a5b02ac0568704860f3ef435e86b101620c1a242c63d09091496139830489df57bc15244db89b613bc5ba451f93ca2c5403b8a8c89df106420e8b6289b7106c20e8b56896b3f34b2f414b896a052c70244b59c3204f47ae44a988ce3a2c4d380bd1fc11216366909b0d8511e601885ff0972274a19bc743060a4fca193d59b09290c8e39f874503ae51a2183c63d2c86402c3824305896246c217cd3ab05671e2c3fb424d8f1e2e5211dc4b70c3907f60ad811082cb31fc25a90a0828f35845a2411187a24d8a07ed07507e902d607e81fd022202d4a208016816b05940fe80fd001a044405a956d0f2e39540a340b5816a3eba0a3c1fd01fa0034085876506021e5cab681650e9e051c3ba912b1c1e08562c8836a828f03f43b281110f2e0c040fe816524f21d3c8c9800d021655b42e185d72256383c1b594c1146e051c7938f7f1f3e066c12688f51305044607e956d0eca07f40b2927906021e5c3a78111042e464c10a80a501661544475823b12d5085607e8797060207f40b2874f2ada044410782150c7a38ea088c1fd01fa0034085956d022257cc842429b8b460daa088c0fd0f2e55b472a80fd0f2e0c043b281fd02ca49e43a79193001a042cab68a7d1c1e44ac9ad83d30e820daca5a85a320aa170c5358f272a3a3dfc7cf824d13061b4400540fd83fa059407e829b132e044214dcfaf05e2365c227819b033e57040f182cf2cad04460b2893103fa044400c802d014a02cc9e1855127ae111c11d411182ca07f407e821502220acc14d4215ab66083c10a95ac85670ed40b281fd03c60c8c9eb80fd006600c400f82b31a6e253c72e89d08567158c535874f0a9211e408a83310e7e0be4ab085a50a590a6e0b2934a822303f40fe81650e9e3f7423c94a50536572a07ec1fd02ca03f40888931002d04460b2893111c607f40b280fd27ea00c41da8fe52c3600c4569801f03fa059499a85c30bae044458e85c8822300c43b0953481fb238c0fe8165076a03f408883f107f2079415990a703661c746b48720856749cc0cd93ca822307f41da8165060a0cc4088811501fa24c42eb93d705660fe49b08ff90a26147a159c2b308190c16183873f0e8a238c0fe8165076a0c1449891b327ae161c277823a860b07f4827939281fb07f40b283b501fa0c1419b82f5064e0cc408894611262175c9eb874f047638bc8c2860923590c9e0b281fd11c60cdc07e83272a764fcc025848501761d0c39f87450f960c14098952b1262175ca9991b2890b40d404c95f6866f03f418281fd02ca0ed419b83310222518447f893114d6170c2eb823b0b3d0cde07e873f064e23fc1da91e903fa05943b8823b27ad0c160fe816523d503f647181fd02ca0ed4a52833723a256cc08587450e7e0c1417682f5090a118423180fd2bee46f40eb95810ee2175a242c77123650c160b281fd23a21cfc1da83370216238ca5287710e7e1d149eb85c30bae46cc73385871d9907f60b2893102ca121434a83052ada121410b820f03fa1d941808797001a05941da874f0952464c26d88b10a4a3fec1b444db80da136a292c76510121492294cd05152512a618281fd06021e5c006860519ee043c2544485860a1e5c006956d03fa05941da876506021d3c29484851ff6222caad45298e9e156408790091c1e247411044db80e60294059855109e112a636892e91f7912161808e90860b07f49c986d7060a238c1da81650fde23d221ed56522dd0c169c9848503fa05941da82f111c610f44d38305066e0cc484f858709b613c2182c43d2726)) (q (ReplayFast.packedGroup 6 0x7460a7825f03a202d43b396072725097e0e880b50f16053c3b38793272655ac1ab8aa114ce2e5c3688541041218b4972822b0f32223c12f889b05b24ef454e41d183a216f40a783b71ee907462de81d121ed13d608485c515d907460e8876716fa171459441d18f16053c1db890b03a213d43b3879322b22a545c485c70aae0d5c533873114a113d64ee95b7162e2be20e8c6df0c0212cc9c687370e6a17d490587dd03a21bec3cd866f09e916f656685bd21ee053c9f3878b029e253c3c986370dee3d1c58f95630fba098442745bd959a43dc3c5814f2ad6371c3aa8c5f116a1dac3b3894f06ae171a195c4b30496471c3a0898e85c709c490d921f24fe46920a7c641029d0ace47189d10169053e0a782b283071e3c531414f829e1a8cab2414f92d61d9c9c9832b0bde09e438383b50ece1d3c169820524ce4b343c587510b7a17fc3c9956b272e2e24533899f172e08ac316926f0f32223c44b889504be226c3f088b9019a2a74335898b0a1a0adc0a2814905c6053c0c145ef865602d416993b90f961e2c2de96270ece1d449b882050f2655ac9cb8a6715422e5c03b926f0456225465f88b9065a262c0a280008b7b1d9c2f74377a4e6574418185fa865716f45b486450b7a0b4c102832b05f60ddc49e89970dee555410f432b8b7a0caa322c5bd0f262b122dec5bd05a6057e0af821e8b7b2acc3c5912505a61d9c87b9393043e08143c9956b0b7a0bec452893d148e2e5a2dec7672ad6456420f85bd0c8915c620f85708feb18dca164645ab1a243c32242d381060dc416987f515990b4e04182d32ada50ba55dc6cd01720b3c3ed4a958ece1e4c9cb9159152a2c5a3fad0e50fea4122169c08315661d9c1694a9d8d1a35f20b2c02d02c91ca61b9872888b30c0422c4a7d860248f253ac0312aa5149631e852492031e0459843058c7a0c122bbd02f0edd0436086857682b302bc0ac479f85862402237c46f0f3d034e0698ff4943f0bc48944a1d9b524df2079c04901e5275e2fc8d1c931f48d4597898e8a2b05dc28a494d8616464202bc58b00aa015a46bc78b05e51fdeab4836e8f830ee40f28ad28d530e3c9f145c18b822c5a153c2fb05fa2872041d367054e020c0afc78b0d51020e3c5855d054e1b4c5ba815f0106572c2b6c7f72ac615b43e0415f8ece4e4c3c58b750aba0a9c17890e517a609840af88a50f82558c427c767041641343c9912502a22e223e0c793163d057e3fb815f2ac615b63b3820b1462107c8ac415f862a28bc55d8b1b0416107c7b140838da62f4c3e0808300da02242b691a5243e1d0c7de815f2471201613895f10d5a127400d801f24a620143a1816f24712016125921f09751fd66cb844f202a035c757455d854e4d9c3c5855d0d53544c96686a88abb1d9c9c990f7016a1574aee956d0f160a9c9b382f121ca566454e87f50b8a275c4b78a4a8feb1e4c5b8455d8ece4e4c153880521ee213cab680b50fea2dd4485904921ca0bc436c878b076e235c135826f0aba1c7437086f7129a16242dc898b2a5a22e444e956b1afa55924a6c813012245a4910484f909e0012402cb750ece0acc2f7d1590bde4492354ca1f0d511fd646587508adb09c48e39603294214746e442a78f161fdc3c58b75054e55b42b6874d0ece4e4c3fa83b90c0e499a3fac94d16ea0a9c117878b20f6371c3c989ff00ee29d444c880b1042201486487f494eb1e4c4ff8767272641ec9378b970d9a1bdc9e68ae0929b0a9cab690f68adb1fdc2b6822f1b8e4edc20f81071f0d15b61178a1b15ae2a0c565841f129a225c43885c5083e15b492a42a7a6ce1d9c1538a75004218dc53e8add13a252ec1538a7500421d9c9b3863714fa2b744e8878b0d532e9c3548a6e93a30ed43a786371cc63d1c36694e1148e178c93395c325d62ccc4e885eb02212b763c58add0d46558a56ed45d15c629bc58182070d524f645d3881d0dee3d1c366880704c20a0c38e4a75854e29d456e88cb01692b76ab29367054e29d454e878b1b8e1e4c3b38add16c22c049ec9393103a201c7a386cd04c22d0c402807713fd29d63b3878b16ea45642e287f713af1e4c92a8755160116f63958ade854f16f49b387670f16275c05a88e3054e0b4a4ebca9d129f1d9c3c9956b1a962e5c83d8de4925b275c03b8aca8b7b4d9ca8a875126ce1e2c496894f14de295452585bd24a924b63b3946d0f164d9c3a88767274e1dac45a8891125a29d45b24c85877251ca63fcb1715c52e561d69035234a0fc22fcc06f00e617e25bcd0b72666450230cc7910c312dd69b38a9c96df04b41b44b638192433a5aed5f318c249145a542598c621b3c36482592ab12d5e3a09194969b1e041fa4b4b887e10b4b1641ab8c0e006c08981aa969310ac01a874508c616da5a2c559248653149f591b502310d461a8922096670ee49964b298ece1e4491b8b7d0c322bb2593c437084e42b258ec3bf2aa12c5e0848aec962b105ca064aed9d6a4dcc3b548d7876e0bc4356904921ca09ac90490030152235a570c78b15422d845338077040e32da56fc10928a25632569c38f07f12ace1c295ce952b2b741bb8b0095230e0ca4547f1876209c43f846adabe201343e042d38f1629dc9b3878b0f260b4c5b0878b2aca1ab49d3878b15221d548ac85c524a92a464ee8af90bdf17bc2e2872524a9) (q (ReplayFast.packedGroup 6 0x467445c935f077e0224a68408b845a056436b854101164d6c0d2c63118ed05660f9822d02b24d6c027804b14aa09cc366807112d6069493b815b17664bac37c871a92d7078c0f2896a924f14fc14f4159845a07cc03890bb00a6109c49395bf0a8e14fc52a8273164e4bac75781590439249e11690bb03e601c453c8b27255e249c3904a79845a1b5403881f32176109c02992770e361be439189f5198e06949b7821c94c73a2c8e4871a845b298c1168609002e4f2c10f4a63845a295488696412176298a116c74914c61b5452a9453045a42ec3dd8443016a41a2531c0b5043d29560f98277255e1bec528c6cd0e391f4636c82f1076e0aa487293db0d8e135cabb43dd876e0f7415644fd88be1d8463544bf898a3fdc3e840c7818e4802235c4fd097e423a210c46b08412926269948e948f340ca7442ab84d60aaa151d59926ee0a8a4cdc0ab235516267e88588915f350c09a8dbc8ebf4fac08c93e5294d1c2e28b87048c3322bc69445ef8c3227da294cf090a163c42193c32711d617bc4cd4327864e1d7c1b885290c5e318c3854529864e1d943af956d0f2e02d422f85290d3e565c89945298ebe0c9c18087972ada1d3c1078528864f0dc43af83272ada15e63cb821313da318a29dc579085d0c9e3b2875f06021d3c1b8956d0f2e02d41da800d2a3e1f04351836b06ce0f4c19393950b46164429d844909310c9e3b2874f0ab240241934a3f8e762d5a4e8c437084e274469045638ac6543c84685b6946b365c9c943a3a5c2539c1d14385870a0e0a45fc8bf07e527b63a587410c66275e3b293e516de00d24e8c12d0d46396411e465d887e19724e4c8eb2725265e3a092bb1fa10e0e1c19470922b2454ac443858f1e1e4c1c2498f8c024872351c7650d45023e047801b009648c24c5c6d50e96472a4bcc74b2c16156486d85cf241e40247a5496ba5d60a7a4a7d4710f1e0e1653d837f15d10e0e1c18384924f1af435f949a921f07c46d648f18cde516a350ca4914dd15e634a9596885f1d9400683010e9e0d9c2bc842f1b2e1b640cd83e0885f1f043b2842f2ada1e5c110935b03ee1b3435082f50fb515e6180876506d604b41da800d0f2e1d3c2bc8ffa853f1b3414f48ed94f61a345d7484fa07206223afc84f0ebd22fe88383f08ebf1d7c6a548b98ec63d1c2aa8a34909f1d7c2ae837f22dd1d563c78a5483071d540c1475f8ebe4eea3e5c00124b60a046b646a18c8a0ee41fc83f103ca0f4c35047c187aa04bc1b247998f1e286a3b4c591231d1d563ca878d14cd1cc60a890948d53352c08391588d470c34a9846a18d9a02fc3cd930f1fc11a6e31b933d1fe232a2335d267272519161dc83d52061190e5b5841f16fd12d625a8b9916ce2d42126c24d175d0ef636b87db0f3609cc1de86c286670c048e98332870b0e1450945fb8d9a1f6a2f7c38511d91716038806d0551060e0c18a788357158c01a4089811206aa193c5cf118a1564180832f009e1d3cb1c85c91392115c19392c88adb1e6c4bc455d8f165422016c019005a111ca9c44a58e8a38ea217c3cd124d108e5aa940287a318dc97d429f8f361c6a045c60901164b3a0e8c22503e6455a08ad0090069024e4b5808d029e190404981152796180c3048a472a290456a5d8093959a023405a874f029e0ee40e885b90846181c08a910d2bba55fc1e88cd9053e024a211c1d10f16057a1e8c6d7085e3a5a0e8cacd011a0c540a794830aba08149e58603148e1e2c3a8898b116a2244937952c82c3180c0b089d6839f12c4211863d2849057e2e28ace811b02343b4808d0c82073c0af8082839f023435186a10d36073c0e88b04839f053c304808d0d461a241dc87670c82073c4ac9267043e0e3c5f9864318460f4461485c306ae12921e8c5d7091a124461294d7184d073ea5d808d9566053c2b686090772073c04683d107ce34dc9ae8fdd242e07cc45f91fc87a3073c3b3838f089e4e4a167c5cb1f2902360a7856d039e1d9c9c9808d0c12444c1789221242e34da0e7c767272615b4368814f0ece3f7c8ce81cf059e078c0f2838f0f364efc5ca42cf8da23f7c8ce83b9059e0f442f780ad0d5117be1e8919d0da246943cd93be859f18241dc92670e72321481982f502b617ea0e7c14f0ada1b447ef919d0ece519c0e782cf190a0bb42f784a124061b0a2f7c14f0ada1d9c3688fdf039e0b3c33541cf829e15b43688fdf233a519c320821f0c120ee493381cf0bde2aec1ed81e321ae0fe46158be717e6191453f8627184d19ae1dc91808c8b1b4438b84d70d8517ee3688fdf233a1e6c9df8bb2839f053c2b686d11fbe4674a3386090bde2aec1ed81e3039e444a2f7c56d029e1b447ef919d28ce1d9c64285ef03c61e6c9df90348bdf053c1dc876723010b3e0eb83db059e0b5c946456d8ada2b322e5c033271d16f62e589ec8adb053c3b386410ada1d3430380830b7a23c41789227190a1f048539555036653ca2b6c641029e0ee42f78cbd0db20bc43b38083190a17eca5486450df21e2c8d2856d278919169ba83b9197a1b6417893db240a14fc1118cd1234a02240278eaf242917ee36c946704e252422f7c6410b7b087c041414f8f1629dc0a74377875e0dda12fccc30cce33ba0e8c2f11946434a0a7c1d10d461a8434d814f0c821e2c12f8a3f06ae544a12fc7931735) (ReplayFast.packedGroup 6 0x1444041828f099a07643c181930a3e0f243548d5e8a3f1aa46aa43c987220b0c28f88a7106a0f141e481b51cf9147e16186f10dde1e2432f8ee70746199c75d41d997c62fec5fa8c0303b22ffa266c3ef031e2fcc8cd44b19766079405f43c193920c24b0493a5079a0f040ad84b10df21e6c81a912e89630eb450b82750612272473183a3079a0f043668b43274a579419d8341043e23ac1c8832706721b0c39a8fdf0f06020c0ca8193206e063c14784fb099a3afc7768edd197239fc15f84b0899b13ec3548d551ab2000469982c3096301ac0da80c523ed0f061d68a1704ea0c244e48e630746579419d8341043e1b349d283cd11d60e44193833907821cd439d86bd0f060dbc9bc85d92b864e342f3811d01060a3c4fb8d551abe356c87a88850c350f061d68a1704ea0c244e48e630746579419d8341043e1b341399609274a0f3447583270d861be41e081692b8640d405f83f501be484408e8f9701060a3c4fb8d4d1aa209248b743c193920eb450b82750612398c1d193a5079a4de475b434193920cecaf2834120cd0ef604589688683272450b86bf2bca0cec9a083ad12564e942f58341015a411c25d434193920eb449593a50bd6579419d9341061258241e68341017612ec0d284d90d0624241d6895909a6136447585d71a5e4f5a1a0c631077a04f219dca1704ea0c24b0493a5016a00341c387972ba203bc49b430f843e3004147c28f14e10b8eaab821c851f0a3c534948715010ae692e84c718fe2dda14fc2fd05fe2832147ca6d14d22a9a138cf97203109760eb928e83631d2ca1140278dba18c4013827118c21fc412186ac82cf040c0ee953e82bb1b341d6827105e243948aa8cd126ea172c02581f7061e40ac5b6921f05c64c9209ec0730daa05749c3813d097602b405d829e827b057493181b1027a17ac0ae86d50e96059c3ce8b332482466c8dc91cb18de47d46804167827a17ac36a874b233606c49f0813d0bd6057403986d50e9609748ee851d0d76269405a8b332372472c81a91f502ce0464680425d827a17ac49541d98f12189c5ce41b18daa05744b486bb0e35052e39d87430fee549209ec6d50c62195c318813d0f020a3c935413d8daa4e1c0ae80731d0a014c39e851d051e570ca708d67206a1fd419d815d0daa4e1c02993d113ea06bc23492dd255e326c03988a1036204f41a0814a83630fbc1c781d902563f8a0a5cf5f1e563c146698f5b057200e42808cda827b4b7495789f506e248a41f9814b07824a4412e813d035e4b0c70d8c891bbe37bc70a80c90a020ae40d843c1827a38721a0cf05049e3d8219dc0730daa4e1c3a5815d1d0a105c029873d051e4cb4ae1851d0e2a17a4a708d671bd640d41e08fe32bc21e7496e82cb27a227d424f83410a3e161c501838d225a0cc4080833b096218a42cf84cd0ae5167e3c78af486770f0c19d87db0b3e01dc3c78b0e8b3f1e3c5444587a5ba105c09581d90b3e076c1f781010b0e1e1c4a04587a2b215cc43987e30f16276c54393d315e5147e2dc88bd06f657a457b85bf15fd0dee1e185bd16310d063ce92dd2b8627d410282d9114204ac0ec859f07de040419e833b122a147c1bd8341098f057c928437b86f6282a1a0c57310e61f8c263834113de2d841c993ec86f72ac41bd8aaa8683161c2b9433daad62c2219dc33b067a0d0465f44c78ae621bc42b84c700ee27fc4ee862512810f063ce93d111420f0248ac9f9153601dc5ac46298f1e276403b8a8489631e3c57843c198de4abc4fa8205071e48a425889150f1627dc0fc80010b7218a41bf91ef1a4e0f046b749158f162ae41e18ab489630bcc48a84b11506551c54d491585e6000449684b11522057c8f791588963494425847dda58204c23edc78f13bd1cf636a815d0e350a3e30f851b00e640d20aed0bb0fba1244245851126260a3c0ae93c0852f07d463d415d8fba151c36a8631134a42ec248848b26ce1444989828f00e61cf414b802f03e6084caac87db0df61c5c0ae8d7b122a07140e68a46922b1cf403985f70f0216d489683f4852f122c39e854709221444989807328620a5c2fb92890bc616d48968b4d0e2e53b214bc167052d1fd63a592c08fbb4d9c28890bb262618c43ee874b00a601cc20292c08fbb1b5485d85110e9618c49b393132616156c14793570a661cfca5e875d002e1f7401781f324ca05b23eec74b0daa18c485d93670a224c4c985855b051e4d5c299875d220650c407780f51a021a6e05a838e8a671d1c80480fb28610a3e85d8511262618c414791030526005c85886d5261617c434d85970b2616049cb93d70a66327a34dd0bb0daa18c4147930b26ce1444989925902020a4c10284170a4e127c05a8d791a960dc418f881d10ae131c17c428f851e18c403982978bc64baa147c51121764c4c2f89367052e18c405c81cb03aa52f4248828f134a1b5491080a7248231bc52344b195d22c946348b7e851f42ec9b380530c621b543a58717235a1b141479029270a4d8c10e4349a4420edc48a42d585aa56bca6483491cad118e8918f94882b0ccca8c44119aaa04cc6e5422d8852118c20a4089a21a024c3b186f71cc61b343a68089045a104425c8e330d3508b60448763064e18dc8ce8e630c0e1d342ac903d0e8e1fd418681130b1650c404140899cc612c431b86f70fba)))) (q (q (ReplayFast.packedGroup 6 0x12f429784c5018e3c1c78a9313056e058482b958a82c33c342628f071dfa0a0413e80771d663be402981f302c2169439089c083d3021478580a9015602b40688f0d0c4e3a0c9088cbf00ca037477e85010e7a07a413e8ef90d7e3c5415b870d1a4a3b1c309917110c907a605480ab015a034478686271d06484465f80dd1dfa1cf445480d50f6502160688f0d0c4e3a0c06e8efd015202ac0569211197e140439e8401010a4a4c3d990b52abd02160688f0d09821cf406084a310a620f485c885d1a5a0b7429b405d81a23c3478885010e7a095c784805d197e021474180dd1dfa00e40098f0b09820e7c5b182db2121004e06e8efd0026034478685010e7a0304063853510be1ec4454827d0401031e06e8efd00ca034478685010e7a030405680a9014a301c25e84c50d7e1aec7838ef9080a4c4c15880c70ffa427440090b921124c0c01e81bd1bba014c73280f50fb9031e13e82b104ca49f40f48eb32862035406381bd0382399407a8ddc81ab42e41e54085836e034478685010e7a0304056805f10c2220429a8539097a13042628f0b1e0e4c4c2ec8a5880bf076c39e80d11e1a02a40528c07216a052463381410c523c3c6b180ed0eca164485993651e0e0fec02885811f2a1052009c0d11e1a140439e80c100263c2c20084c11b09004e78a805f1dfa0374741873d01a23c3404283611356218442e80d510fa1bb4009436180be3bf406e8e83036e034478685010e7a030405686e70dd212fc78380d510c2220429a8617097a176498940d58e7a42d422940859d063c5403280d11e1a1cf406987091e25017e03280d11e1a140439e80c1015a02a460382d9056e0354430885f10ba42e43d8888d03be2a3c01e81c11e0a39941cf8ddd00723c2c07a86b1097a13140988f0706c23c0c804943080bb095c7848f110e7a034478680d901ae3bf4741805f1e1601ac02e8f15056e1c34069405d9e16035c74180d91dfa03447868f110a021cf4060846b1e0e1d6425e808509d614d402e885f056a0ac44288f051df254bc8f28e6488d711ac42f885122091d66785806b01ae3a0c06c8efd01a23c3439e87591df20ac406987858e223c4a3acc04d1e16036477e873d01a23c340528759007a0a440f98d0f26b6022c78985a520ce1c4451d84272b5900f6656803d1d651d660688f0d0a021cf406087a30f5a210c43388110a72197c383852c8eaf1afc78a405f81b23bf40688f0d0a021cf43ac80d71d06034478685010e7a218442e90b50eae4db402f475781b21d5a12bcf1104ae1e123abc7d91df9095e12b8f0b0eae1f6615b82b104023c523e5c1491e1d095e0688f0d0a021f2c43090b904ae1d5e77e80dd0ead095e39e82b505623c1412b8cbf0797415c69642579df203447868c0701ae3a0c78982570282319c7598d6305220f2a3e5c73d01a23c340608535098232fc06c87591df91e163568cbf01ae1d5e741814918ce1bce2cd8f0e8d5b03447868f110a021cf406080650d5a37740e086f28d5b03447868f110a021cf406080ad015602943ab8e83222a3bf401c86ad00c61eb43b4c8670eb35754789439f80723bf403280d11e1a140439e80c1015613045b18535212209e413e885d195a3be454781df255a39941cf8f048eaf3c440db806501a23c34280873d01821bce446944d10ba176429a84bd09821bca39ec0d11e1a1be62438f128de73fc478542018d7e3be2068c0db197e00e403280df1d06038477e80a9014a301c0a48c67028218a47878d6301da166c2cb8f090a523c440db86f90de61e8c85c884301a2031c8cb844d1e0a3be478383fb0ed2080402880348df3037c74181491e1e319c05481411ac6166c2ce80ed0c52301c2348cab00a21604857811b2cc65462379c0c120ae018a378c59718cd1b0685c91fb1e251ac603e807b04fa05dc95e8ef88d5b415c77e46299d06319c0a090871ac5189697992b28bd719bc7cb4381864e02341c045e99376040c50845e7a7ca1f622f0cc7904b242ea2dec2f1076e1e74aaa8517234a036c379459f82d61ac210bc0b50f0a085a2c3d2eb0f39147e081890703ba213a266c64b10e258a2208c26113a617821e6c32714360dd451343c98eb21d5c584432992de0cb419443c58be2560a1e0c3ff09862394a2b807a87471d043a180fe87231604a8c433b8f96200a17ac01d23750ae66e182758282347a0ecc5d70b8636020add0bb26b504ce9d28a1704e609d418496092bca0f341d688eb064e272438386cd06760d0410f83c10d7e056c0ec898707460bd481a8ca7039a0f14117808312b204cc4d9878b057104ce08e821f02660e4446b8d54826739fc6ec81331abd0f164e481d9142e09cc9d283ad079a1b341e086bf07460c244c3815b0d82579419d8341043e1c1c13a88eb051e0f141c88cf7023a27dc6af43c5864e2fd476887830bd64de41f78e77078a256408e851e878b12ec9f5841087471c7c85183f487230e4419c83a30586143c87a878928410e8e161839106722ffc3c185eb26f2375c0df83c5107220ec1d1850d0a063b9c77884d31fe10e8e16183090dde197c1d18eb683b3056c1e093a50176146428d84b71faa4de4926415b942e0f0435f86c12bca272419d8341043e1b34383827304ea0c24b0493a5079a0eb447583270672056c5a184b109f6446c28c851b095a) (ReplayFast.packedGroup 6 0xd41fd8011089a42d442382b505863bf478a92bf0e2a20ac35f81cf0bae08b43824011802611a423a8cab09ca50aa007cf0900ce3be48c48e872c3a1f0c008800f216a2004131844d04f211d48a88caa80bb012403687430de2319c076862906b20c2418583010bce166c782925f0232047c1fd8f090a5239942c0810d00ce32ac226803da16a58744238ef905861d5a009c0a5015200f439f80131d06017c65f805d02ee05043148d63060201243af405d80be32fc06c8efd00ba3c440098e8301a23c3431385010e7a01f43b487e880fb017478880131d0603440f08f0c80bf017478880131d06034478686270a021cf4060807d0a6a218c3f381e1010a358c0098e8300be02a40bb817b02c101f60688f0d098a01f4783408581a23c3402e8f1100263a0c31385010e7a0304020817f04ae3c1c03e945900f501f602f80d11e1a02b425e84c126263c2a009c05d1e2200f405680a90156484406e8cbf1dfa02746b180130fae01f413c827d018e3be473281bd03fe09dc0be80e922d901f600987b3015202ac0569211197e00e402f80d11e1a03048f3929300fa3c1c78584bd2625004e04e8d63015202ac0569211197e0174788873d216a04d40a28ddd1e1e166c78480852abe004a04ec0dd00be017478888331cca06f42d2803d013a07d405480ab015a484465f80650072037477e80d11e1a017478885010e7a34b466d87a5056a0adc15887b11e0a3c5477c839b04ee1afc13c92931e15027605480ab015a484465f80650072037477e80d11e1a017478885010e7a32b47598d2d19b60a043d282b705621ec478a8ef925261afc785405f80ba00f43a280d11e1a176404e805f1cca17dc3be87810c02028c65f817b02fa3a0c6b180dd1dfa03c40278051195a3acc1568f070502131450240f1807a176404e805f1cca028c65f817d1ac601749ab81770e861cfc603955a8147017401e87450bb2017c9ab85fd1cca02740bb80a501ae3a0c0bc8d6301e2012409084b927e5017e04e8177007a02a407d816d0612017c65f80d70c51017e01e809d02ee0e7478280fb015205b41d091891df2017478881c301a23c3428080c101463bf406e8e830c4e1ab4b0e805f1e11028e01e809d02ee03ec054816d07423be4034839d1e0a462402e8f1103860b6413e80d11e1a01747888501007a1d0c39f87450e7a030460380392c9e470c8768cad1e1613142998f06813b0344786805d1e22140439e80c103d232fc03281e51d06037477e8039013a188c0428f0f1e1207042cd8ddd014656a473280c7040201e478294af0f5d028e01c80650fae426485c87b5014634b416d8078840300f41ce818b026a358a0e0c05d010a3c2478880d11e1a188c78781c10b36377204ec1e51d0603740f48cbf00ba3c44100809d0d5a0e7c784801380263c2a100c0c101a23c3439e805d1e2214040f48cbf03ca3a0c06e8efd0c2a00e4440887f107e42e43d888631a5a01e416e853883cb00f405481db04023c140f28c6684af1314a2c80b68403017478880d11e1a07a465f81e100ba3c440db80d11e1a189c03285010e7a03043f287e910fa219c30b85350f12130478a8f0b0d7e462444641e981a23c3402e8f110a02035c7418627036e07843f2887d0c29079607b92c4818f00f43a1873f0e8a02ac603827904fa079202ec05d1e0e034478681b91e1207a42cb8f0f081e031c65f41e980ba3c1c0688f0d03723c2485988450f6200fc1fe88e1015a02a40558c67242232fc262825683cb2e8477c405d81a23c3402e84ff1e1206e62d385932cb1017602e8f0f0b2e377401e86f1026a358c07880510b02079408d405d80ba00f42dc81492cb205147418359228e358a02ec03d015a02ac0528f05018e32fc02e8e83256a3bf415a81b91e1e07a40dd81bf1cca37740a288e91ac60c248f641e980723bf4032873d0182415c3df41b99e0a029405680ab00ba3a0c95a8efd056a031c65f803900ca00f439e80c10b26165c7848ddd037e1f143df8135109a32b46b1955f03ea03c4a188f0a818f035c741805d83d21f2a01ec0c71e1e00f465f80d702923a0a01ec0c71e1e01740688f0d007a3c1cb2c840f0b4e3c2201ec201014a02b402e80ab03723a0c95a80c71e1e03447868c072cb205146b180ed0b52169c2d091231f2a00f4784420180ba034478684bd098213147858f07080a56940638f0f014a301cb2c81451ac6014410080ed1f79080605480a500a203b43ee41b9818e1f2a0b0c8551cc9031e1008cbf01a23c340638f0909fe017405680ab014a07a474192b51dfa06e40b04257814a02b405592b51dfa034478680c111520b742108861216a42ca01ecefd1d6600f486a89a883730294056805d015608040f48e83256a3bf465f873d01aa12f402e8201197e034478684c11e1613147838405078a39942f680a5015a02ac0638f0903d23a0c95a8efd09fe301c2ca85970e8e377435d81b9203a3c52100c05d01ae1bc20f4c59718c9031e2c9805d81a23c3405680a901563c44280805d0c4e3a0c90880dd197e3bf406381618e7a034478680c11e260f2c38890f0818f01740428f09015202ac05680d11e1a3c443138e83242232fc3118f0f180e13042628f0b1e0e48949484085815202ac05680d11e1a3c443138e83242232fc01c80dd1dfa1cf40428f0b03d2)) (q (ReplayFast.packedGroup 6 0xb144bd84a11e2a3c2c16187eb2535011e0078e83038e011c8438d63013a32fc0078e83038e011c8438d63008223a4732817d008a04c401480110192149c784805f1e1611d48f8405f801e3a0c0e390871ac601044748e6502fa04c40728031003600bc1f38f0503763a1c77c82c5200a01f2023c045001e3a0c1f38cbf007a3c1c022804700be05dc6b180410d46003c74181c719060c2c042809d8b36051478740859e2600840098f0908e647c4785943104aa3b6ca7582cb0a3a44b202fc00f1d06071c8834047807a3c1c02886a3008a32fc0078e831e26008411780470066101c20484050806414c7858f0900ba4084a8c84c108e61dd421184291655011e02883e70bcd011637c804702ee32fc01c8efd008a3acc656913121aa583a022c04702ee32fc01e8f0700723bf40648053008a3c2c039840507961e943d88f9300f23be413c805e808b003c74180851bba071c65f8013098216940224085808e05dc65f803d1e0e00e477e80c9026a358c0288f130b4a0084243960f0f4a1ec4898929b1f2601e47598f0b1df209e4202805f83e656b486e40479dfa1e14023405d81da0e42023cf1300263bf465f80c9001e3a0c78e8047090e0f2c4dc87ab0f5a20544338fef1e22140429b807705cd011e2348efd007a3c1c65f80650a4e003c74180131e3a00e40238fef091a14a40f381af0392336c15a8f04808f149c787849b027206e478840458072583c3d287b1019244f403d403d88fe32fc26284170a4e003c741803d008e0f9c0224047801e3a0c00880c900ca0f9c782805d04f2479c3d987b1217234b40239107035e42248c4828904a9011e174800f1d060fb413c91e70f5e3c140088c0703c6500402f918905860a3478a878309e6480c28e818f1ac63c4478580471cc9017e78280c900ca003c7418013111a077c0df81bb1e223774732851b01ea23a48508c830612546a02ec00f1d060f9c7828011098a0324032801300ba05dc05b87af0f7220f443385370e0e0bdca6782af058a22340ef81bf03763c448828ddd1cca3c2c07a92d511d101760078e8300221314064801300ba218442f886721721ec469680b7001e3a0c1f68c0707ce3c1403291072b9a06bc0e394cf1cca1f14b2c817d23120b0c6b18f150e2a095452a81111489017629b87071b150116782806f00e201ccb028e651df213c41c98944807b3bf465f80d5098a1ecc42988611152447c13e8f151df21afcb248f0a8023140c2808f1524063c42007c1db0292319c787859b001e076c0a48f0f0de23c440a08d6318ce03b40658f0900ba399401e801100be15ac2c093571e0e32ac01f83fd010a04649f58049197e05ec1e08045098a3c2c25e88e71e1902161da922880bf04744808ffa8023074c0578f11036e03b40658c0702ee017c8e885910b3a118c008405f83a605dc0578f11036e03b40658391002332ac78385291e1203b460385910b3a004465f8049272900f602e81db02923c3c37885291e12003c78881b70282358c63380ed0196301c31487650b2252d401e8cbf00da0124915805f010a0e447838cab007e465c42687ad00c60b3c12a408580da3c2460391d1201241448bd8299250e3be477e8f0719560214900405f8282358c0ed8c6702923c3c378800f00ba18a401e8cbf009201b407687650ebe046c2e780b4807b301c07694b50b221d9473285291e123c440db80cb007205ec01e809d1cca474405180211e2500f601c80ed00ce004c1c8805f1e0e465c1e08845216a00f478540a3980e40247ca928708263c1c1e08f0a813b1644076809d014602943cb811a814b3c442c085cf1956279a051cf0901da0e4402f8119023a3c1c027856b0b9e4e2c1fe804513d612f4169409d8bee4d5c3c08ffb023901760ed81491e1e1bc4294800f1e2206dc0a08d6318ce03b4065801300de07344748c83013a32fc032805d02ee07749bc816d257a17641eb8ef9289a185415e883f1e2a218c8a4851d1e1a11d478584c10a690276037925f032204ec1eb91cf012101762c888e9039a3c24076803900ba3c2c04e839100be3c1caaf84c312cd02763b2806f1e12301c04e9009009e4214943917b1e0e32ac13c8eff232d01762c888e90eca073403780ed180e4bfc7ca805d013b4744806816c80bb01940e680ed00260e4402f8f07232e211485a803d8f62211c05b82af214a3c32007c1db02923c3c3788f11036e05046b18c6701da032c0098c070e8a1cfc0078cbf00ca00e402e835906120c2c1808f0507223c1c02f859b1e1214a404e803d1cca01bc0ba91f5039a52cc0bb8165214a01f47ca8f0d1672448201ec0391e2206dc065817b078200f4785409d855e211c042d0b5232d00f6039814d007901f603282770d7e09e478a807905861faa02fc0ed0722166c655405d801e32fc0ed81491e1e1bc478881b70282358c63380ed019618a483688e90b3602bc7328f090a5205ec01e8469195601442c080b5023d00f67328f1100223c1c0288581023e4fcc1fd8405089a3c2c42285db10a2129a008ce651e0a00e40328f110782465c01e8f0a801f1d0c39f81db02923c3c3788f11036e05046b18c6701da032c603804900ba074c0e68e650b36003caad85810b9e4e2c65593d6801f14a478480671e0a02ec05c804900da1d0c3a28c0702ee068c0d0800f03fe) (q (ReplayFast.packedGroup 6 0x35d204ec32719be3d847a48f311f0a360c4bf89c702ee3e4c46087af028a39ac43e8f7f08ba165c2ec861b1f050216a55871c80fb50b4986405f8ea60f22023c8a1272501162f78d82807b2dec3498a52806f0efca49401389ae14642a540119492153a007c523017d001e009800f1d06001c78680371e1e59640a281c71ac6451c3b28011267241542e1855927ee440c4ac93608023301c009800f1d06001c7868011197e00dcb2c81c71e1e05146b1803d1dfa01148a3876501da079c0bb818b1cca011c782949f29ba23049fb8ef92c6a39748cc8f15252a3acc6568450808f003c74180371e1e05146b180132cb2071c0f3818b1cca066c0bb91470eca03b40088cbf0072030c0038f0d180e0f4c1ac83e1214a1ffc7858feb1e2228741e08f0709c60144a8c84490ca60cca022c46901861c1c29f81e72672066c3c183f10b4a1c4c94782de807b00dc78781451ac6003c7419659038e001c7868013180e00f438c81e707ce13ca01ec00f1d0600dcb2c8f0f028a358c8a3876501da071c0088cbf0186001c786801303ce0f9c0bb818b1e0a527ca6e8e6527ee442cb1a8ef9233207b494a8eb2806f004465f80c300ca001c786800f1d06004c01b81e71fde06bc0e48f05007a11a424784911e263c242948f0707fa113485a884d108e1eb416182b5231234b478a8efd133a1c5c118403d801e3a0c00980071e1a00dc0f381c71bba04d46b181c92c76004465f8c07297a49b405a84bd0dae113c52291cb23363bf401e88a9135209f475992ad1df100f60078e830026001c786803703ce301c0e38ddd026a358c05a8a4524da52f436b91cb1dfa04742c08f070d821eca01bc0071e1a004465f80390186004c0bb8037007a15442a485130a22145c25e8f091e163c5403d84010f6642d40738f12807b00dc0078e83000e3c34789803d090611ec7838f09204e166c30486d71bba04d46b181990b0245dc2eb403d806e05dc0078e83000e3c340088cbf0072030c603803d008a409c25e860900f61ecc2cd90b91bba0f2c09a8efd1ac606648d640459e2a3c4c0108707002232fc0618065000e3c340078e830cfe53ac51c85a507ce3c143cf8f1105da404201ec011197e00e406180071e1a003c7418ce10a2e3bf488183cb097a46da01bc011197e00e40038f0d001e3a0c0098469091e12447898021006e1c1c2a0853f007a1c5c0d98efd0b4a3c1415a958b04f209f41408ef902b23aca01ec7071e0e3c24789846902ee004465f80390186003c7418f1529d614346f38845109621343d888870f5a01e41e58d2d04f23bf44ce83e701163c148c486ee806f001c78684911e0e123c78483fd1e2600842348177001e3a0c0088cbf01860194009803d079634b477e899d07ce00dc11881e31e0a39948c4802303163c546b1846f026a070c0228ddc807b004465f80390186001c78680130f461e9442187b124f601ec78a84bd0a2e153a01bc0211e12004465f80c300ca001c786800f1d060f9c0f18f05004606ec78a94eb058638c2008c0071e1a00dc26b8f0b09d2003c7418011031a39940cb8d6301d2067c0bb8c07026a05146ee8f0f008e165c1f091cb1e223c1477e85070bb60ad4066908a806f003c7418011032e358c0ce819f000e3c340098c07028a00ec78790271e1200dc2a585490a22145c8d68f0b1e2a3c4c77e8661204900de0078e830022065c6b181351bba051478780071e1a165c7889027038e01b4789803700460f9c4fa8f1529d6461c7828255223900de0038f0d001e3a0c00881971ac6051478790271e12124478383fd1e2611a409a8ddd0b2e14a40c68e65008e071c01d806701d201b477e85a5019a24843df90eb055e4ff4a754011801e3a0c00981e7000e3c348588f07001e3a0c0d781c5039607240e38e651e223c146ee8067026a358c8ef88131dfa12f426b80cd056a3c2c1ff85070f7a2392003c0111e12003c7418013007a079c0e38ddd038a399403381c91e0a06bc80a963b09fe001c2938475019e04d46b1881320f2477c25e844f1dfa349415a8f15108e1c1485a8036807b004478484ff000e149c0078e8302ee065c0c6819f1ac639940748475019e04d40a2803b1bba3c3c0e38047007a3c1c1fe85971e22017c782844d00ce211485a87d5108e430c0aa82af1e2a176c908851d1e15017e01d83e70b4a2382023c1bd008b165c788403d819e019c603803d07c2472c7828efd056a1694b27403d809a004c15084ed1d66290414e82951dfa32b46408ef88023001c0078e83007a358c0cb80131ffa001c0078e83007a358c40990790dbe00442938013180e596402284df202d011683c8049032e204c906907f0afe22dc84f919e8023001c0078e83180e00446b1803d826a05143798ddc8023204c83c84eb09da405a003cc07007a3c1c0238ddd000e02bc05d9659026a358c02885810022100c24696512026119c2c7862f0fe652541c84011997e003c7418007038a39940e58f111e12149c23a807d1e1607247828045015e004406480651e26017c7828e650d7e475c77c407d89823352003c047000e596202fcf1529d61c243cf4007808a003c74180471bba301c00981351ac60f9c78281bf197e03240f38177031613cc73280eb00be3c4428080071d0e3c2c35c8ef880bf032403280130b263c2427f8e871df2) (ReplayFast.packedGroup 6 0x41720d5c45b2ae206ac2d942cd83c6029a165d0d107f10b165e18782833f067c694400f8396003a0b7c1f503e605bc81542bda34a0e92154c1491b8103ae15480ea856f4cbca4c42b18882111c026935485570eb41d4939b074d0aa69f5811d08ce53942ac844481d703ac08e42a58416107c18d881d103e225426642a3a26e03dc79742a18f2a2e3a14ec22b06e6001a14dce5f26ee0fc214cc78f035d0a56467825104923532146d5d1255d0a1e11580a281d71564635406f80a645ea020c09315fd00de3a68607006d00561938f7f00de01c40368e731e8233ec00a8e4706a60d3c7938f8f03de01041b68da480830c9c7bf80151c8e0d2c0388f4106a60d3c404806f0e4e01b467d802900560ce40209101131a181c2ac8cf70b0a194490340419e4e3bd4a8590fd250900560368cfb00e23d040378e7300520c9c7bf8339260a03ac3e4909d0faa00546d28041069a3e3c39391a705764a140bb90071de901060378e73260a1f3c84187c9213a01c47a0802b1e4e4444a8588a304f24a5a00ac33900de39cc98287cf21061f243d880eb00e63f040368cfb00e23d041938f7f02fa010494c901b1f8a1c9c1a68f27002a4bc420083ff0cbe3ecc7f68f9e84e31e4c0cb426d8c5a1ca4105868d122109a647581bd837a06ea132c5e9020a041c4da42638eaa021212fd1b92af107b63c081ec804f57cc01340e7ac12039a12bc6d30555092e9b882a2845b46742fd422596d223fa10ac55b08f1002606d8008842318eca5b42018ec22d220ffc2d705d507b63be87ee83d30c046cf41e5843625820f0c637060d077e366848483b7040c9f641c9842a45ea0e0c38b0ee506fe9948afe837b115485d41bbaaaa1e7428b890b133652f488192210b7a0f6a0dcc5c1010906de9b88fcf21c906c63d3810c835f43dc56d8a131142018455f41a1884e361a0cec6cd0e9618c41de8b330bc102de3ca8196804f02dc01340478456011a0cbc1972465066e411888e83331b3437b875b12da1c720cbc8a11616018451541918f162c7a0c7c25f19fd062e38b82cb28f505fe1db949282f3040c4fe4175821e045c4b0960a82db0c9c0494169a196024a0b2c63113490586099809282b30cb4971413b8276141c2878faa82773e9c2848fb6827302d41c24121809e56c208dd4fb0cad0446319865a821b53dc48940fb8e9631b2043d25d14de2aa41038ae28103021c04040f1851e2fca073d1a524c903661478ed881031b5c30084b30c72316c3e691b10d8e167c0b487410df61e6c33785f5010209c2043c4b30dae18048cd86d70c021cdc9d485f5010e3e5c29e8545221625ec38e40878e6e18042fa93a9010e14f42a2910b12f6531a043c7372912021c30086d721f211f2043c6d70c020ec407380d92c0224ac1668cbd05e203c415682a5010e09a44bd866f0e3d03c606c86d70c020ec43c1892b059a32f4b0080e701e209a414885ea81e30bc439c83b1197a1b5c15492cb010e400438f853d2349036607383b10dae18042f884ab01e21e0c1d8873905e2333c98f83a9251e021c2a280d881e3039c25784ab0be201cc1d886d7005e006c1888e5b199e0ea49479109010e0ab4300892b059a4dd2073c6010bf20caa06cc3b10dae0aa4156945b04da50c206ac379018d032606a80c906f229ea06ac3272a0d034622f87612c4e173cab840cf818e033c1be9504819f033c1ba80c6819f257406383791425031e19380c7019e0a1c57f40cf864e51aa064c3270191031e19380c70f1e032653b8b08818f031c1b889490169031e3c78327156e0dfc1e640c19016016a05fc9f72add02de318824b04220864afa84b900690236193808c814b00ac038801900e6089436986c8814726b4003409d827a419a042ca4d22b222840308b2c808f0de40034045aa060a3a01ec03d0dea4d9c450874b064e1a8c00395f30af2028c022822f101a0934332809d010a28640238cd7014a00d402790db2bd60002042c045007a0c9c1278006808f011401e8327000e228437a822f049a19949b395f306721d2c23480851e5a011c052c76503ea0a6c8044045814600f41938007067211a4022809d19be021479840a3807a1bd49b395f30af21a8c3b2874b009648ac84b9069043a4f94804836b296a168c24d91510931027601e86f526ce57cc0f9804793a242ea022c045025e00f42d283270dea4d9caf985790d461d940238a332346320c4bc83e7252a3a4c0a08d82808b00f419385a50dea4d9caf985790d461d94450895f06d60d9484b8a330616253410e83e70efa1dfc02782e311f20112042d1651a5900f69b3846903e200f432f845f2c220ce4193808500de01c403680730042337c7988f791ee239ac061959d0a0a212485a900f260a38441ae8f6103765872042c74b007a18bc9b381f12c2252749c0941b08be34846c38683092e1dfc28b9040807b4d9c0f888a125ba4b84835937125ae52ac19380b1017215e401e808506b604b40d8804b009e086486d809d045e286450480a314a502169b3937125ae02c40f889d120d64b743a58a3f010900f69b3937125ae02c40f889d120d64b7401e808588ee195201ed36726e20c9c96b80b10af202e40f894ab20d64b8496e88a10c9e54944f6812d0096013c10c90db010a0274117824d0d2600f45728aad0147041c0008d6f04fa))))) (q (q (q (ReplayFast.packedGroup 6 0x48e3b38161272605dc0a78279117103f611783270ed60c5c392891081e70b3425840d1a0ea0fda067c3d32945031e0638375019e03543cc40b180e201cc05880b31ca102966c181351c21024647788ae809b0edc3a681ab0cd601340488435084a46642ff80d1014a04fc01a40d1809206ac068809123320edc40282350efa0ab494f900301f9029601780910866029421a8222809b03440528091086a10cc1db802b00520132068ce3303564e4a052c04911c6173c079820f118a4e740488435084a01241db8035014a03446d4812b20323fbc8608d352895043e5b0878b16bd02962e780a5117a043c9ed9392821f043c052879d2a4631ca087c0f3041e0244212947728be1df42ac85cf118a4e748cc8049042a043c35d8123017202a405d8a1f1ca1048e39d83b720be23a495590c1022616b4296845b28025622087c5cf01e6083c46280a52332548c45540f3812210d42128049076e238c9f483b70092238c9ce8091086a10948cc94770da613ba052d39d012210942e78049076e122c8588a7d014a0cbc465833504960d141019476814b173c048848b14fa4e748588435084a466402483b70ab2083c4628fe7014a517c198877d068a00d4079936b021e16d49c1812b042a1b0c13592eb0e15043eacd812281e70344acd8da8814b173c10788c514fa4e740488435084a01241db810f0b9202944a84091ac1a02446da80f3115a0edc877877d02de17146da960d0122408c2e7832d2b6a265430c845701be12520f0c093274d03ce2e788bd02de36d4b0690ef009249a48cc82c127d60e3c1c28d290c3203cc47d80df1b8a1edc11241ab8eba1dba048c09102df46642e782f105de07ac24c4091876e43bc3be8db52332583402482ad0122204c05580a907ea12741ed413f8da618fc09f414b8da6088c0fb813f84de0852089c6d905e20d22052cf2902de00d2018c0310231013608c804d28bd0156185830d0e1e00d2026c77d0446588a024c04903c20c34369813f009a572c08c4049809a1b4c3a68051009e012402a91990c0a13dc27c84ad07b901563b29447009a013c0249049009a0784028804f0da61d0c0248201076e0ab400f80190ab201542e788fb0d86029422d92d329a502963b285b3092a04bc0114055864e04fc0f08309009a0144027811304020b4c1db814b0a921b4c3a687830afe1032026c6d3076e570c02681e1014a1d0c2ac843b0da63fc402a84350952398c03fc8c92725015602686d303c21d0c2ac80a508763fc43618521003e1d94923960d0ba2119c3d49392809b078405280370e86156421d801f0da606ac1008215009a0a2414880532c1a0154ac18257267629cca6c834b0b4901563a186c327ae0c2418681731a46145c8818470809b1b4c0f08743014a007c2ac843b0402085413581ab061200dc00c813f064e0edc169805500fe0134b06814b0516095c36194b10eca0c9c7b4834b068e16dc00783f484af0c9cac188e726760d2c7b442158d8a470436440558ab2029421d81e1006e0b4c10081ab027e1b4c1db8257055a085402a801906121d941938559086a15f40a58d410b6604bc1a59127147908562ac80a508760784184803705a608040d5813f064e0edc3a6945f02961b4c156926723721524abc42018da6587a052c6d32b9602920d5c7650ab217448c68772814b0784185830d076e1b4c0529623006a0c2410a82010e863b1436182e321ce2d7409f81c122960c9c16994ab146e06ac4b78a2d1432299452d8167138508060f0830b061a0edc36980a52c4600d417190e70e8604fc3b285590e9a494c2c4937b0ba20aa417385b70402102c2308c7520920bc4a8042e7825e0d641a588be85530c9c18482d302960edc186830b2c4600d43a185930b2e1d94a87851b0ac654340e585e4814b07843a1813f014a0aa2171c4252c190296af980a4855307843a1813f0da60aa432a830b04450aa60f0830b061a04fc5a5822283c3070467b813f03c208d6178939283c318c431f86d3076e334435e8a51272506ae04182f1096a15246d18f7d07de0504754414b966a2b045868b3f02ce27aa09fc00d0ab2414c31e863f060208d4369810f28ee242c0f04031827e04b43b282a9003600bc2b287fb061a00c40a5811d0866088a0a5c74f065a0da2018d56d027e04b43b282a92ae2122c014801b005e06ac2b287fb174a03bc08e874d0b060b9c09687652ae200c445e830d005e52740a5836f2a220b8a173c565025a0c343b283688297075c5e386b7106d00c62b2812d0062006c014802f293a275c1f1814a855304fc2e7811d2ada04fc2e7811d0e9e174c24887650aca04b45d2830d0062006c1968e590d46492c01e92d72992075c8bd82a905c71c849c942a9a20e28d209fc03105c6594483e8c7100361d3409687652ae2043c3028b4505ce00c4014802f11161594186867906de075c1f283d3025a1d94186874d2ae215943028b450cf20dbc8f082e700520f8c461813f117a29aa09fcf01027e0aa2173c565061a19e435142e380361594096830d00621d943a582e31cb21a8c07d899285c71d2c096830d0eca0b8c08e929d087219ec2bd42e38aca0c3417190e914e90b8e1c490f285bf18cca8742dd94b6294c516948d1431005601085d70b86005216dc437084e4f943a5845f0c5e084421542cf85a2) (ReplayFast.packedGroup 6 0x2f5c0e281570cbe19dc6f0824f02fe424c3d180630906388c29980730d7e1c0406e80d713e1050e7218dab0d7e37d40a08dbd0286055e72189a72522174c85d868707de45020a1c65f0cee378412781ef1e361fb484e826707260f9470b40038a0e142c280850f02863dec7e38fbb1f5a102c2d185ab0006055c6d0400380e6313c13c80ed1f2a3bbc35d87471b120c9405486bf1e7e09ec13f8f5519f2288ca1a80032631055e2808c4f0a0e3eec2878fc702823a9c0c086bb0e8d050e2cd81430a161404287860d1eda3ec47d18c4304021aeca5a80f703023a7435f8f3703d64e2c9fd8325131a50d40ab41eb8d363db20abcceb04fe3b8a0a1c50b0a02026c30681eb0b363db47d181571f4614042858c43013e08044748e710d7652d407b8131210202e47c681fb1e421afc79b960303de0e4c0cb86110285080662181f786961aeca5a415780e6310c234865f0b2207dc790820106720d2c995928302ae52fc77142019886174c35d94b505463a741c78141064a364a0fbc59105a907ae28585010a1e166c7d841df881601cc19692951e9649a40f981f72541076e0a08d9a80ab0154a6c416f84fa09ec648818f1ba9014e029816f191906ee6e88e210cb24b7c71e416fa2a238842478e3d09065362029c48f17aa09e4140827d1ba237cc0f980710d7a59540b78053035505be71e8e2102b605bc6c641ab8806404c99f419183221afc6f8419184f209f413d8c8b1b9e063e025806682fb168c758407580ea32d413e8f3324d247ec3d187d302fa35cc076898c82fb1764609931102d239a203dc075196a09f401c84bd09a2090c79991fb0f4a1ec403d817726f24404734817d1ae506167d28f4f030a33b413e86bf1e71061613c806700961afc772827b1e7106061a580f7226d05fe78d81758d7e37d20b7c4830dee2cf20b4c8e906963b2a0b1c5530a91050e15d826710620f1a02ac0551c8a121c727405588d2058c71484031fda393c01084891c92164c2c78e4d028604e4709869b045e018402a82b9204e13842688a6526b217d4a6a405580a231c402a90e88287144c20190131fda17440b78de90ce2050c02993d508861b6c26886c282873fb420185d125b2014468f82b90286409c70984e109c605a20b7cbdd045219f48ff862f137a0ae422084e109c6250c0b4c3eb22ed058e2418e4e829f141c2858e3f134e38d209fd5f3027e10cc0a782130436173c2c4414fa66e0d5209fc175272504a61c7819e81e718c4178911b0bc6161c3ce8695234655543a5817f076e4d9c366811b027e37ac487838f07aa04a491080f3027a3b7ca8b8fef0bfa01aa09fcf47259a4372091c6cd25ca09347a386f704c20a0c38f40fd871e0a7205bc6d50766058c2b3863102360ef407e40899592275403b8a80808f011c3c580470f26267a035c63102ca31dc3054069823a1d34ad5406789ae4982032c1d71ad5011e0348089024601941da838d2c5e23ac4d689910f1e011a032c0b7027e053c035806700ca48bc45e85d11309019645e874900ce01ac032887910f6215c3f1882f03b6260445085d111aa251c4aa956712e214ac265414f917a174448d413f917a16e4916813f020a231c0a7882b1231053e45e85b900d6019c43484190ba6245a09fc06b00ce486443b886d282502de45e85b90e92019448f80c70ba2174c4be895b030a041c05b894b11d624cc09f851f12e64c2446c413f80d601940b440b7a4762602044c0691332262445e85b912ba17440d78085020e48b2034c08900d202dc47588bd0b721d240338065018e04fc0c293b1166618040a785d302de077408281810fbe206c43695870ade1cbc18c8917083224620b7c06b00ca231c46888d3020e05a629584190ae65024264414f80ce01940d789392076236a09fc069016e0eb409f814f010904fe03480b711d60eb43a4813f029f0614ae1413f80ca246c49781850a3e2ccc46a40b791d60eb41c6962f135a02da023c93f008e23f2034c069076a0e34b1788eb053602de4c880b7008e053a05bc93f0f1e24e2034c069016e01a43a48169030a2ccc0b7813f035d05be0338065130220b43f092230f1a237a0b4c8bd02d2174404241698f2a01a64ba88a100d1053e47e878f11ed034635f955480d31d243668b33029e23ac149884102d2250c3b880d11322077c39d85e3048205bc25b89910d9a019c0328069031e064464c8cbb242e1afc6bc871a82d30a4c42088eb0e921b3459988bd00ce0194034876d07a2563c4c881df16f205bc0c78191193232ec2f98168831f26440b7806500d2333435f818e83230194331866519e21afc662416f80d6019467a8cc082d3569c176899b059d034649290b701a202520a7c98f11d606ea09fc78f1251048e3c789ae811326bc3c789988083048c3b3939702da010404440fda7ba0ea2044c78b01fa1d9c3c9939301122e5a020c0fd02d243dc3b3820d127a1e4c17d82fd008204cc0cb40fd84f219043b3809301fa55b43cb8221005604fc9c940fd812608bc1938767026603f43c590f7041a1e4c8ac819116462d8207ec78b012604cc11783270ece43dc1068c5f0f264e4c45a819101fa0bf42e3893d06ae2e5a091c7930f16299c1048767272626840bb814f064e09e43208161032e048c5cb92e51132208486481af027f55b41c39597085d)) (q (ReplayFast.packedGroup 6 0xe13c8003002600440c585070a1613ec13c80390052166c35f80091822306c01d827b031e2fe2004c50b09f6141c01c80290b3600cc0fb850b09f6141c014859b00661afc35d859d0036420489b859100a61d1c1fa8781064223a4306926b1fce1674840913700a616442cd80730a1609e415580a706260a5c00482f520b6318419d8057028227cc1798e7b0c22513a029c77b07e9006e13c801b01ee03e4033874700772ee4608827d183500ce35f8f4504f23cb44bb827b031e3b52014c0290b363daa014c59b1e9a00cc014801b01ca03dc07c80f51cde167462082790e8e1af479a827d19d2036c8a8823322923e440bb8f8b234e3ea43eb90b923f500ce2cd8f4d0066166c7a68c4104f216442ce803b1e6a09f413d8ce91dc201b40258114807716742c890810b36310435e82d100aa569c96d824517424d8c0978c41056d00ce019859b188209e42c8859d00763cd435e9655048a52d4a8780a9073212442a584e1228500ee00f8c4104f209f413d8ce91dc2454416f917a8073141c01c8f5309f609e401d807100a633cc1408eeb03e601547528063028236740768f4a80c73ddc19681411b3901560e38e5c80a71ad416880711896036c8968ea5028236742ef918327dd00ee13c918b1e7a09f413d8cf31dd6012cadf86d1236207443a0873b0d3d00e604d82790072314c60e825b0d7e304c3fc827d17fa063c5dd40398d661aec35f850b0a0e0614306803b19ba014c205807300720152029c6bb00a5015665a8cdd1d1205046b980ed21c24404027898d006a181c0fa9113039a05a41d5403b8d761afc13c800909ae063c7f88ed702d2180c9354039813e183466e803b19f600e426884b319ce47ec3d180531962015465280f5039a39b422e88e880ab332465a81411ae643848808ce302ee46a2029c18102f900e667d8cb504f23fc42ec8169194a4d5c01c8ce7217647ec06b87a31ae61f4c0a080e902aa32c40bb80df1ff900ee04d809f0c1a09f47a0807b1fe205a403a93570073122c98540118026000c283850b0a1e183401d803900a600447c08fb51eb2015467e827d00c63d0c75686b9038e0fac3c18a49229a180c7f840638a1e3e042858fb509f609e413e814105023d0c6d38ef701da077c0f9943080ab294486f40118a16143c2cd8f5114a213ec008850f0b36142c7b98ea304f205046cd937f19e209f41408f3b1dd207cc451401181be071c99c801080a7143c285800300261834283803b007213ec13c80531f6a01543668fb90e0e3dcc1f783e907c646e47518a49027a24ec2488f9903b63dcc9bf857f01ae33c47748083113d0156009850f0a16014c7b980030c1a141c01d803909f60152029c50f0a16000c009860d0a0e00ec01c84fb04f2166c7c0805300ab0fa452492d280a7166c287850b007201547e586cd0e0e038402991b91fe23bdc3018fdb00120b4c7d0889f19f901562cd80e100a63fc402a86031ffa440475681411b4d015636691b880a71b34342403b9f7e166c09d403998aa166c62440138a16143c0098e351c92141c71f8003091e163c27d840b2026053c5ee8e1304f2183431b8fd700721b347a392db0076014ca7185551c0637a4124805480a73b24269919a80772f7413c80ab01c2037c06d85451742569c7018dc3192a3fc4188828112064d5c6ec815904e900e65ee848f0c6e3f5c2c7840b202601cc13c95e7192a00e46ec803b1c0609f46fc88b30156037cad38dc306223e5413a403b81c21534118928c8073579c64a8281221e380a009c0030a0e09e430680131c7238ac247818b1bfa00e413c84fb0c1a38ac247803b0a0e062c6fe8e3d04b6018c459870700a5018e283827909f61834715818b1bfa38f40108bd501be036c6dd8c8d028209f468a8df3009e1af40f982770356056a01dc0ab0e061bec233854d0a4a14c201ccdd1050209ec6468df322a21af40dd40138006142c13c80130322062c6fd4013800613ec00989a7091e00ec6ff8039012100ee38b8ff2807309e40b740138006026c13c860d0cbe19cc33b8013007600e47238de3014216c4031848325ce1344712406380c61e8c8498f1b012100e633b8673000613ec24780390f8e4d8201cc003002619dc32f89650076000c13c80a1028236bc01c86bf1b6100e604d82791e36424c3d18063090636dc8a88c7d007209f46d940a1849e096c0c58dda802719b4339840b00e609e40098e0d17a23434a4a937f0b1e3e5435f8c86802709e40098d1926fe324401c8dff04fa024635f8df6807309e40c54013891e00e46708d0b0122000406d8012812309f435f8d088073123c2c7866d0ce6102c039827926fe00e43a694951f2a338435f89f0807309e49bf848f081600e404884d309aa57ec06b86bf0141035e4c6832d22e902864f891b9176a2f3a048c48f0d7e058a01cc4d12a89000e283850b0a02143c04d80031c16390471b8e451c5a102c0488d1701ae028401c803f191e388c26e848d0b02551206bc40b00e62f5c4d385990b1e173c35d94951b7e3e541928dd3286a323c13f81748143390c5eb865f0ce619b433b94951bc2093c0bf90930f46018c2418e231b7e0c941c840918a02143c722850b1c5a141c71b8bd701221aec6df4091820214042878e450a1638b42838e37013602840a180910e861cfc3a2803b1c86) (q (ReplayFast.packedGroup 6 0x268c619405980f2578c03e800b2bda037c3bd83f103a61de43a687770e9e079ca3f80590e3901f604687330e6e16c403c9349091e03cc03e8483185901f639987370b6201e49a4848f0ef21d2c3bd874d0eee02345e88c230806594409a82c480f7002c0e1807d00d60ad46024079abc6002ca5c40758c5a1922039c0f30b9a2a62038c00b019a030c5db405d801605145e0405980161dec6a240438912120461f402f9876120c6294023817602b4493400b811a002a00ac84d00f5002e01780230e660164097800b0e6a1d243a6940b0d0211942cd85c3002a314c81a804280b3008c017800b0e661ce41b583e32bad008e017802307de0d4c02c8bef026e2f6a02cc02f00460d4c1f7874b0e921d3c11795e305e2087c1478be3026e2f32011c00b005e1de43a587350ef61d243a687770e9e30b4010822f00ba0bc41778a1514d6069c22f9411020e0b1408e93910c8a0164011822707b101763a587490e9e087c078402f805e578a021c74b0e6a1d24a058a6a805f1d243a7838f0e961d3c178821f0e9203d2005c02f0e961d24343808d185a0fbc5f783e3186e06d43a48071049a00bc39a8777013609e4174805d01763fcc0058c7518b24b8487f807318162ef4600866700860314623840b00ea1b943758bb080eb0b0c05d90ed00f612f444484bb0bb2187c30d8c5680bb01c404d82e904f2023461683ef17de0f8c61b81b5005e01743bc87350e721dec3bb940109f6002c90d823b25c243fc0398c0b177a038460082bf008603140b8807517c21ec40bd807881371d2c3a4874f061d02363a4874f070901c60178071255101ce3a5874f0512087a038c74b005e436439a802f0eee53f4005868900e2316438587050a42147462884fb188e31342008073108a214425184c121fe2ef2039cc4715b2557a038c02f00e222d4050809280e31a243bb873529fa002c038828918021e443a4874f15ce082c0c1407191221a2403887490e9e01cc5738c5f048d01ce3a5874f0dc6021c49140718e9e023202ec7350eee01c403986c8805f1d243a783850e960bc410f82ed005e1c1c3bc87330e721dec3a680f901f609341478bf117e60fbc1f18be306de2fd40a08149025a04bc15f8bbf17fa047402e94350b2e166ca3f8bf711e22ffc5fc84db1162026c33292eb18a103ee17880f90e9e1d2c10f822f18020bc43a5874f2a0503e63a4874f070a1d2c10f838f01eb01145f9402fa5ba0b1c3a6874f048208f400e802f023e03e411780f481f30c9c178874b0e921d3c1478bf3177e050409a83ef06a62f2a07ac327185a0d4c1f78c9e81e74f5c47593d701e606645a040f381e64f5c07a801f168103d605a80f505322b0a07ac96327ae536413680f90f1e03d207cd3d711d62baa07ac8eb15dd03ce5a7878f167503960bc81ae81b3087c06c40e183522b440d640dda192065a06dd3d50561034e53d8209175102761de85e0803f228414988a1117a027400786d5016a007c37f89310eda0fa42e880db01ba16dc3a080d30ca9037636a88bd001e02d437f874b0c6252d206dc6d514c6163c07d40d3801e1b5437f874b0f76419c93384d92399027645e86d50e46027424890ba813b034c00786d50e46007c04e90bb09c215f43dd8442813b23ac06986d52762027436a872301a6003c8d784d120cd027636a8723133655cc04e40d38daa1c8c05a84910caa1ceca21409d801e027200fc01f20d2549c87d94ee804f2ad41158a18801f009c47582f112161a541c3800f194603ca007c02712161a54aaa879d0a2e112c475800f076e1b743a5801726ce086431892672176115430591032a4e265c1a84027804e06f204fc78f0f2629ea014c0b5071e1862013c79d1216468c34a800f076e00a419f90bb092222f41c7400f85e20edc48586dd0e962c742af8783001e07fc04f91a31bd6161caaa85692b120f54013409f8d2a2c7436e874b076e1e0c0078217114a0f9404f838b069e0474365409f8dba1d2c1db80d2804f003c90b8b1d0dba1d2c1db878303fe157c01386bf0bf9009e0eb802707b5003e1db874b0abe2c74089800f013e0b444cd93da813f003c1db874b0abe4884485879d297a027a007c3b70e96157c58e81132442242c6f5813d0f3a55541689517001e57fa069c783042e09a41c740a78c6a53fa033c067014222d440c832706824d9c10290c904e1019e87b80b5070e019a050c76727261e2c05080a70ece1e4c5508041274e1734263816527ad029e3b38793045e0c9c3c580a1154201049d381330ed61d4c0868b9681431e4c11783270f16012404280a70ed6029405081ae814f01240af40a5870e1a52050c1071d69027e3ce93fd2aa9011e02391788137011c0694091808e1efa03ec047258d01ee02387c480eb011c844406b808e211a033d0bb00ce008416d406788be0c9c317951d047208443a587630d9e57cc85d811b034201f469080f9292a0292031c76506021d3c89581c880af55d419a4053883e082c06a82a50e5a1cbc32593890ae100ee413887502a210441cb40398212476c18e4033876a0fc4806828d11b900a6035892a80371e3ca0a8b8d002322f4a0a8b8d0022174c59b4009a82a2e34a208afd14ba0de40044013841e08dc13793208023018452e400994ba0ce4a0a8b8d2c5e00241158b8a80130ed41c6962f0145) (ReplayFast.packedGroup 6 0x19cab280c50d2e54b20a4c32d000103163b39397012618c403387510aba1d9c06284c70ed622d44358793010a1e44ac394391735031606280b4825b5214004406781262b343678637281e3d1c08d81b121ba02d49c080670565047eb0881f10de9043604980dd8ece04b2035c79300d502965b9800881271d9c00993a6812308bc85d804108621a9a041c841001101ae06e81ae80830694008401382da024c00980490081004e0498acd0026020c9db8205008202940208013045e028445a864d083e20644488161259a49bc58890c9158d004e04980a1116a08bc009806b040a3172035c0410dbe0edc56682f1209204ec2738722802743dc00980410776024c320806a8027004c02086df21ee02c405a91990126073c0868797070e024408f410d8776083c02c941c802743dc04987970082024c18086df01621d8c31b80cb00260432020c78b0081044e1dc8609022501f603e80088083024c05088b510320c9c320804102c22a340a4808721922a0a0a4c14900821b3404980a1116a224411786412ada1e5c10289350dee49bc555414980822aba05bc5f50011017605b805c82870184079414186720354143824c82771b5c066413582ba03c2097c3b901f104561db86d9022904b60079392824b0284046406f841a0c7a001c00300dd047e00189d6822b000c99641138006450a086c003152503ee001917a81f3000c93340f5800644d2078c003244d03a600191b881c3000c8cd40db80064022066c0030f05032e0018746818b059456640c395d20bf459240ad8702253a04ec27301cd026e4f181968123000c3a084a4811b0044566407d80062cca03cc7670f26352c0dc9124805b1804004401180f6003c1e8800300f642ec016863101e61b5403c80b5095201f4931801104bd01f600190bb26ce1b5426884e12336537a016c07b00fa02d49b3802d217601ea03ec07b00fa02d49b380030daa18c485d90672a9e046c09e90dd04b217fc1ef919b20ea52a203ec00f00f71d9c0f040798ece04e200ac6750029006e36786250029002603d80b5018e006ca0c88bd0ba200242dc807b016a01e40798afb035e50dc042400980fa5064415800880fb006c5ad407b9142506203cc8eb283101ce34880f280e3000cab3406baada0e1c17892ed0a7501962e5814a80bb18c404e405980063f7202ac41d01e500260049418808f57cc92286310ab218148b991d4801323ac0044043883e564c2b84009a82e00245c34011a17613648334009914203cc45e85b9001217440088047035e27ec57d80850a2a512417d80c7103a207cac2889d10e2105c20e84190ade2e045ad872b003e1b6c5c28a571b0e1aac0218b82808f1e3c00840438dc6150a004c043016a506400483b5071a22f42ea8e910e7e510a004c00928320e3434a40438086002602380090f1e2e12023c78d0011010ea0b801f170d00fe1d7830311ba4f7c92b80b5079e161a017c13f016900b60078cca802b5664ae9400b810a041c0d74003805e005400195e300161de43bb87230e3a507c2a3802c805f578c00a800300161de43bb87370e461c742a3802f2a6e187c3cd402fabc61ddc00587230ef6445c001402d85ae019200ac03f00061d2c3a68015005a00bc61d84030b4e59445ec8135179100be2c98002805b005407984830006164c6294015802a4d4462240158e9a03cc23d934f18a5000e3998737002a16b400a800301e600b4017403f8e921d342e1402f808600ba016c047002a000c03c95e30e0e002c3bc874b0ef61d343bb844109ca100c25e802d2ca24f5406d803f00aa01cc5dd8bc90f4205041578abd17d901565fe8145177d011e00a800301e6002c60e8489184100fe12d8251180100569a8800380b201e4af1870700161ddc2a3803f091e124438e8003183e30f462b80cd23f6096c3d588152692002c60f805d203e30d2001c00b0eee1c74248848f0b7215042a3846906e21c1c9a4812500ba000c60c8c1b182e0ff428581c3089a211485a87d5002a032c0388be51ffa01544098177031a30345e08bdf072603a40a940158386002cb0e807b181a0d4cacc4003819a000c2858047187e30dc8cb81c3056a0052023c50b04b6011c6179197223247ea023c50b019a070c15a80468007033461c8c47186247ec0e182b521720b84001806a807f1cdc39985ad0e661cdc2d895e300161ddc03c871d0916151c02c870700ba00fc60f8c3d18ae30d4066825b056a094a02ec34f1362452201fd5e30e0e01e42a3800b0eee1c7403e848b0a7e00fc6178c1717d230dc066825b23f6071c7fe80210f5612c440a82af05c900feaf1870700f201642a3800b0eee1c7403e812508d20dc40e1808d007e017460e8c53019a096c15a958b0006024202ed5e300161ddc03c871d0a8e016438387790e721dec3a4874d0e9e01745f78c211ffa0154263947f260230541bd93b31d86302a02ec03f2bc6002c3bb80790e3a15042a3846900b21ce43a4874d0042026c5f280552766131c02e9301181a30141bd8813049e01c48b3409b807e070c38380cd04b60ad48fd80910f56220c37b874b0e921d342638a4f0c2223d4357408d8916002c39c87490e9a576c60c8c3b17d6008402a93b3098e4c046078c0906f63b0a03ec48b00fa052461d407d8016052460e8c5304b600848fd91490f56)))) (q (q (ReplayFast.packedGroup 6 0x58c01381070f1e0162019c30303fa49ccae88033013a064c9a640b19d1e3822046c8f3016101ee01f939280f341640c4807b00ee0232039c077017d01a603c810900d5019e006927107c649ca020c079020601aa014c7f300d100564648014804303f43c780c4802b4e4c014804101a2122c01080730922019c21a84590182084400a40c1886a3f442e4822100ad00567318f470d9a4d1400a932280cf105c03980d1087a466429380df00ce00a49cb8ebd05f2133c42d825b0181019e9d3820b00ce011206fc607025d034603993a70167057421e407380825534a07843f007e02d486e8f46808301040b080730296057c0b28433274d01ce02081610f1e01cc21993a70d1a053a039c78f008205840b2814e8083034403980b301be010453040df803e1a82059c16502ba007c5d18b8e80e701cc06f80d10166060c0ae8b9e81bf10cc5a940738e0e034403981350a9210e415040d1892222f2059c1650305003e31895f30daa25a408d865501c2109c9ee800f03ca0344011ce53004602ca007d5f30daa18c408d8655084e4f744b4800f20ce437406f8e5301cd00963b2802481c302d400786d50c62195408d896920ce08740789281019a0382079c48701e505b623d80f282d7120407941658d3203ca0aec6a501e504fe24180f2827316ec07941358d3a03ca094c5d90c15049e2ec8620822b17640b840ff8bb205ca004c5f7001103d62fe800881e312cc00440df896e0022068c16b0011033e3018008819b17fc00440bb8ac2002205cc00f0269014606a82a48063014401840b3875a0af203ac7072725012e29f804a804702cc011406d80da01d204ec0ab0139006e00d891c813315dc09f408f86f6131a03ac08f0129019e01f923680cb106c0794061a73e548432588730e5a4eb202cc14b017a01e4029809080971bf438d403f805200fc05a80f3001e4e9c1db86d90272175c2e180cd009635dc08e806129e2019c760841d040a363c82484eb0881012e014803f027202d4079800f274e0bc408a805902ae0184a7880671d82041c1028bd302c900a602482f10db21c8c01f82f10052037c34d92a280530bc401f83b70096019401480f080cb429c83a957d0a95012e227869b007f01340b6803f04d601d402580b900ca1e742a082f880cb12f401f816d04d601d405d83b701f2019430580cf2442329c0e58098819f0edc07c860b02da00fc13580750176097478c809981a257fa032c04b02da00fc135807501760edc07c890b05e21b6416681e3237a4a8c04c80650e45026614892ef0131019609381a3178a291c2478322809705b401f826b00ea02ec48582f100ca0b3406783b701f2012c0949048809705b401f826b00ea0bc4148804b009e019404c82cc80eb242c2b64065809a003c96682f1194601940b040118f1e0042032d3a7015a35dc21e80650d1a01e40ae807480cb35dc21e868d0f1e06bc0ad8074809700fc148800f172500fe0b683b701f2242c178800f0db2453c8ae804b007e03d4ac4811500c903d602584df26ea2db201fc16f007e02e61ea8387089d00fe17883b722ba083c01f816f017602e48a7804b02da03e448586d901ea1504182833709be1c7c01a8fc30e8205d4910844f194e44b419680fe82eb06cc8de90c72b6a05d207ad2cd036e05bc05d80b905e20edc8a7816d01f2242c36c9589033e03d416691bd065210f20bac3a31f7905be0b683b701f2242c36c879b045a1f449ed86c70c7a0454304853f097505b636c8e5282d31e3c19e401180222e420a0c0110281030e00880c28137004404d40278022009a069c01101a5036600880d881cb0044072408980220222064c0110191048e008812282cb004416e4163802206fa05fc011017d0586008824c82bf0044476415d8022190a0adc01111e9056600884b482af00444584155802227f20a9c0111571053e0088a648297004453d412580222a7a086c011156103f60088b9881bb004457f40c580222ec205ec01116d502860088b24812700445ce409180222dfa046c011162501ee0088a8a80f30044574406b80222802033c01114a5011e056816680831a2c07940258612032a008c10d012600443b3819d1599004eacc823f1cbe0092008c09301ba02f487b80bd2aca004410f8041008e081c05e855d00261d9c08e89f3063e354c410838f11760282023c0410022019cab2855d00262a8c4e58a970d2e13d2020c0110082004c8214041817a1e44008821f05a646640208125116a206400995650aba081ca65831f27ce040c4f04041824a22d440c807b2aca15740098aa50266532c5904011959a15740239565040e004402080a1116a206405e808d00d500460469565008e081c05e855d0122059400880790141024605e82d318de4ee4ab28047040e18c42ae87671d0a105c3c582f3098e00048f78914811b57cc05e8341011a01040088deb0046419c8d2813c811b019c1a0891d2aca1e4405e87670f162c1c07e8bac808f2abc02382d3040a18c42ae8767011a3a1420b878b1d9e27344868a9a811b011c1698205017a15740b2808d014204cc03cc8b5103201aa023c6cf155e01040998531008e2abc05e81a501e602442ae8078817b031416980bd012657cc3188c62810302041bb40c5959a02d40098767034a4e9a05ec78b0189027605e809c818b) (ReplayFast.packedGroup 6 0xed404f801b828205a200ac0c9007e00141da80b51bd647649b3803d023e25444958161014657847f281e503da48fc08580ef01da04a400a83f306c6051c9a1866501ea53e494880b0802b41cc7f7813d01e9004e8ac80210026024c01f8005070e0dc405a861d02c2017c00a819d003500561c380b50c3a058402f803f000a0dc400a92ef26ce006e9d38161024a065c06e8163029e0f0c17f834303364b9200ac015016a187401f80050046055401f838702c2017c1b880b5024a065c06e8163029e023c17f8343104a224441492e5218a4e9c0a68deb00da006c34783e51ac9008e00a8387016a18740b0805f007e00141b88155024a065c06e8163029e0f0c1ca82ff068604b4412810f112201dc9728001168e4e9a00ac10502a9004e01085bf002604143c78014802f117c72b401580d6052c05a803f0d9a1874089819d00fa058405e93a7004a2792009c0b50c3a0584009878f007e01ac086814b002a2334437889525ca06749d34015819e04ba009c03f000a05842df817703ba1e3c086814b014242a409680bd00ee06243ef889310da4b942b993a7082e50345bc8148801f155c01d40098176002405b91f50b5d00160028013000600540999393075a0c548ac800f12564e9c0228011002d003e00980030252003a00bc023103a207c44a887100860be2007c00322b2004c00a8133272600a417d9397087a0be40848051001e4e9a009c015000604cc9c983ad00520bec09d802d002e00bc00993990272032497b4013862a000c0d28541274e01148ac93970026018401c8161082e16e4249402f862a04940aa80850706053c2ab890525ee2b7c103881d112a201c0b581a50a82048c9d34017862a00460088016805305a406e401780d2024200acd4b002a4e4c30e80b4802b4e4c6a583af01f2058400180b5002e005437093a7016a1b3421e91591d7a4e5c01992e5112e226442c880b00520be42a080810e3e0f8c16c94268053107c02d9307099d005e001800f23b204a200ac43d02c24e9c316813300be1a3400a888f113619a40b0843d02c62a740b440158066191a001c8c9002a4e9c01780b311924e4c464802f00061a6c4648015002e02b400a88c9007e036200bc02f01690056464802f00061a6c46480c9005e00a4927801502b215247be8d7f08da05140b68f7b0b363db200ad0bb005e232400b8029249e000c01a8031006e00544078c9e806f005c931869b220e3402018c0350062000c2ce813101ee15d49b34035806215f421f86d52a4e00a4927802f1192000c2ac80af006e1674095922b006a25a40fa80ca806f52f4931869b13163402018c029005e232400192430daa00c4a07869b2b1e095421e4031807e02d434d878103f2483c9244029805e2324014807f002e00fc05a8120805301fc014802f0062160433d89688063503403f402980521dfc00189b101da00c4014877f0cb900c69158656805300c46308439087e00a4020832f0006451c07688e9210e046405480368083000c01788c90d3500a66308439087e000c4d880ed085a00c491590870e7e000c8a38559015207340148037806e3982018c02f000615643be86070b0615fc01880412cd2044439d86350c5e26c4a3b80ea808300c407685830efa000c0278655136248aa018c57f0b061df4164802f809a01fc017809921b62694053960a805f01fc2e7855900621fec6d481d5005e490c3be80cd0096049a017c02f006300c402688c9274e00ce21e82091d7900c646485cf00623a540b09199009a4e9c03f8003076a27a4471843d1d7a0be49cb92e500ee225c44c87e110b2202c142826100664ebc24f8041086a2db2020c5cf00fe491c08b8b6c806723242e78e950ab2105c01985850202045c0668189030e07a40a681510752026a018c8c902c2000c9d38d4b0027004c3c7843d04da0372017c5cf0006156427e4023863e0c7406a82fb1449000e0e08023000600bc3b280490ab22d7406d821c8047000c21f90ba80071d9402485590046000c08b80fb2ad90096069810c80472324024821f0062009406686070eca1564099858d01fe47d42d880ef0afa009430380cd00621814024960d00460714099811480474e9c099804523ea008c03282f88063009430280490c0e1e040188925216e57249cb82cb087a352c081829480630094303939700ae4e9c018820d1a9500c601286050092181c06687811d7a4e9c01893a3064e054c0cb81dd020601e481c806e8063054464b808900ee011c0874025919201c4012814308790096012803121dd009602483270ab25114a2f858b27264e9c20b805900f60174012862b1a9608343258899104201bc072878f008101760338d4b274e0c9c106878f00ba028203dd44500e304bc9c94067a74e0c9c0d78197041a017651888b9146d0166a22805780923af2001c7650092156418080b50b9e583400180568067105cb068064804f107c9d34005804e1b3c0024027a72601ec046805d0009008e73c81371b99004e19e826d02950016038939300f604cc009869b071e4e7492b830307661b3407c8027000a064c01140278606027492b81fd25d60ecc07c86cd0116035c46e9301269a019c0ca871f01c61e6a009c0c900f604cc1d99393221a03e48ac8033043e0114009861d2cba055c769401381924e9c0b08013000e)) (q (ReplayFast.packedGroup 5 0x3408384bd0306007c1c58371117a16e400380030026003c1db8cbd01720a9c97a88a11305003e00080110012003408384bd0306007c45e83710b72001c007878f010e29bc4e2841f1219004e000800d03061b340048011020e007c45e838b06e216e4003807d209621cc4108013002a1e3c0438953144d0056000800d0306007c1b8800914be01bc5034013800200341b88009020e22f42dc81830d9a01f456a83b9003e001c65e80b9032e1e3c51740118006098a002c0050019002e0008003001a001c005838b117a0dc400485b914424bdc0168004801f0004006838b06e2002445e85b914be290c510841f279d00364988000801300044508007035e050c3cc4005800a00240a140058002000c45e93b122ee0fac004838d023a0dc447585b904ca003414f8005137626d497a8055001e26fa002c00100060e3445e83710b7200140d7808506be015452f800f803e060a002c001000622f41c683710b7207746a4813f01e605b469e8d431a7e00142c7859309a2351c05b904502ce183c56b400d80020e340018265023a0dc447588bd0b72065c4db8a29141e07741538d49027e5612004c8a10001001e4ae8000800b0004220801f0a910006001807522b2004c08380071a9600840068371007e10f475e9159040e0c7c40f88710002008401f86cd033a044c03e93a72a4223340ad4001800e04740038d77004200fc00291590002155c0038d4b001a4e5c1b880090c1a00542ee819680030084006843d00021b5c01680e91946050a004d3970042456400680071a960dc401f8ebd087a081c18f881f0fc2205c4138001002e1e3c00881971ab6087c00781a5005a175c00440178186024c97c80a527d900463c78787032e1cc40414001800e0044010803f000a008401f8ebd22b20be400b80011a1e42dc04b80952772007405582771aae2c5401340118022352a00bcebd272e01dc17c400d800e008401f800d043e0084003803f002e00346378d77018e076475e9397034a2d1c03982f8802f008401f800d000e067410f4015a5f21e3c0614013800e352a006c0071a9610f4010803f001a081c75e400d8042003400983b90c1204ea009c43d01aa001c8ac8d712b21003621e80d5000e00343548d528023001c008400d8202456417c805326ce4e9a003c021002600fc0028015000e00ac00c8bab12a1001e00a80b5007e001cab6800d0f2e0c04acb8765207e1f041b5836701b60f4c03185a325d6126a003c023002a00fc1da80b500363a4400b800680370ed483880b5000e005ca0589cf247d001e21e80c9076a41c4003801b02c5008e06483b5016a255c00b80a302c6) (q (ReplayFast.packedGroup 1 0x60c0018005276a596a002c001001a000c0c1838b00120044003878f144e292ca1986d7005a0012003c0110006060c52186d70015000e00080110012) (ReplayFast.packedGroup 0 0x445081430002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34210 : (runProg 6 (evenMask 217) (s34210,get4 s34210 0) p34210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h64 h76 h84 h96 h107 h112 h116 h117 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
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
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34210 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z5056 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),(R Z6394 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2382 126),(R Z7246 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z286,Z3753,Z286,Z286⟩,⟨Z1088,Z5206,Z1088,Z1088⟩,⟨(R u4 Z1833 4),Z6904,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2663 u116 116),Z7412,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z440,Z4192,Z440,Z440⟩,⟨(R u121 Z1265 121),(R (R Z5493 u112 112) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1986 7),Z7037,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2863 117),Z7584,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4563 u112 112),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1409,(R Z5817 u112 112),Z1409,Z1409⟩,⟨Z2177,Z7133,Z2177,Z2177⟩,⟨(R u126 Z3209 126),Z7765,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3570,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z913 u84 84),(R (R Z5095 u84 84) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1734,(R Z6526 u116 116),Z1734,Z1734⟩,⟨(R (R Z2451 u112 112) u127 127),Z7266,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z3800,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1121,(R (R Z5297 u112 112) u127 127),Z1121,Z1121⟩,⟨Z1893,Z6925,Z1893,Z1893⟩,⟨Z2680,(R Z7472 u116 116),Z2680,Z2680⟩⟩,⟨⟨Z491,(R Z4286 u112 112),Z491,Z491⟩,⟨Z1315,Z5574,Z1315,Z1315⟩,⟨(R u71 Z2022 71),Z7053,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7613,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z695,(R (R Z4672 u112 112) u127 127),Z695,Z695⟩,⟨Z1490,Z5855,Z1490,Z1490⟩,⟨(R u107 Z2228 107),Z7163,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3328,Z7814,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),(R Z5138 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1759,Z6630,Z1759,Z1759⟩,⟨Z2560,Z7283,Z2560,Z2560⟩⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,⟨(R u7 Z1148 7),Z5361,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1928,Z6965,Z1928,Z1928⟩,⟨(R u117 Z2764 117),Z7503,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R Z4368 u127 127),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨Z1358,(R (R Z5692 u112 112) u127 127),Z1358,Z1358⟩,⟨Z2068,Z7076,Z2068,Z2068⟩,⟨(R u121 Z2961 121),(R Z7683 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4918 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1553,Z6126,Z1553,Z1553⟩,⟨Z2256,(R Z7200 u116 116),Z2256,Z2256⟩,⟨Z3386,(R Z7838 u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z3691,(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨Z1023,(R (R Z5173 u84 84) u112 112),Z1023,Z1023⟩,⟨(R u107 Z1802 107),Z6887,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2619,Z7309,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z370 71),(R Z4126 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1205,Z5406,Z1205,Z1205⟩,⟨Z1961,Z7003,Z1961,Z1961⟩,⟨Z2825,Z7546,Z2825,Z2825⟩⟩,⟨⟨Z632,(R Z4487 u112 112),Z632,Z632⟩,⟨Z1386,(R (R Z5737 u112 112) u127 127),Z1386,Z1386⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7096,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7739 u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z782 u32 32),Z4973,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u96 Z1635 96),(R Z6286 u116 116),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7222,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3533,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z877,(R Z5071 u84 84),Z877,Z877⟩,⟨(R u65 Z1695 65),Z6418,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2394 126),Z7250,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z290,Z3757,Z290,Z290⟩,⟨Z1103,(R Z5228 u112 112),Z1103,Z1103⟩,⟨(R u4 Z1838 4),Z6908,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2668,Z7440,Z2668,Z2668⟩⟩,⟨⟨Z459,(R Z4227 u112 112),Z459,Z459⟩,⟨(R u121 Z1274 121),(R Z5508 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1993 7),Z7041,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2884,Z7590,Z2884,Z2884⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4623 u112 112),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1424,(R (R Z5822 u112 112) u127 127),Z1424,Z1424⟩,⟨Z2186,Z7142,Z2186,Z2186⟩,⟨Z3231,Z7772,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z5105 u84 84),Z917,Z917⟩,⟨Z1743,Z6554,Z1743,Z1743⟩,⟨(R Z2476 u46 46),Z7271,(R Z2476 u46 46),(R Z2476 u46 46)⟩⟩,⟨⟨(R u71 Z320 71),Z3823,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1126,(R Z5302 u127 127),Z1126,Z1126⟩,⟨Z1898,Z6933,Z1898,Z1898⟩,⟨Z2684,(R Z7481 u116 116),Z2684,Z2684⟩⟩,⟨⟨Z531,(R Z4311 u127 127),Z531,Z531⟩,⟨Z1325,Z5658,Z1325,Z1325⟩,⟨Z2035,Z7059,Z2035,Z2035⟩,⟨(R u57 Z2941 57),Z7639,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z702,Z4722,Z702,Z702⟩,⟨(R Z1498 u125 125),(R Z5862 u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u107 Z2234 107),(R Z7170 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3355,(R Z7821 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u4 Z976 4),(R Z5146 u84 84),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1763,Z6650,Z1763,Z1763⟩,⟨(R Z2584 u58 58),Z7289,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z338 7),Z4060,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),Z5371,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1946 u46 46),Z6978,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7512,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),Z4384,(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨Z1369,(R Z5697 u127 127),Z1369,Z1369⟩,⟨(R Z2077 u112 112),(R Z7080 u116 116),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7695 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4927,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1578 u32 32),Z6154,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u12 Z2260 12),Z7205,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3424,(R Z7849 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3707,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,(R Z5178 u84 84),Z1051,Z1051⟩,⟨Z1818,Z6891,Z1818,Z1818⟩,⟨Z2635,Z7339,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z392 1),(R Z4136 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1210 96),(R Z5417 u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1966,Z7016,Z1966,Z1966⟩,⟨Z2834,Z7551,Z2834,Z2834⟩⟩,⟨⟨Z641,Z4506,Z641,Z641⟩,⟨Z1390,(R Z5751 u127 127),Z1390,Z1390⟩,⟨(R u121 Z2128 121),Z7104,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3089 64),(R Z7746 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z811,(R Z4995 u112 112),Z811,Z811⟩,⟨(R u96 Z1643 96),Z6314,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2326,Z7226,Z2326,Z2326⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R Z5078 u84 84),Z897,Z897⟩,⟨(R u65 Z1703 65),Z6466,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2409,(R Z7255 u116 116),Z2409,Z2409⟩⟩,⟨⟨Z295,Z3776,Z295,Z295⟩,⟨Z1108,Z5256,Z1108,Z1108⟩,⟨Z1855,Z6913,Z1855,Z1855⟩,⟨Z2672,Z7449,Z2672,Z2672⟩⟩,⟨⟨Z483,Z4256,Z483,Z483⟩,⟨(R u121 Z1280 121),Z5537,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2007 71),Z7045,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2897,Z7594,Z2897,Z2897⟩⟩,⟨⟨Z683,(R Z4655 u112 112),Z683,Z683⟩,⟨Z1447,(R Z5841 u112 112),Z1447,Z1447⟩,⟨(R u107 Z2219 107),(R Z7150 u116 116),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7797,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3608,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z941 u3 3),(R Z5127 u84 84),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1750,Z6574,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7275,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3833,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R Z5312 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u117 Z1903 117),Z6942,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2746 117),Z7490,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R Z540 u76 76),Z4332,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1337,(R Z5671 u127 127),Z1337,Z1337⟩,⟨Z2047,Z7067,Z2047,Z2047⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7650 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4732 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1535 126),(R Z5872 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2238 107),Z7190,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3373,Z7826,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u4 Z982 4),(R Z5152 u84 84),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z6682 u116 116),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2596,Z7293,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z342 7),Z4075,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),Z5376,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1951,(R Z6990 u116 116),Z1951,Z1951⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7522,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z609,(R Z4420 u127 127),Z609,Z609⟩,⟨Z1374,Z5705,Z1374,Z1374⟩,⟨(R Z2081 u112 112),Z7084,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z3019 57),Z7717,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4946,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u96 Z1582 96),Z6194,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u107 Z2271 107),Z7209,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3713,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1058 117),(R Z5184 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1822 4),Z6895,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2655,Z7378,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z421 65),(R Z4152 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1223 96),(R Z5457 u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1972,Z7021,Z1972,Z1972⟩,⟨(R Z2849 u53 53),Z7558,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z649,Z4515,Z649,Z649⟩,⟨Z1394,(R (R Z5773 u112 112) u127 127),Z1394,Z1394⟩,⟨(R (R Z2161 u46 46) u58 58),Z7110,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7752 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z5013,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6350,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2336,Z7231,Z2336,Z2336⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z909,(R Z5086 u84 84),Z909,Z909⟩,⟨Z1723,Z6502,Z1723,Z1723⟩,⟨(R Z2426 u43 43),Z7261,(R Z2426 u43 43),(R Z2426 u43 43)⟩⟩,⟨⟨(R u7 Z304 7),Z3783,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,Z5275,Z1114,Z1114⟩,⟨(R (R Z1868 u68 68) u116 116),Z6919,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2676,Z7464,Z2676,Z2676⟩⟩,⟨⟨(R Z487 u76 76),Z4271,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5549,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u71 Z2016 71),Z7049,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2920,Z7602,Z2920,Z2920⟩⟩,⟨⟨Z690,(R Z4667 u112 112),Z690,Z690⟩,⟨Z1478,(R Z5850 u112 112),Z1478,Z1478⟩,⟨(R u107 Z2223 107),(R Z7156 u116 116),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3319,Z7802,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3612,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z961,(R Z5133 u84 84),Z961,Z961⟩,⟨Z1755,Z6602,Z1755,Z1755⟩,⟨(R u121 Z2547 121),Z7279,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3862,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),Z5338,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u117 Z1914 117),Z6958,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2755 117),Z7497,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u12 Z552 12),(R Z4343 u112 112),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1341,(R Z5687 u112 112),Z1341,Z1341⟩,⟨Z2055,Z7072,Z2055,Z2055⟩,⟨(R u121 Z2953 121),Z7669,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4909 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z6074,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2242,Z7195,Z2242,Z2242⟩,⟨Z3380,(R Z7832 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3677,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u4 Z987 4),(R Z5167 u84 84),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1794,(R Z6710 u116 116),Z1794,Z1794⟩,⟨(R Z2610 u116 116),Z7300,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4091,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R Z5397 u112 112),Z1182,Z1182⟩,⟨Z1955,Z6995,Z1955,Z1955⟩,⟨(R u126 Z2813 126),(R Z7529 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z626,Z4482,Z626,Z626⟩,⟨Z1379,(R Z5716 u127 127),Z1379,Z1379⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7089,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3033 57),Z7729,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z754,(R Z4959 u112 112),Z754,Z754⟩,⟨Z1591,Z6218,Z1591,Z1591⟩,⟨Z2295,Z7214,Z2295,Z2295⟩,Z3446⟩⟩,⟨⟨⟨Z268,Z3738,Z268,Z268⟩,⟨Z1076,(R (R Z5191 u84 84) u127 127),Z1076,Z1076⟩,⟨(R u4 Z1827 4),(R Z6899 u116 116),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2659,Z7403,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4164 u84 84) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z5472 u127 127),Z1235,Z1235⟩,⟨Z1976,Z7027,Z1976,Z1976⟩,⟨(R u117 Z2854 117),Z7568,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z653,Z4543,Z653,Z653⟩,⟨(R u12 Z1402 12),(R Z5782 u127 127),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2169,Z7124,Z2169,Z2169⟩,⟨(R u126 Z3205 126),(R Z7757 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5020 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6374,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2345 u125 125),Z7237,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3527,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R Z5059 u84 84),Z859,Z859⟩,⟨(R u65 Z1689 65),Z6398,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2384 126),Z7247,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z287,Z3754,Z287,Z287⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5207 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u4 Z1834 4),Z6905,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2664 u116 116),Z7413,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u12 Z452 12),Z4211,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u121 Z1268 121),(R Z5498 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1987 7),Z7038,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2864 117),(R Z7586 u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4564 u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u12 Z1410 12),(R Z5818 u112 112),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2180,(R Z7135 u116 116),Z2180,Z2180⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7766 u116 116),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z914 u84 84),(R Z5096 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1739,Z6538,Z1739,Z1739⟩,⟨Z2459,Z7267,Z2459,Z2459⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3818,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1123,Z5298,Z1123,Z1123⟩,⟨(R Z1894 u53 53),Z6926,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2681,Z7473,Z2681,Z2681⟩⟩,⟨⟨(R Z492 u76 76),(R Z4287 u112 112),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1316,(R Z5580 u127 127),Z1316,Z1316⟩,⟨(R u71 Z2023 71),Z7054,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7616 u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z696,Z4683,Z696,Z696⟩,⟨(R Z1495 u125 125),(R Z5856 u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 Z2230 107),(R Z7165 u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3351,Z7818,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R (R Z5141 u84 84) u112 112),Z969,Z969⟩,⟨Z1760,Z6634,Z1760,Z1760⟩,⟨Z2576,(R Z7285 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z3881,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u7 Z1149 7),(R Z5362 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1931,(R Z6969 u116 116),Z1931,Z1931⟩,⟨(R (R u117 Z2766 117) u125 125),Z7506,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u12 (R u4 Z560 4) 12),Z4376,(R u12 (R u4 Z560 4) 12),(R u12 (R u4 Z560 4) 12)⟩,⟨Z1363,Z5693,Z1363,Z1363⟩,⟨Z2069,Z7077,Z2069,Z2069⟩,⟨(R u121 Z2962 121),Z7684,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4919 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1566,Z6130,Z1566,Z1566⟩,⟨(R u12 Z2257 12),Z7201,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3388,Z7839,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3692,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1044,(R (R Z5175 u84 84) u112 112),Z1044,Z1044⟩,⟨(R u107 Z1805 107),Z6888,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2620,Z7314,Z2620,Z2620⟩⟩,⟨⟨(R Z386 u68 68),(R Z4128 u84 84),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1206 u32 32),(R Z5407 u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z1962,Z7005,Z1962,Z1962⟩,⟨Z2830,Z7547,Z2830,Z2830⟩⟩,⟨⟨Z635,(R Z4488 u112 112),Z635,Z635⟩,⟨Z1387,Z5741,Z1387,Z1387⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7097,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3059 121),Z7741,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u96 Z787 96),Z4977,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u96 Z1637 96),Z6294,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2322,Z7223,Z2322,Z2322⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3534,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z879,(R (R Z5072 u84 84) u127 127),Z879,Z879⟩,⟨(R u65 Z1698 65),(R Z6442 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2396 u112 112),Z7252,(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨Z291,Z3759,Z291,Z291⟩,⟨Z1105,Z5233,Z1105,Z1105⟩,⟨Z1845,Z6910,Z1845,Z1845⟩,⟨Z2669,(R Z7442 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z472,(R Z4228 u112 112),Z472,Z472⟩,⟨(R u121 Z1276 121),(R Z5525 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1995 7),Z7042,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2885,Z7591,Z2885,Z2885⟩⟩,⟨⟨Z679,(R Z4624 u112 112),Z679,Z679⟩,⟨(R u96 Z1427 96),(R Z5831 u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2187,(R Z7143 u116 116),Z2187,Z2187⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7776,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,(R (R Z5108 u84 84) u112 112),Z926,Z926⟩,⟨Z1744,Z6558,Z1744,Z1744⟩,⟨Z2507,Z7272,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z321 71),Z3824,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1127,(R Z5306 u127 127),Z1127,Z1127⟩,⟨Z1899,Z6937,Z1899,Z1899⟩,⟨Z2685,(R Z7484 u116 116),Z2685,Z2685⟩⟩,⟨⟨(R u107 Z532 107),Z4316,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1326,Z5661,Z1326,Z1326⟩,⟨Z2041,Z7060,Z2041,Z2041⟩,⟨(R u57 Z2945 57),Z7643,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z703,(R Z4727 u127 127),Z703,Z703⟩,⟨(R Z1499 u125 125),Z5866,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2235 107),Z7183,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3357,Z7822,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z977,(R (R Z5147 u84 84) u127 127),Z977,Z977⟩,⟨Z1764,Z6658,Z1764,Z1764⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7290 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4064,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u71 Z1165 71),(R Z5372 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6979,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7513,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u12 (R u4 Z566 4) 12),Z4391,(R u12 (R u4 Z566 4) 12),(R u12 (R u4 Z566 4) 12)⟩,⟨Z1370,Z5699,Z1370,Z1370⟩,⟨(R Z2078 u112 112),Z7081,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7707,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4931,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1579,Z6174,Z1579,Z1579⟩,⟨(R u12 Z2261 12),Z7206,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3425,(R Z7851 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3708,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1053 117),(R Z5180 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1819,Z6892,Z1819,Z1819⟩,⟨Z2637,(R Z7360 u116 116),Z2637,Z2637⟩⟩,⟨⟨(R u1 Z398 1),(R Z4142 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1212,(R Z5447 u112 112),Z1212,Z1212⟩,⟨Z1968,Z7017,Z1968,Z1968⟩,⟨Z2842,Z7553,Z2842,Z2842⟩⟩,⟨⟨Z644,Z4508,Z644,Z644⟩,⟨Z1391,(R Z5752 u127 127),Z1391,Z1391⟩,⟨Z2136,(R Z7105 u116 116),Z2136,Z2136⟩,⟨(R Z3095 u58 58),Z7748,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u1 Z814 1),Z5000,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1644 96),Z6318,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2330,Z7227,Z2330,Z2330⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3548,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z899,(R (R Z5081 u84 84) u112 112),Z899,Z899⟩,⟨(R u65 Z1704 65),Z6478,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2411,Z7256,Z2411,Z2411⟩⟩,⟨⟨Z296,Z3778,Z296,Z296⟩,⟨Z1110,(R Z5257 u127 127),Z1110,Z1110⟩,⟨(R Z1865 u116 116),(R Z6915 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2673,(R Z7451 u116 116),Z2673,Z2673⟩⟩,⟨⟨Z484,Z4260,Z484,Z484⟩,⟨Z1282,Z5540,Z1282,Z1282⟩,⟨(R u71 Z2010 71),Z7046,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2907,(R Z7595 u116 116),Z2907,Z2907⟩⟩,⟨⟨Z685,(R Z4663 u112 112),Z685,Z685⟩,⟨Z1461,(R (R Z5842 u112 112) u127 127),Z1461,Z1461⟩,⟨(R u107 Z2220 107),Z7153,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7798,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3609,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z942 u3 3),(R Z5128 u84 84),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1752,Z6586,Z1752,Z1752⟩,⟨(R u121 Z2541 121),(R Z7276 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3854,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),Z5321,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u117 Z1905 117),Z6946,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2748 117),Z7491,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u12 Z547 12),Z4339,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1338,(R Z5680 u112 112),Z1338,Z1338⟩,⟨Z2048,Z7068,Z2048,Z2048⟩,⟨(R u121 Z2949 121),Z7663,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4904 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1536 126),Z6030,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u107 Z2239 107),Z7191,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3375,(R Z7828 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z983,(R Z5155 u84 84),Z983,Z983⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z6694 u116 116),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2605,Z7294,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z343 7),Z4079,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),Z5379,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1952,Z6992,Z1952,Z1952⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7523,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z620,Z4474,Z620,Z620⟩,⟨Z1375,(R Z5706 u127 127),Z1375,Z1375⟩,⟨(R Z2082 u112 112),Z7085,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z3020 57),Z7719,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4949,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u96 Z1584 96),Z6202,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u107 Z2276 107),Z7210,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3715,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1064 117),(R Z5185 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1824,Z6896,Z1824,Z1824⟩,⟨Z2656,(R Z7393 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z422 65),(R Z4160 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1224,Z5462,Z1224,Z1224⟩,⟨Z1973,Z7023,Z1973,Z1973⟩,⟨Z2850,(R Z7559 u116 116),Z2850,Z2850⟩⟩,⟨⟨Z650,Z4523,Z650,Z650⟩,⟨Z1396,Z5774,Z1396,Z1396⟩,⟨(R (R Z2162 u46 46) u58 58),Z7114,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z7753,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z5015,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6362,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2339,Z7232,Z2339,Z2339⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z910,(R (R Z5087 u84 84) u127 127),Z910,Z910⟩,⟨Z1724,Z6506,Z1724,Z1724⟩,⟨(R Z2427 u43 43),Z7262,(R Z2427 u43 43),(R Z2427 u43 43)⟩⟩,⟨⟨(R u7 Z306 7),Z3784,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1115,(R Z5276 u127 127),Z1115,Z1115⟩,⟨(R (R Z1869 u68 68) u116 116),Z6920,(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨Z2677,(R Z7466 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R Z488 u76 76),Z4275,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1312 u58 58),(R Z5550 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u71 Z2018 71),Z7050,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7605,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z691,(R Z4668 u112 112),Z691,Z691⟩,⟨Z1484,(R (R Z5851 u112 112) u127 127),Z1484,Z1484⟩,⟨(R u107 Z2224 107),Z7157,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3320,Z7808,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3613,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u84 84),(R Z5135 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1756,Z6614,Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z7280,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3864,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R Z5339 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1919,Z6959,Z1919,Z1919⟩,⟨(R u117 Z2757 117),Z7498,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4344 u112 112),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1346,(R Z5688 u112 112),Z1346,Z1346⟩,⟨Z2057,Z7073,Z2057,Z2057⟩,⟨(R u121 Z2955 121),Z7672,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4911 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1544 126),Z6086,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2253,Z7196,Z2253,Z2253⟩,⟨Z3382,Z7833,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3679,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u4 Z989 4),(R Z5170 u84 84),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u107 Z1796 107),Z6884,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2611,Z7303,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z364 71),(R Z4095 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1183,(R Z5401 u112 112),Z1183,Z1183⟩,⟨Z1956,Z6996,Z1956,Z1956⟩,⟨(R u126 Z2815 126),Z7533,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z628,Z4483,Z628,Z628⟩,⟨Z1381,(R Z5725 u112 112),Z1381,Z1381⟩,⟨(R u121 Z2115 121),Z7092,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),Z7736,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z758,Z4964,Z758,Z758⟩,⟨(R Z1605 u127 127),(R Z6226 u116 116),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2310,Z7216,Z2310,Z2310⟩,Z3447⟩⟩,⟨⟨⟨Z269,Z3741,Z269,Z269⟩,⟨Z1077,(R (R Z5192 u84 84) u127 127),Z1077,Z1077⟩,⟨(R u4 Z1828 4),Z6900,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2660 u116 116),Z7404,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4170 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z5481 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1977,(R Z7032 u116 116),Z1977,Z1977⟩,⟨(R u117 Z2855 117),Z7577,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z654,Z4547,Z654,Z654⟩,⟨Z1403,Z5786,Z1403,Z1403⟩,⟨Z2171,(R Z7126 u116 116),Z2171,Z2171⟩,⟨(R u126 Z3206 126),Z7759,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5029 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,Z6382,Z1659,Z1659⟩,⟨(R Z2346 u125 125),Z7241,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3530,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z5062 u84 84),Z864,Z864⟩,⟨(R u65 Z1692 65),Z6406,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2391 126),Z7248,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z288,Z3755,Z288,Z288⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5215 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u4 Z1836 4),Z6906,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2665,Z7418,Z2665,Z2665⟩⟩,⟨⟨(R u12 Z453 12),Z4216,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1270 121),(R Z5502 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1990 7),Z7039,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2876 u127 127),Z7588,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4587 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u12 Z1414 12),(R Z5820 u112 112),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2183,Z7138,Z2183,Z2183⟩,⟨(R u64 Z3220 64),(R Z7768 u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3574,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z915,(R Z5100 u84 84),Z915,Z915⟩,⟨Z1740,Z6542,Z1740,Z1740⟩,⟨(R u64 Z2462 64),Z7268,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u71 Z318 71),Z3821,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1124,Z5300,Z1124,Z1124⟩,⟨(R Z1895 u53 53),Z6928,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2682,Z7475,Z2682,Z2682⟩⟩,⟨⟨Z493,Z4292,Z493,Z493⟩,⟨Z1317,(R Z5586 u127 127),Z1317,Z1317⟩,⟨Z2024,Z7055,Z2024,Z2024⟩,⟨(R u57 Z2939 57),(R Z7625 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z699,Z4702,Z699,Z699⟩,⟨(R Z1496 u125 125),Z5860,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2232 107),(R Z7168 u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3352,Z7819,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,(R Z5142 u84 84),Z971,Z971⟩,⟨Z1761,Z6638,Z1761,Z1761⟩,⟨(R (R Z2581 u54 54) u58 58),Z7286,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4052 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z5366 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1937,Z6975,Z1937,Z1937⟩,⟨(R (R u117 Z2767 117) u125 125),Z7508,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),Z4380,(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨Z1364,Z5695,Z1364,Z1364⟩,⟨Z2072,Z7078,Z2072,Z2072⟩,⟨(R u121 Z2963 121),Z7690,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4920 u84 84) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1574 u32 32),Z6138,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u12 Z2258 12),Z7203,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3390,(R Z7844 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3694,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1046 u53 53),(R (R Z5176 u84 84) u112 112),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u107 Z1808 107),Z6889,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2623,Z7322,Z2623,Z2623⟩⟩,⟨⟨Z387,(R Z4130 u84 84),Z387,Z387⟩,⟨(R Z1207 u32 32),Z5415,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1963,Z7011,Z1963,Z1963⟩,⟨Z2831,Z7548,Z2831,Z2831⟩⟩,⟨⟨Z637,Z4490,Z637,Z637⟩,⟨Z1388,(R Z5746 u127 127),Z1388,Z1388⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7098,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7742,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u96 Z798 96),(R Z4978 u127 127),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u96 Z1638 96),Z6306,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2323,Z7224,Z2323,Z2323⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3545,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,(R Z5073 u84 84),Z882,Z882⟩,⟨(R u65 Z1700 65),Z6450,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2401,Z7253,Z2401,Z2401⟩⟩,⟨⟨Z293,Z3763,Z293,Z293⟩,⟨Z1106,(R Z5234 u127 127),Z1106,Z1106⟩,⟨Z1846,Z6911,Z1846,Z1846⟩,⟨Z2670,Z7445,Z2670,Z2670⟩⟩,⟨⟨Z473,Z4243,Z473,Z473⟩,⟨(R u121 Z1277 121),Z5530,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1996 7),Z7043,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2888,Z7592,Z2888,Z2888⟩⟩,⟨⟨Z680,Z4639,Z680,Z680⟩,⟨(R u96 Z1433 96),(R Z5837 u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u107 Z2216 107),Z7145,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7777,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z938 u3 3),(R Z5113 u84 84),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1746,(R Z6562 u116 116),Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z7273,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3825,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1128,Z5310,Z1128,Z1128⟩,⟨(R u117 Z1900 117),Z6938,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2686,Z7485,Z2686,Z2686⟩⟩,⟨⟨(R u107 Z535 107),Z4322,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1328,(R Z5665 u112 112),Z1328,Z1328⟩,⟨Z2042,Z7061,Z2042,Z2042⟩,⟨(R u57 Z2946 57),Z7645,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z704,(R Z4730 u127 127),Z704,Z704⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5867 u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u107 Z2236 107),(R Z7186 u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3359,Z7823,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u4 Z978 4),(R (R Z5150 u84 84) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z6666 u116 116),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7291,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4068,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u71 Z1167 71),Z5374,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6980 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7518,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z599,(R Z4396 u112 112),Z599,Z599⟩,⟨Z1372,Z5700,Z1372,Z1372⟩,⟨Z2079,Z7082,Z2079,Z2079⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7712,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4936 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 Z1580 96),Z6178,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u12 Z2262 12),Z7207,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3710,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,(R Z5181 u84 84),Z1054,Z1054⟩,⟨Z1820,Z6893,Z1820,Z1820⟩,⟨Z2651,Z7370,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z415 65),(R Z4148 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1217 96),Z5452,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1969,Z7018,Z1969,Z1969⟩,⟨Z2843,Z7556,Z2843,Z2843⟩⟩,⟨⟨Z646,(R Z4510 u127 127),Z646,Z646⟩,⟨Z1392,(R Z5769 u112 112),Z1392,Z1392⟩,⟨(R (R Z2157 u46 46) u58 58),Z7107,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3107,Z7749,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z817 1),(R Z5001 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1646 96),Z6334,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2332,Z7228,Z2332,Z2332⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3550,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z907,(R Z5082 u84 84),Z907,Z907⟩,⟨Z1706,(R Z6486 u116 116),Z1706,Z1706⟩,⟨(R Z2423 u43 43),Z7258,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨Z297,Z3780,Z297,Z297⟩,⟨Z1112,(R Z5267 u127 127),Z1112,Z1112⟩,⟨(R Z1866 u68 68),Z6916,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2674,Z7461,Z2674,Z2674⟩⟩,⟨⟨Z485,Z4266,Z485,Z485⟩,⟨Z1288,(R Z5541 u127 127),Z1288,Z1288⟩,⟨(R u71 Z2012 71),Z7047,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2908,Z7596,Z2908,Z2908⟩⟩,⟨⟨Z687,(R Z4664 u112 112),Z687,Z687⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5845 u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2221 107),Z7154,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7799,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3610,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z943 u3 3),(R (R Z5131 u84 84) u112 112),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1753,Z6590,Z1753,Z1753⟩,⟨(R u121 Z2542 121),Z7277,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3859,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),Z5325,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1908,Z6955,Z1908,Z1908⟩,⟨(R u117 Z2749 117),Z7492,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),Z4340,(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨Z1339,Z5685,Z1339,Z1339⟩,⟨Z2052,Z7069,Z2052,Z2052⟩,⟨(R u121 Z2951 121),Z7667,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4905 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6034,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u107 Z2240 107),Z7192,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3376,Z7829,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3670,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u4 Z984 4),(R (R Z5156 u84 84) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1791 u3 3) u43 43),Z6698,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨(R Z2607 u116 116),Z7298,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4083,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),Z5380,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1953,Z6993,Z1953,Z1953⟩,⟨(R u126 Z2809 126),Z7524,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z621,Z4475,Z621,Z621⟩,⟨Z1376,(R Z5707 u127 127),Z1376,Z1376⟩,⟨Z2083,Z7086,Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z7723,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4950,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u96 Z1585 96),Z6210,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2282,Z7211,Z2282,Z2282⟩,Z3443⟩⟩,⟨⟨⟨Z247,Z3733,Z247,Z247⟩,⟨(R u117 Z1067 117),(R (R Z5186 u84 84) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1825 4),Z6897,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2657,Z7398,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4162 u84 84) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1228 96),(R Z5466 u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1974,(R Z7025 u116 116),Z1974,Z1974⟩,⟨(R Z2851 u53 53),(R Z7562 u116 116),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z651,Z4531,Z651,Z651⟩,⟨(R u12 Z1397 12),Z5777,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2164,Z7118,Z2164,Z2164⟩,⟨(R (R Z3123 u116 116) u128 128),Z7754,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z5018,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u96 Z1656 96) u128 128),Z6366,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R Z2342 u125 125),Z7233,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z911 u84 84),(R Z5088 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1726,Z6518,Z1726,Z1726⟩,⟨(R u107 Z2438 107),(R Z7263 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u7 Z314 7),Z3789,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1118,(R Z5292 u112 112),Z1118,Z1118⟩,⟨(R (R Z1870 u68 68) u116 116),Z6923,(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨Z2678,Z7469,Z2678,Z2678⟩⟩,⟨⟨(R Z489 u76 76),Z4276,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5570 u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u71 Z2019 71),(R Z7051 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7607,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z692,(R (R Z4670 u112 112) u127 127),Z692,Z692⟩,⟨Z1485,(R (R Z5852 u112 112) u127 127),Z1485,Z1485⟩,⟨(R u107 Z2225 107),Z7159,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3322,(R Z7810 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3620,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z966 u84 84),(R Z5136 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1757,Z6618,Z1757,Z1757⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7281 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3866,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),Z5353,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1924,Z6960,Z1924,Z1924⟩,⟨(R u117 Z2758 117),(R Z7499 u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u12 (R u4 Z554 4) 12),Z4350,(R u12 (R u4 Z554 4) 12),(R u12 (R u4 Z554 4) 12)⟩,⟨Z1347,(R Z5690 u112 112),Z1347,Z1347⟩,⟨Z2059,Z7074,Z2059,Z2059⟩,⟨(R u121 Z2956 121),Z7674,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4914 u84 84) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1545 126),(R Z6094 u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2254,Z7197,Z2254,Z2254⟩,⟨Z3384,Z7834,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),Z3689,(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨(R u4 Z990 4),(R (R Z5171 u84 84) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1797,Z6885,Z1797,Z1797⟩,⟨(R Z2612 u116 116),(R Z7305 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4111,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1195,(R (R Z5402 u112 112) u127 127),Z1195,Z1195⟩,⟨Z1957,Z6997,Z1957,Z1957⟩,⟨(R u126 Z2816 126),Z7538,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z629,Z4484,Z629,Z629⟩,⟨Z1384,(R Z5733 u112 112),Z1384,Z1384⟩,⟨(R u121 Z2117 121),(R Z7093 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7737,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u12 Z771 12),(R Z4965 u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u96 Z1633 96),Z6230,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7217,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3449⟩⟩,⟨⟨⟨Z270,Z3750,Z270,Z270⟩,⟨Z1079,Z5198,Z1079,Z1079⟩,⟨Z1829,Z6902,Z1829,Z1829⟩,⟨(R Z2661 u116 116),Z7408,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4187 u84 84) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R Z5487 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1981 7),Z7033,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2857,Z7578,Z2857,Z2857⟩⟩,⟨⟨Z657,Z4559,Z657,Z657⟩,⟨(R u12 Z1404 12),(R Z5787 u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2173,Z7130,Z2173,Z2173⟩,⟨(R u126 Z3207 126),(R Z7761 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5040 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1663 1),Z6386,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2347 u125 125),Z7242,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3531,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z875,(R (R Z5066 u84 84) u112 112),Z875,Z875⟩,⟨(R u65 Z1694 65),Z6410,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2393 126),Z7249,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z289,Z3756,Z289,Z289⟩,⟨(R (R Z1102 u30 30) u54 54),Z5220,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u4 Z1837 4),Z6907,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2667,(R Z7421 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u12 Z456 12),Z4224,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u121 Z1271 121),(R Z5507 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1992 7),Z7040,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2878,Z7589,Z2878,Z2878⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4588 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 Z1421 96),(R Z5821 u112 112),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2185,Z7141,Z2185,Z2185⟩,⟨(R u64 Z3221 64),Z7769,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z916 u84 84),(R (R Z5101 u84 84) u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1741,Z6550,Z1741,Z1741⟩,⟨Z2463,(R Z7270 u116 116),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z319 71),Z3822,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1125,Z5301,Z1125,Z1125⟩,⟨(R Z1897 u53 53),Z6932,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2683,Z7479,Z2683,Z2683⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z4303,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1322,(R Z5656 u112 112),Z1322,Z1322⟩,⟨Z2030,Z7058,Z2030,Z2030⟩,⟨(R u57 Z2940 57),(R Z7628 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z701,(R Z4707 u127 127),Z701,Z701⟩,⟨(R Z1497 u125 125),(R Z5861 u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2233 107),Z7169,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3353,Z7820,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u4 Z973 4),(R Z5145 u84 84),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1762,(R Z6646 u116 116),Z1762,Z1762⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7288 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),Z4059,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),Z5368,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6976,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7509,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u12 (R u4 Z563 4) 12),Z4383,(R u12 (R u4 Z563 4) 12),(R u12 (R u4 Z563 4) 12)⟩,⟨Z1368,Z5696,Z1368,Z1368⟩,⟨Z2075,Z7079,Z2075,Z2075⟩,⟨(R (R u121 Z2964 121) u125 125),Z7693,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z736 71),Z4921,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1577 u32 32),Z6142,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2259,Z7204,Z2259,Z2259⟩,⟨Z3422,Z7845,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3696,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1049 u53 53),(R (R (R Z5177 u84 84) u112 112) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1814,Z6890,Z1814,Z1814⟩,⟨Z2632,Z7337,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z389 1),(R Z4131 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1208 u32 32),(R Z5416 u127 127),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1965,Z7012,Z1965,Z1965⟩,⟨Z2832,Z7549,Z2832,Z2832⟩⟩,⟨⟨Z638,Z4494,Z638,Z638⟩,⟨Z1389,Z5750,Z1389,Z1389⟩,⟨(R u121 Z2126 121),Z7103,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z7743,Z3071,Z3071⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z4994,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u96 Z1640 96),Z6310,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2325,(R Z7225 u116 116),Z2325,Z2325⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,(R Z5074 u84 84),Z895,Z895⟩,⟨(R u65 Z1701 65),Z6462,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2404,Z7254,Z2404,Z2404⟩⟩,⟨⟨Z294,Z3775,Z294,Z294⟩,⟨Z1107,(R Z5251 u112 112),Z1107,Z1107⟩,⟨Z1849,Z6912,Z1849,Z1849⟩,⟨Z2671,Z7446,Z2671,Z2671⟩⟩,⟨⟨Z476,(R Z4252 u127 127),Z476,Z476⟩,⟨(R u121 Z1279 121),(R Z5535 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1997 7),Z7044,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u64 Z2895 64),Z7593,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z682,(R Z4651 u112 112),Z682,Z682⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5838 u112 112),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u107 Z2217 107),Z7148,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7792 u116 116),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z940 u3 3),(R (R Z5114 u84 84) u127 127),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1749,Z6570,Z1749,Z1749⟩,⟨(R u121 Z2535 121),Z7274,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3830,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,(R Z5311 u127 127),Z1129,Z1129⟩,⟨Z1902,Z6939,Z1902,Z1902⟩,⟨Z2692,Z7489,Z2692,Z2692⟩⟩,⟨⟨(R u107 Z538 107),Z4331,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1336,Z5670,Z1336,Z1336⟩,⟨Z2044,Z7064,Z2044,Z2044⟩,⟨(R u57 Z2947 57),Z7648,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z705,(R Z4731 u127 127),Z705,Z705⟩,⟨(R u126 Z1533 126),(R Z5868 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u107 Z2237 107),Z7189,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3372,(R Z7825 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u4 Z980 4),(R Z5151 u84 84),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1788 u3 3),Z6674,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2593,(R Z7292 u116 116),Z2593,Z2593⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4074,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u71 Z1169 71),(R Z5375 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6988,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7520 u116 116),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z603,Z4411,Z603,Z603⟩,⟨Z1373,(R Z5701 u127 127),Z1373,Z1373⟩,⟨(R Z2080 u112 112),Z7083,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7714,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4944,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 Z1581 96),Z6186,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u107 Z2270 107),Z7208,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3428⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3712,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1056 117),(R (R Z5182 u84 84) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1821,Z6894,Z1821,Z1821⟩,⟨Z2652,Z7377,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z418 65),(R Z4150 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1222 96),(R Z5453 u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1971,(R Z7020 u116 116),Z1971,Z1971⟩,⟨(R Z2848 u53 53),Z7557,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z647,(R Z4512 u127 127),Z647,Z647⟩,⟨Z1393,(R Z5772 u112 112),Z1393,Z1393⟩,⟨(R (R Z2159 u46 46) u58 58),Z7108,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7750,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5011 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 Z1649 96),(R Z6342 u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2334,Z7229,Z2334,Z2334⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,(R Z5085 u84 84),Z908,Z908⟩,⟨Z1712,Z6498,Z1712,Z1712⟩,⟨Z2425,Z7260,Z2425,Z2425⟩⟩,⟨⟨Z298,Z3782,Z298,Z298⟩,⟨Z1113,Z5271,Z1113,Z1113⟩,⟨(R (R Z1867 u68 68) u116 116),Z6918,(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨Z2675,Z7463,Z2675,Z2675⟩⟩,⟨⟨Z486,Z4267,Z486,Z486⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5544 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u71 Z2013 71),Z7048,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2914,Z7601,Z2914,Z2914⟩⟩,⟨⟨Z689,(R Z4666 u112 112),Z689,Z689⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5846 u112 112) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2222 107),Z7155,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3318,(R Z7801 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3611,Z35,Z35⟩,⟨Z958,(R Z5132 u84 84),Z958,Z958⟩,⟨Z1754,(R Z6594 u116 116),Z1754,Z1754⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7278,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3861,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R Z5326 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u117 Z1911 117),(R Z6957 u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2751 117),Z7496,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R Z4342 u112 112),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨Z1340,(R Z5686 u127 127),Z1340,Z1340⟩,⟨Z2053,Z7071,Z2053,Z2053⟩,⟨(R u121 Z2952 121),Z7668,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4907 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6058,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u107 Z2241 107),Z7194,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3378,Z7831,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3675,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u4 Z986 4),(R (R Z5165 u84 84) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u107 Z1793 107),(R Z6702 u116 116),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2608 u116 116),Z7299,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4084,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R Z5381 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1954,Z6994,Z1954,Z1954⟩,⟨(R u126 Z2812 126),Z7527,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z625,Z4476,Z625,Z625⟩,⟨Z1378,Z5715,Z1378,Z1378⟩,⟨(R u57 Z2089 57),Z7087,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),(R Z7728 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4951 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1590,Z6214,Z1590,Z1590⟩,⟨(R (R Z2294 u76 76) u112 112),Z7212,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3445⟩⟩,⟨⟨⟨Z267,Z3737,Z267,Z267⟩,⟨Z1070,(R Z5190 u84 84),Z1070,Z1070⟩,⟨Z1826,Z6898,Z1826,Z1826⟩,⟨Z2658,Z7402,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4163 u84 84) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1231 u84 84),Z5471,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z1975,Z7026,Z1975,Z1975⟩,⟨(R u117 Z2852 117),Z7563,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z652,Z4542,Z652,Z652⟩,⟨Z1398,(R Z5778 u127 127),Z1398,Z1398⟩,⟨Z2166,Z7120,Z2166,Z2166⟩,⟨(R u126 Z3204 126),Z7755,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z847 65),Z5019,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6370,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2344 u125 125),Z7234,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z912 u84 84),(R Z5090 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1729,Z6522,Z1729,Z1729⟩,⟨(R u107 Z2440 107),Z7265,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u7 Z315 7),Z3799,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1119,(R Z5296 u112 112),Z1119,Z1119⟩,⟨Z1871,Z6924,Z1871,Z1871⟩,⟨Z2679,Z7470,Z2679,Z2679⟩⟩,⟨⟨(R Z490 u76 76),Z4283,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5571 u112 112) u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u71 Z2021 71),Z7052,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2928 u128 128),Z7608,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z693,(R (R Z4671 u112 112) u127 127),Z693,Z693⟩,⟨Z1487,Z5854,Z1487,Z1487⟩,⟨(R u107 Z2226 107),(R Z7161 u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3326,(R Z7813 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3633,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z967 u84 84),(R (R Z5137 u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1758,(R Z6622 u116 116),Z1758,Z1758⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7282,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z333 71),Z3868,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),(R Z5356 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1925,Z6961,Z1925,Z1925⟩,⟨(R u117 Z2761 117),Z7500,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R Z4367 u127 127),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨Z1349,(R Z5691 u112 112),Z1349,Z1349⟩,⟨Z2062,Z7075,Z2062,Z2062⟩,⟨(R u121 Z2957 121),Z7678,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4915 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1546 126),Z6114,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u12 Z2255 12),Z7198,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3385,Z7837,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),Z3690,(R u12 (R u4 Z159 4) 12),(R u12 (R u4 Z159 4) 12)⟩,⟨Z992,(R (R Z5172 u84 84) u112 112),Z992,Z992⟩,⟨(R u107 Z1799 107),Z6886,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2613,Z7308,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z369 71),(R Z4119 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1203 u32 32),Z5405,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1959,(R Z6999 u116 116),Z1959,Z1959⟩,⟨(R u126 Z2818 126),Z7541,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z631,(R Z4486 u112 112),Z631,Z631⟩,⟨Z1385,(R Z5736 u112 112),Z1385,Z1385⟩,⟨(R u121 Z2119 121),Z7094,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),Z7738,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z773,(R Z4972 u112 112),Z773,Z773⟩,⟨(R u96 Z1634 96),Z6250,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7218,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3454⟩⟩,⟨⟨⟨Z285,Z3752,Z285,Z285⟩,⟨Z1082,(R Z5201 u112 112),Z1082,Z1082⟩,⟨(R u4 Z1831 4),Z6903,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2662 u116 116),Z7410,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z436,(R (R Z4188 u84 84) u127 127),Z436,Z436⟩,⟨(R u57 Z1248 57),(R Z5492 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1984 7),(R Z7036 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2858,Z7583,Z2858,Z2858⟩⟩,⟨⟨Z663,Z4560,Z663,Z663⟩,⟨(R u12 Z1408 12),(R Z5788 u127 127),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2175,Z7132,Z2175,Z2175⟩,⟨(R u126 Z3208 126),(R Z7764 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5041 u112 112) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),Z6390,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2380 126),Z7244,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3522⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34210 ok34210)
