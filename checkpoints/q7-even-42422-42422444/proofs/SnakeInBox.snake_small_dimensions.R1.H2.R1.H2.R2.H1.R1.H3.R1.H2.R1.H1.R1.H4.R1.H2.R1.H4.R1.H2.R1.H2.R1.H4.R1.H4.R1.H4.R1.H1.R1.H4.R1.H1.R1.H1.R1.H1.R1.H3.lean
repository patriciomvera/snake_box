import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s40388 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408183) (lf 720658410730946582) (lf 155653)) (node (lf 12013854883) (lf 918817891968090136) (lf 12013854883) (lf 12013854883)) (node (lf 55531042054213) (lf 9150503894947532996662) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 1130507969201946632) (lf 15504023779) (lf 15504023779))) (node (node (lf 1663115) (lf 3318163) (lf 7231979448788838760480) (lf 1663115)) (node (lf 8633913990596238000266) (lf 6715425576528734748700) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57730333810761) (lf 1008916274136809536) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407411962059) (lf 1130534359763107882) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117110136316053) (lf 837764098019508268) (lf 999890383721447462) (lf 117110136316053)) (node (lf 103915996995733) (lf 918828887084367916) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728595) (lf 8412634141893413404744) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 828737103596027912) (lf 2023635) (lf 2023635))) (node (node (lf 828750302635262088) (lf 1008926172627337306) (lf 909831584239665214) (lf 828750302635262088)) (node (lf 1531963) (lf 8412616116499787612212) (lf 1531963) (lf 1531963)) (node (lf 53332287332425) (lf 1035944470984310868) (lf 53332287332425) (lf 53332287332425)) (node (lf 991297) (lf 7305703363693911605260) (lf 991297) (lf 991297)))) (node (node (node (lf 1204363) (lf 3195205) (lf 7305766419586253045782) (lf 1204363)) (node (lf 12148121765) (lf 8633977029991542095896) (lf 12148121765) (lf 12148121765)) (node (lf 125907571875973) (lf 8634112154473037873206) (lf 125907571875973) (lf 125907571875973)) (node (lf 1603338648727093284) (lf 134700107235348) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 7527046280383705464964) (lf 3359083) (lf 792723701350400036) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 1035913683047809052) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1486246157188956235) (lf 112158642372672) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 15906676941) (lf 134703328460868) (lf 15906676941) (lf 15906676941))) (node (node (lf 1252047979033067543) (lf 1116991672695062580) (lf 8781505956480817807402) (lf 1252047979033067543)) (node (lf 93696104730989123407855638) (lf 8412670155297269645356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 46734814781461) (lf 9150593976835685220424) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 891787498916200456) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236565) (lf 1117019160754192486) (lf 107758045757508) (lf 18143888236565)) (node (lf 9224227823600260169882) (lf 8486484157588052852788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909840411) (lf 8634112172065223917654) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 891789699013197836) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 6272613645666841002010) (lf 4630683653)) (node (lf 15503515811) (lf 954846692342661144) (lf 15503515811) (lf 15503515811)) (node (lf 1468229559387742274) (lf 1035930175722225722) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 131407143526599) (lf 137999044771866) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1204243) (lf 3449251) (lf 909817290588504100) (lf 1204243)) (node (lf 1450033) (lf 8412724189696705167388) (lf 1450033) (lf 1450033)) (node (lf 8634058124478159274122) (lf 1117010363385823296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192058063) (lf 7305577260705321746440) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 18143619768329) (lf 1053944576715079738) (lf 96762929479728) (lf 18143619768329)) (node (lf 135801968320663) (lf 1080958477025542188) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232775720983) (lf 8043744298613848326220) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147481) (lf 7010429357724455305228) (lf 8121147481) (lf 8121147481))) (node (node (lf 103914654638221) (lf 8633778871607937433624) (lf 1071967769371410506) (lf 103914654638221)) (node (lf 11732696719620923932726) (lf 9150666023434607001652) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 69825498701911) (lf 1080983765792981082) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408153) (lf 6272613642368306118676) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3408215) (lf 8781505947684724785178) (lf 1122313)) (node (lf 96768164659336) (lf 9150593950447406153752) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535120453701) (lf 981886981804605498) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642343) (lf 1130514568285077542) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 29139004497941) (lf 954846693215076376) (lf 828753597881057318) (lf 29139004497941)) (node (lf 12148170915) (lf 7527082324569524437036) (lf 12148170915) (lf 12148170915)) (node (lf 129756131000460) (lf 1053967664244621376) (lf 129756131000460) (lf 129756131000460)) (node (lf 132507124990128) (lf 7305649318299359805448) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 84628054252200188107210772) (lf 136348770959424) (lf 999900278654959672) (lf 84628054252200188107210772)) (node (lf 66524279119897) (lf 837768495193604148) (lf 66524279119897) (lf 66524279119897)) (node (lf 1108007568553951430) (lf 8486466160781729382484) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056381) (lf 7010456379322219577356) (lf 2056381) (lf 2056381))) (node (node (lf 88521223381137) (lf 7527082313574408159256) (lf 88521223381137) (lf 88521223381137)) (node (lf 5033730115) (lf 954863182198341686) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018385) (lf 9150639028225121796196) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227941) (lf 855765298430066708) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548883) (lf 3277113) (lf 6789149499130388987926) (lf 548883)) (node (lf 8338730055520019054755) (lf 1008889885857677336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115941660810297348) (lf 954863185017077814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772475619) (lf 1130534357481406472) (lf 15772475619) (lf 15772475619))) (node (node (lf 1207006483456303108) (lf 3391845) (lf 999887084515426336) (lf 1207006483456303108)) (node (lf 26941055131661) (lf 810733703289798684) (lf 26941055131661) (lf 26941055131661)) (node (lf 110514274869385) (lf 1080973869248479296) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234498250) (lf 134702523154488) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 117110136283269) (lf 981879286095626284) (lf 7305703380186586021930) (lf 117110136283269)) (node (lf 103915996881045) (lf 1008900880973955116) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839151123) (lf 8265096218100487585864) (lf 5839151123) (lf 5839151123)) (node (lf 2056371) (lf 7305766411889671651336) (lf 2056371) (lf 2056371))) (node (node (lf 1270064574820999186) (lf 1117012563684425818) (lf 999903577189777470) (lf 1270064574820999186)) (node (lf 1414162721943142426) (lf 7822338320538517733428) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 48933972287513) (lf 1080980467258097748) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162371) (lf 828739303156154380) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3162439) (lf 7453367393773962166294) (lf 1597587)) (node (lf 15369412773) (lf 7896125281440327368728) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182341) (lf 9150639002936354357302) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099008066820260004) (lf 1130514567211335702) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1187975) (lf 3506539) (lf 7231979450987862016036) (lf 1187975)) (node (lf 8707709974640019669132) (lf 85770363207708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129206509478091) (lf 1026937269984591936) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 16442392656) (lf 1957999) (lf 1957999))) (node (node (lf 118209782161559) (lf 100064886784054) (lf 8781532978078582079530) (lf 118209782161559)) (node (lf 101717107957927) (lf 963864886713696300) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544182333624451366932) (lf 9150611991234194735176) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523800631) (lf 74773770665992) (lf 8523800631) (lf 8523800631))) (node (node (lf 10477894764999764770828) (lf 128652189614186) (lf 909835983359918150) (lf 10477894764999764770828)) (node (lf 12685058221) (lf 8486511179185817124916) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066955) (lf 9150666042126304673878) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260685) (lf 1071933684510818316) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074084997) (lf 3211601) (lf 7010510430214329516058) (lf 11074084997)) (node (lf 11879637157) (lf 8486466127796380549144) (lf 11879637157) (lf 11879637157)) (node (lf 118211393167559) (lf 102263037624378) (lf 118211393167559) (lf 118211393167559)) (node (lf 135805726941351) (lf 1130496975696117792) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10134659219) (lf 3219847) (lf 7010528451209908797478) (lf 10134659219)) (node (lf 1369155863667154988) (lf 9150593952646429409308) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 42336231399437) (lf 1035947767908483136) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957436268750) (lf 6789077433839769534472) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 48929945346057) (lf 109960223064128) (lf 7453340390867895566392) (lf 48929945346057)) (node (lf 9076626847213796245654) (lf 7822239241346715402292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151174) (lf 1008918475173527628) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8120901689) (lf 666609716033650700) (lf 8120901689) (lf 8120901689))) (node (node (lf 846764701413228684) (lf 6715389545532692463640) (lf 1071978764487606352) (lf 846764701413228684)) (node (lf 1564854) (lf 7527109351664846848054) (lf 1564854) (lf 1564854)) (node (lf 1576329145255452762) (lf 1026943868799320160) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3326235) (lf 8781370836397368541204) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1188989885655097348) (lf 3211609) (lf 84669375381530) (lf 1188989885655097348)) (node (lf 1400875) (lf 1026904286380720152) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 1026922978078392378) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129454227529) (lf 1130534359494672422) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 83417800140907063963435012) (lf 83572212875288) (lf 7453340380972290916390) (lf 83417800140907063963435012)) (node (lf 12282388627) (lf 9150395803058917769260) (lf 12282388627) (lf 12282388627)) (node (lf 14966972615) (lf 1053968763756265536) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 6789149491433807593480) (lf 974931) (lf 974931))) (node (node (lf 101715094462613) (lf 1117002667811340360) (lf 1071957873766760504) (lf 101715094462613)) (node (lf 11511308769138242387992) (lf 963869282075672628) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1108007568553853078) (lf 981901275455766612) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 137455329968316) (lf 7010501415318493364236) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 88521156264080) (lf 6863008534118911098904) (lf 88521156264080) (lf 88521156264080)) (node (lf 14161584323) (lf 1026920777310011446) (lf 14161584323) (lf 14161584323)) (node (lf 6510288977) (lf 9150639029324633423974) (lf 6510288977) (lf 6510288977)) (node (lf 3440941) (lf 882786896731209748) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 6494019608349008805910) (lf 1138821)) (node (lf 10773348923200854310916) (lf 1080947480969347096) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289283) (lf 8855419040162426601526) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442787) (lf 1130488178260787212) (lf 15772442787) (lf 15772442787))) (node (node (lf 95118293082253) (lf 3539301) (lf 7010510435711887654948) (lf 95118293082253)) (node (lf 1351106279510458380) (lf 819740902544556060) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 110514207752328) (lf 963882476215304256) (lf 110514207752328) (lf 110514207752328)) (node (lf 9224444022773874507946) (lf 1130511271360757822) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 7822230218758660702340) (lf 1116987274916986924) (lf 828755795830571050) (lf 7822230218758660702340)) (node (lf 9002857884217955877012) (lf 1080958476085624876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 8265105225299742343240) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056518695862450) (lf 855758702970912776) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120409073885339) (lf 1117015862219309152) (lf 1071961172301512766) (lf 120409073885339)) (node (lf 105015911276715) (lf 918833288486420532) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769369) (lf 9150566962934502342742) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326211) (lf 855760900920426508) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3293511) (lf 891795196571336726) (lf 872488965)) (node (lf 125905692565637) (lf 9150503878454858579992) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 1116992771602710582) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1130496975293464602) (lf 1892455) (lf 1892455))) (node (node (lf 113259362467974) (lf 3359091) (lf 882795692287361060) (lf 113259362467974)) (node (lf 516145) (lf 7896161312436369653788) (lf 516145) (lf 516145)) (node (lf 120410416439491) (lf 1117009263874179136) (lf 120410416439491) (lf 120410416439491)) (node (lf 7584211047) (lf 6789032397843495747592) (lf 7584211047) (lf 7584211047))) (node (node (lf 7896026202252887867526) (lf 1080963975456096310) (lf 7010591507102250238000) (lf 7896026202252887867526)) (node (lf 135802505339063) (lf 9150593961442522431532) (lf 135802505339063) (lf 135802505339063)) (node (lf 134154714497220) (lf 1035937873914544200) (lf 134154714497220) (lf 134154714497220)) (node (lf 16712130791) (lf 5534689831825006821388) (lf 16712130791) (lf 16712130791))) (node (node (lf 1279039888305586188) (lf 136348771008632) (lf 1071965570347958342) (lf 1279039888305586188)) (node (lf 1564735) (lf 1026919679543509044) (lf 1564735) (lf 1564735)) (node (lf 1126021967331868874) (lf 9150593986731289870426) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227925) (lf 6789077440436839301140) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221601413) (lf 3342673) (lf 8781415875692177211418) (lf 13221601413)) (node (lf 11879637129) (lf 8265123213309972791320) (lf 11879637129) (lf 11879637129)) (node (lf 127008023044291) (lf 8633995063081749282874) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720846502) (lf 1130525563267301412) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10403111059) (lf 3408255) (lf 6789194543922755797030) (lf 10403111059)) (node (lf 16174686353) (lf 9150620974244193681436) (lf 16174686353) (lf 16174686353)) (node (lf 130305886871749) (lf 119855223881792) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856913489) (lf 675614716802023432) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 48930482233365) (lf 117657073008704) (lf 882806687940509752) (lf 48930482233365)) (node (lf 35737953558581) (lf 8633895980591412068404) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038389123694614) (lf 1026932873683042380) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905708437688) (lf 8781316788803793485836) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 35736342732825) (lf 8264916047727113371672) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356162593) (lf 8264979114614571089974) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025162959) (lf 9150639026026098540640) (lf 123710025162959) (lf 123710025162959)) (node (lf 3490077) (lf 738671708655091732) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10268844169) (lf 3359067) (lf 747685506053357600) (lf 10268844169)) (node (lf 7181131819) (lf 9150638986443679940632) (lf 7181131819) (lf 7181131819)) (node (lf 48933166964745) (lf 8855491099955487916090) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196226605860044872) (lf 1130511270018580522) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 117108257235091) (lf 85771235622940) (lf 8781505954281794551846) (lf 117108257235091)) (node (lf 1482805) (lf 7896026213243641315372) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 1080992560946430016) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 8781397851398063046664) (lf 679987) (lf 679987))) (node (node (lf 101715631349909) (lf 981896878281670732) (lf 882809987549134910) (lf 101715631349909)) (node (lf 12416639129) (lf 1035926877187342388) (lf 12416639129) (lf 12416639129)) (node (lf 66526426882133) (lf 9150593983432754987092) (lf 66526426882133) (lf 66526426882133)) (node (lf 69826438225983) (lf 738667311682322444) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 123156108083344) (lf 7896026202248525037592) (lf 123156108083344) (lf 123156108083344)) (node (lf 15235342531) (lf 1116992771199598646) (lf 15235342531) (lf 15235342531)) (node (lf 15101313184) (lf 9150666053121420951658) (lf 15101313184) (lf 15101313184)) (node (lf 3309873) (lf 909808493958610964) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 7453313350578433622038) (lf 1138823)) (node (lf 15369281699) (lf 7822320290746845429784) (lf 15369281699) (lf 15369281699)) (node (lf 125907840344261) (lf 1008906380545622070) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139018789) (lf 134699570364428) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112711552835717) (lf 3457383) (lf 765702102512386084) (lf 112711552835717)) (node (lf 97318390292621) (lf 954848888547180572) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829979623499) (lf 1035940071326974016) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726061) (lf 138001460691006) (lf 15906726061) (lf 15906726061))) (node (node (lf 47832447000599) (lf 98965375156276) (lf 7305766430581369323562) (lf 47832447000599)) (node (lf 34638441930775) (lf 900814491930394668) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698569923) (lf 981894678385999944) (lf 14698569923) (lf 14698569923)) (node (lf 2007221) (lf 882780299661443080) (lf 2007221) (lf 2007221))) (node (node (lf 981886983818403978) (lf 125353654730852) (lf 891820484265033796) (lf 981886983818403978)) (node (lf 9224227824150620029098) (lf 9150539922645040398388) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103972048106303450790821912) (lf 9150593984532266614870) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3211529) (lf 882782498684698636) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 999881586957287446) (lf 1409392645)) (node (lf 56628540137507) (lf 8412670144302153367576) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687899719) (lf 963872580610555962) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 1130512368456482842) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10805715081) (lf 3252619) (lf 8781532974780047196196) (lf 10805715081)) (node (lf 909355) (lf 954848891365916700) (lf 909355) (lf 909355)) (node (lf 8043708269824413548682) (lf 1026938369496236096) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735143) (lf 5903624711100845686792) (lf 8523735143) (lf 8523735143))) (node (node (lf 18143619768341) (lf 963872584167505978) (lf 855780692129726512) (lf 18143619768341)) (node (lf 105015642841239) (lf 9150620983040286703660) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761367) (lf 1117002667207360584) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 6124985642184786214924) (lf 16577781943) (lf 16577781943))) (node (node (lf 86322065875085) (lf 702645109048705048) (lf 999907975907491910) (lf 86322065875085)) (node (lf 69823350956087) (lf 1035926878798266420) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956382669815962) (lf 1035947769519194202) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227927) (lf 6272586620770541846548) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122439) (lf 3473749) (lf 7231979445490303877146) (lf 1122439)) (node (lf 12416491657) (lf 8412724187497681911832) (lf 12416491657) (lf 12416491657)) (node (lf 8486466154191170060422) (lf 954865384040333370) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 1103483074916057126) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161240211) (lf 819738704393715736) (lf 7453313359374526644262) (lf 14161240211)) (node (lf 3959857203) (lf 1080949680932519964) (lf 3959857203) (lf 3959857203)) (node (lf 129756131049668) (lf 1080987063388209216) (lf 129756131049668) (lf 129756131049668)) (node (lf 62129454063665) (lf 6789122469836043321352) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 31338296188937) (lf 126453166161984) (lf 909828285704781880) (lf 31338296188937)) (node (lf 66524816023607) (lf 837768491032854580) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804653068487) (lf 1053954471447314508) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056427) (lf 7231799293808627335180) (lf 2056427) (lf 2056427))) (node (node (lf 1297071879269613592) (lf 6715425574329711493144) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 4362477601) (lf 9150422830154240180278) (lf 4362477601) (lf 4362477601)) (node (lf 123160269373646) (lf 1117015861346893920) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244321) (lf 792714903646765076) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7379382255801213173892) (lf 3162463) (lf 7010591498306157215776) (lf 7379382255801213173892)) (node (lf 129205167022243) (lf 1116976278928293912) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535120437257) (lf 918844280247222336) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545429098570) (lf 138000118513706) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 99516339658901) (lf 1116978478823964700) (lf 891803992664358950) (lf 99516339658901)) (node (lf 1387139475112869908) (lf 837764092986343468) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1513271052884082760) (lf 131949851967552) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 2007251) (lf 6789194527430081380360) (lf 2007251) (lf 2007251))) (node (node (lf 720660063086346376) (lf 1117009265149542484) (lf 8191246185913173721150) (lf 720660063086346376)) (node (lf 16711622837) (lf 98964502741044) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348761) (lf 9150611997831264501844) (lf 53332287348761) (lf 53332287348761)) (node (lf 1040481) (lf 7305676342096147333132) (lf 1040481) (lf 1040481))) (node (node (lf 11476967587) (lf 837753097870065688) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 9150485880549023481910) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 1130488177992351752) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 7010456384819777716246) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 6272631657866327261206) (lf 286725)) (node (lf 15235080355) (lf 954846689523925016) (lf 15235080355) (lf 15235080355)) (node (lf 55531042086981) (lf 918834387998048310) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772459235) (lf 137997836812296) (lf 15772459235) (lf 15772459235))) (node (node (lf 1155085) (lf 3342687) (lf 855771895499833376) (lf 1155085)) (node (lf 1053944578863022218) (lf 810733699129049116) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48933703852041) (lf 1026930672914726976) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411962027) (lf 1130507971886301232) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 99516339626117) (lf 94567328645164) (lf 8781650069469870669862) (lf 99516339626117)) (node (lf 99517816152213) (lf 954857684640202796) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 8486421118188385828936) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 828737104132898824) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 1035947770391609434) (lf 8191264200311683235902) (lf 1269787)) (node (lf 34638576050203) (lf 8855337974269622157364) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769429) (lf 9150639019429028773972) (lf 66526963769429) (lf 66526963769429)) (node (lf 925793) (lf 792710506137124876) (lf 925793) (lf 925793)))) (node (node (node (lf 1335435) (lf 3227973) (lf 7453340372176197894166) (lf 1335435)) (node (lf 11611185285) (lf 8855337958876459368472) (lf 11611185285) (lf 11611185285)) (node (lf 125908377247941) (lf 8855473083357955145782) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909316706469) (lf 1130488178931875862) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046286980976582794) (lf 3391851) (lf 7010591500505180471332) (lf 7527046286980976582794)) (node (lf 8707709976289488486564) (lf 1053928081825726492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1486246157188948034) (lf 963886874261880896) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 15906676909) (lf 138001997561926) (lf 15906676909) (lf 15906676909))) (node (node (lf 1252047979033059346) (lf 1116991672963498036) (lf 7453367404769078444074) (lf 1252047979033059346)) (node (lf 93696104703966975552176150) (lf 9150539918246993887276) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48933972254741) (lf 1008916276150272072) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 891787499989942280) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888236557) (lf 126453166358630) (lf 107759119499332) (lf 18143888236557)) (node (lf 12685107381) (lf 9150566944242804670516) (lf 12685107381) (lf 12685107381)) (node (lf 1558297154224275530) (lf 9150621006130030886998) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178765) (lf 909804096448970764) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 7010483408616565243930) (lf 4630814725)) (node (lf 15503646887) (lf 8043744270026546003992) (lf 15503646887) (lf 15503646887)) (node (lf 113812943986883) (lf 1053944574500143162) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407143526567) (lf 1130525562596212762) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1543675923) (lf 3473785) (lf 90165859713060) (lf 1543675923)) (node (lf 4362477613) (lf 8486511165991677591580) (lf 4362477613) (lf 4362477613)) (node (lf 1679437) (lf 117656200593472) (lf 1679437) (lf 1679437)) (node (lf 131407411994831) (lf 666607517547266056) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 31338296188951) (lf 1080966174479351866) (lf 96764003287088) (lf 31338296188951)) (node (lf 7010591510958326464662) (lf 1116987274044571692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 963882478899740748) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147449) (lf 7231790286609372577804) (lf 8121147449) (lf 8121147449))) (node (node (lf 103914386137229) (lf 8855139800492854706200) (lf 122052099637328) (lf 103914386137229)) (node (lf 12819316918) (lf 1080962875072053300) (lf 12819316918) (lf 12819316918)) (node (lf 69825364451415) (lf 1117012562812010586) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 6789122476433113088020) (lf 3162395) (lf 3162395)))) (node (node (node (lf 145137145552900) (lf 3424599) (lf 882790195266093082) (lf 145137145552900)) (node (lf 101166211170440) (lf 1008889887871205400) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933166964805) (lf 1008908579568877626) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129454243913) (lf 137999850012710) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 46731190542357) (lf 981868290979348504) (lf 8781478932684030279718) (lf 46731190542357)) (node (lf 12148170899) (lf 7822230229749414133804) (lf 12148170899) (lf 12148170899)) (node (lf 13893198023) (lf 1080989262411497536) (lf 13893198023) (lf 13893198023)) (node (lf 16175186096) (lf 738665111048454152) (lf 16175186096) (lf 16175186096))) (node (node (lf 84628054252196339615170568) (lf 9329164352) (lf 101162049798200) (lf 84628054252196339615170568)) (node (lf 66524816023577) (lf 900818886352961588) (lf 66524816023577) (lf 66524816023577)) (node (lf 999917328870719638) (lf 8855401042256591503444) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007277) (lf 6272613637970259607564) (lf 2007277) (lf 2007277))) (node (node (lf 123705863938201) (lf 8855247886883911794712) (lf 123705863938201) (lf 123705863938201)) (node (lf 5033746499) (lf 963870381587300406) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 1053967665586847844) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162407) (lf 7305793440084505690132) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548899) (lf 3309881) (lf 7305658333195195957270) (lf 548899)) (node (lf 1351717) (lf 1026904284635594776) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904068) (lf 8486466144289054965814) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504007363) (lf 1103463281961631756) (lf 15504007363) (lf 15504007363))) (node (node (lf 1207006484530044932) (lf 3424613) (lf 87967910264864) (lf 1207006484530044932)) (node (lf 24741897609229) (lf 819740898383806492) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490503876) (lf 1117002666804314176) (lf 13490503876) (lf 13490503876)) (node (lf 9224444023324234498218) (lf 138001058037816) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 6641530511650192507012) (lf 1035922481624170540) (lf 792726998811541546) (lf 6641530511650192507012)) (node (lf 9002857885867424759972) (lf 1026915279751872556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 9150539933640156676168) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 7453340364479616499720) (lf 1859795) (lf 1859795))) (node (node (lf 1270064576834265106) (lf 119856096591962) (lf 104460584615998) (lf 1270064576834265106)) (node (lf 105016045559963) (lf 8265060178308352278580) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426865689) (lf 1117009264277127252) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195139) (lf 828739304229896204) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597603) (lf 3211591) (lf 882787995705966614) (lf 1597603)) (node (lf 15369281669) (lf 8265060162915189489688) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172896167502018) (lf 1053942376819408950) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099004218327990436) (lf 137998776270870) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1695889) (lf 3162479) (lf 855774096133701668) (lf 1695889)) (node (lf 8707709976289488437388) (lf 8265042150715703230492) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120410282221763) (lf 1035944469373550656) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856929895) (lf 138003608223824) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 118209782145171) (lf 1035927978913873974) (lf 7453376411968333201450) (lf 118209782145171)) (node (lf 101717107957911) (lf 8855419034664868462636) (lf 101717107957911) (lf 101717107957911)) (node (lf 1531270608053633044) (lf 1026930674659786824) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986798679) (lf 1071931485487497224) (lf 7986798679) (lf 7986798679))) (node (node (lf 1279039888305635348) (lf 1117024658312331376) (lf 8781560015069509140550) (lf 1279039888305635348)) (node (lf 12685058205) (lf 9150593965840568942644) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066907) (lf 1080981566769725526) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 5682272796012252938260) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221568645) (lf 3244369) (lf 7305658335394219212826) (lf 13221568645)) (node (lf 12416508069) (lf 8855401009271242670104) (lf 12416508069) (lf 12416508069)) (node (lf 127007486189767) (lf 8043681238323460374586) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 1130507970812559392) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403094675) (lf 3416479) (lf 7305676356389798494246) (lf 10403094675)) (node (lf 11879686289) (lf 1008892086894460956) (lf 11879686289) (lf 11879686289)) (node (lf 44535388872717) (lf 1053962166686400576) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957436235982) (lf 7010438362724686807048) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 48932092846103) (lf 109960491499584) (lf 855785090176237624) (lf 48932092846103)) (node (lf 9076653869361651826838) (lf 7896026217641687826484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 8486529206778466173004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66527500640313) (lf 666609716570521612) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 846763051944411276) (lf 774702703086764056) (lf 122052770775128) (lf 846763051944411276)) (node (lf 12819316918) (lf 7822257256844736544822) (lf 12819316918) (lf 12819316918)) (node (lf 1576329145255452758) (lf 8634112177562782056544) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3375389) (lf 7010501419716539875348) (lf 3375389) (lf 3375389)))) (node (node (node (lf 145140366901257) (lf 3227993) (lf 6789149504627947126816) (lf 145140366901257)) (node (lf 3959791659) (lf 8634112137980363456536) (lf 3959791659) (lf 3959791659)) (node (lf 57729796874311) (lf 8634112156672061128762) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738633) (lf 1130500274902138922) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 83418980732527781374738436) (lf 810733704162213916) (lf 855775194571587622) (lf 83418980732527781374738436)) (node (lf 12550824099) (lf 810742499382820908) (lf 12550824099) (lf 12550824099)) (node (lf 16040714439) (lf 1080990361923141696) (lf 16040714439) (lf 16040714439)) (node (lf 974899) (lf 7010510420318724866056) (lf 974899) (lf 974899))) (node (node (lf 88520954929289) (lf 1117002668079775816) (lf 7305793463174249873470) (lf 88520954929289)) (node (lf 12416639157) (lf 981883680853590068) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 8412724220483030745172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523735135) (lf 7305649320498383061004) (lf 8523735135) (lf 8523735135))) (node (node (lf 1008894837687255184) (lf 819738699360550936) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15235326147) (lf 1035927976698970166) (lf 15235326147) (lf 15235326147)) (node (lf 53332287299617) (lf 1053968765098475622) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457325) (lf 8191237155624174780436) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 7010528442413815775254) (lf 1204357)) (node (lf 10773348927598900822020) (lf 1116976278525181976) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907840311491) (lf 9150566945342316298294) (lf 125907840311491) (lf 125907840311491)) (node (lf 8634112179769926238370) (lf 1130494775330652172) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112710479126669) (lf 3359079) (lf 6789167521225479897124) (lf 112710479126669)) (node (lf 1351104630041640972) (lf 837755296893321244) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13490503816) (lf 981896874993221696) (lf 13490503816) (lf 13490503816)) (node (lf 16175177963) (lf 1130512370872401982) (lf 16175177963) (lf 16175177963))) (node (node (lf 7822230220957683957892) (lf 94567329153068) (lf 828755796904312874) (lf 7822230220957683957892)) (node (lf 9002857885867424645268) (lf 1116987273641459756) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698602707) (lf 9150548940839411433544) (lf 14698602707) (lf 14698602707)) (node (lf 2040053) (lf 8781505937789120135176) (lf 2040053) (lf 2040053))) (node (node (lf 120409073868947) (lf 123154631475296) (lf 8781650082664010203198) (lf 120409073868947)) (node (lf 105015911276699) (lf 7896161325630509187124) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426767385) (lf 981902374967394390) (lf 66526426767385) (lf 66526426767385)) (node (lf 3547567) (lf 855760901994168332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 8781541974282720559126) (lf 1409359877)) (node (lf 125906229436549) (lf 918817895323631640) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 900822184887844922) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616135) (lf 1130500273828397082) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 9731940489) (lf 3391859) (lf 882795692824231972) (lf 9731940489)) (node (lf 909361) (lf 8265096193911231774748) (lf 909361) (lf 909361)) (node (lf 129206509461699) (lf 116556688949312) (lf 129206509461699) (lf 129206509461699)) (node (lf 8523751535) (lf 7453115184498247565320) (lf 8523751535) (lf 8523751535))) (node (node (lf 963870386017198214) (lf 1116992772475125814) (lf 828759093828583472) (lf 963870386017198214)) (node (lf 101717107859607) (lf 1008900882987483180) (lf 101717107859607) (lf 101717107859607)) (node (lf 134154714497172) (lf 1053952272424058952) (lf 134154714497172) (lf 134154714497172)) (node (lf 16712130775) (lf 5682263784414951669772) (lf 16712130775) (lf 16712130775))) (node (node (lf 88521223397525) (lf 6346382606463792283672) (lf 999907975236354118) (lf 88521223397525)) (node (lf 35738356244535) (lf 8634112153373526245428) (lf 35738356244535) (lf 35738356244535)) (node (lf 1126021967331868826) (lf 1008926171754922074) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326229) (lf 7010438369321756573716) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074183301) (lf 3375445) (lf 7010591495007622332442) (lf 11074183301)) (node (lf 12416508041) (lf 8855419023669752184856) (lf 12416508041) (lf 12416508041)) (node (lf 127008023109831) (lf 918836587021303866) (lf 127008023109831) (lf 127008023109831)) (node (lf 1071983720075411622) (lf 134701181108260) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 12013723795) (lf 702645114081869848) (lf 7010591501604692099110) (lf 12013723795)) (node (lf 131953275011216) (lf 1035913684658733084) (lf 131953275011216) (lf 131953275011216)) (node (lf 112713566560397) (lf 1026943867054456896) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856716849) (lf 675614717875765256) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 31337759285257) (lf 119856096297024) (lf 891813887195267128) (lf 31337759285257)) (node (lf 31339772813337) (lf 8855256909476329340980) (lf 31339772813337) (lf 31339772813337)) (node (lf 122609976631495) (lf 9150621000632472748108) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905708437688) (lf 6051207673089068548108) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 53328528777241) (lf 8412490000317058220056) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592289) (lf 8412553067204515938358) (lf 4362592289) (lf 4362592289)) (node (lf 122610245099727) (lf 1053965466563592288) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522845) (lf 8191093040436098662420) (lf 3522845) (lf 3522845)))) (node (node (node (lf 110511187435657) (lf 3440987) (lf 6789194540624220913696) (lf 110511187435657)) (node (lf 102815948431523) (lf 1053925884144992280) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729259986953) (lf 9150639005135377612858) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860028488) (lf 1130512369530224682) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 99516339626131) (lf 954848892238331932) (lf 7453376409769309945894) (lf 99516339626131)) (node (lf 31339638579237) (lf 8633895976193365557292) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192781) (lf 1117021358502264896) (lf 62128917192781) (lf 62128917192781)) (node (lf 1666396739890462770) (lf 6789167505832317108232) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 101715094446217) (lf 1026932874555457612) (lf 8781532989073698357310) (lf 101715094446217)) (node (lf 16711622839) (lf 1053941275965259828) (lf 16711622839) (lf 16711622839)) (node (lf 48934106603545) (lf 1008922873220038740) (lf 48934106603545) (lf 48934106603545)) (node (lf 14093884494345342271550) (lf 6789149493632830849036) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1335331) (lf 8855256894083166552088) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 100064014368822) (lf 14161633475) (lf 14161633475)) (node (lf 15101313184) (lf 1080992561886003306) (lf 15101313184) (lf 15101313184)) (node (lf 3375413) (lf 81369766690836) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 828744800177422358) (lf 1204359)) (node (lf 99517413499043) (lf 7896107267041817853976) (lf 99517413499043) (lf 99517413499043)) (node (lf 112713432342661) (lf 8634103147273783115830) (lf 112713432342661) (lf 112713432342661)) (node (lf 1603338648727339076) (lf 1130525561656688652) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 112711552966797) (lf 3539303) (lf 765702103586127908) (lf 112711552966797)) (node (lf 95119232770189) (lf 963856087936139292) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829979607107) (lf 1053954470104891456) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177957) (lf 1130525565012131902) (lf 16175177957) (lf 16175177957))) (node (node (lf 1252030384833749010) (lf 900818890580885556) (lf 7453340383171314171946) (lf 1252030384833749010)) (node (lf 31339772698647) (lf 9150503889449974857772) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569875) (lf 8412724213885960978504) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 882780300735184904) (lf 2023543) (lf 2023543))) (node (node (lf 8043618171440365453450) (lf 1053968765970890854) (lf 891820485338775620) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 954862085505450036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103972048137830297584074776) (lf 1008923972731666518) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3227913) (lf 8781532961585907662860) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 82470352125974) (lf 2483134469)) (node (lf 6912663591) (lf 8486457120597125791768) (lf 6912663591) (lf 6912663591)) (node (lf 1468220762355195970) (lf 981886979388473402) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 108203214782563847118798918) (lf 1130514567479771162) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11879456905) (lf 3375481) (lf 891802891542118436) (lf 11879456905)) (node (lf 516135) (lf 8265105201110486532124) (lf 516135) (lf 516135)) (node (lf 8634004080183119200394) (lf 1035945568885194816) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503584177088541573222) (lf 6789068426640514777096) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13745439023113) (lf 981886982677020730) (lf 855780693203468336) (lf 13745439023113)) (node (lf 100617327796375) (lf 1035922480751755308) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587207) (lf 8486457149184428113996) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 6272559594774731063308) (lf 16577650871) (lf 16577650871))) (node (node (lf 103914386186389) (lf 7895909108658213191704) (lf 8781650087062056714310) (lf 103914386186389)) (node (lf 8523358271) (lf 8855491096656953032756) (lf 8523358271) (lf 8523358271)) (node (lf 1826911) (lf 9150639022727563657306) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 7010456383720266088468) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1237127) (lf 3490133) (lf 7305766421785276301338) (lf 1237127)) (node (lf 12416589961) (lf 8486511163792654336024) (lf 12416589961) (lf 12416589961)) (node (lf 8486466157489772093574) (lf 8043744288718243676218) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243941) (lf 1130504672680280102) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7748434236364146507923) (lf 837753102903230488) (lf 828753596270444582) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 1116978477951549468) (lf 3959873587) (lf 3959873587)) (node (lf 112713499443340) (lf 1117015860944044096) (lf 112713499443340) (lf 112713499443340)) (node (lf 132507192107185) (lf 7010483398720960593928) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 48930482233353) (lf 128652189450304) (lf 909828286778523704) (lf 48930482233353)) (node (lf 66524279136281) (lf 7896044232040197341236) (lf 66524279136281) (lf 66524279136281)) (node (lf 122609976533143) (lf 9150666036628746534988) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056411) (lf 7453160222693544607756) (lf 2056411) (lf 2056411))) (node (node (lf 1297089471455658008) (lf 6862999526919656341528) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 11806208975238511067168) (lf 837769594705231926) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 123160269340878) (lf 8855473108646722584676) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277089) (lf 7010591491709087449108) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1155211) (lf 3211615) (lf 828750297735561248) (lf 1155211)) (node (lf 837764100167843978) (lf 774704902110019612) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57730333745221) (lf 954873077803057216) (lf 57730333745221) (lf 57730333745221)) (node (lf 1630363545429098538) (lf 1130525563669954602) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 117108525703317) (lf 85771236130844) (lf 909818391173873702) (lf 117108525703317)) (node (lf 1387137825643986964) (lf 8633913990591875072044) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1513271053890756684) (lf 136347898544192) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 2007219) (lf 7305703361494888349704) (lf 2007219) (lf 2007219))) (node (node (lf 828750302635278484) (lf 1035945571368353878) (lf 891817186803892286) (lf 828750302635278484)) (node (lf 136901614280857) (lf 7527172400960118521908) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526426882121) (lf 1026937271729553492) (lf 66526426882121) (lf 66526426882121)) (node (lf 1040449) (lf 7453250294686092181516) (lf 1040449) (lf 1040449))) (node (node (lf 12013838499) (lf 9150422813661565763608) (lf 12013838499) (lf 12013838499)) (node (lf 55530236715075) (lf 900819989488533558) (lf 55530236715075) (lf 55530236715075)) (node (lf 7181475939) (lf 1130494775062216712) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 6789122477532624715798) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 548869) (lf 3522871) (lf 6493992586751244533782) (lf 548869)) (node (lf 12013887651) (lf 963853888912883736) (lf 12013887651) (lf 12013887651)) (node (lf 97926090784102505085681668) (lf 7896161326730020814902) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789635) (lf 1130525561388253192) (lf 15369789635) (lf 15369789635))) (node (node (lf 42334217805837) (lf 3514795) (lf 855771896036704288) (lf 42334217805837)) (node (lf 1417261) (lf 8855247889082935050268) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 1035937872303685696) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411765419) (lf 134701986283568) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117108525670533) (lf 900814492534374444) (lf 6789194546121779052586) (lf 117108525670533)) (node (lf 103916265447573) (lf 963864884029161516) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107603027) (lf 9150503904843137646664) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 828737105206640648) (lf 2056419) (lf 2056419))) (node (node (lf 50031738724379) (lf 1053962168901124186) (lf 909831585313407038) (lf 50031738724379)) (node (lf 1414164371814629418) (lf 9150485879449511854132) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287332377) (lf 1053958869493825620) (lf 53332287332377) (lf 53332287332377)) (node (lf 925761) (lf 792710507210866700) (lf 925761) (lf 925761)))) (node (node (node (lf 1597579) (lf 3260741) (lf 855766398478565398) (lf 1597579)) (node (lf 15369347237) (lf 9150485864056349065240) (lf 15369347237) (lf 15369347237)) (node (lf 117111747289221) (lf 1035927978309894198) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307497435301) (lf 1130496975025029142) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7527046286980775231620) (lf 3441003) (lf 828752497295687716) (lf 7527046286980775231620)) (node (lf 8707655931444491223180) (lf 1080949679992602652) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 113813212455107) (lf 981901273039798336) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906480301) (lf 1130525565549002822) (lf 15906480301) (lf 15906480301))) (node (node (lf 100615582834835) (lf 98965375664180) (lf 882798991359115306) (lf 100615582834835)) (node (lf 93696104730988573316399126) (lf 954857687458938924) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1531272257522516036) (lf 8486529204579442917448) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800679) (lf 8781541966586139164680) (lf 8523800679) (lf 8523800679))) (node (node (lf 15944730714125) (lf 1080992562758418538) (lf 107759119564868) (lf 15944730714125)) (node (lf 12685107373) (lf 981883683269722164) (lf 12685107373) (lf 12685107373)) (node (lf 1558297154224275482) (lf 1035945570495938646) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195149) (lf 909804097522712588) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3539277) (lf 738675007189975066) (lf 9463472261)) (node (lf 127005875298467) (lf 8265105198911463276568) (lf 127005875298467) (lf 127005875298467)) (node (lf 118210990497987) (lf 1080966172667019322) (lf 118210990497987) (lf 118210990497987)) (node (lf 127008828350631) (lf 137999044902938) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1812111379) (lf 3539321) (lf 999889283538681892) (lf 1812111379)) (node (lf 7583834161) (lf 8634085118581622439964) (lf 7583834161) (lf 7583834161)) (node (lf 44535388921925) (lf 1008926169741606976) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957436268774) (lf 666607518621007880) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 48930482233367) (lf 1116994971498381370) (lf 1071953475720118320) (lf 48930482233367)) (node (lf 9076653869361651925158) (lf 819754092523339828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 47834326425623) (lf 981896877409255500) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121032793) (lf 7305577262904345001996) (lf 8121032793) (lf 8121032793))) (node (node (lf 720662262378037388) (lf 9150287705672744402968) (lf 6980042832) (lf 720662262378037388)) (node (lf 12819316918) (lf 1116991672091082804) (lf 12819316918) (lf 12819316918)) (node (lf 12913288357932669026390) (lf 8634103170363527299168) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3195163) (lf 7010483405318030360596) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1188989885655097348) (lf 3490135) (lf 7453376403172240179226) (lf 1188989885655097348)) (node (lf 101166882275464) (lf 8855464059666025971736) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729259987013) (lf 8634103149472806371386) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755017) (lf 1130525563401519142) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46732801155093) (lf 1008889888743620632) (lf 7231979452087373643814) (lf 46732801155093)) (node (lf 12550856883) (lf 7896017206044386557996) (lf 12550856883) (lf 12550856883)) (node (lf 14966972619) (lf 1117018059967332416) (lf 14966972619) (lf 14966972619)) (node (lf 16175169712) (lf 738665111585325064) (lf 16175169712) (lf 16175169712))) (node (node (lf 88520954929301) (lf 918844284475113544) (lf 1071957873766629432) (lf 88520954929301)) (node (lf 11511056563710617616408) (lf 918833285130879028) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1108007568553951382) (lf 9150548947436481200212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007229) (lf 7010483400919983849484) (lf 2007229) (lf 2007229))) (node (node (lf 123705863938193) (lf 9150395792063801491480) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356277955) (lf 981884780365217846) (lf 13356277955) (lf 13356277955)) (node (lf 6510338129) (lf 9150666049822886068324) (lf 6510338129) (lf 6510338129)) (node (lf 3309863) (lf 7453367392674450538516) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1161964990027153412) (lf 3359035) (lf 7453232285785140805654) (lf 1161964990027153412)) (node (lf 55528894341157) (lf 1035911484024553496) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853827) (lf 9150548930943806783542) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007331) (lf 1130484879725854732) (lf 15504007331) (lf 15504007331))) (node (node (lf 1207006484530167821) (lf 3457381) (lf 1071944679627227168) (lf 1207006484530167821)) (node (lf 26941055082509) (lf 7822239228152575868956) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514207752328) (lf 109959619084352) (lf 110514207752328) (lf 110514207752328)) (node (lf 9224444023324234301610) (lf 134702523285560) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822122132367603810436) (lf 1053936880133685292) (lf 792726999885283370) (lf 7822122132367603810436)) (node (lf 9002857885867424759956) (lf 1035922479140831276) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698586323) (lf 954873080621727816) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 855758701360300040) (lf 1859763) (lf 1859763))) (node (node (lf 102814874558611) (lf 1035951068926492768) (lf 999903577189843006) (lf 102814874558611)) (node (lf 103916399648923) (lf 8412634130898297126964) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769417) (lf 8265123247394833252438) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 8781478918390379118604) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 882787996242837526) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 8412634115505134338072) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 9150666024534118629430) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074083391570215076) (lf 1130525562327777302) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695883) (lf 3285391) (lf 8781505953182282924068) (lf 1695883)) (node (lf 401451) (lf 9150485866255372320796) (lf 401451) (lf 401451)) (node (lf 129206375243971) (lf 1053958868151468096) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826572574827) (lf 134705073340504) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 819738705199775878) (lf 1035927979182309430) (lf 8781541985277836836906) (lf 819738705199775878)) (node (lf 105015777091751) (lf 9150566939844758159404) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531272257522401300) (lf 8855473093253559795784) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986798647) (lf 999873890375893000) (lf 7986798647) (lf 7986798647))) (node (node (lf 1279039888305635340) (lf 131950724497520) (lf 108857557385286) (lf 1279039888305635340)) (node (lf 12684992669) (lf 1008905281033994292) (lf 12684992669) (lf 12684992669)) (node (lf 122610245001371) (lf 1117010363788755030) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 5903633724897170210836) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3260753) (lf 8191102050933888303130) (lf 10000375941)) (node (lf 11208532105) (lf 9150548914451132366872) (lf 11208532105) (lf 11208532105)) (node (lf 127008023060679) (lf 8043699252721969889338) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805189808295) (lf 134701180977188) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12013707411) (lf 3359103) (lf 8191120071929467584550) (lf 12013707411)) (node (lf 16174686381) (lf 9150611967044938924060) (lf 16174686381) (lf 16174686381)) (node (lf 1495239061920104516) (lf 1080983764853276736) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407344877774) (lf 7305586267904576503816) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 18143619751945) (lf 112159514787904) (lf 8191210153817619808312) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 8043600170231632674868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511405016791359471638) (lf 8634103159368411021388) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13872496543862660726840) (lf 8191020978444014092300) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 846764701413179532) (lf 7822194189957278826520) (lf 130849266532440) (lf 846764701413179532)) (node (lf 35738356228145) (lf 7896044233139708969014) (lf 35738356228145) (lf 35738356228145)) (node (lf 123710025195735) (lf 8855473106447699329120) (lf 123710025195735) (lf 123710025195735)) (node (lf 3440925) (lf 7305649324896429572116) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10268778629) (lf 3277145) (lf 7305658338692754096160) (lf 10268778629)) (node (lf 58827831877675) (lf 9150620972045170425880) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120453641) (lf 8855473085556978401338) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642313) (lf 1130504672948715562) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 86321931657363) (lf 819740903416971292) (lf 8191210143922015158310) (lf 86321931657363)) (node (lf 12550824083) (lf 6863008545114027376684) (lf 12550824083) (lf 12550824083)) (node (lf 16040845519) (lf 1117019159478976576) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 7305658325498614562824) (lf 811091) (lf 811091))) (node (node (lf 101715631349911) (lf 109960223506504) (lf 882809985938522174) (lf 101715631349911)) (node (lf 101717107974297) (lf 1008905279020466228) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348821) (lf 8486511196778003169364) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523735103) (lf 738667310608580620) (lf 8523735103) (lf 8523735103))) (node (node (lf 123156108116120) (lf 7379517368183718068248) (lf 123156108116120) (lf 123156108116120)) (node (lf 13624729795) (lf 1053942375476887606) (lf 13624729795) (lf 13624729795)) (node (lf 1843422) (lf 9150666050922397696102) (lf 1843422) (lf 1843422)) (node (lf 3506477) (lf 882786897804951572) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 6789194535126662774806) (lf 1335429)) (node (lf 11611185315) (lf 83571339952152) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182403) (lf 981884782781349942) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 1130496974353940492) (lf 1876069) (lf 1876069))) (node (node (lf 112711552868493) (lf 3408231) (lf 7010528450110397169700) (lf 112711552868493)) (node (lf 1351106279510409228) (lf 900805692213428252) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13490487432) (lf 1008918473160097856) (lf 13490487432) (lf 13490487432)) (node (lf 15906726117) (lf 1130514569895690302) (lf 15906726117) (lf 15906726117))) (node (node (lf 7822230220957885309060) (lf 819754097556504628) (lf 8781478934883053535274) (lf 7822230220957885309060)) (node (lf 1499191) (lf 94566456229932) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 963880279876485192) (lf 14430134467) (lf 14430134467)) (node (lf 2007269) (lf 7305793433487435923464) (lf 2007269) (lf 2007269))) (node (node (lf 837755303000948874) (lf 1117018060974129252) (lf 1071961172301643838) (lf 837755303000948874)) (node (lf 105015911211163) (lf 8412670159695316156468) (lf 105015911211163) (lf 105015911211163)) (node (lf 103972048137830297584173128) (lf 8486511197877514797142) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3383707) (lf 7305793435686459179020) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483101701) (lf 3162443) (lf 909809593470238742) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 7896161310237346398232) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167501956) (lf 918836583665762362) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029942616103) (lf 1130504671874973722) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10805715085) (lf 3424627) (lf 8191237164420267802660) (lf 10805715085)) (node (lf 352295) (lf 8855392004271011168284) (lf 352295) (lf 352295)) (node (lf 129207314800843) (lf 981902372551442496) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438324327) (lf 5534689829625983565832) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 963870385950048390) (lf 100064887291958) (lf 8191183127821809025072) (lf 963870385950048390)) (node (lf 135802102669479) (lf 9150611975841031946284) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098995421161226388) (lf 9150666034429723279432) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130743) (lf 5903624713299868942348) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223397517) (lf 6641530511643681980440) (lf 108858631192646) (lf 88521223397517)) (node (lf 69823350956091) (lf 8855473082258443518004) (lf 69823350956091) (lf 69823350956091)) (node (lf 1126021967331803290) (lf 9150612001129799385178) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162391) (lf 675621313871790100) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221666949) (lf 3391829) (lf 828746999737548826) (lf 13221666949)) (node (lf 12416589989) (lf 9150566928849641881624) (lf 12416589989) (lf 12416589989)) (node (lf 7896134315035445444742) (lf 8412670162993851039802) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108012517094375590) (lf 1130496976098770982) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14161207443) (lf 774702708119928856) (lf 7231952430489609371686) (lf 14161207443)) (node (lf 1466419) (lf 1053928083168247836) (lf 1466419) (lf 1466419)) (node (lf 130305886871693) (lf 1035951066443415616) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584161873) (lf 6125012661583527231496) (lf 7584161873) (lf 7584161873))) (node (node (lf 48929945329673) (lf 123154362794048) (lf 891813888269008952) (lf 48929945329673)) (node (lf 66524279136309) (lf 9150404814656219037748) (lf 66524279136309) (lf 66524279136309)) (node (lf 122609976631447) (lf 1035940072937799756) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905708437688) (lf 6272568601973985820684) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 53330676293661) (lf 9150359763266782461976) (lf 53330676293661) (lf 53330676293661)) (node (lf 35737953509409) (lf 8486340043499488362550) (lf 35737953509409) (lf 35737953509409)) (node (lf 1008928926708973774) (lf 9150666047623862812768) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178785) (lf 6789149498030877360148) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13490069641) (lf 3473755) (lf 7305703374689027883040) (lf 13490069641)) (node (lf 129204227498147) (lf 9150666008041444212760) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933703852101) (lf 1053944575842664506) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925227) (lf 1130514568553513002) (lf 1925227) (lf 1925227))) (node (node (lf 117108525670547) (lf 1026906486276390940) (lf 891803991590617126) (lf 117108525670547)) (node (lf 31339638464533) (lf 9150404810258172526636) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192777) (lf 128651317035072) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056437) (lf 7010528434717234380808) (lf 2056437) (lf 2056437))) (node (node (lf 101715631349897) (lf 1080976070084001868) (lf 891817185193279550) (lf 101715631349897)) (node (lf 136901614297241) (lf 1080962874132135988) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287348809) (lf 8486529211176512684116) (lf 53332287348809) (lf 53332287348809)) (node (lf 1040505) (lf 6789167508031340363788) (lf 1040505) (lf 1040505))) (node (node (lf 2617548835) (lf 9150404799263056248856) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 8265042165009354391606) (lf 15235375299) (lf 15235375299)) (node (lf 1843360) (lf 1117021358905032810) (lf 1843360) (lf 1843360)) (node (lf 3391797) (lf 81370840498196) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 828744800714293270) (lf 1335431)) (node (lf 125905692565667) (lf 8265042148516679974936) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377215173) (lf 9150611981338590085174) (lf 125908377215173) (lf 125908377215173)) (node (lf 1603338648727339044) (lf 1130496974890811412) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 6346382602072256233604) (lf 3228009) (lf 7305703376888051138596) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 1008892084880932892) (lf 97318390243469) (lf 97318390243469)) (node (lf 1486237360156401730) (lf 1080976068271767616) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 16175177933) (lf 138001460822078) (lf 16175177933) (lf 16175177933))) (node (node (lf 1252047977019793426) (lf 954862086377865268) (lf 855777393594843178) (lf 1252047977019793426)) (node (lf 34638307581975) (lf 918828890439909420) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 8486511190180933402696) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 7453376393276635529224) (lf 8523817079) (lf 8523817079))) (node (node (lf 981886983751221386) (lf 1080990363735162982) (lf 909834882774548548) (lf 981886983751221386)) (node (lf 9224227824150619963546) (lf 9150548929844295155764) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103972048137830297449857048) (lf 9150611998930776129622) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3260681) (lf 7453376395475658784780) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630618117) (lf 3375437) (lf 1071939182068957206) (lf 4630618117)) (node (lf 1324114369164140578) (lf 8855392002071987912728) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1468229558448218178) (lf 1008908577555349562) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 108203214782563847118798886) (lf 137999044706330) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879587985) (lf 3408249) (lf 891802892078989348) (lf 11879587985)) (node (lf 909351) (lf 9150548916650155622428) (lf 909351) (lf 909351)) (node (lf 8634058124478226456714) (lf 1053959967663112256) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507192090855) (lf 7010429355525432049672) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 31337759301653) (lf 1008908580441292858) (lf 882802289893998640) (lf 31337759301653)) (node (lf 105015642742935) (lf 9150638997438796218412) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106587159) (lf 9150539935839179931724) (lf 48934106587159) (lf 48934106587159)) (node (lf 1117028512710705334) (lf 6493920523659648335884) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 88521223348365) (lf 8412417942723020161048) (lf 111056580640842) (lf 88521223348365)) (node (lf 69823216705591) (lf 9150639001836842729524) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034775) (lf 1053962168028708954) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293463) (lf 693635712381304852) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1368199) (lf 3539285) (lf 855768597501820954) (lf 1368199)) (node (lf 828759099600830600) (lf 8634085116382599184408) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8486466157489704943750) (lf 963872583295090746) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755045) (lf 1130507971215212582) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1220629) (lf 83572212367384) (lf 828753596807315494) (lf 1220629)) (node (lf 12282405043) (lf 810742495222071340) (lf 12282405043) (lf 12282405043)) (node (lf 129756131049612) (lf 123153758814272) (lf 129756131049612) (lf 129756131049612)) (node (lf 16175186156) (lf 720650713075810312) (lf 16175186156) (lf 16175186156))) (node (node (lf 48932092911641) (lf 131950724382784) (lf 101160975990840) (lf 48932092911641)) (node (lf 35737953542169) (lf 8633913994989921583156) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804653068439) (lf 1117004866230616140) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056379) (lf 675616915288408076) (lf 2056379) (lf 2056379))) (node (node (lf 1297089473536073756) (lf 810731500105793560) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 1597507) (lf 900819985864589366) (lf 1597507) (lf 1597507)) (node (lf 122610177982670) (lf 9150621013826612281444) (lf 122610177982670) (lf 122610177982670)) (node (lf 3293473) (lf 828743701202665492) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1269899) (lf 3244383) (lf 828750298272432160) (lf 1269899)) (node (lf 1053936882281627786) (lf 8264916049926136627228) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 48933166948361) (lf 963880277192015936) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630361895557480490) (lf 134701583761450) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 99516071190661) (lf 810742500255236140) (lf 8781559997477323096102) (lf 99516071190661)) (node (lf 1387139475112755220) (lf 837764097147093036) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1513271053890756680) (lf 7822338331533634011208) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2056439) (lf 792708308187611144) (lf 2056439) (lf 2056439))) (node (node (lf 828746454143238280) (lf 1117010364661170262) (lf 8781541996272953114686) (lf 828746454143238280)) (node (lf 16711622809) (lf 7822320306140008218676) (lf 16711622809) (lf 16711622809)) (node (lf 48934106505241) (lf 8855473099850629562452) (lf 48934106505241) (lf 48934106505241)) (node (lf 991345) (lf 765688908372852748) (lf 991345) (lf 991345))) (node (node (lf 15235063971) (lf 837753102030815256) (lf 15235063971) (lf 15235063971)) (node (lf 46734412161093) (lf 7896125297933001785398) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778806339) (lf 1130496974085505032) (lf 6778806339) (lf 6778806339)) (node (lf 3522869) (lf 7010483406417541988374) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 286739) (lf 3227961) (lf 738672808166719510) (lf 286739)) (node (lf 15235113123) (lf 981868287690801176) (lf 15235113123) (lf 15235113123)) (node (lf 97926681079912863791333380) (lf 9150539923744552026166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789603) (lf 137997836943368) (lf 15369789603) (lf 15369789603))) (node (node (lf 1206988891270258692) (lf 3375461) (lf 8191210140623480274976) (lf 1206988891270258692)) (node (lf 26941055131685) (lf 9150395794262824747036) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745161) (lf 1053952271081603136) (lf 57730333745161) (lf 57730333745161)) (node (lf 129207851638955) (lf 1130507972423172152) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117110136348821) (lf 963864887586111532) (lf 7010555475006696325162) (lf 117110136348821)) (node (lf 101716973625493) (lf 981879282807078956) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 7896161336625625464904) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 7231979435594699227144) (lf 2056403) (lf 2056403))) (node (node (lf 1270046982634954770) (lf 1080983766665396314) (lf 104459510874174) (lf 1270046982634954770)) (node (lf 1414164371814629402) (lf 900818889976905780) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426865737) (lf 9150666041026793046100) (lf 66526426865737) (lf 66526426865737)) (node (lf 794689) (lf 7010591487311040937996) (lf 794689) (lf 794689)))) (node (node (node (lf 1335443) (lf 3342661) (lf 8191210135125922136086) (lf 1335443)) (node (lf 12148056197) (lf 900803496814116888) (lf 12148056197) (lf 12148056197)) (node (lf 125907840311429) (lf 8855491097756464660534) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099008066820260036) (lf 1130507970141470742) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1187979) (lf 3457387) (lf 828752498369429540) (lf 1187979)) (node (lf 8707709976289488486540) (lf 1116978477548437532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 120410416455883) (lf 1008922871206674496) (lf 120410416455883) (lf 120410416455883)) (node (lf 8855504637150434525356) (lf 134703731114058) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118207768879251) (lf 837769595577647158) (lf 882798992432857130) (lf 118207768879251)) (node (lf 105015777091763) (lf 9150548925446248644652) (lf 105015777091763) (lf 105015777091763)) (node (lf 1531272257522515988) (lf 8855464086054305038408) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800663) (lf 74772696924168) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888187405) (lf 1117021359777448042) (lf 1071964470836527172) (lf 18143888187405)) (node (lf 12685107357) (lf 8412724202890844700724) (lf 12685107357) (lf 12685107357)) (node (lf 1558295504352788506) (lf 1053959969005453398) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244301) (lf 76972793987084) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3178833) (lf 6789149501329412243482) (lf 10000343173)) (node (lf 1035927981061849222) (lf 8412679151501408124952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127007083520195) (lf 1116994970222854202) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805726941383) (lf 1130534358689366042) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1812127763) (lf 3187075) (lf 6789167522324991524902) (lf 1812127763)) (node (lf 62126769446957) (lf 8855446047466539712540) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388921869) (lf 1026940568519524416) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317913796814) (lf 5903633718300100444168) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 31337759301641) (lf 102263910547514) (lf 7305766438277950718008) (lf 31337759301641)) (node (lf 9076653869361651925142) (lf 7527091336166825705524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641372183) (lf 9150593979034708475980) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121032761) (lf 7453151215494289850380) (lf 8121032761) (lf 8121032761))) (node (node (lf 846764701413228692) (lf 702645113209454616) (lf 130849266401360) (lf 846764701413228692)) (node (lf 1564858) (lf 7379535399074901999670) (lf 1564858) (lf 1564858)) (node (lf 1576312652513886294) (lf 9150612004428334268512) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3244315) (lf 720657310145576980) (lf 3244315) (lf 3244315)))) (node (node (node (lf 145140366778372) (lf 3178841) (lf 84668301574170) (lf 145140366778372)) (node (lf 101166882259080) (lf 9150611964845915668504) (lf 101166882259080) (lf 101166882259080)) (node (lf 40136939708425) (lf 9150611983537613340730) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642341) (lf 134701315325990) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 46732801187861) (lf 1116976279800709144) (lf 7305766428382346068006) (lf 46732801187861)) (node (lf 12282388643) (lf 8264952087519248678956) (lf 12282388643) (lf 12282388643)) (node (lf 16040714443) (lf 125352782102592) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 6272640657369000624136) (lf 974947) (lf 974947))) (node (node (lf 84122774184073) (lf 1008916277022687304) (lf 999900279326097464) (lf 84122774184073)) (node (lf 11511308769138242404376) (lf 954862082686713908) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1108003719927611542) (lf 963886876946251860) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1941693) (lf 6789140486433576091660) (lf 1941693) (lf 1941693))) (node (node (lf 123705863905425) (lf 810731504266543128) (lf 123705863905425) (lf 123705863905425)) (node (lf 13624713411) (lf 1008906378532094006) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 1117018060370149476) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375405) (lf 882786896194338836) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 747680007421476886) (lf 1106053)) (node (lf 10773132750418740527108) (lf 1053925882802470936) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907571876035) (lf 963870384271835190) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772442819) (lf 1130485979237498892) (lf 15772442819) (lf 15772442819))) (node (node (lf 112709673787525) (lf 3506533) (lf 6789149506826970382372) (lf 112709673787525)) (node (lf 1351106279510458404) (lf 9150404801462079504412) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 110514207752328) (lf 954875276826345536) (lf 110514207752328) (lf 110514207752328)) (node (lf 9224435015574619766954) (lf 138001058168888) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 7822230220957885309074) (lf 1116987274648551468) (lf 7010591503803715354666) (lf 7822230220957885309074)) (node (lf 9002839869819446395028) (lf 1053936877918748716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916739) (lf 8043744296414825070664) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 855758701897170952) (lf 1728691) (lf 1728691))) (node (node (lf 120407060603027) (lf 1080987065200279648) (lf 104460584681534) (lf 120407060603027)) (node (lf 103916399583387) (lf 9150503893848021368884) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287234073) (lf 8855419057754612645974) (lf 53332287234073) (lf 53332287234073)) (node (lf 3318163) (lf 7231979437793722482700) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3260743) (lf 891795195497594902) (lf 1089541)) (node (lf 125906229502117) (lf 8486421091800106762264) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 1080963974583681078) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820014244) (lf 1130494776270176282) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1695879) (lf 3482023) (lf 7305793448880598712356) (lf 1695879)) (node (lf 401447) (lf 918820094346887196) (lf 401447) (lf 401447)) (node (lf 129207314784459) (lf 1080980466318344256) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826572574823) (lf 5460866824533992112136) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 963853893275631750) (lf 1053942377691824182) (lf 909820589123387434) (lf 963853893275631750)) (node (lf 105015777091735) (lf 981879285223211052) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 9150620998433449492552) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 74773770731528) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279038238836817932) (lf 136348502573176) (lf 108858631127110) (lf 1279038238836817932)) (node (lf 851282596235411612) (lf 8855464075059188760628) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 120410684874907) (lf 8634085152666482901082) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 6272568606372032331796) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3293521) (lf 7010528444612839030810) (lf 11074117765)) (node (lf 12416589991) (lf 963853891597418520) (lf 12416589991) (lf 12416589991)) (node (lf 127007486173379) (lf 8486421110491804434490) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108016365720846534) (lf 1103503965503078436) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14161191059) (lf 3383707) (lf 8781415882289246978086) (lf 14161191059)) (node (lf 132503030833297) (lf 1026906485403975708) (lf 132503030833297) (lf 132503030833297)) (node (lf 1495237412451287052) (lf 1117012562409111616) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974385) (lf 7453160220494521352200) (lf 1974385) (lf 1974385))) (node (node (lf 31338296188949) (lf 116557561364544) (lf 855785091249979448) (lf 31338296188949)) (node (lf 1515577) (lf 8264961099116549947444) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 9150611993433217990732) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712122612) (lf 666609717644263436) (lf 16712122612) (lf 16712122612))) (node (node (lf 1318945) (lf 7895981166252251250712) (lf 1071978764487688286) (lf 1318945)) (node (lf 35738356228129) (lf 8043618185729653817398) (lf 35738356228129) (lf 35738356228129)) (node (lf 123710025195727) (lf 1035951068054077536) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473693) (lf 738671708118220820) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13490004101) (lf 3342681) (lf 747685504442744864) (lf 13490004101)) (node (lf 3959775267) (lf 1035911485635477528) (lf 3959775267) (lf 3959775267)) (node (lf 57730333745223) (lf 1035930177333149754) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282160193960349040712) (lf 1130507971483648042) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 99516071190675) (lf 837755301926486044) (lf 855775195645329446) (lf 99516071190675)) (node (lf 6863008549520194945170) (lf 819749694476828716) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750395977) (lf 126452293746752) (lf 53331750395977) (lf 53331750395977)) (node (lf 811059) (lf 7453232278088559411208) (lf 811059) (lf 811059))) (node (node (lf 88520954912905) (lf 109960491941960) (lf 882809986475393086) (lf 88520954912905)) (node (lf 136901614297269) (lf 1026919677798383668) (lf 136901614297269) (lf 136901614297269)) (node (lf 48934106603593) (lf 8855446078252865290324) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523604031) (lf 8191093036038052151308) (lf 8523604031) (lf 8523604031))) (node (node (lf 123156108116112) (lf 7822239225953552613400) (lf 123156108116112) (lf 123156108116112)) (node (lf 14161600707) (lf 1080963973643763766) (lf 14161600707) (lf 14161600707)) (node (lf 15101313184) (lf 1117019159881777254) (lf 15101313184) (lf 15101313184)) (node (lf 3522861) (lf 891794097059708948) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597573) (lf 3162431) (lf 7010591492808599076886) (lf 1597573)) (node (lf 12148056227) (lf 7527172385566955733016) (lf 12148056227) (lf 12148056227)) (node (lf 117111747322053) (lf 9150593966940080570422) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731139264581) (lf 1130507969470382092) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 112710479093893) (lf 3424615) (lf 7305676355290286866468) (lf 112710479093893)) (node (lf 97318390292645) (lf 918820090991345692) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 1026932871938015296) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 138001460625470) (lf 15906726093) (lf 15906726093))) (node (node (lf 1237015) (lf 837768496066019380) (lf 7231979454286396899370) (lf 1237015)) (node (lf 34638441930791) (lf 9150485875051465343020) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134419) (lf 8265123239698251857992) (lf 14430134419) (lf 14430134419)) (node (lf 2007253) (lf 882780299124572168) (lf 2007253) (lf 2007253))) (node (node (lf 981870491076804746) (lf 1117018061242564708) (lf 891820483728162884) (lf 981870491076804746)) (node (lf 102816351084699) (lf 8855392017465150701620) (lf 102816351084699) (lf 102816351084699)) (node (lf 103971162662587912732344344) (lf 8855446079352376918102) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178761) (lf 7453367388276404027404) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3195211) (lf 82469278318614) (lf 4630585349)) (node (lf 1368103) (lf 8265096191712208519192) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 954865381221597242) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 1130507970409906202) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879456909) (lf 3506547) (lf 882795693897973796) (lf 11879456909)) (node (lf 516139) (lf 9150539909450900865052) (lf 516139) (lf 516139)) (node (lf 129207314768067) (lf 1008923970718318656) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449960551) (lf 5682263782215928414216) (lf 7449960551) (lf 7449960551))) (node (node (lf 1253401) (lf 102263910039610) (lf 8781478938181588418608) (lf 1253401)) (node (lf 105015642841255) (lf 1026915281496997932) (lf 105015642841255) (lf 105015642841255)) (node (lf 134154714382484) (lf 1080973870188331080) (lf 134154714382484) (lf 134154714382484)) (node (lf 16577781975) (lf 6051198665889813790732) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914654638235) (lf 6715317487938654404632) (lf 1071965570348023878) (lf 103914654638235)) (node (lf 4362592311) (lf 9150620987438333214772) (lf 4362592311) (lf 4362592311)) (node (lf 1126020317460381850) (lf 1026940570264436826) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211543) (lf 5903651739295679725588) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221798021) (lf 3424597) (lf 828747000811290650) (lf 13221798021)) (node (lf 11879620745) (lf 981868290106933272) (lf 11879620745) (lf 11879620745)) (node (lf 8486430125394151096454) (lf 9150539925943575281722) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720617126) (lf 1130500274633703462) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 12013756563) (lf 810731505138958360) (lf 7305739406784581795878) (lf 12013756563)) (node (lf 3691421747) (lf 9150666010240467468316) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 1053965465221333056) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584161841) (lf 7305604282303086018568) (lf 7584161841) (lf 7584161841))) (node (node (lf 48932092846101) (lf 125353654517824) (lf 8781541992974418231352) (lf 48932092846101)) (node (lf 35737953558553) (lf 819754096684089396) (lf 35737953558553) (lf 35737953558553)) (node (lf 118211661586583) (lf 9150639015030982262860) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712106168) (lf 6493929530858903093260) (lf 16712106168) (lf 16712106168))) (node (node (lf 53330676293657) (lf 774702707247513624) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362543137) (lf 8633913996089433210934) (lf 4362543137) (lf 4362543137)) (node (lf 123160269373654) (lf 1080987064327864416) (lf 123160269373654) (lf 123160269373654)) (node (lf 3211553) (lf 747678907372978196) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13490135177) (lf 3490139) (lf 792721500716531744) (lf 13490135177)) (node (lf 129205167038635) (lf 1080947481909264408) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874309) (lf 1116994970625966138) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076604459) (lf 138000118448170) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117110136283283) (lf 1035913685531148316) (lf 8191246172719034187814) (lf 117110136283283)) (node (lf 1387139475112869924) (lf 819749698637578284) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1513262256791060552) (lf 1117024657037197376) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2007267) (lf 7305676339897124077576) (lf 2007267) (lf 2007267))) (node (node (lf 6789122479188201341064) (lf 1117004867103031372) (lf 891817185730150462) (lf 6789122479188201341064)) (node (lf 12416622745) (lf 1116991671687970868) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769431) (lf 8855464092651374805076) (lf 66526963769431) (lf 66526963769431)) (node (lf 1040497) (lf 7010528436916257636364) (lf 1040497) (lf 1040497))) (node (node (lf 11208532131) (lf 819738703521300504) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 8855337975369133785142) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 1117024657439916144) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 5903651740395191353366) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 828744801788035094) (lf 1597575)) (node (lf 125906229436579) (lf 8412616101106624823320) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111478853765) (lf 1026920779055136822) (lf 117111478853765) (lf 117111478853765)) (node (lf 1603336999258325028) (lf 1130507970007253012) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7526974222789667537028) (lf 3309929) (lf 792723700276658212) (lf 7526974222789667537028)) (node (lf 130304007577765) (lf 1026906483658850332) (lf 130304007577765) (lf 130304007577765)) (node (lf 1486246156249423938) (lf 1117004865827602496) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 16175177901) (lf 1130534361105285182) (lf 16175177901) (lf 16175177901))) (node (node (lf 10256777044238889312274) (lf 1080962875944468532) (lf 855777394668585002) (lf 10256777044238889312274)) (node (lf 93696104730989123407855654) (lf 7896161321232462676012) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972369429) (lf 8634085142770878251080) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 891787498379329544) (lf 8121147495) (lf 8121147495))) (node (node (lf 1286173) (lf 1117019160485757030) (lf 909834883848290372) (lf 1286173)) (node (lf 9224218816401005428890) (lf 8412697181293080428596) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1794139) (lf 1026938371241181270) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 891789697939456012) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3440973) (lf 1071939182069088278) (lf 2483200005)) (node (lf 12282290339) (lf 9150539907251877609496) (lf 12282290339) (lf 12282290339)) (node (lf 1468229559387750471) (lf 1026922976333267002) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 108203214755541699262988326) (lf 134700509888538) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 792721505079361672) (lf 3424633) (lf 891802893152731172) (lf 792721505079361672)) (node (lf 909375) (lf 963856090620674076) (lf 909375) (lf 909375)) (node (lf 8634058123378647646346) (lf 1080981565829988416) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192090831) (lf 7231790284410349322248) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 48929945346069) (lf 1035930178205564986) (lf 891809490222497840) (lf 48929945346069)) (node (lf 135802505322663) (lf 1053936879261270060) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232775721031) (lf 954875279644983372) (lf 52232775721031) (lf 52232775721031)) (node (lf 2039929) (lf 6789068428839538032652) (lf 2039929) (lf 2039929))) (node (node (lf 103914654638229) (lf 8486204919017992585240) (lf 8781650089261079969866) (lf 103914654638229)) (node (lf 8523341883) (lf 1053941277307781172) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701915) (lf 9150666044325327929434) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 8781343814799604269076) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1630343) (lf 3359063) (lf 855768598575562778) (lf 1630343)) (node (lf 101166882275492) (lf 8855446045267516456984) (lf 101166882275492) (lf 101166882275492)) (node (lf 1646665) (lf 8265123232001670463546) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 1130512369261789222) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 46732801122323) (lf 900803497686532120) (lf 8191183122324250886182) (lf 46732801122323)) (node (lf 12550840499) (lf 7379508371979579588652) (lf 12550840499) (lf 12550840499)) (node (lf 1062962225558880396) (lf 1035953265466703936) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507124990128) (lf 720650714149552136) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 48932092846089) (lf 136348502523968) (lf 101162049732664) (lf 48932092846089)) (node (lf 66524816023605) (lf 9150422829054728552500) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116066455) (lf 8265105231896812109908) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056429) (lf 6272586616372495335436) (lf 2056429) (lf 2056429))) (node (node (lf 1297089473536073752) (lf 7379508360984463310872) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 4765294659) (lf 918834384642506806) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 1035953267077333092) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 7231979442191768993812) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1400971) (lf 3277151) (lf 828750299346173984) (lf 1400971)) (node (lf 1053944578930204810) (lf 774704906270769180) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 57729259970569) (lf 981894675969933376) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407546245347) (lf 138000118644778) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 117108257235077) (lf 819749699509993516) (lf 91266445148198) (lf 117108257235077)) (node (lf 103915996995749) (lf 900814488306450476) (lf 103915996995749) (lf 103915996995749)) (node (lf 12396716473473078755400) (lf 8265060189303468556360) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 2023651) (lf 7010591485112017682440) (lf 2023651) (lf 2023651))) (node (node (lf 828750302635278472) (lf 117657073336406) (lf 909831583702794302) (lf 828750302635278472)) (node (lf 1116994424628740248) (lf 8265042163909842763828) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 66526426882073) (lf 9150621005030519259220) (lf 66526426882073) (lf 66526426882073)) (node (lf 991329) (lf 765688909446594572) (lf 991329) (lf 991329))) (node (node (lf 11476983971) (lf 900803493190172696) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 8043699250522946633782) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 1130504670667014152) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 720658409657204758) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p40388 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa8a37ac26b24de2d7437a87090e0a1bf43af87590ea238dc60d82cd17ae1d4c1da8df30fe20d1412482431c8a18a46f5865b1bc51fc637a87050ebe1d6412a83731c8a18a46fa86671bc51d4e5ae87511c6e306c5eb82cd0e121bf43f88243068a1d4c72247f18eb21b143f88e4698371d4471b8b5d0eb22d4659f83b5161d1d465ae87090dfa49f43a8824f069a2d445ebc759259e1d6461583b517d92d463a88e9d0ea61d643bd8b3f059a2bce3c28df28ea71d6438286f504aa1d7c314824f0dfa2c3c67082cd19e2196c9698ce88ea349f438486fd068e2d743ac8751059a2cfc5798b0f076a2f5c71347518e121bf41a38b5d0dea1c143af87590ea62fb46788cf5077a389c743831b1cba09243a886291d3a33cc3338ce08ea71c2437e834716ba1d643a983b5076630aa3a9c7090dfa0d1c37a87591c4e2f5c5798753044a1d4474e8c1b1852199c61347538eb23a1c3b086f50e121bf41858b5106be1d4c6144bd79d0e1d8437a87090dfa1d6418d835106b23974124830b25a12d763b086f50e121bf43ac875d23da2bec1668c71188649bc71a927d18ca0d1c5eb83b91c4e3a1c18d83511cba2d74124830a98cb1d743ac8c7123da1bd438487050dfa1d7c1278255069a18a45eb8c6507723a7432d8c6b25a7194432a84eb0d9138d68f686f50e0a1d7c3ac875d1c6e0ee45eb8e3504aa0dcc722862918e6199c6324e359c6e4b5471a426b84d64b4a96bc3b917ad4b568f687610dea1c2437e87590eba0ee45eb834504920c2c3a88b5d06be31ca969d1ed0eb21d743bd8c4284d749bc13552cb85b20bda135d2cb1c6e0a14966826b1cdd4b3603e87590eba4b32968c75117794b2e3ac92cf25954b36140802724ed4b2e13583b10e121bf43ac92cb076a4b44969927d25994b2e13583b1259649f496952d18eb24b441b992b2a5a70a143ac875d250638c2968c75917d94b3e1de83b319e94b361a38beca5971c2437e875918560d1c1b98cf525931e046fa419b80fa1d6c3ae80310066385c70f80cb0372066a93dc0b524f54b1e37286c8a58b1c1437e87590caa1b32955c0b325554b0e0659276a583016c197812ca57f02e40f452b585b24ad295ec78116294aee3ad87591cea489c73952b98fb24ade45c879aa56b0bdc92d8386901b233c40652b399e61dd467a47f18eb233a43f886af19e948560239214a56323243d252878de64a1c44352af809e0272956c4711cf14aae03d804501394aa6022804703954a9e45c882c8fcb1f944408830a54b13942ee52a3857a395a950c1bd03d14a7e1f1854708814a760138282a4fb01f493e47b991721ee23f8c75919f233c435a8cea8f1f1e3c3f8527b80f606f493d47b5918e1ed294dc75d0eb207fc141528b8eba0cb41e247e3a5161f8a94cc8c70fc54a5e46487c4a52b231c41452938faa076a948c75d0eb6066603e8198a51f0324096528d8f6a4a2e4638796a5131f5c3d7c8c90f5d4a1e46788b0a50b1d743ac928380fe09fa903c081240d4a063c787e49147232c451527d8eba1d6c93e527f80fa49f6068819ca4f7013404e52798eba0f2a93bc75d0eb649d603e819ca4e713a42ee527189d217b2937c75d078d201638b84170a611e4e3c98804a4b7496c406526d8e2e1d4a935c20104061c42934c1290691499e0c281aa8feb232c3fa52638e32498a932c72b08721522931c2dd061949860fe802ca4bf1c4c285925e86f70e9c07c837aa4bf041c29947ff919e1ffa1bdc71305be0dec186525d8e2e142c07d8532a4b7233c3f952598e2e0b7c080830ca4af1414293525582320c8245ac8b50de5494e3e688579182215a438c7130ea11e563ca88710b4521de2d28387102b21dc4428814a4a3214c927c8cf10e14936389874e90bf233c42f524b8eba0e6c1ce82eb04f949269228710a48f1f343fbc8c10fed491601380290c25490e04981e503914906103827ca47f1cbc2bc81190a9548f637f86f70e9d48ee34b84af09b148e638a8530a46f15bc91ac5030a4948ce0098029085948c67cc828d227948be90f922d80fe07e413e522b8ab6154c06d52298606033408551f98db247e28f3c3ed23cd489e04084e307da1302912c165244703240855221a4423c9c2358f20a4434864794846f1e3d0e7e3ae83a5073d487e3ae839ea43b13a42ad85d4902f231c40b521b815607aa90cc48108d23c8a90bc05f08ae1cdc22a521580b202e40b78078a427001400084690a8610ec08e9211905e483e45687baa41b0e8c16f830aa41702b4057802c83fb07ec0fe87108ac71cdc2b1805f09c6115a904c05f09c61152702c0810eb23814903c4e50981481602f874f0e621ccc22e5203817248060b581e8a3ff1b748fec4ed016147ee37f870b0ac947e6002846b087647a427c47558e621d528fbc0b902d607aa8fac8c710f147ce0b291f1819204328f7cb15074a31223abc7130ead47b63ac875d18e947ae27b91e99052231c42351e78102138c25c45698ad21c042b151e58e3208a431751e38a2a145c38786f90616087e119821f005947861d68768a3bf07fc13d51dd917a22264658888a3b712642d351d98c96351a466c8cf1199475e38086f906ea1d4a8eac0d9032d474e28785110059474616d83b30709464e8c991790c7243b26a3c1ff048d13d62de85070b4513c627884f51a8d) (ReplayFast.packedGroup 6 0x19c2e48001077e062a62fc1cf0bce17c462f4e9d88da4ad431893051052231c3cb806b02be39e2731c24f0f49392672582b71c9136be97d8e9a98bf1d6c3ac875d18be36cc6d78271077e39ba3d2c75d078e1e947318e9698c30e0c3b78c609cc71e9415d8e629ce3232441b4c4b80fe02c225ec08109791e963d28c4b1ce23974749805f11961d643648e61056a39ba738cc4b1ce2232a73fc0bd016139c63ac92c50d92017c7308e6585760adc72a4e618eb21d7403f827f1cbf0b3c0584c4f817a07aa625c7a518963a4c27588ca98971e9446584eb0576397a3d2c4370f4a4b1446547a58f4a3974465844109ce3a541f18c4b260a18dc74e4c4b9056232441b849d098e0ad44b2ce17259e39ba416c0ab03e11e962368437088201843ad875d0926312c68c83b518fd110693784411d2e49bc3d2882d25da4c243d284411cca1d7c3ac92c70eb617743af8759258a017c9138e7f0d9a01ec226926f1c2e137474e8e95098e12144b2482d905a1104985482d8eb639943d285d90bbe177429c844108da20b495a8c511d3e49bc15c8e6e905b313c3ad8e650f4a17642ef85dd0a721104416846d18a1313e2208c4f2615385619e83ca989f1e9496c844125f211043d28e650eb6177429c85d90bbe313c2368c511d3e0f8c21d8829118e211c27e84f7098e126495a875905721acc70a89a9016e4bf2628c7590d921b34367863118a1384e3ad8759098302042604c51887e47a427e4c4f888210dc3d292c51d3e0af498847a58eba110473284e9261e1d742209307088239942768e9f057211043d292b518a11e9673284ed0f4a1104416ce9f05664a8a3d2c4410eba4c342208e6509da3a7c27284e90e0a1bf432c87a525f220b462792cf18a349bc7374c4f888249bc70b482d8ebe020c26384dd0eb21d746288c530d6a313a3d2c4411cca1d740c2882d0f4a384c96793029c27110473284ed1d3e0af4709482d888239942768e9f09ca39823d2c03107c6131c04487a70f4a22e4464882d109239c297ec05d01614b7e23c84f6a5b302043ad875909820f9c00f84bd0ebe02c405b84e0a57701ac956d2b903bd110615b8440a537177c27e4e718eb611b421d92df09ed11067328e7108813a061e88a949ce31d6c27280810eb21304015875d05061d6c27285d90bbe02043ac84c107ce0f7425e84c3092e4aec7388e8108ce20a4463884709ee39da220c2bf08813a063ad85dd0a724ab421d4e7f8eb613a42ec80b1017a17d2220ce6508823a0403f929b25f911063ad875909da17642ef9315256a4b643648e730d9e110473f882908e6231c42384fd1ced4c5698a8e5785620aec72b44418eb613b42ee85390eb24bbc1f184410c621b3298ac75b09da176438286fd0eb21b3432a805f0bea02f4058807f26270aec72a530ba4de3a5a983c3c71d2d3996732930b260e0ae474f53118eba0f1c72e530f878e3a4a97fd2ff09814c2e3ae930726164c3695a9302a6173994984c75d078e232a74fd26f1d3d4c1e732930725af4ad496b53079cca4bf61d888caa5e300c40454e61857a3982732d2f11cca4bf473d92f1056e49bc74d530587c64c06236843ca5fb1d64364875f0eba01fc13f8283003a02c416786e49ccb4bc43ae930125e202b473292fb856e39ea978c75b0ebe1d6498292f101024bf2978d2f125f54c1697885a109ce4be2981c3c71cdd4bf697e84bca5e30adc2d0875b0eb24bbc978808109ce007c2605301878e3a6a97fc01f01614bf626083e709c2007c05880b715f54bee2d092f98eba0f1c74a4e65a5360aec73252f7867a195297ac0b70dc94bce3ae807f0eb20a0c015875b09ce1302978c5a10eb61d7c3ac92ef0102139c25e84c100560f9c27087590eba0ac40588283016e39aa977ce7500fe4a6c716c2bb1cc138a671685a11c514bb697682b705723a4c96c8e9ea5db4ad47378e7325b24b5a3c6c8b90f194bae96b8e6f05723a7a974c13b02394b9e0a0811ca5af0adc96b52e58eb61d6442588b9105a10f41ee83e3056e130473a52e3a56e212a96cc75925b136f63bd8dbc9cd30ac473748cb91960af415f8e5c919739a415d8e9e9167232c45986f2979f1d6c3ae8bcf07660ee463052e18eb61d745f28cd1077a30ea96fc5390bbe175a96ec03500c54b6e15b82ad1d054b6632586cca5af0afc74052d58bce13f25e7c75b0eba30541da8bcea5a71ee43e352af83f24aba411c8b910454b460fc82a69067206441952cf80f61d643ae829904fd4ad603f929aa55f1d643ae807f052e0a028f6d2b903b1391e38286fd0eb24b4a722c08700ca38d695b87a69be7031c08d4deba4ee032c0e6480f9196203a6e9c7b90fb131c63ba8da698d7214440c87aa98cb1ddc67a4c2780f602dc14e92ae98370ed495a4bd78f0e374a45fc8c1117d215671b927d1c4d1d4e46588548ea30b6417c46f585b20e1a135c26b0dea49bc3a8875295f71d7c3ac92c68fe31d643ae82828ea31fc43a8875b0eb21d740ce802705063a0c1568e6e8ea349f43a88b510fe21d8438486fd0ebe0d341a3929b04960a8c57d47518fe21d8438486fd0ebe2bec5ae834d068e4a6c3a84b5d8eb21d745eb92d723d92d463ac875d16b92bee3ac875d16a22bea5aecbd718851fc63b0875f0eb201fc03d82a712191d4e37a8e3324de0ac471b47518496)) (q (ReplayFast.packedGroup 6 0x4ba313c7150c4d18be38a862e8c571c54315462d8e2a18b229bc7170a6d14c638b85308a6b1c5c29a468d8eb21a32348c7590d211a263ac8688861b1c6418643138e320c4a185c71906150e863ae83a0873b1d741ce43998eba0e62712c07d23a9065e03e8196832b01f40ca45b98eb616e222cc05f08b1116e02f845a88ab017c22a47f180fe1fc2711c7312499387e38c920c9c3b0fb49044d4780ba351a704c19b1c11380e0cd8e029bff066c6ff4e0183363802703c19b1c0d386e27485da9c2f056c0ed412d80b605b40964e11a3da018a707c05b02ca4a3a6fec5eb09064aea6fdc60f005937e60648dbd80b604b26d7c6970ed135063fc87eb915e1faa630c6930dc9317e2ad85ec98b71a843b44c5180b605ac096474f8e661d3a626c6a1083213625ffc6a509b1117602f845c97fb17642ed85130b6d0c5e18b900d0632436218bc31d062e406241dd26f03391f0e40c883a8f4b1e8c24dc8c70f850efe6de8cca833b06741df8e83055e126a1dfc19d077e395c0cec19b033a094470087a503392f3e01484328f4b4ad43d248cb8f0a077a0cec19d11951eee065802c833b067422082cd259a1eea220c7590881259602e8333025921560158432906f36cc3bd8cc48f37049406d419d833a1e6c1df4829889a159a3cdc19d03361e6c0ce92b504a21e960cd82b71bf91e6e1288e00833b067462f819d1cad1e363bc8aa884ff13b43cd419d91961d743dd875900fe0a0c967819b0e121bf43af870709ba09fc27684eb033a390c71c8e371c7637e47178e3d1c2220dc263834d1c4615ac18e854717f906763dd827f09d613b43af92cf09ba1d743ac807f050609a40cd875b0dfa1c1c0ce8e011d2a3a5c4b28e9b1d2620dc26385a11c4e15ac2a38d4084ff1d743ac807f0506007473086c8833b1d643dd807f0eba0a0c0ce8829106e38b40ce86fd0e120d34967875d0eb201fc14181f304fe0a149578855018e1e947558ea51ca2386c1f1803b098e022c006878d0f4d21563af84dd0eb61d747148e2b1c1e131c6268d45077a2ffa41bc027003a1c2437e870704b60d142b081349053066c15d8dfa8f8b0e0c4938947077224da3ddc7bb056e0ad472e47bba62639ba3d2c5a11051110672386c4833b13b4962419b8eba0f1c0ce819b0882126e1df8e5c8883066c0ce8c50877f4ad41df426b8da613e20cec19d25ae09aa0cec19d03362bea135c19b1cad06760cd875b0eb21d74056826b033a009c14183bfa5b61e92135c441056238ca0cdc19b04d63a7c15c8bcf04d7066c96b88cb033711043b0875b0eba09ac71b8e9700fa4a440ce801b019639a422088551c6e1d6c3ae807d033a032c70f813b0336139c27684eb1d2a3a6c74983e31cc509ae22087610eb61d741df8e6b077e09ac22087c509361d643dd86c8893709ac22087090dfa20a41a6927d09351f163ad875f00fa01ec0408e1109ba20dc71d47bb85a24bf21dfc26b08821d6c37e875d0e0e13b42758c610f7638f43e2927d1c5615ac2a38d93077e316a630c4eb015a0adc70b47bb89ce02b43dd82b718c11eee6d792b509da02bc056875b0eba38c493e819d004e03040658e650c624c1441782b7115a39ec7128e1d0f76151c9744e658e121bf4123824f068d38c66d792b508820adc7184daf815a1d6c3ac875d1b5e067401382831cc936be220849b857638ba135c4410ec21d6c3ae8daf1c6e3a5c03e9291033a006c0658e690882215471b875b0eba01f40ce80cb1c3e04ec0cd826b09ce13b42758e951d36126c7494e6b9c7a01f4948819d0036032c734ce6b016136be15b84410ec21d6c3ae8daf256a39dc718807d252206740658e6925fa39ae05b80bd039939a62208e3124fa38943ad875d00fa06740658e1d027600cc13584e709da13ac6308e7b1c2e126e24d8e6388da151c72ac0651c9710ec724d2950f2d2f3e220875b0eb21d7471b8e6f00fa2f3a6d7c7591b5e4b14364805f1cc24c4a6d7c0ad057636ba70bc4410eb61d643ae8e39179e39ca6d7c4410eb61d643ae8e2f179e3952630c4410eb61d643ae8e3b1cea2f3e94e819c92e34a5c4154829979e4b82220c75d078e110496d8971256a20a24b8c75d078e11044b88c5f9cba31461578e8292e3110472b48798bca13f2414c4410f4b39a47354441a4de11043d292b51cee0adc74b47c589da3aaa3cdc5f50bb11106937879b0f4a4bb43cd87a5256a110497587a5256a36bc236875b0bba176429c85df18a111063d292b525d61e6c3d292b500ba11043ad875f0f8a20a472580bd016201ec0408e1709ba3a5441bc4c712e120a62dd8c5e8f8b1e943cd87590d9a18c436486cf256a0174220875b0eba1f1405e80b112760efc4c547c58b7611b422085f11c921d6c2f392d513024b923cdc75d078e1e9495a92eb0f4a4ad4220875b0eba13b4275879b1d2639cc6308ea48f3713b43d292b51b5e398c23684e709da1e9495a84410eb2317c724879b056e3a5474383e30f8a1b143678837118e20a421d853f1d3120de3cb884700d6019c27e813702a600c42ef8e1f1c2e06f490d47c587c611b42208631260a20a441588c711921e5c3e2883700ce128c000827103151e6e3d292b50882398c23684e70eb239bc9778e6d1d3a1b14367879b0bc239e23cdc4fd1096214442388b91032231c3cd87c910f2) (q (ReplayFast.packedGroup 6 0x142c99653d78bf6187a9eacd4704c14f4e62580b100fa487a9e8c4c7098a3d0a9e7c85711494f367a581491e614f2e02f8568a79302d47a45033a06240cc31a900aa63711b498d843ea78f00c42638088a78b168424e502d890611e481653c38c96091a9e0c0c7030d4efe97184f8a77b38d40434e65808239929ddc6970d154ee61c983c4a76f030c0638f328f171e2c3cc53b580ae00b29d9c60b0e721c429d8c0ab0d914ebe319843ca75b034409a53ab89d2116a9c4c4e327114ea616e83ab06194e9e1ca827aa74b1cd41b78870a74702dc05053a1813607329cfc5f90c394e76281856d0a4d4e6e4418886a73317e43c8539781f20c329cac73510e14e4e28985b2822b032c0ca410f822a004c08753918a1a20129c7c5cf09754e362868530a7171a4c3b4538987da115a9c3c88b11494e161bc8756a7071a6c37253518c0e08743144435a6a2133a215c42b002e10d29c0c05109a64dfe1f3842ca6fb49349bdc6ff0c514de63fe82f6a6ef14342995375895e4bba9b9c2df243d1bb63a988890c361bb429253718a1a14d29b7c229061d4db639d856aa6d71cec1a353698a1614d29b3c8570a494d9638586290c4e015c1f4842ca6c7142c299536185ba0c3a9afc4230c594d7692d8750a6b71cec0948346a6b309dc1cf53578c061a229aac4af0b614d4e03b8494a6a3224c41e534f8e7604a42b2534d832216ca91cc41d24714d2e303802ca69321cc42b8526a68f041429a53458c0e181401653438a1a16c29a0c3a50ed14cfe0f280b0a67b041c188533b81f614ca99cc0e7035d4cde42287ef05254cd6114830aa66720343e5531184ee1a2a874c6030c51408e16c8388862f408c18b931121d14cc62fd867ca65f073c2fa532d820e14ca2d3c5050b4d4cae1ca83caa65301ec05a80b0a64f1d9c26c532580a2027a991c4bd09820f9c2705321a56220aa98fc3e308e64c7621e931b9c92019a98cc547253e484409153178c121a2298ac03708ce10f47248064a627011404f5023862e408a988c31d06364522987c5d30a2616c2986c0d103294c2e35284dea61316ac71253078632046a074c08701d2076a981c0d705be065297dc1691b794be638881fd005a181411a52ef8a2617342d852ed830236f2975c0cb0366065273dc3e50ab639ea974c03d0996022a338c4810e9619c274dc6951d354b960ca819901b216c26fdc6111bf54b8601480cd019e1174323c6410c8e1c4296dc6130e214b663b386dca5af0fc41f78710a59f0eac18552c7916e10b2962c69d0db94aee2858530a56b2274957c8730b454a8e8ff85eca54314142d14e11879e384294ec0bd03d11f963f2823ca5230b74185528f89d21172946c03108f2132c93ec0651c6a0222936c05301920c1c0b4810aa4b31a5c34752418ab6176a914c7b52525486e3018626a40b0f1c1e483a7240948660b292a0a41b016c05852098bf2187a902c2e5243d47b60868115019a0c2a8f4c6cb0d92477e304868ea3b3142c40251d58bd613da80cc3df0875403635f80b09d57032409a40e9a5621f5a01fc03f05ea03a2752c8b708613a7e18d8df29d3b13b43654e9b8c061a3a3f2c7e5087d3a6604380e90f621e9a74bc6090ca93a56349868e9d2701ac97184f69d07120c2f5806b2572076a73dc4e908a939e616c83849cef132c0444e758bd6076a739c6250ed139be1f2842c9cdb00ac2174e6b8e261da26e9c5e30a82076c6e9811c9cd3151c0914e658a4603aa731c68f0c06184411a4e6187ca117272ec1fd0469395e95b80669ca313ac1f284569c8f1e443f94e4387be10f2152c4eb01610a861528767054138f606788049c77211c27b4e398382027271bc02701a60c3411a486590ca1bca719c7950fe538163da8df296bb4adc03548cf87ca10ba464c3e50861231e18a83c891834a3403148b983821da245bc3eb07d21c4245ac063251a37ca458c7ff0fe522be097834b8e760d121a1c3430e060d2a456c74b06cd158e2b1856491571c4c90248a789064862450c75b1c091d3e389874e913b230445a48979182225a431c8c110c5200e460880291172304445488591722272435c8b910d5201e45c88068fc322e43f047b191721ec23c4c8c70f1120d646388aa903b231c41a47fd903a1ff23f7c81d0fdd1f4e40e87d290cb2214432485b910a216a421c88510851f4644287d0913f22bc4534899915e2262420c8af10812236457888c8f23233c3c84893919e2282441c8cf1125206640c888290df2064437485190322142413c819104d2206440889e90172204405487f915a21fa436c8ad10d9202645688088fb722b43ed478b91921e2a410c8c910411bce45b86f28f2322c4379400d8f2200323c5c78b00191e263c4800c96a32d745a84e318e6649b2717c3a324b138b603f92408eab1c4c3aa4e2b80a648a225cc0810971029603d80a4814301ec05046298e2a18a2187c719061d0c4638c83109c5301748ec44bb810212ea25fc081097d1a2e3ac868a848f0174123428380fe0a0a13dc07f04f509f603f827c9c4f01fc8ef428180fe0a021cdc75d073514ce38b85328b671d6c2d9468f8eb21a3a2dac75b0b6916de3ad85b68b631d6c2d8445780be115a099c05b026504d602d813480f3016403c409f80f6027a04ec07b0139028e03d80a28263016c098412f80b6) (ReplayFast.packedGroup 6 0x4742a71c85d0ffa0bf2a6dc7bf1032172a791cf2329ba536aa70c20d05fa537ea158620a9bb11c4239846d2389536e791805f29ad3c8e02f805924423c8c02f805924423cbc02f8059244211a479454d98d3e1da2a6bd4d7090612148da54d7a35a121c8d754d58c0218a2a55c70b0dfe159a32bc7192955194e32b86ff0ca5534e3da811aa9a31a9404d84e0932b0e9c1e3492187c61272487c90f124208344ca54cf841a188298ec69d0d2612ea001c00b00064c72a66c4c30865532e34d8626a99300dc0328407298f20843cc54c58bf2186a990d3210111530e3c184f8a9831a8c3b454bf8e6a0dd4438531587be4c52a5ed379273d52ee2858566a9730df43ab54b79d8e052c76c54b582863ad2a59c1391d913eb67d68159028205347d84fada9663f0c0a38faca96704ec0a98ffaa3771a5425d5101a372440487b8633220546e6a5991b90c6a46eaa59c6370c72473a9d0c3ad274152c63fa82f8a95f082c1608260a95b0e8c3b454ab87561da2a54c0e50ea21fec42d941aa4cb180432a48658e56219493254a78f3a20bc236843b000a0192a52c6850d0e193aa51c70b0e1e0822a50c28304fa0b94a4fc3a507351e960d285a11cee1e94a43549d87be118c21d549b8a620442a4cc4f71caf395c4255497808a02cc03c5495802e007c012802b23a614d241cc4c5093a10144118838a927482c22b549189d6115aa47c6090d2126d64e289b906be26d2a46c0ab0d99522e269948987ce12e2a43c0c5034a06222d5c5ab24e952161d38768a90716840c55481818e048aa3fc0b5036a0272a3ec51528f70fd4388547982ca04baa3bc5ad23cd51d602a8493085d51ce0ff827ca8e303542ab8134a8df227c43a546d892e19e230bc7f30ffa1e4446286170e9951ae02d812f004202c2a28c08528a151a628594678e761c42a32c50f085d518e39a837310e15186200945f8bf6186aa0ac73b0ac91ba637486eb282951761b693a8a8b70ffc335861aa8b31d9c0e481c7009a0282a2bc6010c4d5156421888ea6ff18a4313805726fd514e39d8560884316fc2d1440f881e108401654518362494c2954bcf80262f3aa27c0510149477e040807f23bd513686390d90cee438aa25c5fb0c3a4de69bc8890845f01ec03f86a3045e0aa2a24c3f90a69405680a90d1063a44c2a23c85310be152aa22c871288702b4040807f0dfe1cc4a1954418dc61b94815c6930d993d76040807d0b693d668158f5d098a3d62815c4c7099240aa4c9d14d204e0c6c8764981932626042e0898a932716f42e18992a6cf0fe49b3543f810201ec34b84dca87b100ca1dc6f32873216c292543790b61bcaa1ac69b0ed150ce34786910d261b2aa18c6bd0dbd5046a0887faa85f1a74a11542d8c3a50ae44687f8a8530894150542785ae038417c542585ae0be2414c737105142ae7c9828b2155508e040807b09b93ee62fd861c9ec701fc7dc8f63034606947e04f639f7201ec03f8f3b03423d8aa10c3cb033924762fd826d0cf523ce24c85a2864b020403e832491d723ac47988d701ce2382479c0e301c22472475c8d311d60394479541f9f563cc40d18faca83b1cbc92a541b8a0615cc29354198bf609b4a0bc4990cf95056293899185f223be3fe885c864b14342db416d91de0c944c880211b7a04d41e1941502da0df447c5415a80650364b0940b8ef626c20b6c16d02d2410a477c32511de00846de813528160df4a01540b92660ecc4b053ff8d3e0a9a82fc26d071219ec82ec89f10254106446861a9f7301ec03f807d1ebe41040d38fb8a08701ec03e8f619eca5032192c021026a50241928f609ecb502c7e281a51ec93d863c08952864b00849ff899111de01ec03e83c3064a23b44948185126a0ed482e8fbb1ec2069c821812d20a61d2c82f4325864a0ecc827c3bd12c50c9608b940f030a1c8c16d807f00fa0e1c827881110060ad4192540da81a410aa09c79311894ffe1e593fea823216c29353ff8042383c6de816913224ffc3c08928a7ff4ffca07c78111e14ffe9ff8e62a813020403e85130b6d38d601880651c6a4bc24c8d4011321501e4588320a80b078c0e454018f02398e3ba8962932300846de940111de04d44c88767075a0eac1e18e62a80301ec03e816d02d20712731c08100f6004403f940312662584488892307660d448878f8704da0a2c4d38e63214526460108dbd026a24f409681e3280625843c38990927b01ec03e81c891df00846de813511de05a4a04940491df00846de940111de01ec03e81c503c624dc3c3893ca8035004a049407128950367dd81a71ec1502e0d081a31e8150263c08936a80f00841be8dbca803008409a9401280b2514a01c73310e1500649b892707860d649ff8937124e0f0c03d807d1c1e251c1dc90531f0e06947ed53ff80f60d64a0093ff1f0e068c83c540180fa414c9ffc3b30772251a9fec05101414fee10282070e2142063888207243d416684081a320b14fe69c984c0a7ef03f418953f5829204829f9c5e10b954fc605b829901414fbe1ca8194a7db13ac22d53eb852e4fa60fc827aa7cf012403c53e5880246929f1c7750f0233ba696c66b0cce34b29f0c6610cca197469353dfa7b64f7c3bb877b19ed4f7e6fb878519f54f766c5877b19614f6e3be87750f0233e29e5c05b27954f66289934ca65b)))) (q (q (ReplayFast.packedGroup 6 0x574ca99961389ce1b72b08c02704f9583e027809eac1b487c17283c8ac1750ac17d55fbabf6569e3c095a6ac07223c44887fd10b6580c17d5609859a0a8aab7c35f2add581e16682250545581635a8b70ac071bc4295560190b614b2affc721198557f6a8c9455099d55d63bd9587183137461fa8612899b1e1c3bc8aa91942039c20184cc8bd337443bf9574899b14b42f484ccabf72b6c3bd8aa6abf3327c3bd8d5cabef099c98982aa9f933efc7e481a31ea157d628d81930b65560e0739582abe70b3437255f18e6e193aaf7c3ed09c612eaaf6c48b0096124aaf5c4e70d99574e1d295d289eb334427a8cc2abd315c455d53418eba4d02a96d52d0ad1579e05584c0abcb07540e88a58abc702048e985310a660f9caf0c0f50059577e0c681caabbb170c2d155db8cce19ac5c15253a4a62a7a4e0c1d513811eee04085310a660f9c3dd55d987ce14c29a3c425268d575e065810aabab4bac2f749699e4625a24a4cf231291574e3ae87690e2657462f695ccaad755ac3bd8775199d55ae66887811b85559eaa9877b2acd554e65987811b154b26ab595528f071e0c3c287810f0e37523c1c7830efe1df466c478399ee1e0c66d52b3a5661dec96455cdab9a573e3bf87810eea3372ae6d5cd0ef61e1c6ec55cd99f61de466d4dd199e61e1c6e855c9ab92572e3c0954aab932f143bd8b76aaa357243bf9550ab932eac3c38b76ab8f00a400b8110ab8b037417c55c38a2a00b2ae0c1290ad107860f08110ab7f496c73c55bd8a5656ee42d888eab6f139cadb55b987ea0f9c31355b7850600ac26055b58832515aad9c3f90c4d56c60688196ab5f180489a55ad844a18baad5c7330ac1473e2df91cea26b1cc432751338fee0bf2839d13320e6179c89a4dcd8d5a1ad46e649c781ce03944e355578b0a555a5dac6ad0d6a2ed2ad4c5770b1a341a210c50508414e1e01682ed24a3145c38852218bf64e1ca3048a7a442229a2d3c5050b4e494429255a78eea2aa29b6c51702564db2ad2c0e701ca26e24c9c5c31325568e27386e0ab431c4c9ef4dc9ab421dec3c38dc8ab43339c3bc8cd2ab3f1dec3c08c76ab3b31243bc8c3cab37408c92d92caa70f4e1c33e4d899b1232cc3bb8cae9b131dec3c28d88ab2f565caccc77b0f0e35caacbcca70ef232caacacca30ef6359aac9cd850ef632b2ac8cb9b0ef62d9aac7c89d114a19f2ab9d58f0f0a1e1cab9558fab1e1de43bb8cd8ab1f33e43c18cdcab1b0ed4633558b99861de465b5563aac62eb43bd8b6c98cb100491b4af398ca1dec5794c6598ca33c2ac2d58517af1dec5eb5585ab0a335aac4c34f10e1561e1a89424ab0b1de467a55838ffa5092ac0c2310c5955fe20c848eaafb22744524bc397861ddc3c28b7897872f0c3bd8b74aaf7109c270557998c61dec61e5577859a53f2abac78119ad55ce6eb877b19b155c65028439141955be1aa8beca4a7074c5055247a48e0bf20d5c0e70a5a494c0d5556da9c614b2ab5c7872ad332ccab3c775196155963ba8ce6aac71e1c3bc8b78aac34fec141555f83fe0a0aaaec78719f1556e0658112aab316042c1856d1a25555e2c0856d143555562bb8a34aaa735c43ba8d72aaa31dd45d6554f8e2a1da2aa6cb772a971dd45bc55498cb652f271bc0c91c6d4fe627393f89c230564708483987c220e2970c4eb25c1549e3869526a9bb1c84a6e551580f65452a7fc69929fd551e05e81f0a9cf00eca7354698e2e51a2aa2c1e30bdd34b632e8d2ca9fb1a743724e45806239129cbc3ab272d53ae05b94fca1d300e4a7548a18d3643a20cdc19b114154a616f9528a6af1a549ab422f875208baa2ec0f928b938b63418e2caa871a7c349869d2a6a550c05580a3014254e400b84beaa871a7c349869d2a6a12f425d9539002e0292a9ad5352a7a0282aa0c4bd097600ac1f9934d050154fe12d86e2aa7b005413e553b832216d2a9cc7672a6f06442d9870f243d54d6055953384fa00ac25d55318322543aa97c0e5283554b6a298e0eaa571c04926552987460e62a93c39b07420e947164e39816a38e2001c003047954963868654aa47180c34a8628aa431c3c1a4551f876607547e2551d80a6044aa8dd15b22d219dc88949db86c60d7c4ed551988064f5aa6ec5710a06153275ac72b0e421c9c6f7415782ae3ad2a6bc73b0e721162336c6690cc619b46ee5221a9ae48824efc9df16c60d844ff49df86be0d8c4ef48a7a9ae3ca44538f2ea9af5374a6b55178e76156c1a453e18cb619a43338d2e9a4b34a49f08d24a77b00c49de52738aa649ca2d5c0d90b55545602c80b323f9544e24185eb09f94c4e0599312aa23011c06481670219543e28685b2aa1b1c4445b950b8c1a00b2a84c3e1098a12729fcc68527f1541e0f1933f0ba204ba9ded3bd00c5486605a9218880f010c23b8619080d541627285ad0bb1540e34b860f095a1a22a6cc3ad29b1526e040805b06820cec935871107ea00b297dc01707ce51f416e949a8657032419592faaa0307dc12354ff84ee0a8aa7ec2991f6b014404e4ec39d86051c7da54fb8ae615e42bf8d70a9f306d404f54f7836a065a8ddc5050a4902be057801f001e13448dd842ea9eb1af432954f38b5a065aa78c547023953be9bb842ca9db095431454eb834e02223d2c0410f4953a63858534a9cf0a3404554e584da) (q (ReplayFast.packedGroup 6 0x1dec3bc8fd3174257427e9cdc92b9a2c24106962d05f6589c16b873517cd3f3eae98dc5009e1d740cf84972ba2584c260802b0052005c11a81131742039c6e4961b041a3f4c7e785e519ba518cb15561b962a1e1c599559195ee2ca408c89d6aa7309f41cc4dc5809e1d74ae98dc49f97038c4f34dc5ab92558c5d0d61317412ea6b0984bc9743130499185f11cd6005c71c4421aa822e842108ba895971e045818ca919562f84106865d05ae0d54a5e404f809e44ca54ec34f0ead2a5e3f5889f052a19e416086a90dc521166bd877b195113361349330809f013c34e869f092e54e42668a970d3a3f3454e8acb108a35646a8c77b19352b2e34d8de30ef217b46e24a9d8d3e3f2a266c04f0d3e1a74a9c84972b22586cb188d51041a100ca8c962f111e210c42d84cd0ef61de42f68a9c899b1a742f684cd159526464c8852c9aa3013c34d8d50ac63013cb1887790ef61a742f68c94ac631a742f68d490f0e3282b17c0e72c064f5ab12c7811941587e0729601ac02223ab0dc04f2c361dec3bc869f0bda2c22b0dc69f162a1a7c3c3962eaa7354d4a9c55f58ef62ee2abfc2550dc955d62ff94ed85ae1cb43c8541185a21b929cec65f176d4d2e3178629084e4d2a027c04f226717b4acb43d385ae0bda0d5d42b05f9013e0d595d307a6013cb0d83a72bea129c0c88d4d0b661c2c387922f0c5a109c13e81e1003a312a027c5ed009d2556a7688708de70b941c6c7390691013e040875d2ba606acafa83d3033e013c38a84ab092e558cae695850ed2039ca0886f30ef225549ce85130e664e4c438838d069e1c443038601005a335421395410c5e22941059132a73b1de464095cd2b16518c28187270ade2f9c29382d710a621743c887fd2ae91bcea0895cd2ac6039c3a78cdd2b9a562ca318503273a2fcc42e885b05ae1cbc3fe86f32aeb0bec2fb820b0c515046ae695630e9e1dec3c38d2301ce366ca3185030ade5044aba404f8832138431392ab0e1a55fc02f804ea5f3144ca29404f8e2a106427086270c5e1c2c37f804f25f10f4e1e991ef2c3717b43c6d61b0f1a2a72b0dc77b0f0e2b2a8f7c75d074e0644b0f41e1812607240f081ca87a70f4c2f6958487a7574cac884972c363544b12963107a608342f680e7092e58b417d82d717e61de45f343d38bda1d741c08b371cd60f4c8f756318bda58ae3c385fb01ce58acaba562f8bda2ccab16c5fb2c571fe444f86792c531aa436e5627ab120bf2454c7d111515896a3195d0ac472644a97561b81ce125c3c0877519ce17ec58a820d0dba1aa433c88a50fee222c17e87470c39584616880b0ac0b58145bc55918bda558aa99cbad0d6a2ea2a2ac2d706a20bda9bcc2d706a2083417b4feb88063dbe10685f905ae0d449bc861e957f133ca2a861e908b100c04288448edf133ca2a945e835754cc6a681ab0ede2ae43bd8a988edf58440d595910ede2afa7b4c04f01491dbe3bd95331a9a574c3ae95671606584c6478ca9097602141068e6b0056005c1f980a5046a16cc7b7838b0ede3da255fc1ab2ba654cc29295911a9a34fc6c58b251af6021410695ef2c2612ec015801707e6029411a95ab1ede3dac6b3853f1ed9149639f9566835754cc6a681ab0a4a2a5e56a877b15451496b0895d32a6635340d58feb2c36588c24b8a970a4a1dec54f85fb041a100cb0995190976221c015801707ce224c11a90b50ed619e2292ca972bde2b6c5679613041a100c25d95190056005c1f983e7111e08d4ad590af216a216c55f85030a7e149254bcaaf0ef62a5ab11ca7f0ef629eab0dcd4d2b4d57f61aa9537a6f25462a3dc2d706aa0bda99cc775150d3fae544877b150535361d3953683575844ae981ab1f9a039c0cf84971fbe35347e5808526721dec7f58ce0a673378c7f5c40310893f2e59f877b161d3536ae996211a9a3f2c6ac4fe387e651ea7efc73f25653f365df877b16e506aeb0881aa966f2d0c3bc8b3095d7535432982490dc506aeae98aeb166e06ac24b961b01ce067c7e6877b192e3f2e10695f52ba61d74afc96131cd612ec015801707e6044c11a85b31fa60e2c3b78fca966f06ac24b95d315d6586c073819f2bea2cdc7e6c0852bfa35462f68dc8966f57bc6ae8d51041a584c25d802b002e0fccad58113046a350c7e68fd30a7e3f421e9c779161106aeae98aeb092e586cb1080e7033e06ac3bd8b0b08061decafa95d30eba2c4cb098e6b0976005c1f983e7022616cc7f5838b0ede3f7a0d5d5f52ba65884073819f2bde1d745a18b371cd6100c58a96130976005c1f983e7022616ccad58fe31fd6060c1c58b290a7e3f7c1e981aa908b039c267883f108a215c3e9852b267214040c185b2ac432c743bd8b00ac371e043ba92bd1942021467395fd841a100cafe52bd8eea4af2575caeb2c2356e4b0984baaa8317fc35a867895d7574c3ae84972b9239acaa085fb2c22100c5758085099e20f444986790d524b62575caeb0ef62b72b08cb910ef62d92aa0cb6f0ef62ec2a9ec085099d54d6b08953d2a6a51cc0409541074e06449ec81c90962482c2d981cb24960814380811128f205c4b0d561f8b66587637c8768ac370d241e45619841a02141494d858eea3612b0bc7fd05f5585627380b09b8f379c3bc8dc695cf2bac3bc8ae697172e443bc8b8a974f2ec43bc8ba6aa67) (ReplayFast.packedGroup 6 0x2cca64ac3a7004e59d25d6c5fb1832366c7238bac9413329c65b8c950ae62822723c20d05ae141c3978e4728a94bfe2748652998b0b5c7234c95998a133464a4dd781024bfa6e6c3a70e26144c0c8873321020b94a04924a98233734b4f8dd696570b5cb7d85012a65294e5958c112da6294ab7dc2d70e5e227291fc0dd04160c42431c37b05be0e9c6508cc319ea2854b7c84990a0e16f408384f5061a21cc1b78863247e2fcab7ccca119a233d450a8cb30b0a1332b7bd2bb26c60fe406e81aaadeb0de443856f387f2187a521c5bf0b82290ab33c69d1cd554d62fd867a9a8308341498d4105f90dd60c883a72de61c04387850d0a36590c90f9667002a51cc1bd96912a6a176cb5080ab06ea02841a49479039142063ae90812c8554d60c895350b695bce0c8934d2de3595c2db566783220e9c91796671c3e0dbcb5056ef841a533c14996ed8fde2242b75c4ab2ce15ba60c896e7874e5a82b72d347082259c2b71c20d28955b862fd85ff19bd5b7e3fa87c0accf0e9cb339642adbb51bc33c56db80be0a92b6cc37906195b5e29595bb28bd5b5632f939eada70d4c2d3c20d07a5003640c800c899b126420191bb0b4e21640c1889f099a487ab68d24f110d5b3e3728257091d5b3696b845cad97100c8dd96c9ab761882b63c4031f355b06b6095ccad8b15942b396c389d21762b54c015004e5aa2b60d5732aff1a6c9be957f0ead5afe64a877b1a915986381924ca33b0ff48d0919d098e3e62683c75d2cc128d651a8d070af22862b56d6ad1a2215cc50e56bd8156176ab5dc4ed0ba95ae606a8130ad6f139425e56b5845218aab59c5150e215ac63d7882aad5f48bc18556ad8ade16245224a358aea163c51a56ab84fa0f24a944233820608cc18856a982225a42b53d6912d4b01440e556a38e0621c2b50c3c90735599e00a80272ccd588e0729622ad3f1aac6e7524b8792492ab4ec4e5097548de1fe9236ad37113424956998c0218aaaf8c44d2be15a4e39c9692ad2f1a6ca6a56958d3618bab49c44d0ca95a460e381cb016a0282b47c50523b55a3600a802b08595a2e115862e96db0d7c5f04b4f96da0d645a756898c0e08643165687a44e1582abdc6a1012e55ea2c6cd730b1a3432b42d685194d599e0889666ad0b163463d49df93be2e14512835d191559feb3289d913ba0d644f2565789ca176aad4cb9916ce0d645a44c17acae305a48dcf231235556603e80192cf535c66b895592b5259fab41d1c52116179c8e55681ace20e626b8cd712d065a026b8cd5f1ae215ec68456838ae2161c688566980fa008cb215665acc659a4b3256819a4215bc6cc567f9aca15d4685567d825e0d0ab33c3a72ccd46fe2df86b5093246fab3dc39b073a01fcb38567980fa01fc1ce4a1b8b2215dc2c68a1aacef029c0f8893caceb0634b215189a31215fc2c98d10a31328742bd8a44a10f02ac2ea5083a10646242f59086a107178c2f09082ace742148c385e7231959c617582ed005959be03e807b039559b6391872117c559ae9138dbd0ad559a61af835106ba27d2b32d66517e1599e0e381cb016a07c2b32c3531425598e1aa836106be27aa60bcc1706a2336ab30c3991c5a1c42a1ac7152869597e791896cacbb0f9c25d565b8e2a1d7417586070e2159663008650ab8b140437895c50a69595e1aa835f17cd595632a86512ca713ac22a55b58d4256d2aeec7150d4252126f1c5072bb935666f184031ab15946955848eaa1b1d7401682eb2a19593e1f384beab57142cad5563f8366065ab09c04d0139576607d8536a6831a7c9a055d18eba58fa027d5d1009e584caec84beac271a74b0984c12bb30fccaec55d1809e1434ae8964f2bde576425d84e7225258e43ab953f0925593eae88e230d3a013c38b875d0ed2129cb26c6cd25b1592e2118530ac930834a9956478e72183438856458b8616fc6cc564384fa487ab20d24f09e958fe1729468ac7b120423d846f232d58ee3868398aa671fdc44582fb2a66187a8eed1dd0e9958e6286853126ee58de1f38055085d58d630382190c5158ce34d9456ac6332840428b14ac370fe42984af586a22bd2aa1c7370e2106ae0d593d6aa670fe406e8534a8731ce4a864897914a225c31e513580ae014c29a51338d3656e2894c69b0db9013e0279132a1731c4c3ae82e50e6a1c4285bc69b2b7212fa85ac7030ca942c61e48398a15f0b5ca1e4f9b9742517a6e2c503174f1004a308ba1a872223a5c5c5050a063642573c0e728a11e361ae89d48bcb1dfc3c08cd2809f17b40274421ac4a57e2027d585009e1e3434e84bf07ea12f427392272b9a44d434f802b04fa005c34d823507ce550c24b85e508421dec3bc8dc919aa2c2464a86b5041a100c85c44218842221c3bc8ba715ce2e2ca9984032a3244a41458f9a8bcb1a7425f83f5097a139c91391350d3e00ac00b869b046a0f9cab18dc90d3a1a7cb0d820d0bca35246e78403215e42e431990b68bcb1e1c6508403216a1794858478d809e1d74ae887130f1a4d045d0478daba21c4c6e2878d290b1d74a424421a49e224c2105339a6722a22b16cd390ef23482b15cde70ef63392b13c18304d2487aae9c4030dd93f4e03b84929b8b574c6e2804f0eba4acc5d095849f9f06942674dc5809e3714adc961309813716ae98dc501ce013c3ae84971f9e))) (q (ReplayFast.packedGroup 6 0x5bac2db4e4f96ee08345894dd7874e590c00a969096372c6c1068b8e9b770f9422c4d8f978219a45c24d3facca34fa33cc5fb0cf135662738dd69aa309949f3825e9a7f59fc5bb835716a9324e32f8dec91df024c16f83a7020e0c44b55830c90af22f43a644cd8a0a140c6c7409381261cfc95984cd05ca0b7c37d82d5012617ec6ac878127b637244778857192614146a88aef17be0834ac54c93960e2f94649820d2bf9215e5b58b4516ca1414391943c899b024c39f92b301261e0404984cd0eea2c52266cd3f012635646dd88570e7e0e9cae484cd041a599a6ddc7810e3237241d38dbb099b1cfc3ba956b099a32826ddc3a7032248bc185836b2dcd3566292809290af312c42b4d518bf6185a6a2c2d72dc534fe9ed809297435b4418548758a0a140c65a40938126598443a8ba09853100cb8148758df6372417282df11de4f74ae488752ad62cfc10689af177f100cafc4875967a355c6dd8c2919e6100c43a4ba1812659849ef48ef85ca1c3c1d381910b6e02049254875a6f223bc8dd41e19a6e1dec644409381261d3c9598bbf012607843a7837517420e9c43a46a78d4e1da243ac8752ad613343bd8c9e977f024c3a79566974317349ec41e181261d3c0f08b3f9626257e3bd8b4283c307849ef869d1b921d7432b92432b9208344af4b1d9a722a5e3bd8c8a935f497c8dd495fa3de0dd21cdc37328050dbe91890b28127024c1b7839a90eb370c2668d5c87370e9cab3839b2ad64acc26695f887374acc1d381912d42215c1cd956690af0e9c1ba81912c865aa41dfc1e30be90e6e1d381910736487cb21801d002a48bcb34871906160cc48408501074e0dd40c8969101ba09a42938859113e4cc424b953b0b9e5c021b7c37506de060c0c88875270a0efcac989af12be14142e185a510e6215c8dd84031aa126be2828d59167e2efc8dd820d10b2214c42e888d249e1ff430f85a50dde16ec17d954501ca29ca4afc77b197921d61b78191074e1d7473586a7270a257c43a9595099a2a5c6a148758bf60dbc0c183a70a0e21d42e189af099a1694439877b28c62f7cb7d8b64935f518c283877b272e2d9a43ac5070bf60dbc0c88183074e21d42668ca1163a2e4466294631805257e4af89af1b25257e2fd8ba112be518c28187270ef6324c5f290af16d52e866a28b2f1ad22e942018503041a2e8254bc77b192126be3bd8cb492bf1dec65248758bf62c9469f970f0932476c439887511164f5c1fc83ff1a1a2a5c265848b244e46f21b7c3a7245e590c90f96e7040e42e48eb96a906de0c2a049d367074e59a41ba875d135e4f7c34e8dc90cae312c92180932ad657243bd895f162633042e18e4f036a47fc2f84e4f841a59a491791ff1c9d312e34e8375074e0644625801d2c855c163938729181926be1ba875d168626bc9ef869d0cae2f141068c4b2ccf490c1ba8dc923df5c148f752438d3a137402784e5264547be1d3922f1c99312e1d3819123de487c92185cf18954d9eb8583752cce493439a85050b3e0e9c2f685f50b765a842ee8183036a13942d284db26ce21cab33c75d074e599c6c4570f841608345cd837906155c3605585dcae171d741d396672e0e5c2c3bd87851b815c2e66897098eee3332b83c3a72cd20dd40c896432486007405884a70b9e54eab82c1b50be95c0e2008d04a72f323c6568be11946476c2fd9396998b1cbc6629378ae034cfc2fa56e58e1e5b92a37d46f23b507861d3875d0322144cb7481e12c86487c39d871927f52cae59582f6ac170834b0593d6acd75adcb3556ff8e6e1c44a85c60b2a155bf634e841709b1185e3918616adf318341208654adef591c01653d3882214d22e9c8510fbd078664a83a70322144c9ec96430b6e174c00a801d005612ec0f093d2ade70644b5056d999f60d7453c56d391161fdc17e82f701ba1bbcb7985349827333c1a88c12ad57085c1b596aaada3085c113802cad831ce4121860b088e1952b57d22f03660c32b4fc44d091559d639d837124d10dd61ba95ccac83100cb009518ac3714549d955bb98d613daac5c4032a3256ec8dd55338cce28f230bc2d706aa1e44a1d861711760bdc30c874ca72f5bec43952af85a21b8a91fc377272d391e2c585711489373644487531f7248fc2934dc98d3a52126a4c49726612f5e477852a975b5b449eb4a098a02586a431ca5709eb0b5c1a9962286f756eca8c4375ad8237243a7837b2a6613d41ba95852d7e20dc24c9463106e218c504877b0a0e32da595d42b27ad28262fd9563106e218c3bd8cb717ce170c7234863975a33721bdc74f05be0e9c6e6886317ae218c3bd837b05be54cc27a83a71656298c6cd95970ae63522431d2af05be0e9c6e684f506f654cc66b82df074e218c504525fab764f5a6e6c1072db12cae1d388638322373227ac7790f0e5904a99837519a23284ac28b150932218c5bc820d09ea38c41a796f689eb1de43c38b1516f20834ac285fb2b1613d44398b2b28c62fca431ccd124be218ab20c7870ef254ccacb96752d3e33446508b792b0a2c5420184990bf6083430f874f2c82221a3cac795110d5a7eb3a95330f0e1de41d382df06f65be25d0cba12a3159d61ba9533874e1d74b3395729b9b0b7c1bc96ae86eb37341ba52af8e665bd2723d6fb255d35266d98d49099a35ca5d6cdb3175a) (q (ReplayFast.packedGroup 6 0x519a5fecbfd0b695d5e89984baaeab09b41c25131a91a1b7a851d1311f0e0a34851575380ae189aba8cbdd06b627fa73bc03d1ced5d0e0fc8280ab475cd4ad19742ae9f0b7c18655a38d361afcad193569d873b0c0a9813d1da15d360688dbcae9727ec53889e513aa566e136959a9bd737ac0e4574987ce00b2ba3c0c302395d16301869b0d161a3c35f9743a26612e2ba0d7411da205347ff5741827204ec76e573f9c260672b9ec3f309715cee0978348ae7313a422b50ffa2860abc87f571dae3a2d0ab9bcc77076630c2b9ac6030d361a3c0fc9716ae670b74a3348af915e0d0ab85d20b2e155cc6a4886e2ae5b146c0c7972d2e5f5a742db572d8b6216cc25d818f241559861369660ae5748341a457298e725c3c3885705ad565c1218bcc311bea35746e18499062d2f1e1da8bc6ae4f00cc0325725912619eab91cc4904da33d28c4c3b304da30aa0bbd2ed02ed286e50d9188ae430d24b8fc0d50e215c766fa826d18ed5c6e39d9250ae3318a4386830aae2f09ec34757158c521c34302860706225c4e079802cae230b84171802cae1f0b9cb8755e380ba578ab87c2e900595c2e36686e2ae0f20ec3b44e8382b63a0ab82cc47077a2fc26c8c5c11b215c0e1e38344ae03063c2db560597da1ad45f54b73ac0a2dca5b6c10706252cf65b68b3cadcf1cec28b82e90e21555e8e9802d01ea14ca2c6d6e72aae1632934c73b24d15bee04d84dcadd704a41a156e981f20c4ab6cd4530e765a163878344965b5a1459696d917895a1650a8cfb06c22de2596c35f16592f361da83b917991606b428c8b1962160466d5685ad0a161c2c18c80adcf34e46c585811bb1555e2c385831a4529461d989fc9487290c52885c3148928d6aab8a34adcb295cb5bc5bd149d5abe02a842d02220b7445b4c37986e0ef45f056ab87720ed45ec56a9819a033c38854df8d32537ab3fc71d2e0959a61748344accf49d40e25661a5960ed4adf55fd87722d1aaf1c05b2b270f1c1a1558b8a3616caa98cb45077a2d62a94c699075a537e3ac8768a87b0e9cb57830aa71f283c65e857d190d47be52b85891a31312e8f78c4b0b1215bc52751ef9ace29042be8d0c967b2cf46584b6d96da15c45b6858b1409312e68a8573144d02be1ba83a7015e0b94b348c4b23de1a742fa85ed03ca2c7c0da9643003a47fa92fcc8d0af6330a8f7c0af2103518c9ef4a77a1021e143bd8a76a10328443bb8a149b9313a42494c4b85ca5c1a5dec57f14792db6651857f14052d066c38a750ae636a259eccc10ae6284a057c375074e02bc34e8dc90bea17b437d8c4b2d4206d458fc4dd2646129490349cf96da1cfc1aa95a8939b27342b8858b139d273658f857f1399133663d857b194502be9ef80af099a1dec3bb8b10899b2d043c28b14815f13343a78375074e1d7473580af167a1c3c17582ed268e14c4208920b17592cf68f78374815f0dd4529850d2dd22ef464a80af0a61294e9c88b3c899b1d3c8408af31b120dd41d3924d0bea17b4381873103c616ecb739707030606d42ee84e50792136c1cc83f904d22f0c10693d7110e224492788930fde1ff4a9a828f24be294c26685a4a4bf0b1c35686ab19dd492e39b865082f34eb40bc51db8bba17ba85cca4f0ef62812857c445092542061ba85f505be0e9c9c7890f921e0c425d6c5dd0bd9243e1e4922d2a512416509878514e923be5918b270ae62752353d4df05ed024e049890f175a1c3c172853301f6420485c8093121e2eb41ba870f0a6214cc07d90810e7e23bc172837f05d6041411a9663214a083448282ed074e067c3ae838108be103490584bb22b21a9c36785f522ba06cc0de8e0f20aa3e2480e93c1098e1f2442884f88d4f1c5c3534905882e42bc48296e4a15f1e044814dd79b7a159a5dec70f268e06448574bad921e1cfc47780930e2e0dd41d3924b1b92393c84087750f024accab58b151942497c1068499218248bc5d6925d1bae0dfc5de9158975b060c38b8dc919424f6466181b30a0e14dc8ed83f91759497eb5b804ea4632fb45078119197942e639f96630eea1e049598bf3162a323416b866b2dc54206487873f11de57226ebc71706ea0e9c9b1850b1bad401e2fd945a82c7119c0b14bbd869e598c92e80fb03c6497c9d681c6967b105c40285370a1e17d42f681bd240e136a482cf2312092cb65bc836313cd2c6e39f967f06c60d6c5a2495f84d242e2487c8ef01261c5c9258dc912be1c3c16a870305d60b94299853101ba03ec08283f9249a08d41bf8d3f214a243c58d95e322b232545968b3d041a2ef2596c4991746582c5964c95832216da4afc0930e2e0dd41d3895f26c6142c64a8dd78e76490c8404c9581260dd44af9363271e17d24afc0930e2e0dd49258dc91c9e325447793d903c604bc91892b32b9217ec4af90070a6614dc6eb850107f2060c30f8887249e55ac2d293dd8b7617b2803c3750d9e177c1d3819f070206f40d9922f2c8641147b6900700564f0425f87c92186430442884c709f54f662fa8374a497492c9ef53978e0214c2727c375074e14340c896430056393a9c7c3a726cf06ccb50525f81f605ea925d6612463518c9185243836617d2918c375012647beb7385f50366475ea958532a3772eb48ed4e4faa624e3c2db495f9c9e08344af50b9892e19f2857c70f064a) (ReplayFast.packedGroup 6 0x90caacc12b0691553e8e591b308e63cb29b2d70f2e352d36198871094e729cc5f9835516f1246e48d8b4d16d544ae092834896af0f1c1a34b4d86aa2f9248dc35f06b22d320c3c7010e06036a00fc3a700fa01fc9029558801f1a6cb1a8715001e0eb411282cd2c0e53543178629055601fc382870d0dfe18143018051258e5c2c00d9556801f1a6cb1a801f001e0c5c450891b030e007cae6869b2c6a003c18b88a10e2a521448d958b12d22cb49b28b572a9e44ac300909ea2571c5434d94852c6a4d9414089df08b21dd43bd8ccf19822c4c6798ced193e311c24c843904da44aaac5d76500f6555aaa7c69b2c6a003c18b88a1003e246c92e9557216f2cb43ba90b6a6cb1a6c301958b0c5142de473896106ba248a84fc7390486595282acc3119f60d445e24e6f81660282450c605082a189a007c01f001e58cc73790552b9906deaa795c8801f1c5434d95cd290a007c1a7909f2bc6003c45086e50d361c543ad8769290a4d94b1a90b72d5606dc9199665a13216daa83c2d92af942de34d87150eb61da4a42963505a20284b55966724664264bae48a18d361b9438a869b2b9a521445090b72e0e1d8400f834f213e578ca8396aaacc31dd4596554f8eea1e041aa8bf2a13f573400f9055877e25a25a7cc17169d34fe31786290c0a10b24b4cd3f2cca2c6a48dc96912360d7c4a44b57aeae42dcb96920a94e70d641af8b56939f273cad4400f8d36007c1a796350e2a003c115968b009618a413182670e0a091cae694852a0d007e00f938292df25243c08968862f1a6c214968a803f007c34d83172c6653543008415049225bcae68a732caa1c0482a853294e741549b1496f8d360c5ca6a825704aa37fcaa74317aeea29cc941831712de181c10c823f05ce08224b7c2d10d365dd418b96ab27fa007cae697650852105453992830e2a5d7c07a852f2416524cbab9707037e06ec2f785b712de00b402d85dd0e76159a4b7d09f2cc226c4474859312dd59863ba877b12c1427ea0089b1122225144b08923134e427c1059660a13f24444bb8989134e126484f575f8d365dd418b975f003d5d8e67785ff19e95d7e29987010e161c3c314824904aa5c0ab55c62f0c4e092412a976ead131c3437f8346acbf08fc1044317803e1a6c18b938f8c4e4dfe3858530862f4dfc12b82551bfe1a6c38a95cd0ed20b4411580a1003e5dd4bb2824904320f1453984150c46597c9c780f50a5e06fc0dd920b29260bbc2f797570e2216dc39e855d2d1225a418b802d2d562582b44c7752ebd4e3eb2f801f082a4dfc12a95cd05a208ac05097752eca0864539928326c614cc9bb8511216e482c36685f52d121e049c7568992d24cfc4be896b0afa239a9c7c949271e4cfca8d89590cca252ab2fd37f04aa0924bba8a7325065de29bfc2d1003e5dd434d862f0c5210a49fe8607048e4dfcbb295cca6ff0dfc03c826294e7007cbba869b0c06189c314841508520864ac5818712921decb2f4187864a555a00fc69b0dca1a6c00f86270dfe1c34317977504920954b8181870d36007c31387050e2a5dd445096332b9a1da49bf8c4b25b229cc2f641878d36007c31387050e2a5dd445096892d1618bc10595cd0ed24dfc16880a104aa095c140818720ab06fc2fa4a738ba21b320c3c3c5033e29cc0db91511e06458c8888f8922963f7482a803108fe019c1c180c5030e4a5c3cc4a73838a5d34539537f8d36007cb45862f04aa095c31386052eea2284b4496332b9a4dfc076920b2e971b3436e537f83c6060200fc69b003e1b92625d37f18955b663248710ab371414295537f8eea1decbb19566803f007cae697752b364dfc3b09506803f003c00f842caa0f0efc168869b0e2a17d41e395070c521c3437f92c700224a8aa83d2330456092412a842d068600941f2812f2a0e5b62b33c1c500fa5dea9bfc69b0e2a1da4382937f1075566e16895cd0d36599c115842d004a007c9514a73838a3b640c1974b0eea27f453989d72b36279a4f4c3b513d1599e16893fd2b9a48ccbba869b0e2a535431487050e1a1bfc3038769258e091c025805504c60dfc0f181c52cce05e2bbdc0b10b9e17c2b33c1e32eb6599a450c69b0c064dfc4504e6f8d36535430082432eee08ac7375779a2220ad486e458d8ef61632987d30f01615dde39c8654aeeb1c5434d9484aee701c413257718a1a144493a576f8e1a1bfcb814db180aa04426c8d6451b2236c2bb6c7050ed15cdeb9b8cfaaed700b40c6967aaed30b9493456b38e765acabb3c28305515d9607d81e30bde07142d58532aec7322c2b78cc0a25f0eac0e681c901e644babb0c2dd27655d7e3c08c8d24be164c92e8a14aebb01540dd842d07d216da147c26d051d5d6e2e69749036e17ba266c4cd0ae2161c63e57498b9a4e4a853d0a71f160a2c88956ab878a5aac8a38eff20f2056c2388a24a9671dd43c08a149db33eb476c94b31d755d1621c8dac918b1ff4462874ca92b1054a4a55a38d7a1a2aac5d74527d6568a928c73724a144be03e802ca217389cac548a1ae6a2282882c07d00fe487a84fcfa321820a2c89750938d3618a27bad10521260a347ba509981025d227b6cf6d22163e0c145909e9edb3db4143828d1ef93db67b6828921312bb61dc83b515d95d661d98b56ab17194c9258e1c831f063cac554678a26))))) (q (q (q (ReplayFast.packedGroup 6 0x25dcc36896b07fe3c5246ac73110e201fc77b807b06fa3b34127824b120e3bec1508ee1050e2352766c07f1dee0ad4776490780420dcc1be8dbd1d9a01fc77b807b049e092c77d82a11dc20a1c47f81190e9e241ac33c02330ce61c4c358373048e3bb415d83c91e1161c64cb865f30df124c4b5586d804a00444bb843309320c944c4586b90e202b401194430e6a1b3412398699e4a18d4776586793421d5c4d1837312b20f2449683b91e1161960568e230d99618ec2a807f1dee020478e8f250cee269cad7899aa6971a849a555f38ece57cabd9c6ff0e065ecac30d38909b9617e015802905dd61763508626b0b70b3434f86e49cd71a7c735585981e2049c0be54e9884653a49af585780521464988c1950b6d3a6e301802904ee0bb49888e9b073e139c0c984b8b0ab01fc0408e9aab031a8c2149580b0a70aa405b809eb0a30ea411082a2b09f1df465f584d8806517ab76c2952dda187ac25c0b927cd27662e685ec936f27644f780e7136d612603e80b0b08f1d8c37258458eea330ac21c19f264161062248566b07f07d411e583d8dde0bdac1dce492f3160e653c98378ef6284a943d2870c3560d653280b0b0674a5440f5831a3d65e62c17c5f929d94c86bcc84c7264156a62639498939f273cad48c0706a232c27eec3711fb960b638a8717119129962e885ec8cc319845324d6d9ada164451d582b8e265732c14c5830b16296ac13cab701ca2a1aa57c5830b16297a6bfc65b1afd206e03a849287b71fcc40d9455295e0f6a6becd770cba35f25bbcaa701ce2ddac12c77b1b59608e3b192a2af23603436e56e580825e42521ca432dca298a1c4c2d904da0e22984c3972612341ac10c0cb29e5607e38b91e0b03b0b5ca25581b87e616a42605819ad5200b2c0bc71706925c84a34812eb02b04542db50bb84e60e7a771cee308e242ea736c0151cd9604e02680a4b02308943518628b01f02e40f55365a6ca00b2c06c4ed1cfd54ee257953ab0172c34674826d1881602638a88b909ae1a8c9fe58078bce077200ec02b0046007400a83a72d01601628598038e7604a42b358018eb61da2737c0451cdd5ffeb9f83e703395ff6285934e8f2b14142fd84030c3612643ca57fba6c65fe602a8530afef0ef416d838491e7141c47955a38c12568abfac6a10c5d5fce06580cf0b654a461b59290afe31af498b49b9937227141ac89b6afdf451c31b90d2adf31c6418687610e215a163ba8a149b47368c53685731afd47063809684a3571cdcb7c97b1005946a66778c41077a2faa87ec24304bd43ee1ff861aa1e73f1c87d91a90c7247027e3cfc721e618cc87e4fc78c6e18d48d54e978d923a5c3654fbd9e963ef40d18fc6afdb265c488820d1245407601a80649e074074bf6814502863c0abf6d01d1d920574768501d82b605640a0901cafd7009c08557e9804a10baa07d40f11f12b663ba877d15b15f9e063811cafcb031c0c457e3a7f609eabf0c4e50b5a5222befc39525c95f762729488afb70fac21757d98a86165abebc03100c95f5606a8134a96b1a7c34e8b17010a34127d5c0132fa90e1e16d8386829f053ca5a4eb79f56050475b54b5839e3eb4a5a8ed8afab00a421741398272050c79f57d3904e1eaab39c6a30c4d2b0e1d686991cd526fe56189bf03ae2a82841d0832ce55f46613829904115f3e068812ea447011c91157cd808e0442be5c0b903e15f2627183ed08b926eebe481d703aa26eabe4ca0503a62a6a8eac46923a95f1e1f3969c8c7b1a5431e57c58ece1b92be1c4af0b6d5f060648130a9630394a5857bf8b9e17b25a3d7bf17be0d7c5a357bf86b20d545b257bd81ce5092bddc12902fd215602b885504695ee602b8234a6f70de411496a306161d9c9bd57af86ee5ebabdbd711005a03bc18657b587460c42bd9c30b0ece18a2bd8c60b08a21952bd7c69b045258d48f28629061e0fac02a80ef00595eb608393a887eb1c2c2d985b707ea5a72bd5c4e50971273638787030ac923be4e688eeaec31c64bb0487b8b8e062494b887aaf53182432857a7a3a614c2bd2c6bf0d154dee9bd8870af47145c2b35687a40e5a1a40ac0572131169640a85a4af431684823579f898a101abcec5412e8d5e6e2a1949caf330f8c21d5797818a0622bcad28304f6081c34445e38bc6385abc9c0d129e55e461ef84632f1f148c202578d8d32180c11286288c7b180c345423b847618f2bc5c68509755e260ec92b900c95e1e20e94caaf0b1c3437f8348af070b643c8578185aa1e42bbfc78b00cd5df698882772c754c4634c9310a8af1a6c20e9456a9434feca50577b82725d1aad1c6932b454c2e04d930aadd30eacb744233875608caadbc6852b6d56b635195aca6bf1a849af54ff874a53fa9a8c6a326a15d3e1d1974ea8f30324a3c5779a44e067297dc3f325f55dd623c92e7806e019272ac141294e11b490792e70012000472a576f80924982bb6c2891f0d5d96166822104cd5d7e02a923302195d760238078aeaf0ea4110830aae5b189cb1a840eae17039c3a8570787521da2b55c0550859599e171830c97db1e045f64fdd825205f24b7cec31fba3c0c09d901c801f1c5434d800f075608a4bb68628801f25bc34d800f2b9a50bc951c6e505a24a8a26fc07b0102137ab03c07d010216daaf1c12b0ace5ce42b2558b8e72) (q (ReplayFast.packedGroup 6 0x4182137c7c506fa09bca3188d592c622c449b83c7015a008c0b6892910e20ef4398873311d6091c2ee89511326254a137c77b0f8a0df4458826f124922c603f807d272a0f24b5183a084df0df41e39463128e020403d807f02da24d41d983512292451c80b910f1f0e11cc1f180c7006209bcbbf47c580f60084008807d0f8a0e7c49e81c5074e03740889463064a3becad583db11621dec49a892511d225fc4a382db07661d443978119280d22c64c388d706ae24521edc91911ba24a449b8963130e0b643a888b1064a1ca41de8efb064256ac08c8950873f02b401280110046073c3a794630792007c3ab924d069e1cc4a2188eb048e1b342ee839f11da0f6c4a8895312c623544ac48ed815a177449c893b128e24fc46ac5c323710f6e1ed83b3076a24d21edc023048e01843bd8935124a26a44bf898b13460f6c2ff87f78a0e53b23e2c0a703d20044010810b0f8a1fdca318dbc8fef01843fb81552e811f16008802102161fdc46a88fb11e2518c6de88ed07920ee43e248d580f6008403e8fbd02be05240ad941f1f860dcc6de47f780f601f446988e928c623641e488dd07723d8236bc07f1ec63f0436b8fae8f8b01ec7b28fc51f661b5e0a088d28b73029c03f807d033e074407081e91f6e3f041c18fc4873f02b403f807d0e621ccca2186cd073e43dc86690ed220641341c18633127d0e7e05686cd073e268c4c185c312f50e7e040807f058e3f1c1cf82b721e10e7e03e86330cee412c2d08984873b24ec1368984858f0b1c31a863321950b1e8968637219d09c64ba8270845f518c4d09855134e02b4053807b0042004403f807d0d8e0b4c4d5822f0d46604416382250cc61aac4918945055218bc4b583ad083210741fa88f9022625e44c480e7030a3efa163c07f00fa0b941cf42718b7261540568271058e0e7412b82512d2e1b5a1cec60130220f241ce46d78d92194a1cec0a705a65a5c12a82290dae24cc49189611dda26c2163c39d078616e413882c730aa02b436687c50fee618a1cec5b9014e0e7413882d30d360b1c03f807d0792245c1d087030e1a25521cec5b904e20b1cc2a807f00fa6044166870d073e0f0c3e288d512b10b1e03f807d058e08bcc08825b0e1a1bfc1cf839c858f008c123985500fe095c12d82c726f625c449989a7122225144d0816d078609b44b083b32fde404c18d90c8858f029c169869b0c521c3437f82c7073b21c41e18023048e24cc4b08923128a26841a883b32fdd0b1e03f807d07920e82138c3c90b72615403f82c7120224cc4d38961122e0e744a283b304e23bd21cec9611266615403d807f00fa25c41ce8ed711ee248c3b3891106a253541258ef31d620a2477c49178f8a2682480c5b9058e240436b87c512b124062dc82c730aa02b436b86cd0f8a235434d86de8f8b16e4c2a80ad0d9a008c1239869125e1f1246ac0ad0d9a26744d1892d13361ab41dc8f128daf615405695af0dae1a6c36447f78b726154767892f13361f1631b87c48daf1804398865529aa092c43842c7a81a1b5c163877b126a1fdc46a89128fef0eccc2a89a900f601fc13691d11eee441c408828d0fee4254a2a822912490b1e46a86d7131a24044c7869b12860b1c4c6892702da01ec03f937b122e0d444d2837d04b21d3c46d893902324014808828b1ead26960118871202a1cc4123498f931a249c011937b122e0d444c78871128e1cc41dc82472fde24fa36bc98d0dae24da4c6c07f00fa0e841ce87030e1a1d9c43882590c511b5ec2a895b12522354481826d131a1a6c4ae904f00fe1b5c883498db0aa256c481826d131a263e12c937c931b256c056807f10e2258c39883bd1daa256246ac07b00fe50a22dcc8d512ea16e4a0649738e06549247bc07f00fa0e84a9390b48b731d5c2dc924d28866194a9f48f59e6e18647a148eb810201f438085b68b73020403e924d0e0216e42db8efa8b7349343ab837d06f217b400880a700f20204380807d0b72510c03f870307920e8439886c500f600844b997cb100a5f340e288eb11ea24fc496898d12b2547c47b48f591ea266432d89ac91eb23d43bd895c91eb01ec03e81c50cb61abc7e488f492e71b144b94987930e24a41a988dc930f0d441ae88d892eb518ca0649739dce261c4b9865b12e9261e0408eeb135a263c4d291bf130d3bae32d877713313b9e4ce877713453b5636686b52241235646a8f1d1daa2354773865f28c661ba773d463132d3b56a3189a091ab3c7446a892f0f8a18dc4d1877b12b11f160118247015a01fc03e8ee71daa3bbc3668f0b0e1a0f2477583a10f893bbe01182471de218cc92689a0925f1bfc3818023048e01fc03e83c907423b3c7858eef125d3c2e056808100fe50ca777c99b1352250431b83bd1dd53b3e0b68023048e02b403f86750d9a3b3c7778f0b0c6e24b44d183bd127d3c2e77386771de13bbe77a86771e253b3e011824701023c2c7678eef1f8e0c744964f258346076a78ece2328193bee056874f0bb93bde8c489129ddb0ee41a88efe9daf01fc03e83a507393b364b08785135525c603f807d07464dca483d29f12e2520a46ad86711aa241c3b38ecd078e3b3403e807f2c193b3603e8ed700fe3bdc00c802500223c24b3d83831289241ec3388d523be269c03f8ef701023c7433b8f25132e02b48f4942f0926) (ReplayFast.packedGroup 6 0x38347058643048e0c541968efb1e7e3cec789811f241e1e7461e936d23fa3a741688f1d855a3cf261ec07d09d6115c058845f00ea30f2789cf3102963d2a77dc33703fe0e54141868328ce5c6c93a4ef9a52a1ed477b8315067a0cb47988f3f028e048277bce291a8e3d143188be7087d3bd60ad806a9de71a142db85dc9de33cfc1258f369ddf11b476b80029ddb016405d80b09dd70c54196833d1e6204e46f94e4988e610f4724806a9dcf22dc9da4edd80ba383470592dd00c63cdc01781f7006e00b445b8f429db310f476bc6371e9d3b5605c93c91d5e2ff4767c03500cd3b1e01a931e9d7304d47984eb19d623d2275bc5431e953ac67a587e5838a02e402c87e507c63d1cb0a8bfd086e3d4415986331e7a096c79f874b1d6210fc29c85431e6205ac099812f28c6094406a85330ca6368a758c2b31e7a096c79f86d10c6620c444086708fcb2ff43f28f51056618cc9d786d11e7a20c412d88810ce23cfa3f2c0b917fa1f9421d85390a8614fc7988f4d02d613b4a3547e5838a02e402c80b1254e212c5fe84ed1e9a14fc2f08dc71e7a095c79b82511e7218dc15d81f50fca395e4638f409b8f1b6427e4d6bad9a3d12635c4e5303531a69958f3298b307147a74c3d80d63aba60dc4fd0bc23d2a5fec4691e952f9e2388f4a97ab1b447a446f5a6ba1bd25e9d1fd0bd92f46a4092d3278102461d6809103992f1e299933b02292dde5bb8f1908da46825bbc46108ce3c9a59bc06f09292bf6185926315f3014c086498393062be41b0835d193d2be65b28363171d2bb62c585911ad52a2634f82cd30a129462f28dc693d3563467249e1a35231bc1d98c24938f307c67383b318d126b64d68be9077a30fa4d6c3b9076a2f4a4d5d1a907720ed45ea49a993522bbc57c83bd162926a65768af707662bf24d2c5530ab249aa4d1c92f14a228524ced50104cd24be49789f69337266c76e907d028e3ffa4cdd4b70292057c7fd4999ae0a5cda4c9cbe7077a30f24c7cb370eea1dfc599498d931a0a2c1438f56931b3d4c1449004930f2ddc6584985925a2902148c5070521260e51889e106be28024bfd3d11fcd25ee4bd8ff109923d224bdc4cb098a3d1a4bac2510929256672b894092ab050409049538bd611a427e494d80ae10ca4a3c04d0225250e02a81129283131427c493f858e0aa249ec48309fa4b8c032493b98d613e249cc3e7086124d635e97a89263002421d492f93d227aa496c9c71f962a22494c5052692168a493c3b507722f4248fc0d7032924661068b14922f148c2318a18922b0ee45e34913981231641d98cb29217317460783b3198524265c3877b16c521de0c2887692031dec4ff438b87160f1a47dd6d1061d053e7d68ed9029e3ae409e8ec691ef11dc8d648f18d5244a2476c50b2a8523a608388e891d7090c13247e78fce240a474c3ab2cdd235e1b6936084df00440118235058e09ba46ac08100fe3a52458c0ad0d99149e28185710a4d0f6e35083da8fcf23c44ad8953129a24dc3e2c26d010201ec03f807d010a3dec7af8499030a250236bc2292d2d16e620e938e87b7108c26f43c3883a4aea163c01100460b1a137c3ad04dd0716a0081c4873b1e043be895c80330c9400c807b004a00840088023021a44bc088437d803201ec0128011004644ba163c2cd04690a4624c96dd0b4509c63ad80ad010201f45fe41c5838a02b401288ab281908be35291e0838b07144b882710b720b1ca31894506d60b74bab8911134201841be98550452269c13392cf04da0b0411788f9052250bc042897686fb16e44d0827100c261c2163c1c512e20b1c9c28944858f07142dc827100c20df44b082c712b10df62dc81c504e201841be940b058f25c41e18023048e02b4040807f00fa0de413183db04421f144388733288623ac2ee86cd21e60b1c8c985a1073a24221bec1c512e20f0c2dc8023048e09c403089a1125a0de41d9826306fa0884485826d288a266a2dcc1c5281a0de43aa43db87b6413c49443db91da0ecc49a437d80f601fc1be8f76873f020403f948e86fb00c4040807f22364c7c88c429f8e061c3432742918bfe01ec03f82911ef21f9c3199724838b09c40e2940c84df01ec03f93fe838b09bca31829f06fa0f6c0e285b9073e0e9c49e45b9814e07a41e480110042042c6de807d0dae16e4458813b029a3fda458c8e9077223622dcc07d116107161ed802128c60a7c1be8dbd04de029c008807d0786071408581e90dae16e447688b19ff2410c09d88d28b730044010810b124a251c47485b911f51b5e03e86d7056e3eea0e2d46307860f6c010829f06fa36f4137807b002201f41cf81c502220c9477d95ab0ef6251c49a897f11d20ecc08c8ff887b70084a31829f06fa36f4137806100f6004403e88b1073e24f40e283a701ba0f6c08848b191ba24640538021002201f408581e911e2038475b8fb6853f518c46a875528c60f24458826f00c202b4008807f004601f4123826504c6235c14f82cd046a615436682c70f8a23b477b894691db0ed41dc89268f8b416c31b9048853f518c45880610046091c13282630416235c1e4826f015a029c040807f0d960b4c14f868d0f8a250c49889ad123e0d4460d48d78ef6268a3e2c65b0f8a24944a389a913320b642ff86ab044a417c48947c580fe01f43579051056e))) (q (ReplayFast.packedGroup 6 0x47e14b84a31c1a382c08f8f470d023d4415f86c71e811a0601480272786192c34082e9120d1b1e1e4811f1e8e138c14b82b91e761a1c2518e0d1c160ba419f971b04865b3208fc4a301821b1c18a82e917aa3d0419e832d118e3cc479f811f1ea20ae41598f3b1e7a4fac79b82511d5e051c01a88c10235047e79880290c9620f428b811f01b52f561748297094600a47068e0b057e0adc7a88f3b0c961a0c483d71b1079231e1c086c7062a128c060833d065a3cc44638eaf0ce23cd409c811b0f6e4a5c48384eb09d23d447a682b929063cec1ca8f32920f128c014801b004202c47b280751ea2192c22b48c79e921b1c251833d1e620c54060832d1e7e051c08d920f0f3a5d3c19f82e9092e00a400d88c71ea2192c41e8c3d2456145c2b248c7852e004c01386a905724d5c79d82771f7e08d47ab46c7892e0a5c25180290026006c01080271c1a382c12393c30c124c5c3268f5126ae1a4434b86991e9e0acc13d8f3d2ce22f5412482510e223d2479b8eaf23a6121401a895908663d0a14bc4a30182006c01086c71ea20afc15c82b31e823cec79e955f28e60e541c082971e663cdc16582511e9e02c475780351e92121433780671e8a1e5c27484e309363d34a418f468f8f241c09146c78946030401386c709d613b42738f491e8a3d347a387c7048e0c545fe88c71e62151c7348907a4225e62463c02709461f1c1238e0d1c16034406a8341067a3d04a508e108f8f1b1c2758f4509ce3d1c1f184ed1e9a3d2425180c10052004c00d80211c1a382c3188f4f08d610f441592970f8e0e04b38948310f2036479947c78d8e18c42738f4709da3d342758f450946030401382831e760adc7a083cb1c2a0c5498c8f308d8f128c00d8021004e02c43e382831e760ab479e86c7118e1aea363c2d10d8d1f1e010801b094600a40098e0d1c1659c43e386cd10f3190cb6c47c780520e0425180c101aa146c06c85171e6213047998f470d9a18c43258f45120e17747a647c3a93e51cc1d044a3803600840138f39057a0abc15a8f511e7a3cec43c84a304fa397c36444a39e720ad479d82bb1e823b641ca80290042006c009967110f20af47a880271c1a382c34184a31e9a1f0c28b93870aba036a3e1cef30a361772251cf39056a3cec15e8f510d0a3d1c33a82bb1e823b641ca8f3307020abc79e802110f23bb4757801b1cfe3cd47a480c10052179c2d094830f8e1f2495b87c31032128c2e3800507c614e47a296531e96117c7d64ed99e720aec1e38f4090f33ce415d8f41078e0af47a884e71e8e13ac7a283e309da3d347a482b51e760aec7a080c107020e5479994830f8e4a9c5fe8ed8902f0af41208f38879f00d479f8f4f038a121443c806725fa1e5c05e82d1252a1ed479a8159079e3cc41e080091f821b2a1e7cf3f1e6a056440b8f41079e37f47a54e11856e3cea40bc33d07910f0679f93071cae046a1b3c2b71e7601fc3cb92950012000406382bb05623ce479e82511d5e3f041248d47049e3cdc7a78f3f10f20c5497e8365017a3cd21b2c79d10121e5c40b8141079e38441b383c106c93f06318864b26023d127dfcf6300c93ef601a86ba9f77371c7a74cff8ce23cd47a585eb1f5e3cf427580590b7617cc67f8f4f038a01d40584cff99fe4e243258fb7855e3ce267fc4eb1e8e0abc79c864b08ae0f947a184db27a211d467f4faf89d631647764fad82b601927c3c2510ca53dee7a78f7b07da0f947a184db12f63d2423b86711e6a3d2c2f585f519fd3dee27497391ef63ce43258f511e9e07147b2c2b31ec93dee7a784e9038a0abc7b2ceed1e793d8e2418f4a9ebf005c03c480b88c240623dec6711e6a0f546f987bd101622b47a54f57806a3cda7a9c7bf106610fa758c547087d22061278f3e907b13ac22e483585723d441568f3d118e39523cfd1fd1e99000e239863700051aee1248f368cdf00d424280670f4221443cf88810f2e20d494a88791ea21b4431993af09fa13e4337931b260a0f7c7a384cf09ca20f47a688930b821aec15c933090f300d424280670f4221442768f4d0daa21e23e5c3e1093d0f060d787cb101a408c3ba83c08fcb0ac47a046718ce23d2c7a48eb11e9e071405c80590fca0a947a24eb19e7223d615e8f508ce3094c79f8f4f0ce23ac47a2467180b202e40e280b11e9213ac7a886d109d23d347a5874b0902178427e884b110a19cc33886150c62093447a83e50912012c218936308b13c761f0979e9df7071431b86351e8a0a947a848c78156029c4638eaf1dda3c72463c64b1e8a3d3c01a847300ce1e5c78e80bd1e6a3d243da9295006a18c47068e0b1df63d1498d93010a72002415b82b91e823d4432186491ea63cc40a088c702353d4e19e81351e27034cb8f4efb817a3cd47a480351e9e121403387a110a20ad479c864b1ea23d3c36895131e951f8e3f180669cab02ec75780bd1e6a0ad479c8141006a02ac7068e0b1caa3d1477d8247062a018c3cb82b70f6a3d040908337067e14e4b664e55817a3cd405d8eaf02823d24055846d1caa151c80e85391e9a1e8442882b91ea23a74367929b0bb53bee05d8eaf017a3cd401581410156115c22e845f0a7240743cb87b5056e395c0904eb98a72151c75c411f9c1a382c01380d7023e1c44b8d8737048d047e0608029004e045c03e853900ba) (q (ReplayFast.packedGroup 6 0x3d121b2c3291db10cf62f385ca86530cec01780a902723abc121832886770cf419d8f38867b0cd48fa802f015202f479a8f4903ea14e409c8eaf067a3d142ad8f4b1e9a4fcc1e48dfd07763d0219ec335252a3d240fa853902723abc2368ed7087d0cee00d8dbd005e04e405480bd049e060219ac797005e02a405e8f351e9204e47578f4b09063bd2054cf3d1f6e0cec7a281391d5e0cd40178f4f08e60cf40548f4a867b006c1218dbc867704e4757801b066a36f419d81f50e7600bc0558e0d1c16155c96b8f4b0236115c22f8686866b3cf40fa8e0d1c1604a419a8f450aae157c93593c3079d0cd609b81391d5e0cd43cb86c6866b4a540fa81291e7a14e409c8eaf05660ab47a88ef71e7507d67a4801b026a04bc0178139066a3cf405e8181049e0cbc0fa433582723abc7a58483003604bc09b802f01560b0405f81e700d61e844288fbb0bc20cd2164c3e508a90a5e01b847900cd00be0178fb71e92017401782c102723abc7a781c5090a02c414b88c71e8a0acc7a8880909da139c1238f4d1e8e0c54164833d1e610b262a387c72f32000441987a104790a5e7a7802f052e3d1432583ce852f18c409c8eaf090a00bc36c82b31ea213b42738f4d1e8e4c14953883310961e846e392d500d6177c79a813703e100be0178f3c847b11b4033402f9e9e04e475781c5005e18c414b802f038a18d431b8f512db63d12017c02f00b601747988f39047a0b24495831d07923d02164c02f02723abc02f8f4508e608f402e8f39062a518c4cf82c91e6e095479f874b1e9508f609c8eaf005e017c7a2847300ba3ce402d8973047a0c5439c834904aa3cdc164d83f006a1f8a11ec02f079201740facf3905763d02017c1f51ea200bc15e8f38805f08f40fa8f51038a4bf40178f4505921aea017c01b09d2113c7a68365005e205c905436582723abc4568f48847b071409c8eaf047a0a5e79c836504923cdc1648f45052e3d22164c1391d5e19bc7a4423d91ea07d60e281391d5e3d2405884eb09ce3d147a3930510624a0498f80351e6e092479c81391d5e0aec72b8002827304e479e82571e6e094479c81f501763d3c0e286711e6a016400d8eed057a0aec15a8f491ea23d0479d8faf12ca13b477d8f451e8e3d3423583e30bce10f4417883110fe4a0411e83151d72171c2d08c6882733d247a781c50ce23cd402c82af1e72094c79f83d506d23cc409c82c91e8a0acc2e987e51ea2179c038879e85933d3c36c86711e6a25640ef87d90fba1ee43c782ad05620b241598f3b1e820a147a881ff1c524e9c7758f328fcb0abc79c82530ce23cd41b48f3102723cfc1ea8f4f038a016423582b31ea2174c2f38f4d23fa01d44ff45d388d6077c2e98dc686d30abc79c801b06d236f419ec33d0fc90da63388f35055e3ce41298f3f07aa093479b8f4f0db204dc03b8f4b09021d2c4d28f4512a6212c4278807110a1e3c1b48673041a0b224d2cf7b1e9a33fc1e7496589ce3bb24acc6711e6a17ac7a5490788c2390a463c8c71e7920260ff8808918f13ac1e7c2b31ea10a5e14b8f4d04923cdc01a83cf09d63d447a788ad890a1b4403387a110a2306a14bc4e9052e0f3e62c8364852f3d2c24184e900ba38347058f3d079e11742ad89a51e624f3403587970f6a0a5c799807d01621a1e0548f4e879f0f947a1803707da3d1c7a5848312b21b647a7436586524bf219ac5db1e990ca605e8f3506520564440432984923cdc05e806100360ca46a3824f1e7639549768f3086533d3c7a4824f04923cdc1948f31067a3d0415f83cf1ea10ca67a4848504923cdc03587970f6a02f479a824f1e7e0c5401a8e551be63cec799836503fe3d0416593a68153231c00d8f3d01523cfc194813712ca4f32194c8ad1e820ca479883330d0d0ca63cb88ad1e821ed40558e0d1c161a1c18a83350652048429c85431ad522b61968d4710130ab479d40a99e7a231c3ce880900c202a4053801b1c1a382c1a7815f0e96267418a88ad079a3d0419e833f066e05f44388a2504ce08fc7738494918f3b3c79b824b1e7e057c03548c1803614e42a18f31067a04d23dec6030c591a1e6a38e108d031a6415544a38d0a0a0a06cc0d701b2046a14bc24708ba0c5429c948082471ddc2e4411f8b66130208dc6450c9a1c4200dc0271c1a382c25186811ea2046c123801b1e62034c06a88788037008400d82970d023d4401384a30236091c36180b11e9e1af4318811f1e8a030434381230f7a3abc23988c10232051c0a0843f1e7e3cd4419824b0f423b5479b48c19d6e04723dec67104a6094403a80711e6a3cf47a481390db211ac51141239d6e048a343c0270946046c1238f4f0c62047c7a287bf10663d242358eb7087d046e17483150d023d4408f8f45052e128c0608e0d1c161a1c79e82ad05623cec7a08683067a0cfc19687111e623cfc06c8f3302363abc3388f351e9e04e43de411b828e046c907879d0d8f2f9c03546878492093c1288f371d5e0f3c7a44681823e3d1425180270d520afc1598f411e7a1a047a383e30d0e0cf41968f311e7e09447578f4f028e18cc72446879e8a091c12486311f0e3cdc7578ec71e9d1a0615f8f4107920a5c15c8f3b0d0e0acc79e82bf1e82128c7068e0b062a0ba419e833f065a1c447988f3f01b23ccc12482511e6e3abc01a81471169) (ReplayFast.packedGroup 6 0x607a76bced706e93b6635084231142532c38586070a6a4d1caf04ed78d4a5212616cc2d24693b5624a8e6109253b2616d941c89ab1354b4e4ec7985a3192761d7d51d5614ca75dc0fb030137c638b8768985b410442c4c2387f258ca5e0c4030a06038ca2846878d0e46b25ddc70f05ca0b9c0ca9664976b10ac218805109b92ece88a8f8d051244da5a9cbb316ea2f041ac8b5297672ecc5f7835f18592ece1a8835519ed1ab66f68bb50d5a1abcab78bb2976b2eec5da86b506aa308a5ddd56f177537b675d8ded0d6a37c275dc6ad0d5e37a2539ca7320a93ae66f78df70d5637d275bc7370acd0db61b697b701fa498a757ccb301ce2aa26edd30f096a02c26afc2ab05420e941414d098d961a2251bd7910dc928d651a96ad1a1228dc2be8d5e931b376c4c68f549d4b1434192875b0e2e4d8c2e6974925de5fec06593cb07ce158c2f98e0f261a54b4172943927113a7e30095429cd3159c0648dd69caf046419141618232058272ac3a70322590a725d06b201205047744e49830a07441d9926726660e1a195d6a3061505a628593630a620154217802907d60f9c1f2856702d24b046de832b033a51a2723c69729091ef634a87bc9c870b6c4594e29807a1014be980889c2b083444487f5307a1872708c33b0e165f0a680cdfb1d29265623b8d0084ff26541e3819104fd26564ca81c89c1b1b6c3b44a9981c2039454c4e0b8fca184c922801502151a9e16c86a69c0b1064bfa4df38cba52f2404c4e5101137967ac90289bb7020c4c69003051a40426b6c08305123dd26b5d2d708a9359600a80270219340626586191a012e06013802b2d1a4d2c2184b7d97022dee5bd840316f934b608180f32a15349602a8ea499ff33fcb10828d0512425267fc4cb099245fa649c0b5014531a6073956c8813186403494c70811316623e8c3d8bc64ae47d64c1b82a239d49448e64847b392c11e4c1788065b5a5fec0cf2b852f9e2e885f291f70ddc08085330e1e143c28888fa97ab19ec82e838497570b74bb096f6972f111439d850b0e2e107c244970f1c0e6164934926b00592d3e05a8ab5809a027a0b0c0e106a60584b6f9424950b4b5c22c4a2384865bacbb483c693ff2f345f149a3969e268a4d2c68f0552267e273948a8cdb36446ec40a9815219b44cf866b0cca376a4cfc66d133e37924d1cc171755267e30a866d1925266e015827a92df184419d49598d3a1da2116c103045924be285850f213d24ae34997f12b46479ca5248f58eb24e2a463d72d2c6a4d14207968a9183100c30d48b5884a14d2456c2dd06da03f4187489785ba0db49ad4881875a071a427c44d0486194a41ac053009205f2418c2dd06da49a21c1d14f22260e0c82b481787520884948480987ce1302116c22d0651201e0f385f28fcb00a400b810a8fc71f8c07180e515091f8e55a80e1172d1e7ea7d879f0b1616446af405d81020174b0a47ddb05235b23e3c08109ca02c2090c1211f0a3dc41438f7e8f3f53ec6cc94fb0b0a35923c7c0cb032d1d2e3a58a61147e15b4526415792de055c3c78fb102aa3b223c7c149027e3aea3a5c74b1c8e28da3a5c5832aa91b1e38a94c08d7755042ff88968d0f2ddc23c8f208ce3183cb59466f8d264d5cbed86888ba73c0c4cd45cb8a16592a2abc75b08e71c64b83443d882e14da1eac3772ec90f3e380923887830eac99e43bb8f6203aa1b4c26d2fed0d9e0c1902286cb1a6413b868e867712bc92c4337845a04241884335819658fa198c6a52df50c9e38686ff06890c66351822529a9055e761814b02be055a0ffc0592aad07d6269964e827324bc4d183b9077a27e2090c121221a0a2c8504121851a0a2484d40a99a4a34b49f08d3481231b1436584e70d1d00be37d876880371a5c98b400381523cc40018f390242006c7a082b10632220479e401b80063ce40548f3102723abc19d8f35028200bc00d81f504923cdc01a883500c63cec3cb81ff0f6a024412793b7078107d609c833b066904860018f3901523cc409c8eaf06763cd40a0802f0036048479e82ad05620cdc79d8f411e8a3d3c0ff847300d602443cb8e051e6504860018f3901523cc401781211e7620d435d412182423d040018f3901523cc409c8eaf06763cd40a0802f003607fc0488f331f7a22d2090cf4900063ce40548f3102723abc19d8f3502820afc7de8f5100c61e5c1b394d281234fbc04893a680070aec15a8f411e76000c7998395078d000e0548f3100063cfc7a481391d5e0cec79a81411d3e483c3ce81f480070aec7a083c91e9e02a479881391d5e0cec79a8141005e0d9479b92dd0f2e4a643da82bb1e8202ac7068e0b062a0cc41938121307e000c29c86311ad50d9615782551e790cee01780bd1e7a0ac47a082ad1e760acc7a882af1e7204e475783371e8a0cec3cb8ef911823d2a19dc02f279204e475780bd1e7a0cdc7a2846d055e3ce40548f3100d63b540a38ef0866f0ac47a082ad1e760acc7a882af1e7202a4798802f0156029c09c8eaf00363834705864b1c520cb419b833f1e7e5b340a385391dba3be43cb4335817e00ba194c2df2f6907d67b1806a815300bc09c8eaf015202f479a81f502b63d2a0fac335253200bc0548f4903ea04e47578e0d1c160cec18a873b06523ce416582b506ca3cec17282bd1ea238b43888eef0aae)))) (q (q (ReplayFast.packedGroup 6 0x1e40b38129048e4d8c5c042018912012c1f2824d00b243b4128910d2206351c6dd973908ae4e247289731015a091c013820104062e0477c86910a1649749a1856507921ccc3e1936302de04045f38915084602a41c18a7312361ab48e789a287070e0c8b3914f22d2546c3b88c74922b39b49899351168e35b448a8b310eea2cca48ad0a3214e2ecc6088ded1b96199448a4d6da10641cc4d48d6d1eea0a1c7b34b4794e6246c5a386ad13462d4c2df84f32391440e886848921da094402583e5049a016487b88fd015a09048815115a4f20672881d1d31dae14ca47ec3e521ee1934325982d08aa142c3aa9107020203c4881926b005a426403f807b038a0e7c150812111fa243448888ff06aa546a886c489009660b41f2824d00f2029c055921708ae115432282412206301c883d36321ed440e93797fea1ef10c421686a129a943b6244804b21da01e40258489047e0f9412194931b76145cb9c934ea1db0f9424494d7009660b402c80a701565c3c22b8455068e0914322926f0f3d23de23288f6a19f46948da8461238932268678c890efa322a867c7810f0a34d2866d1b3238611ac8e545a98b521394b9e4f5380fa3d643c74ecd9ea604721cec39d1d99432e4b883c6a1931cec2b394ab0e0e1c3c3cf4c0f8e42303a85aca15196632846738cf51552038cb2050a1877a31123cfd6b326c91d2e3cf874aa06b40d42a3854122ed40d68bc854323191b7e34f86de9eb73b5c29a43f38a0e32921b6c08107e60db27acc75b0e22146e28d8f589103078c4404f598a3200b274cc0391d310fce1f997609bcb3d646f28f5b099640d284fc6a509c13f6e3ba89869b571dec6d54ebdaa3a250c31640bf83ce02fa09ec6990c2209d4345413b82763bfc09e8ebc827704ec0a38fda9f673ecc80b81531d952ef62b88bbca137139cbc5509580fe47f26a5c5412fcd34ee1c9891e9a07340c69d84011a9541862df85bd1a29417e30786111dad41768d391270cee467a7decfbd23f5301e02c804730313016025843293c7144c2b249c38fc6270c07389e295af2b6c3bb8ad693e31dd452749ef93de30144fa857113e130162b9858b181927be4f78c050afe301a82dc3c52ce25a825a6d70f16993a6606281a51d31415e90897e680c700cc0a68062a0ab0ea41108312a0a314e450d8d210af22892356c6ad14e53ae61068df29bdb37b475c504f8dca137405b8fb4a09b0dac9d4504b8e1e143c28896d10781412620196011181344e50d8a4d1a26163c6cc45ab8b56045429950218a7e150481050438e061c343284fb589ba3ed426c50418ece4a8a814d7dd0bd9408e2739488a033197c2fc90faa02709d4308965e9ad735ac32c50118a6214dc9a990058a22042a562c5111589400ea5c8a029ff7142c7fd48c5918a1d427fdc531300a3fecbfe4fff80ee5eea7fdc3e52e713fe62859363300a3b5c1f285309fef4fec1504ff1ae1e00b430894689fcf0044bf44fcb859a4e0a7e4d5f3130b1d3c9ef492d925a261455c80e117353f1e010810a9f8700a400b81129f831c34385812b01b5363e1d692be93b7276c6c7835d13f53efe13495a29f7b5ce4a554fbb830a14142d2c5a5070d252602f84931291398e73189609f6f2fcc3ba8bf0951f2a041af8a8e84470854111802c9f6348cc4a14faf83d217d27c6c74f2ad5363e4ed8b5e93cb2794c1380e301c22e624f2ca3f138a039c4f24d339f0a4d8a5b0d75916c13006aed8d8e950f56743bd878718c5158e2898562936b37542c28d8686c326d41b08a8706c62a0a1b0c9b506c20d745534b8f8ece18b43de83f48ac7158c2d84b47869e500c52e4915990e24546994ac58132042a52ecb47171e327c1a88c00856f0aec15b90c69383270466b8ac503a229724e3ca5f142207544e145638a264e4c9868562935b26b44e34f85ae921734aea4f7b8e061bec7bd413581a604d27bdc7090e1e55824c0c32513013dc63498f41107a1a227b2c5070b861522607c7230e3a303a7b1d67f0e5e30c27abcd911b853b5e07880ff0059391e7238ed698b300dc62c48ed8e2e23b27aac4ab30ad024e30a80928f9713143e54ecf890a3b3a777c6f71ddd155e3528556866f0ea419b4965810225927a8c16724453d3e34e84d895871d6456140678062019a7a6c16b2f953d2e39b97b09e9304fcbce4f478a7e52727a2c1a12f2d007e012801e969f06f45a74f438d2a486a7a0c6932fe13cfe28597fa9e7b48ccb574f3b8e764bea79cc0592edd3cde1d597149e6b0e9cbb54f3385d25c82798c6932e2d37ae3b08dea9e430b7ca1e4dfd82b637f271bc0131c6d007e008801e9e3f1c64b994f158eb6519a58dd66316353c0e17396469a1f0f941f785348b83343c68c85c11a2d3bee70e84dc854b0a943444c13816a4c9248dc91b18262e8a77cc50b24ba16c40cb4ef7816a53e277ac05324c13bce085810f00aa4e32338c3a7075a09ea02dc05b00fe07e40648053005a09ec91683911bf219c40974ef180a20f9c269842e9ba705146e94b778e025482575c69b0d82112c57546878d0e2ddc238846908c63c5a343c6871de211f423a8f1e9de3465c2418f148d0f1a1c8cc4eef8dfe1c343828a849ddb041407a950a985b17e432e8571185927064e081d303ae2a8a4e0c9c1141d3bae080936282d305a47184edd8d3e) (q (ReplayFast.packedGroup 6 0x3aa61d68ea8a2cf098c8a8825ea2b3098c12f804b22a302ec03c492f8e1624ba6b5c70b0e1e35aa8a4cd650621425605b80a282c307440b0405980b242528a3c0593091432602c90c89ea701647a94f5980b23d6228dc0590a351e7e02c879e86db01641b6505f80b2417a06cc05901b13fe602c8ff89fe301647f84ef580b23bd2825c0592095088e02c82229daf016476b4b4d80b22d32820c0592081416e02c905a854b01641524eed80b23bb25ddc0591775376e02c8dda946f016451b4ed980b23b628a2c0592c21340602c8d00972f01645cb48fb80b223ea3e3c0590f8d2e0602c8b8097fb01645fe514380b2542a8a0c0592dfd34b602c8d2c975701645d5500d80b24032773c0591dcd205602c881497a701645e9513d80b260d289bc0592e5144be02c9344a25b01649c3512780b25e9a890c0592355446e02c9680a2330164c11510d80b25eba883c0592f6d440e02c980c918f01644634f3580b23cd279bc0591e6d426602c9098a1e30164aab50ed80b25c42862c0592e1d430602c96d0a1670164b3850a780b259ea852c0592a19428e02c934a8f7701643dd440f80b2103a73fc0591cfd397e02c8e5ea0e70164994506980b24cfa833c05923f9418e02c91fe843f016410f505180b2478a058c059016100b602c802ca08b01648e9503d9146225247ec71911f940d60e781b0a04f0e9ca6c88f501253fce9e7852a9fd354bc1ae94e2942f100c50b4fd185be0ddcbab44738d4a11ca7d4c20d2c5d3e0e281872b0bf250ea7bad25b26f13db616d943a9ecf1c641d588f48b6b4b942da4f5b84164d8242bd5d310ad3c8e07c93a0990358b43c0877f19013b1e7da8ec701393c4e4ac8e398d3a17b42fa8b1f016a38e47da8ec7802e481a756c0511c713aa6352809b055100be1d2802e9d4f0164be1819326aa12bc34983951a021a348fe808f811e1372750c2772c760d9274ece9d072a5f0a74ec697095e0cec34686091d393a269aa953b0e163a2274cc20d2a913a26257833b2fbe16d2742cd0b185234a2726cdfb0e211e2e0f9878a9bf701646fd4d4d81de2e82116c22d1a992e8602c8ba09c7f100c63d4e3d80b2085cb68860f1eb1344e8288d129c4304049bb4d4d80b235349a682730a35386634e84e09b9706cc0f4494780b201ec4a3802d23a635b620885309a4f2d3c0de810b1c7a043a67fc395033131d62af873908b9304602c81032e252fe6013827324e927b64f68a2506ae2fe24f6c35906c627b2600c0c9025d2ffe789812e97670f7c2024baf8d3a37c21e0c10716fa0f025cfc8f506e92e562c580e320912e3620085f91d8d2e0e44587cc96fb1c3c299496d818e167c0c448ff8e1e14d202fc2292a450166791805f00b223fc249896c968f4654878863722f92cce083853691ff1dec47f4b31875a0a8a571d035204d2b861fc938c95bf0394ac34a7f820e0eac29a870f0619265606e85269293150c86e491b8d3e11ca48ac5472079243681a9024920717e432d861a91ff01644a448fd8746256243bc279243d1e9602a96a4805f1d7434c802f26b1192e2868e248c8b1c441cb97e2873f141c43b42f5afc61a3a176c0e30a4d080e8ca91850cee447a06cc7150eba596c9c3403f898e4bc200dc64b00360944371401b84a619143258201049a016403682510486090401f807b005a080c70e845509d2006c37c87190ec61d9434485b109b24c4c73780ed2a8a0a8caaf818d05d9006e101845509d2192c1288e1d107601640368241007e01ec016824304a619143268201049a301c06c839f00365ba40c782edad321d543d28d7105da23f48a891a1227a3fa485982f50db230045d748fd91fa3fcc8ae91c3237a430c17a8619173e168483348fd88ee23f436886d9228923f669a8d2717062fdc30c835521490bb68a182b32399006e02c807b005a192c70e883b01b20804989801b264e0bb4b50439faa8a0e0e989836f97fe4aaa101c059007e01ec03884530161006e126931325564c9c352801b0243557c151403f8486094403882530c96093402c803f0eaa02c403f8081038a0e7c150812111fe2434488951b06b2240a01fc24104a201b412986450c9608041268059015a138c2748453241620ec26d80c1040648543aa87a5007e036438c87630eca17b434482ab1ae251cc7108e891c9a0bd41c1403fa42a13a427181372d320dbc01f47a5a3a63d6a1b7c75508a649c46b8403f89b600fc8a8906306de3fa47cc90b305ea3a6201fc03f1f060acc7d4403f807e41a4822899520cd00fe3d2803f1fea26547e847a5a2820acc8e3403f834a39dc3d387b10f4a456401f90c08f4b069473b87a71046132c3d283e12396101c862420389c620ec120806d2416114c274824304a60804101816728e24eb406987550be614d408d8d711c423a9c7568ea11c323aa43d28e3e8407080427184db0c96094441d824108a613a4056824304a61914326824d00b205ec6038ed70eaa17cc3b182031ae21a241e494731d0a3a8470c82b119fd1f0e5be8b9507fa2e32356c77514fd0e0e7b68ae315be467457042038eca1d8c12682510555080612982010406090c126804b09120f94100820321ee0e0c09981672faa14ca1c1c48904a2080410183e50096093402c845311fa37e488342038912012c1f2824d00b236ec22b80ad0156) (ReplayFast.packedGroup 6 0x44447c48cc305da140ca1b4f89838a1134b4d969f2bda48e41298bcf2241326e1bb911098d35db4887439987920e62615cc3506d2326a1ccc2df0746387c916839895ab014c0164acf85c24522557c01701391ab6ae593550d5a5a5c105963307f2515c39f946d06aa1d14548cc692acd1ab6ae5946d06aa1ab4a38935510361cfc3ba87452b9a4d6c2fa864f1ac23e240b8837e8c9f4ddc2f6853326c6177493987010e16193a41ac83504691ab629295cb185651c4356881b15222b3c16b83550eea2abca9b8ad48d5b30ac567820d0d592a463ba8a90985730ac1aa947129061d1407387810eea55b467384031941520e07383552f7a1fec42d852726aa1d1416b83550eea26441fc86192d3e367a615d4712906206c3a280e70eea307c61596411805520e40d877515ee083460f5471a6aa4674a3854819606083465454718e7e559c39f95fb28da1cfcae4835505ae5ef407387fb10b6149ca3883f90e8a2642a38d3551c324aac247844d28df1e04c22546d903651ae3c0937d8eea2fca8cec4172dfa4e449be4d4785b64672544c3a90d3e2a2411082cd1a8e0aac130825f06ee525a605c7210e46302a9ffc08527fd519e1ac835b1419309e34d842329fa138461396949a070ff46815355a3524d5433293e2a8cb1b04058533ba676344aa28c107292a0f042998511043d51160c181aea8874b749bb5355a6aa46a2a1ec6c10dc550e63528df0a6ab4d549ed5433ae1a17c2a14c41505c247f2a0fc46f1e114bce48d8a8925e60672a09d49704c1502e2858d6d27e73b5c9b15355a7e61a6c36e86c126a9501e1ac835b14154ffe071800298d3572463495fa82ef0ddc38c923f075603e4384817697eb1de45fa53ef86aa4fba9f9c66b26314fbe1ac8b6ea7d7450c32853e18d82114c32953d1882a43c29e7ce6f03994f3605582d2a7971e0462253c9882661729e1c07509294f06b54810ca4cb180493283e52ca94ede133832d04c14ed61689382a74f145c99f53a18a6218ac287851127094e3e3b388c6a71717dcad953878a3616c28ffc229252135be97795ef23fd1646a578d6f0b2228f240dc81b27b54e16115821900594dfea6a9635045600b2933d04524cd4df6913848aa6e7033c6d8462ba6fe18aa9b6c6050c0e47f29b2d74b09da4d768c485f0a6b71e04b1895a69037206cae7869b0dba4d549acc4ed0bd94d5634d81c5269f4514372534d85a240329a5c7150eb2180cb735349838a103c8978626a68b57a4559533f8e76578a99ec9bf03a2075452d532b8192042c029932aa6675a74027532b838a18bc3148429225d3ef63028fbca65302ac0f75245a48a5aa2982d2c50d3a4c1482753178f02197498b531f8eba409a40dc81b26331e04ab249d3937a28b404289d29ac3513c737849494774c646b0857f14754c6e3ae88fca633162c2b88a48a4e33f4c9a992711cc1206e3c0865d10364c5e3ba8ceea61f4b1434e95eb209d4c1ebe4965109c14c16354946ca6034914b7352fd859a53fa97dca590b0628e297cc40d21e14bc6a8784e525b94b96bca868ca5bb1434c0a52d39b625f3424a464f8d82193a19bc6930d7a1b7210dc33704352bee57d86e2a57f09cc15152a39f920aa257dcafb308e21e294fc49919210cbe16e832f025e032418647bba4b61eea94dc69d209d47f608491fca5330f94b295289a51214cc29884111dad4a2628790451dae109429b460b8c1a182a940c70b1dda14ca305c70b0c16499e76b8532a4b75fe42995239838a48ae34e91e98bda28dc2fa481b903647a2779cf3f085e4aea40dd3db1de6090c226925b038a206c0584ef39de647a63c0877524553bce39f91e92b921e04933834f27b6573cc2d824324b648e48f4873925023bcc3ba8cb3142a330c6738b1515523abc10694e305d94a069ed95cf0486496c0e29279a0d217d2779c5ed1de61772933d3db0486496cb608739038a499c8a288eaa4d759a4b3e526780de01d4930d0c52e55496e360844b0ca548e60e2837100ee3f4c475844b05a239fc906817ea3d3090c39c82dd06d647a4b81522b991a19ac673522380da098a511c37114453aee0f18ebaa4375f242474d97a4de5cfa52fd21b1b2e15fc52f521b8b2215dc525521188923f4a7f8c7591fe147fe2e692f8a3fb03dc0164807ae1a201a779c75b0e2e4e449bb8ef301965aa430483f4a2570ba489551fb848a5dda8e9c1c523a63bb49b151e99c3e089c40b83a30e320b943ae81c50e72090c1a48e371742450c96b9776a3c72ec41af8ce6959f1dd456751e181920d228efcf332e75474e1219692a3a313a405851cf847e085c13151cd844e22b28e4c3a52ef9470e28a9140a37f032c08651bda08a35b28dcd1a9163905de171817693c717344f1492b8e6e24aa8d9d4130e9946b625b868882ef078c0e694d912b239bc0bb4d118b8216fc2e18d10a3531dd48d451ab8d3e0eb4b0451a98f023232361c6c3016142168128f0f028242128cfd3fb05014676136958ea32706142839192a32f0b5c6f94b9f9dba1c5c5cf5193a8de50625cfc3a7173d412e08388e9209614ca645d0450a65235e08088d693db27b4ba88c8aa31b09b499842cb859602c277ecefd07a23b7a8c4c0ab03d1461679781472075086e10d9044a2ff041c826517d820e0f0429b853300ae51928bcc1072e9d))) (q (ReplayFast.packedGroup 6 0x226445e880f22222b94527c43916e618ea2fec64b11123ee410585fb114617f452752f398161d3445e888925e64c241fc945f26314c26298850f09164a3c2f652f3918622643bf8781181608ec66a52538bfe4442315c41d092a18ac12c9162a39f28145b48353153508ee2ff86b7047526e6822827329451d1e39f87471371444645e87f511765714a7643dba6be0f6c9b694e89a93326498d8f4f30163522669c69f059a1c5c9a083c525e61b82563caa503ae2b1a4dec9bd2bca494c66943ef88b20fbc2984ed98e1e531a6a6c2df1a99309e76c8c269f7b18047de4177a8ba05da7b1c36b239d08b67ae822c8e431c847b14f658e4e3d925c0c0231701428e98490a291d323a4888537391d25142985c52f26e50d4e1a994269d430e9475053098c0a4f22942c3911ef504d619c8134a25b143c9e947f18ec21d7c3f882a89e770e5498449a5934a1a2a6d1c75d22592eee0148f3a82d31ccc0b4440985d22eea02dd28500b500d601a84088d771ad435d4bab8e322eaa57ec2dd15f907fe02581fe847b11b411e4b81802a2e025e3d771178d28ee51d8da2a23702d4c044ed987b63b62560d6792235257e65694b1141d17f6754895f26150fee1fd85fd0c3526f654f89bd03ae2b029a2c32f15631cfc1bf8b1b0c96458a2c1c3a5216115de9a285830aee2ac2a7cc8bd1b9a22eaa57c05523d937362fd85032f023732a2dc69f1be14f9608680cb2d414bc696e84bb022a4bc28a0c8b71ea70154219432f865e303ec2d93da91fb029c169432f865e193e39f82292d2e4f7a197c64f1ea60b7439c836b04860d141a4926f21960cbc1e3464f91fa4f6cae7864f181e30ac8d4864b08561cfcab393190b0e4f92607c077092a3f4c2238c0f086630ae34e942f23d1303e1bb8011044e03f482083128c9f04043274b5b8e1e144428790c1061d27c6a57853091fb4f6c4f88c0f0eba23f4a2d95cf27b6303c3ae88fd13e2192c5ad8c2b2351303e4f893db2b9e4504a2d92c50d52303c39f87810eea559c98c92b328d6330c6088c490a0617eca9a82db2af9516e325873f28e21dd43c0956726324acc6618ca10a065b1a8a0cb5b22824b14a1791dda9fa1b048a25141a352192c615c73f0f021dd4ab3931928d6285465085870e460d6c42b4b5b889a122c2498b5b00ea1a74a1790630bd927c69ed95cf13e21d744b882df11fa2db4615946b149f1dd43258a4f181e1cfc8d4878126324acc6508a150bf64774a2d4a4f8eea46a42c9857b149d30ae38c904b0bea17b48c481e90bba02e4957850d0c8e124a5b6c7190a164d8c79f80f7228127c6ae793db16da27c2580cc2b160127c682589f0a3bb0d6c8ee49f1981e192c39f8f13235227c43c0877526324acca358a150bf60d6c3a688bd1112228c87d949da60a32824f8c5930af627c2789c5f5293a17b48c485dc96db1c6439b850b265a4d8c69990b5078a39a49138451033a3c4c779436386c60d641ad8a1093e70eac5b6436397de0d8c4f94f5385ba1ce41b58243068a3d4ca71ce1f078d3d4e1b5873904860b741a290cb1ea60e8c1e34f5386d6498c10b82dd0e72090c1a2912b239a517438c91431ea6590c1e3432f8746387c19794d385ba1ce41b5824306921c64095961b218115ae0ce9227101215aa6b0c02908a23582a63c2e123fa22d487654c18bea1d2aa5ec3bd1d910fce1f98ca2a20f0ddc8769106a96f143c5d054af883e10348fe8c8aa9570ed410154a59972149c65454a1836617ca883d107004e2e82857c07726a642bc219538f8452103c1bb830f061603bc9c7440f8e1a0b84171840f2d694e8e14e93a2a93f04c4be085110a6552769c693912f7e510c20684baa92b0fa42194d4d86ee0e8c6a6974ea9270e8c6224d6382de17d2120c2412089185e2b885030c2d2ef65de8d630b16292a5adcbcf2d361cdc2268b5b1809523e0c181aca9171074ad64181830203240bf424184e60902a41d01702923bfaa38c73f28db1e0459e464b8e7e192c9ef4b9f8eba2e7a36fc2cd0dbd515e2269120a88b1c64a424b5b87d2375a4f0c493092a111c219464bb0b6192a090c12104c126ae4d589e0933b26741324ae59f9a2da45ad8ae529ca2d2a523c65d148d4e4e12b849498171c7c605464b8c964e4c34d95cf286f1b749ac974a95db07141148f368fbb1f7432e8aeca727192c3ba8781263219746775355a91a4aba97dc69d23b2105c98396fc95db2bb497d4f7d8a264e4c2d8930d2bde15a2325d3550c9607147be95cea293497485a5111820e0eac53f830d221f107c20690eca16b1cdc226850b1cd24d8a7c4cbf3198631247648a1498a732841d98c5298235c8c58a47d39822089c10b87d284830904a514f7da4f21b0422586e31f0e124a6b0c5151bad326e38782e31bad30461d592cf0626040c87647d387563044876830c8d5b1de450a464b8d5a1b5c325474786b60d8c545464b8e7e57ec3c095cf0d5a4d5440d873f0e8e1d741cc88fd06ee192c7c48b3d0eea1f4a325c37707460b7c0e285f50c9e462418391452d4207a43258afb00ea09823e9ca152c62328467383a305be32cc85a80e30806082c2968acf10ba590c3e994448e8f1d149aa95cf25061ab440d87470eea31246738bf3162a33d416d85fb04da326c887919d1ac258c47be510f942a206c5f987231966) (q (ReplayFast.packedGroup 6 0x32e45b78ce30af64d044628c3e941317ec30d8a090f212c2e3918891111a1ff44618b0a96371c8c3f988bb161750943a6857b16d106c600689c32b9e1c8c325873f16e606c429985370a020fe45278add97da4c62527c2d72b9106c606e8add153e2c2c52785f516361fec0e784170fa206c40428c9695bb03745d38b1b111e224420b87d10ffa50945418add16ca17d4042903496e71df43918b730a6614dc28083f900862fb4c2d8ce297db17ec94340438e2e0b5c021934116e92dce39f80dd16e64c645d3d45f07f22c6a5b9c8910ffa2d66a1295c8963717d40b78494960328f465b4ae5a21a08a4386909287ab01dc1ea4ab181563b52551c41926a52a86bde8a9a953317ec44488b328be1404a244a9585d609cc549c78f243d2a2601582cd04461a7c1d292be949f50945b74a3d8af63712507c73f036d28063a98503246a4e2c45949ed8e9a15c4c2749c3801a0efcae7495bb0b632ba1adc50d2e5e543a006cfdf28d61e04b42895b0f025a143c0835b001a164c2bf89c3078646a24e1cc7d083a14c438594cb27b50d6e3c0800d0b2615fc1ad8c0f0c961dd49ed91a92b9e17d44ca904b03d2330c85a9354932b1dd439f95c92632351458a495f96d22c146a28cb892b700342c5852480870b5c021491bb0b64f7a478d4d927bd1bae17b86eb0e99215e0e98b088e8f074456345fda40e013a2a6d5a51532280a2a5c10501ea44ba294c75b1235149ea68909906610b3e34f82cf1ef60a8a284c69b285e103e82794fd258a0d8e16884e7016100363c0800d26f908f61ef823c801b00347ef4239a48a0432006d3db0f0208e4558800d04525a541978fcb0c961dd4ad3930f2c62513c7d343538eea4d6c7d3431b93861f8c51e42ed8d8a459211cc73f27be003434d8ab10452424c3828656801b00349ed404385b62d62006d3190086303c006864b0f0208e211dd3551f5d08e639182390bf61d3442b88bd11464c1411d4043a63200346078ab10086024c19787230c961d3442b88bd1112203c451945f07f21e04176869d09b2125c33c933118221ad4c0542ed9602328211dc775194100362928781001a08e61ad9684801b0034ab2864b0e461d3445e888928be0fe495d422d8e06326c22290ec801b08e45f6823918e208ec116864b065e302c11c831b0e9a22ec42f88bd0ea600346c2878104520cbc9188ce9141e256ca6e82ed08722a8c64383ab081e2654188422d84760cbc6058239063600341168d850f02192c18d874d117a1d4c6748a0f197a33842fc82ed0a062a8c721809318850c6e1ac835b141d08b611d8221065e302c11c800d0c961d343c088bb10be22f43a98c0b195a48c46748a0f197a33842fc82ed0a062a8c721854b188616ec194822d01ba495c665423b847200345f68fcd1636192c39182d70e9a22f43c0895e84731e0411c416382c6153211cd46b047259b4006864b0e7e08ec58d850906b627b41978861112a280c5068a050bfe10e431f831b29b908ee3ba8cc30c9659b43a688bd0ea608e4006873f04764f7cab38503246a0fe431591a9174e4c6211cd46b0efa59b40068239069e2c6c1b1835b065e280c5068a050a06616c2ff89cb06a6501c114862b1c3e0fe47b689f886a717fc2818c2d08060fe4500931b1e9e27e424b8d468473192c39f8353065e08e21a9c7751986192cb36874d117622f43a9877d001a1cfc1a995670a06149c06e85fd19d628442ff82ed1c86311429483291b9a08a467145fd917a1d4c91a83f90eea18ac2fe8a148c571a6c8f245fdadc222ec42f811929ba10dc45e875305da149c06e923507f2140c4598e4305aa14a4186831104b2123a294c3ab07462a4a1a9c64b0e7e0dfc294850306a62834aba89dc8a530dfc1a98a0282c7058c29445098ea62224b36864b069e2c6c197850917c227ac5f18beb0a060bb42ff88b30e8e0b54967820b04524e7c5f44509869e2224a33835b0bfe280c50285031c8627e470f820b04524e7ca0343fb84663cda1a9c1190266407a006c73f25660034a3580438eea1e041ad8a14801b1df43c093451816192c3a688c3113200340218beb17c62fbc2ff862b0a9e2f72021c00d0c964d14605874d118622643c0873f0c564f7c34d96350086108c1a9937304522a24a2790930bee1c146f883a3050214241fd854f19322c34550980b010a3dfa1fdcb0519222a6c1fd8c388a9f10e4478863a8a132bfc63c8a9518660fee042826d1efd0d4e325823b8e7e08e61bf916280871cfc60587810efa1d3431593df0d36479445e87f50e7e0dfc0218b7524a633aa021d6952996082c777947b22aa2d8c5b8843916d10036a35864b268a302c3a688bd11124bcc11d91a92632517c1fc864b268a302c3a688bb10be230c44c88bd114622243ba877d0efe1e047dc945f200e0fec021800d19d6334c6a4400d8bf60d4c5088cbf087218fc11c800c86a717ec5998cd306a62c146488f4f2636125c8c68c3886a710e431f8239001a4c14500400d823215342a785090a0e00342e4423b8c96302c3a688c3113222f4444878106a60fe4a2f823b19bd0d4e3258c0b0e9a22f43fa878115ca17ec2fe91cf149e2dc455083531419293e46188992222293c5b14ae599be494c5b745fd8c96302c3a688bd0fea1e0439f85fb0bfa024c8dc8ae516e2169c5864ae59186) (ReplayFast.packedGroup 6 0x4a0c1044a9995322e8423b84791e5d2e86793847f23892dce69a8d0509e634825b1d12f21252d66b2986dc96471e3cb214b219e12118478646c38d86194a348ce1d0d212c6ebd284b8954b2a947744a1b949a29542e18a78932b26545fd45758aea344a2e0cd130b82175c8e54575943615d2585c25112e52be604084ad220d2b7656e90dd0292402256ec15f028e403a557c42b08620f9c34b80290c1e1a3c13d810d2e9d18de55786350c6e455a557d0d70c66438a348d3ed0d212a9686b846d21b50246048868a95471a2c34680811bf52a8690a8312953f1a6cb8c4141a1163cbc0a0903a953346948d084851e312a5677290c308da42f2548c055086129ae8478f730516431a527cd8307fa355a504d18522c5280627084bc93db469479784792389278e01480170219270e8f683129347174c48249958eee2fda2e0cd110b824184691495f806600c4001495b89d20b224abc7771ab925462878530929736a46df85c31bed15d64a5858f0aea29324a5ca610afa366249fced9174124de38683f6918b31541368b2091871004b009460917709b459144ef89de356a451c30b061a014c8f84899889a1cdc64d856706160c3428b8af890eb29ac61081191b410bb66f682ec90831004b648c648fcf52bc18947958e7604a44f14753a53a17d230bc41d2741179689790c528d116e62f692a51e9d153e29885ed24e6122a294d36325765d242e694a11d4914262ee86c125fd0f3658f85ec86b714341ad83e70b6d0b3e9d99143226d0a3e34f828e85535584754428f859a090ca0982aa801b0034a3541cd86be2f8a0e3c3cd051d00367ef8781001904b603f807b0551010e34e854e801b071c0068043025a07344e195cf059e4f6c207c7190d3a17d44ec85ed1c720f140f387690ba22c7c557973e859f04b40e6931b27b5071e006812d039a071c16793da838f071cae741cd839a4f6a1f9d1d91d4a4aea0e6c12d07e60734284800d025a073439f840e839b0fcc096869d008600343258529039a153e2fa89d90bda079c7638b1e8a530fcc006864b077e07321f9cfcb07e5103e551800e87e7010c7e4812d0d3a0034325873f0a4a573c2fa85ed03ce174472f86e100b20a8c105877526325724539981c825b4f6c3c080432b9e00341f9840f02ee04b4775864b0fce2b9430b412d8b9a3df4ba492ef0b9a144c0c995ef0bde15a4a96812d2e9d0fce9ed87810086573c4e185b9081e1c8c325873f0a520fcc3ba956714e62de4ab5935b2bf6328416b97bd0a0a12643fc87f310821e442678c232ec50fce325800d081e14a4a0083f28a531cfc3ba8a731329103e3c0840e8a4b1a7c03f807b0bc9103e39f93df0c96003402195cf081e3f2c39f852527be1cfc3ba854f0a52185e3ba873f2ace339cad38ca12ad6613420185050932221c4478c17249e210c7e7968e8a4b1cfc3ba854f0efa616c5ba8b53195e149455295831121179649f82a68b734bbc2e6804f1ef9153e0f185ef2ace339c65085bb0b9a1e54ab54525995e338cc268c9c899b0ffc71f440fab9e010c39f92bb27be17b44ec869f2fba1c5c7e48df106a74d04a1041cd8e7e1dfc2f295511612268c6a240438f02010a0e3c1e31e4505e61bb936e81f3078c07c83ab039a05e40e342cf86ee0b3c384975682f339bc0bc4311a28a1b82021d3db0086573c006831106a60cbc1148ae524e25a540088025285e10b2188c73f0eea29cc18843f38d3658d418b88a124cd0c4602195cf138600343258fcb06a61c8c39f83f3099a1d3445e88c30fea2264207831111461d4c34d85250a9e280491b86ef05ae4c145b2454f995617fc2a7452598f62d8c16b8a00881f58ccb4b83f904162a421f9d271276a2baca0080b086a7010c34d85b9001a0c5cb1a88a124ce25444a5857b00860c5c32589c31f96309c052835286230c4465143d58d36103a188caa116d1010e0219318859f1c641d4869f20aa3f4411082cd2eae256407e82ab059e027a021c77500860c446618749001a192c2818a3d1f3623148d443118c2e1492021d3190c2e010c391864b0bf61df41888caf197e27b42818571117a22ec72194931b990c4600689c32b9e010c30b83110eea1c8c325852507aa22f43a6857119850f563ba85fb1112228c460949c86231df4391864b07520c446578cbf13da15c4a7c43118e46192c18888bd0e9a0f5426643118a520fcc1d485fb0c9622244598fb905aa082c18883a90bf614a41f988b305aa0c2c0b885f487e721d41f946178086573c391800d0c96040429985370a020fe430b893705b62fb44ab88fa926f0d3c717893711f5185e98c81010e4614dc3ba83f90c961cfca2f8887111a493c461874d24be0404710843d0a6614042f685bb2ad6185c94f85a28fcf25c43f34617aad623cc6504043801a192c39f80430c2e0d549f789cf16d228f428185711f362d8c462c3f926a5185e02189c30c2e2dbc54f8ca9118a039c3fd885b2949185e32580430e7e256c4af95c90bf60b5ca2586172901256e3be873f2b9217ec4ad861730b632fa462cb6f153e5ef465440438e7e010c1aa95c883630e9454a40438e46192c39f81b12352010c4af857b0e9a22f43fa88c501ba293c54c9318918b1cfc5ac40438efa1c8c02188c501ba14cc29b850107f22b72462c0430e2e1c8c58d8b0b1412)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80a62bc5f90c764e6c30e48bb9b0622ec62b48759aea35ec3578d768cef463c8c890250cee45dc3198874990718d431990e6926f1c3c49b4c39990630e430c82bd21c9320e8b986192159318e8ca82bd21dd30e615e90908ba711842e9916b08ee45d2230d17b08c2462a60ccf932316132c8b8499b9336337a53fd20b0d990ece6318cdd07663062341c0ab0d9519fe36286830cfe33a21fbca7f07ee13c43e981c522e127fe1e289ff22723e44144911c979b183c79849ff878a26a48c091871f22131cb10490b93fe242a5bec48b065646e24ffc9ff077a2f3461c4a9780e2079c0bf48f791323e62335cced0ef637ba0abc6650cd635d200cc0190f79053e8a282648033055c00c8fd10e32053a239c775152d0cae239963d0656468c234919a88e7433c47b91a108d64662195c47508c646ba0abc15704420cac23948e39e0e3e3c82c93bc88e7055cbab870908e6055c11088e327bd2a7e0548ded0d8a469a3f3d853054513c627887e71af1055e3de875702ae08a454f41578f7a0f1400c8c830e322df4a17895902ae1a74883875b033a0034252932313324aac7004b7d8032320c6c28b7d19b636848dc842b014a0f146be800d1a6e26642788f8f1b7e5d0c6694dbf89e23a4438c830b0e1e1c0c8cf8cd29b4342bc9384d87a63258aa6bec7bd1aa71c6447a4ad18cd6197c2788f8f1aa62ce40428ad099b700645be8c8319b634f603b89e099b700645be87bd066e34dc2158cdb237134de006962a99b700344cc8019190602945be83c509e245c47c781c5220e00ac1408cd3a22e32b6b8e8899abf61dec5898085193d055e6418af9287e055c88382170c1e22622b1c5cd0ac530de6be8d86979726642c38913922630dc1da83b9179532763aa93de96fb04045be4c83844e4fda5b9c24704c5055e3ac8313061603f438787030e1a055a527c77b190523168b788c52239270e27896d527ae37a2462ca4f09e21f9c462489984f649623f3c3fd0802353a278c3ff080234f2248c4f116e5055e38c8af90d2e0bd200cc4910032387c113815680331d5c48d8019307252cc00cc49100321f9c1148019092236143f383c51132057c4e1800d133227c40a349c3803212449ef87e711321a4c19b8c610dba095c469c6bf1da9226600c84911b0a4f7c3f3822711a622644e1823a9937095c37249c3844e085c38c8759193631844ac843327251f9e3f38b371385057e71b8130828f051c0af9482955f1a5c2704aa183a6074466d4a91a07632748b149f58cb629d2469c8a302da38dc1168130892300644698217044e36145be849113e301d47d748dba08a27c2248c7570606236c24849cd8e163c2c822493fa23e44ec1448f9289231c648fe9045081a334c656849091c70b3434f95f691bb29840ea8a1291a70c2c170870f0032234c4f888db814e3eba469c8d30615236646a900d1545234e38196f52b9900666c28019154217d23dec75727bd118623091708ba711ac232916c87331e143bd8d3682af0b7c9f2974e80331d5c00c82df2eae1c649ef814f91ea0e6200ccd85078a055c05380ad03d2053c00c85d32806476a2e9c157014e07a41e2814f003205b403e85d311ba236409c88db11a6238c473818506b2414a0abc15704425d946d041578f7a0c3438188710f7a0c34189822721da0b8c381870f0452085c49f8daf08562abc4648f55001a375c4e6899902ae27d24e6c2e31b791ef649f83c513c62a449bd822906161f9cb4a870f0e065a643de8df9139a00343628e69133237b46259190952324fc4f18a910eae36ba33bd181223a19dc8c84daf953246e26d4c7591b5d368619593de927f24fc5becb7d061924fe6c280f702123684298893f1b5210bc6c883e51b7e46246e28bac828f4094787814722953716a0188a72371057e0a5815f1d9536fe2fa8d849b5350a499a4da18e1e52da49fc411127d366647a93de829f05b403d807d029e04e47b088d29b2358e496e4d858eae57324e6c9cd08b1355e4d5865f13593526a48938925c9351ead186091e821af48854c9b8052183c086830d2e9e1c0c79883ed1935351684c8f309a2700a4688c4b72621342e0cb96a09a134cf450649fb84f61a424eaca71138a293452a89fb14ce28c48c989d4853f111c14f4d0584f602425e0cdad1aba379c6c58bc115b5286e058844b092527d64e28a1b14aa27d451f8fbb13f533ae785879e99d3183c551920b0d95337e256925899a71034222849099970b6c13686b517a932f603a8264995f5bc42d949b5936a29d2656c4472f920fc439e883b0e2119b66c8866d1eae16f46d64143a076458c84591b52d06472c2a38143148932760a1908a99330f9c2454c97a5ae159a643d1c30fa531e695d88b71de531c601493a698cb4aec1f28ef2939b5ce44e64a018eb61d7c3ac819d2ffe280262acdf90ac9310e7078566987f383cb338dbc982f489c6eb80292d0d2c86b358029097d28965568d051a1628949ff8b169533305c54c848708f6120478b4467987e2c84233847922e930fe8b68f0708da45aa619c7590c1249448e1802c98474e24a48935692ff5224684497b92f625fc7f24c218eb218244764c179532305c23e84751e51305e78d84832345302e01484309543612c5504bf7a06e40b47684bed9e5e0564504947921152e9e825842a9743) (q (ReplayFast.packedGroup 6 0xea433f829f23720f143b0876705ea119c215844305c6091c98742f5a7da1b72171c7610e320c0469242e180ba00641d183ab07521ef4260867f1b0a1d5c14f91b9078a1d9c170842b05c64aac17a800d09e234dc568917085eb238c2e942e3885636ba170c40f285e053e2fa85ed03ce1744806831080bb00641d183ab07521ef433f8d850eae0a7c8dc83c50ece351c006805d25560b8422197431c3213c40a742e180320e8c1d583c50f7a130433f8d850eae0ea414f8d4705c2017495582030ece0c3c7bd82e329fa413c70e8b0a85c700348dc83c509e210ac0a7ccd31f1d017600c83a3078a1ef4260867f1b0a1d5c1d583a9053e0b848dc87610ece1c6402e82ff0886119c5ac82e3004a113c0a7405d80320e8c1e287bd098219fc6c2875723720eac1d4829f05c20bd46a38767061e50441318f7b07ee4b1402e904e87ef00348dc83c509e210ac3328f8f19be22645a142f587520eac3b087670e320c0418480fd04c60b8c233842b07ee43da171c64d25ae2d62170c3a90746351c00691b90756103c278842b22de45c4240916c853f46e44898999179626b43ba800d080251ac3c08d470e4631244d5829f05b617e4a1d85052ad64bbc25b8562848f1c64187870f0e061c3417082e31336235417a802d095201b48a2824704b923feb1a8b7291d3197ca6248e3a7123524466c02b179919fe26087bd0cfe2316a1788fa8cff1ef426081010cfe23147f38676918b040429b4871a28a097233fc22921261c34187467796b614ca1f8d7c9107a13ac01583f11e625d2a332d4110145054e0a985b99432285c50f415789e2055c3328d028a5b42ac88f44c180321ef41d58767094a361225ed5cd094b1d4c3724447809601e2221c229044e10ac21883f787ce413a1bec10126c63b0c0be4357afe65a74c0a41e583ca14d410b822713990c4e0068b43001a37d463b8cfb29ca30c2186c109224d0c0e0f087770f0a323216accdf11c50a7e4d689ab1aae244c5c6890a845b0f9c404935d0981080e90a85f483cb23fc187417782ee0ef41dc8c3482ef2f241da8bde82bf319c1368b34827710bc3078d04823f4aac03c813b09ba02acb5e84110a5e045408f413ba5561382081cdfb0cfe01fc55140198e3200646c287bd11ea040c9a08f210be9040e00c8d850e321ef41e281e502061a744ac942f300206743e983e70b71040e08182290442361400c87bd02ee07940af871911ea5d0c11383c5001a080c3ab88e9133208b44ce829f061a5a441719275307204ec12682570bda16b44ff8b3d13de23bc1ab8c6920290a7e3de82030206089c11681e50eae1cf400c871911ea00344cc8217078a03cc18182d504ae1b94371875f14fe0a7c45b848a85ab3804249829fa5ae482cb66422d8032361438c87bd11ea003410187571332040c114822102ee07940af83c5045a0c34b3787d3088e25cc126813b307108b63de8d850406006438c88f5001a1d5c4cc88e902060884ba182270452085c1e28303045a0a7c0d981bd05aa173c93c89e1038a244412b893e85ab3d7428d85b2853f089c10b837d0be2146c2e7914501622bec65e422d80321ef410188e91b0a07940818227045217b44f085dd04ae50f2101cd8500321c643de88f5020608a4110817703ca5d0c3ab83c5001a26648be83f683cb36143de8c2b1b0a1ef414f80190bda17342e885bb02ee17d461f81e5020608a499694030e3223d400682270442085c1e2822d01420c345008d3701ba03cc16a95672ad61414101899904161c6401284450a2a325c8a28b7d0e361b8c1fc86a90a562164429888d119a4f5c3b98df485ab5a7ca4a8828853f00646c287190f7a23d4006940313320f140bb829f0d3a2564a179801033a38043e984a5292e4c8a14fcd852806040c11491b900321c643de88f5001a266499682212e86089c10583c502ee10ac2789117117608b418680dd01e60a7c7c284f11a6e270c447885b0a5614b4282858914a90a7e748871922e20714643422d844e0884387870305c60c0c61b92752d21040e1e280191b0a1c643de88f5001a05dc189830b13e61c3c384870305c253643b48959286a21c48cf8999045a0fdc14f810305aa17d40d985b707da326216ac00d078a26641fb8d372ace2e2c16a4103803236143de871911ea00341e2831306161c243b48959286a1c0c4388999045a05dc4f994d90e1e467c1fb829f05c203cc08182038fa629fc10142d5af820b5406e8443097a0fe41f3852b0bda214c2ee84ed0cee28ec4f7872d273112f625e89368887110c5d644bd897a139c1238c3918c50a7e38c870929b21c3c07989f3053e17c446285cf2c0e02c48a2807504cd0a7e3818871020606f40f2829f0fa610cc0e28c1912ed0a7e0129465053d23162f8970d24ea51621fbc42b2372312c462422d803236143de830b0e1250d44f9870310e21c6447a800d13322564170870f062603cc08183c502ee30dc5908d372ace0fdc2fa822d1c1e0094101882914fd0fde185870f0e0621c4170870d0626040c4f9800d085646e46148cdb07ee45c422881c50fa50576548907f028a407a0a5ca9102960574800413b82763eca4ced3a31cde267266fd11721520a2c7c74cdb848e459a61bd60725de17343e983ed0ac121d643a8c370cce35fa101c1c5010201fc1e289a71332) (ReplayFast.packedGroup 6 0x634948828126c20b749678e1f27b61a4c38c91cd020203bc1c386490c8619fe3328dfb0c9a08fc104869325b256dc82746658102029c7da464d9bf6266c0164649a39a1d6416e8719112e20c4865823f1bf61e7a321c2811c3e1c649ed818d05ba4d8496791cd020203bc1c3864d0056184434986430c921a22321d7ab0c8519361408e1f0e324f6c0c682dd26c24b3c8e6810101de0e1c349827b1546192635f85dd0c8717b4ae745d3a82240321c3c3051bf60e1c3809815096e12d4016823f078e0d0ca888870860b0c1446a4583805a12dc6804571954601fc6fd91ad005914b68658f0b099b04bcb4444a581ee042438c802d116e0c32233c2dd29c60d12230ccc30ae232ca227ca150b1632ca1fdc12b078e4daa1d9c2170a36344486043879eb20de611f970286ef1d843b383130c2600b4388852f09bd0da6b868fae8467075c11943299ba26052189c4111fc64c9a182c70b2c0d0b6e90d84d8853f1df49e5428186d60632119c1d114f9063616d801906f20634332829f0452548c006899921261c342fb869b2c6a1b5cb4a83c5050208cc987944f060a1dec5a18adb2e3a35740428f76860b00344cc8b1319da33cc5f88cfb1996311a119c22907f608cc576807b0a5a244216dd85b0cc90a7e00c818d053e0de44cc86650e7a003434987590cae0ddc252429f8cca616c19482db0cca1cf40c683c500320ddc1bc834f06d231dc53c8de718622d0c14f83b31ece1a74b8e83131bea357440888131006227c7649331283236b424b92ef1b850a7e00c837918620ddc53c818d18ee0d3c56d829f2e3a0c4c6fa88111026200c44f8ec9266236b424b838725de55aa14fc01906ee0de453c8adb03a22d0c618818d18ee19941e2834f0e321a4c14f8d5d010a0e1cab59801060a113c07193772acd113e7e28c9300050e1e72480dd070d0a7e349875914f22b6c0e88c31069e1c644ac8305070e55ac25793751f6a137414f80b502663ff21c3ce49030a038c1c3956710224d8c4018ec91b590ece32b8e0104b61b921b4c77b05b50ca63c082db8cca616c33282db0eb21a4c32b83b285b700641bc832919ca2c4c5f8818d188e0b6c67d872906ee284c4b083c50cca0d3c38c8cf306d217ec136881110262f54401889d113e1aa435a8ec9063e14049988ced198208dc24b90430ca61cdc0ce92c516da11348cf8c9f0856133488b43b380320ddc332873d0d261292194c73d031a199400c837706f20d3c00687590d26195c3ba8ce717e61c8c5548c49142a003419b8cef0cba0ca4408838703060614ab5974919863e242bf91b2865319745f98723142a22fc44588030e9a53147c4858b07f20c0695d956685c70ecc493899284ef1af430495f0848358e4a214221954209040eb8ac8831b0b8c0c686650e321d74a6c418d85c6088419483a30cca1a7c16682ab009a09dc0c6931b2262027a171c46107460b7c48782e306ea0b7c1d193670be90b8e0c6801906ee0c0423082df07461b3417184e709da119c013844f159d14262858d6d23fa4d8a230c6650746354a207c65f163909f634986dc8483284c5508aa6831b1d7433287190482536412086650cfe25c41ba818d0d8249e20c6c6650cfe0b7c1d1840f12e2194c0c692af089602c20c6c66505be19fc1d1840f0ca6090400c83790dae00341bb827d060e06347a58d0f1896024cb15427d86ea4c6c32995ef05be0e8c4b883291a5a4d9c92586510e0217bc64a850884831994c2d82410cca19fc16f83a30eba00641bb8379081e0c0436090b1245a09f4ae68df10db627c413043018cca00641bb92af1f5e1cf2170c41709c109f619482df074625c45679643237e451423042418cfe199416f89710eba00641bb871905c209f411082cd0d3e160c6af8329292e0134130864910f2190c12093c084fb0e8c16f866505c242c413486c10d5219fc006801906ee19343ae8379245a09f471683292d2e00ac56780dd11da594c98d84bb302639b41e496a103060c042e9829f1bca35722e9d5fb256622640d788a92a690c0669483010ba50b8633286df0cfe199416f83a312e21d7400c83770e32103c329873d26361a446f88b6d0d360b84467c53124b6233a348c2df0cfe0e8c00c837708ce1a42460d1450dc51cf600c83792b991a4616f83a3159e0b8a33fc3370ccb00641bc93de8b0709cc16f85828cb3100cade88c0831b0ca416f83a312e243040c696a084ef0b7c13b85828c9b5d34b5044c180aa01345574369801a33cc5f88b1306d2311a233d22d216111860378260889f4d0c68544438886056c0a28eca88873b6c0a48ffc881f51cc85843f788362cda1f8cbbd16810ea653c8adb168633ec0e88bc086fb3bbc348431189da1772180cce5183a0ee46f342ff85960982171c3c92a7108b61168fb509ba02d4a1942e18e161c046b5865909d24d7214fcdad14f20464618405d91ba271200cc0190ece1ef4260805d00ee0a7c114969711fd0a7e00c805d098201dc1be87bd1b0a4104008942f048f34f46d0415787e2123a02ec4c10f7a00643b3867f00ba08a45728011285e34fa02ec01907461ef42608d850eae46e43b383ab075219fc12392ab00da01c4171842b053e0f1402e82e105ea11840ab916b08de45ba171c4e112723ed2123c7bd098236143ab805d05c21cf400c83a30756))) (q (ReplayFast.packedGroup 6 0x14c247fc9e91bcd1a4673685308b8304ec08482810032040407b852d1bf6205c02f875905ba050c38c8691042e27ec4e687110e6a02a447f866d0bae15d486685c091ff040419746918032205c948876722ce079611f8d0482770a0400c881700be498c9b08767042e089c0f28691027523ee3b38b8f0c5a01f4897430b8e021c0c37f830b0ece18b4c0a968d2131057e0af8de091f34bc47f192dc8f8b269c47c8945122225dc3e28988917f27c445f415da3fe1d9c38c8f3d23c9052e0a5815c91bb089c5e78433004a0eca457c8af142519f66bc8d4f1b3a299c6f08ddd1b6a1264a0d85ff10b2214c44f924f0cfa589cb4748d38c3e4f5c2fc8de8918309d43f348bf95623eba457cb13154e327c9ff8cb08c9f2d3c2fa43699cda22dc30941438286205c0c64247805a2ff406485648287050c327814304520da4123818d05ba0dac967930f27b50da60a183690c564f6a1b4c143045206341b5936123fe1d9c1b48101115250049c748a980aa34fa1b4c143045206341b5936100aa0b749678e1f06d20434332c0c92f662d5a1b4c143045206341b5936100aa03dc1ab9401225d0d5e39f909327bd0cbe1b485ec848f017c0a1c28127b6050c1978019035f1ce4121893482874f6c1408719031a0b740a183570eba25c41d18e1f2e9e48bc10b8227019600b4123873b28fa3b9c7a7818d05020d5cba78e1f07460b740a1922f0bd2060c06e820b103606ba2f4cf2127b1091e1ab93db26360a040c6835702860b741d18e1f2e9e48bc0c180dd0416206c12397ad035f1cfcafd93190eea4acc9ad8fb9170606ba123c143031a0d5c140974f01ba206c39f824728ba3c84a608664848f0a040c693db06ae050c16e83a31c3e085cba7922f12e2089c40d91bf1646091c2f4889d8bda173c36688c0848f1cfc12395cc86f31cec16e83790059226638c926326c21d8498090c090f304248de91fc86ef1c6408480f706ed0d5e9ed83570d3a050c36e930f2e96195c273883a90e30b44898473d813a02dc89845e98e7e1dfc3c092c90bd2294458091a886af050c0c693db05021cfc1ab97ad0e7a3bac11d473d8286063414083572f5a206c39f88712b9a4c643ba878125664d6c7898c112ec6328458a8c8d21f60ffc448876f0fde125c39e829325ba3d6a438c357280223ea1abc143031a0d5ca2e904d01ba21c4227c7750f02113a438c81b0cc91b7e78a8dd125dd0d5e0c683570286206c418873f2bf64c643ba87812ace5d8c6508b9514290d5e0a1818d10360d5ca2e904d01ba51c4332c73f26321dd43c095672ec6412465043578286063440d873f06ae46a498c87750f0216d6ab392b3147a330a1abc66527b6063440d81430b6a082cae782810e7e204c9318afd13c60d5ca3686de86af033c1ab48138ece21c2332c18d1036050c2da95cf27b6089c1238813042e0a04332849710f26054a00851a90f3089c10b9263112e21e412b97c4912f0924be24665903619948d4487990f21c04988812502f921e616e83452256432c28d93108b6b050c0c682dd27b60a0496785b510621cfc11dc23b2b9916d60a1818d25221d9c16e8281259e206c9ed85b52b9e204c438c6dd24e24d922dac18d05020b7496792910ece050c9ed95cf0dba5d2c2e784e70b6920c61e38896902746a4332873d8e7e1dd43c0956b2566126465046658e7e1dd498c87812ace4acc6089220896712cc08644bd8a5a19320a1c143097a063414093db0eb21c640c385b9861225620c3c6932752498cbe292d90cca4d320a9c6930eb2383424797c90d11050e9ed86930dca4f6c0a18281031a061c16897ad1f5e573a0a1c281031a12f439e838b030e206c16e873f02a60e8cba78813189620c44f188a308b216e4c2593e70bea5af40a145b9885646944f68a090b7120c6140818d097a1cf41c5815327b61a4ca2248138502063425e873d0716054cba793db0d261b9410b869304ae4e4c7a98bcf102a183c46986888717089c10b875905ba1c6439d8ceb06920d14307812b219643020a9d3db097a085c113877d030e063440d82810e7e054c630825727260e2a0a9d3db097a085c113877d030e063440d82810e7e498cbe282572726312c4f68ff51e5e458c0a991a489670b741fd438b989627b48b191a517da16e2193c1252b25061e259818d097a4f6c140931b044e085c4088187061203bc57c864d1e62432c1934187a8ba1a4c93186650c9a0494895818707160d0a408c24929f912ce0c68649097a089c10b84b30202200e4e685328d2310bc7d590991799192644b8649219600a46a683c6896712f411393db05021a44077873d100625c46a684b30d7e204480644b39bf61a4c34484b3016220468a2977290074f6c34984bd042e089c3be88110e46200c19591a890231a4407784bd044e4f6c34993e915451c8e41e97c917991a4625e8227042e4f6c34982812e9e1c8c3be880311c6326c348480380ee055a3becbcf086620545e6473d897a4f6c1248c608e4709f49ed46df8eea1cfc98c87812ad6559cb658ca08daf08fc8b345d3a5b21a4c1e3936b0256043400885d28d7b0f1c9b5930d2e925732321d36101ee0b749678e1f0a1a344c8fe823f0d7912f60c682810c860b7496793db0d261cfc25e46bd878e22ba266c3c709991a4634391a884a3123c1288c608c87) (q (ReplayFast.packedGroup 6 0x1d6c16e871925220c9c11f9473078e0cfc542834702a64c34a3c951107ea0b547ac8711076a07144bc85012dad0cfe11f815708562a7c38098152c0e00b4258964c864f0a0400c814300e2040c086815d02ae10ac1868a9f02f2119c38098152c0e0f1c1a1930d2a2216cc12e84e522890c36081817901de050c1408019102e01c4086815d239a0c34105821727be1a4c2b886a927d2160c0e2897d12d626844cb8eb5061f10e462b430d820605e40778281003201c408691cd05ba1c641c393de82f3050c1408019102e01c4081810d02ba055c8e680a524c64d84105821727be05e4ba1889704760c2c19393108617146c86591c08477125cbe4815311a6221c449866b061a4aca0bcc01926c2473418283b3024a05e41e3968882f30064931830526c2085c3b388171e6212d49a7415da39a1d6c16e8719045247fc0bc80ef11f60c2c963410d9c4201c2081c1430502006440b810318960434215815707520574c0988f682bb040c1408019102e050c08683a902ae10ac62593611ed223da086c10300e21d6c140801905ba08a48ff830f0ece5d7c31686ff02b9040e0388103021a36420a9cd4f159a2cd46ce8ddd02be34a404284391ef1043608480f700e20a0400c822900be47fc978841511f5040e0388325050219da038c281003201c4086946302050436418801882070a0400c8071020604342528281003201c439d810d0206359419f815313c6184c7a98143102e1f1411d871925221d8478f8c072b9a17b4939848e867f0a0400c8103021a01c432484a505020064038873b021a040c324833f0e320b740a98759228208ec94893df12ea5f120a9c23b0502006403882dd102e050c02f91ff0f8a1d9c1fd88c6820704340a18281003201c439d881705ba1c6493193610ec2085c1148f6902064a0c3e2962b26022264773947d0cca054a081c28100324d84113821724c61d843b3807105ba1c641c58ceb04921b9408181991f810cfe00c82dd08ce0d2418488a2847701c41409403050200640388831028608ec086842b02ae0de41408019102e4a0c19f981313c612fc0a94379821a0cfc140801900e219241bc84a5844e12ca1bcc281003201c4086833f27be192416e85d325210cfe140807128060a0400c881726c23da403892630ece043411d842b02864f7c25c86490716238c512824d0d0d08ee140801900e220c4140801900e21cec086822905ba0c3c8ff876102b90436140801900e2050c0869463281a4aec00c850b0a66042407b840d06f108de6fd8690821b01c41408e31021a01c4775823b27bd04ee1bc8018821b0a0400c80710e760b7438c875900be31e2038c28100324e9409d80dd00e20a0400c8817028608dc2528229044e5d0cb15833f021a18ac332cbbf2acd18ae06e833f302657340a9927113c612fa086cbcf2b9a49c408644a5828608dc03882810032205c09d80dd2522129419f83418e464f7a19fd62b067e559c1a08b8b1fe51296140801925221d9c0a18071102e1f1409d82dd094a199446344a5850200649488767046e04ec9ef88a90c5508de0a180710502006440b87c50276042411b821711b6050c0388237045258ac1408019102e082c19f840f91a6221c44983418cd64accab595f909320c36aa0971d266108de038828100324a449ef872302860a0400c881700e21f1409d8237068208fc186434182760404084828122cd0cfeb1595f907fe2c7211bd5cd050200649488761028601c440b87c5027603dc08493df16c639b416e8101094a1c6c1fc89d50406459c11b8341067e051c47f86bb081e19aa1dacdf519e60ed463946bbabf619ac959956b2bf212643b780850d762d0a09dc28100324e9403882810032205c9b0822924c61d9c0a193df027612e4391c8132b9912e6ba18f690856055c5d4815282af13c47424153a56655acafc84991f2e32b4891413b850200640388143102e1f1433b407185020064a31880300e204ec1408019102e017c0a18719281a055c10b822706124f7c3be84b900ee03bc6fd815318c112e640182810032205c02f813b00e2055c9ef8227042e1df418482dd13c6228c24a824d0f35055e0a182810032205ca06880300e24a443b393df097201dc8e680ef1ec637ec016827b1e621a2c1f3815689734f7c140801925221d9c09d881700be200c0388d6513c609ec7a984b90dfe119c96c872304a1200e140801928c60a0400c8143102e017c09d93df0d26238c215832b16391e6e34983490dfe09ec25ccb1b1e6101c609d82810032205c02f814326c2518c03884b90d7f49c4ae644b99ed21ef2038c1430502006440b82dd26c2089ca31813b00be50347b487bd00e21bfc6fd812516ad01c6296828100324d8410b92630ece1d6416e88170e323cc40388fe309721afc36e40718502006440b93610286017c09d8f6905ba518c3de870100e206643cd40718502006440b9361042e14b40a1805f0276498c11394630ece3da43de88e30efa09ec58e868700e223623dec8af0ef60ea2296c2810f7904ee140801905ba1c6409d85c101ee0404084852d1bf61a4439a88bf2b991706140801926c2085c113880282770a0400c82dd0e3204ec07b8101021214b46fd85c10d231d64c0b8711047e27322e0c2810032205c02f85c10276042408080f70a5a37ec38086911a8a) (ReplayFast.packedGroup 6 0x35b21e7c3cf2499103e3ad8759244e20ea1fdcb9730090e3e1c78f3a87b74cec6b843b5a656043a1d9c0191cb90ea6026894687174b343224387a3a645221bcc04d1a4d0dde7538e9d1d1100d623f803483ff10340ff436d841a465a1b5c2d90d4e37cc20183371b010d5ea1594ce868f4e342a740a3a12a028c3718c6129190d16b4b90fd0486098c05d82d286830c9cb4b93da867f42649c343278e7e0c9cae64329a486487a193c73f27be0c9c34d9436864f180c1ab43258eea1e04230431392fe46245f3430d9d5e2de2185c73f2cc10c267de909285ab1c2c2a58534850310a420a85e484a314341284275a6c63cfc28587e5267e042a138c1291f7909465e38cae847756049e8423983065a9a11bc0e717ae5ef2116c0bb055508a635182aa844f079c8064217aa46192a0f2c3bd030a16920c6c7591c99061e13a89a482bf22dc07e415980460094309414389ba41cc2fa413b992617d208fc55b091903f60fe92da81ef021424c8abe814b2b2455b856d1579006600c80a50eba25c41d182df031a205c1b5873904860e3493192910192085c11394d32e762eaca2e836d06162c8c7a08c9c81e749d4b5340a58032063439c82dd0502090cb81405f80a25d9a00cc18d28c64f7c00c931b00be02940c6873b27be006434e83ab25220b741b58657102249bc1a240a58032017c0c693df0d3a413407983ab2522517416e836b0cae204437e973a80bf4f7c0c6881700324c3c9ef80190e321d6405285b9014a017c00c93df0d3a063440b82dd06d61c6494880f701de03f41c3867e81ef4f7c00c95cd0ea653f2052c01927be06341b58817030d017e0c688170286017c08f81592506029404080ad038a432c4d8894512c2269c36694aa814b06340529291042e142400c40a5821203dc00c818d0e76029416e836b0e321d841bb8313004604ea0acc11f021203dc00c805f1dd6063439d93df05ba0dac38c942f046d047e9b1805fa7be006438c805f03ca0c2408f875b12b1047e0f2810100be089c10b815f031a205c9ef801925f61a7408f873d045a138208fc101031a0dac40b814303da15d408f85d70cda422443c8f2d22c2056447341e5a7be0064462818d00be057c1b5926327be225c00c8217014a44b4309876105ba1c648ef87010a65017e0af818d102e4f7c00c82dd06d64d84948876100be1bfc0f282291eaa0c948fe4229a5b21a74a468d591f69079611f8ba082bf063440b93df00324bec1b585c101ee042408084bd042e1b5a086d7451a71029611483da80bf0b7400c8101175e03dc184973b07b608fc1bb40198502029402f8281021a387c113821705be5d5c4b887d30eba1c6400c815f0f3e183c2f4415f8502050c08682df2eae387c114805f2e9e037410b923f22f21d741d5871902be3c8472a867d27be5304813415f80be04343ae93df0d26195a086c28100324e540864153849a5c0a086c10d0502006440b805f07564a44ba182170416413406e91ff22fe517416e81430e32054c0f295cd041635bc0af83f90bda122c24a824d2a2d0796ae68719028604341408019102e0b7402f83ab23fe51748bf904d01ba4a4410582172e86054c9ef93550bea17b4a3c8179049a095c1a186e321962f4a0bccdc91da9054e0ab815302be1b7cae6415f881e58aa0aec0a700f1054e2158c4b02ae449445d815f2c02234a086c05f07560a046be405f8502006402f8071a8c6573202fc05f021a25c4038889d0a590436296871900be0e8c47a4103a72a4f7a038c281014a0a0438c805f05be387c10b97572e9e0e8c6cc8b2280bf0a0400c8071014a017c16e86bc814b518c00c405f821a0294038875b0502006416e871900be040c47c815d042e08a4113823924e2054a081c05f021a02940388701020605e435f89e282f3029408680710e02017c08180170056581c46d415d80be0294140801906824a42081d8152d3a04542d9405f821a1c640f28719021a0a0400c82dd102e017c038875b020605e48a080a52522119c3b38e27078e0d1c11d870b0d1e5f240ae423b81921d6c16e8719302a1c44a4d88ad099905e6086871902f207961848d9882f3043414080710206006440b805f0e02605425b8f532f921bfc05292910ece0f1c0ae83432a22098a0aec25103c9043605280710502006416e871924c64d8410b822702f24f7c409889702ba09c41a4810d1eb10576140801924c64d840bc8071014a4f7c44b88130e020f1c0ae834282f30a0403880a526ee00649b082270452085c46e817905aa093411d870b1e16146a11dc23b261a006416e96f90b66183c947848e85ab0a040bc801905ba5c0a11dc01905ba2d5a0bcc28100324d84114807126ee050c40b8f69044e498c38086ff2c0e0ecc1e38179024a1ef20bcc7670686225c0f2415da61a32ba0a9c2710a360ca47ac410da61a0fd2081c0190a1a0c940808d1301ee430432140a585020064a31828100e2029408195cd022a5d22081c71900320b7478a85130eb64d8410b822902064c046e8931082070064a049361044e1cec16e871907f638f2052c14300e20a0400c881702064734052810d02ba10ac0ab817901de0c340a9820b042e5d0c11d93110a32146c90581c5134e1b3482e4153861a040c0bc80ef01ba050c0868281003201c40ae81570856205c8e680a5026e)))) (q (q (ReplayFast.packedGroup 6 0x1c5c9a087272b92083418789df06ee393c45f430f8cbe0c3a35ec15705ca1d741a7873904861bccc0b8c010e1614ca341d5cd02ae07dc341801906ba13bc2fc85d1165a1c1c1fb86b50d7a13342e185070522260cae4877b06ee0b6450989df0afa219235ec01907ee4f7c59686b50bf2174428686bb8d7a09b4a9a95c90d762292383d3df0dbf1a4c8f446d7946e17b2341c34f02ae1a0a35fc499256a0b64ae446bdb0b619f235dc2d92c911a0e1218739078e49aa33ecb130f1a2ba22e8c9db188d16e60958ff086bb2e74526835d198113be5368ced06ba2eda266cba314aa0d74667447388ce43c421281050a6d0fde7e68a7106ba33ca122ca3f19620d745cc424185d20324122415782ae07dca5f940c82af01c41208615069e0fdc266815700e252fc120801903ee0d3c2398129152e44f2239d56709de11cc9ce8b8488e7559c2778473162e197c59c44efab9213bc239c20d08e513be58b8b27171a2ce20abc157099b616c277415780e252fc120801903ee185427781af0d06055cab383bf2b922cfc9598fa92bf50fde1fb85b524e10fde00c8a230cfa13349a983f710a911ce33586770ba216e42394683a3ba4b1233bd8251981174669c8dad1bde16e632f88408a1f2c641068b86883735742018d8a86ab1a0c16942418ba20d3c27783bf04824a242fa8015047e106c16682150b7209740b78532848317442778677077e1c5c30a83550a1e4d0434f82cd04822eb4348d3590dc119de2f685f503ce47447e9450f8ba252fc38b81f70c2a0d3c1aa850f047e090c33b87010e0e1c3c8228a8500da229c58e4677869e07dc2e884ef0a1e090c30a83bf003214cc29888cf07f20fec6b194bf0032099c16082d10bda229c8318b85155a2c5c69794b5041a17e4b76450f8c2a00642878d630d2214c41fd82628a1f185400c85330a6e143c1fd9223085d13bea5f93de892312446ea84ef1a6916e610a823f137216e232bc215202504360868dee8ba352fcae645b9847e0f1c8e041f7a80207da122c243071907de00c830b00321d241a78c0f03ee573c40d8615048a0efc511873f27be053c2dc45b582522a5c05885d1089257020a7c14f00850a7e173823f24d1091614f866528160b9c1229268853f206c14f43f780ee23ac39c8243225613349a98c2b1fa60fdcbdc82d308964fac0fc880712de1b2225cc71d2bfd07de0fb8c0f0e7e573c1df93df08371a742fa85ed03ce1f1c7da41f7803207dcae78c0f0e9212e4938881b0f021dd439f93df2ace572458a8ca119860cdc2019235041a106a25cc1f7235212e43c086570eea1cfc33b9567185a330a25cc7391036090c39f85b5126a4f7a0fbc0192b9e303c30a834f0d761af40db81f70bea49c40f384b883ef1af41fd85310a6e4e34387850f1dae07dc0fc91c115260f1a35ec1e301f64f3c75d46bbab9e41049ed469196ee05942fa468fb0662eca2a5c7590a9519fe28a802c84e745641319167008e14d200ec273003919f639c824322565b0411184cc8cef1dd41af4665a3b23fea20dc73f10b222347dc92b28133026420d909e86bf2ee41af8cee8caf10041ff8c8e8b6b1cfc3ba87810b6a46a22dcc73f0eea1e042dc8ca08c934be48934645900a401421e46438032105c402843d213e4d4c562462da01a1b72256c4ad005918ae03b817e8c1f36c4270460baa064eec13c802c8b83170479a45e986da1dd439f801914e5053e34b814e86db00641b645e5a2f618e487745d3858253f21b6d3db181e0db22e0c27915810db60068775066e0db22d2c4170bda14c429b85f518d649ec26d4571903a38ea1bbc417068d0d9625783651d421c2c1bb44bd80321e0450787752a9606dc006820b0e7e51ac9ef82d71be60cdc67743fb9cda5ee214fd2bb07f60d520dbc341036e4c62148c5c3052106de2d295cf0eea0a7c0db84bd0ae21d0c1a088d70b820d3c2e984cd24e1174e1a094010f02206c8d485d30e72090c3058655125e233a2e9ccc319de17e480c8439110e220c31f82bd0c7517061a7881b25760d541fd896306be249225ec7810ae21dd414f834f036e206c39f87490b821ce412184bd23520064ab3830d27be230c49a92b28b8300640db881b0e7e16e6ab38cef0bf20c3482445718eea0a7c39f80191659153e201852a86ab3194c02429f8b4a00640db829f10361cfc3ba83550e2e572c3c093df2b4e4d0458a935b0a9e5384a6796ef01ba223c13488430a664ddca9e870b2ad6125c74a84992565153e39f83f907fe0d648d44355836e206c3ba8781181e0d5214fc781036e0a7cae5881b0eea312467a82d92dc6303c58a429f8f020a7a2a5c609226d0d669c6854f2b990a7e6078775075e0d6414f873f16f20b642a5836b866e4f7a14fc759053e1a4c6f84359836e206c3ba835596f22c54659830d080653820dbc1b727b507361ac835503990d665b48359169506de39f8019036e0dac0068337262d0dae2b8836a8b4b1dd4b124571801a0cdc3ba800d25fa00641b6454b99de3ae458a436d8e7e1e04a3595c919de0db458a436b8eea5894c2d836a8a5b1a4ca18436b801a1a4c3ac8019075e37c4284851906d61e0448c45198e7e144eacf8c488a130064ae544cd848612f603b8262897301dc50d44b781ca3fa2259c3711ffd12c60118a88894b14e439044678a1e) (q (ReplayFast.packedGroup 6 0x108c1d682312416183c7548bf903951e361d686a30e2a600499145838e0a60420c9c1930b051df66f691688edf000c17e45b98a1616e4a0a4761933217a44d647538006273a18bc3171219073600181cd173a30341a88cc08e9716b4bd5474988be0b546dd8459005204c45fb47478d3e2cc23a1c0192b911cf600a97ea84ff545413f46b78d6e127a39cc6d109f11c8e3eb92970fb21ee406397e7031214e438ec59f0bad1c1e8ad84c71f151bce34b8fb48dbb56fc3a846bf9a2a1dec63e46bb8a7e151c81d457788da15da341ca951dc6120c2348ee082bb00440ae467d8aea5e1c3a542318462087401646278ef627da2bbc95f00c902962bb80a486c7020434d938306c61b722f7d0f50a82402a2e8c8b71de9074e09b89bf267a074c66a45b5958e074c3a38cd88ab30cdc00687390ab1017e02b805e81e74ddc29985370a2203ca2acd401066e003412185590ca25ddc27592792b9d1566a00928089df015c20e8442899b05140a48ede8983000c4b4444383f2006411a4385841a48220e3c20d05b209b49eb8b2b110e224440687ef038e0e121fecfc928710fde2aa855d03f90f5e2ac855303f90f5626591eb120d0d8626292de86bf13a4b9c92172cb10d763da92950a8e24c4a7843458886421218bd02115c50c3e4dd8a4486174eac9ae845a85eb004c60542d588b611640558f5e85a31f9408590c523c109c6174924881231a54048406f8e2e01bc645823f0a6608ae380830e835f2b6456b4003835e000ca5f8207a80250320d7c019040e000e00c800282af107416a8626829f4d4401682312145028ec0284451dad01b639d84c08007000c8408fcb0146055ca31877500d9028e84080031f96518c0ab8ce50ef601b68f18de6800706bc051807100060d3c511822b0b6a31c41df829f0252053c0db883504e21a6c03640a3835e01c41a7822b014601dc93888eb05a2286a051c071045606bc001830b0d361af41df82f507aa028c40d877506be1e048d4935b198610e47d0430b8006055c98c4245a4ce411420a853084574f6c00141af8616000a081c5ed0b4a0ddc2ee4003869e1c74001810304560d12081c0030e3a01c408186830d3621c489e406d9ff204a438a8ebd1fba01b401690c907ca189a001c71d069e040c34d80030d7a06bc46340038e3a040c34d8071062e518c38a836124e2231c37293b50dba0d74277824500523ad4281883d000652142e883d713060fdc83185ee87ef2cb4881900d031e0fdc26685ff0b861afa1ebc69b1c0a1064b6740038e0e000a1b0c71d02060c5ca31800f07aa572433b869b0d76003cab380a3167e0d8458e83d72bf257ec33589870de50d8659f8b1d0a0657e4afd83fd15cd000e4c1867d069e0d8408789e500050c5e38e834f0c2e4e5408186bd0d360c5cb1a86bb1142499c1ae8617184e1a6cb1a83171142499c4ef84ef087219f4596983713be15f44c1800f06c2028c0428f9e82070d3c0814721af924d0a38ec15728c658aa38dc9571ab51c1eada87068007021400192ab212a3da41334707989a1a8420c93068de710e404283fd00063ec47ca41af80521c5439c8aeb2b6a06bc1218601097620ec79946838d3658d438a87590c061a0c34d96352a464d2cb9a88151e8508ae11586f28123180c04846f384863d2c862958b27091b0681e867a8d7b1ce4b19824324c90a2e14591088d773bbc6dd86268d070b9434141d183a22aea341c6270c52015c3cf44278826109c86242f3aace4acc17995f88c5b1a4c3164657ac3e5312324c77b1b35153e38782e705d2496c2998649021507de16e92ce82af00640ab81f7040f081c85b44c185d25562254c2e70cad0fd608287a50a690dee082841f0a690dde34b80ab09523ed2194c43d09821912187c70b0e1e477a139c401171107de0fb82078e6a56220fbc27303ee00640ab8207048a573459693df061e0fdc4ec84cd0a0a616c33e95c90ef6083450980e505e648ac4c142f386f6153a148d14529f901d603a8ab084e707dc00c815705224f7c103827330b619f4122835d09de2cb41fb872b0bf2140cae4877b041a284c59e952f01ca214cb20978313061744057930e84e7055c00c8b2d03ee0a4427785f927be0d74103824504e613342e1985b0cfa57243bd820d14262cf4a9780e510b224a444684970c3e0fe42018f4f130509ce0ab8019165a07dc1ae829109de1cac2fc8207048a140cae4877b142654bc42c8853111a1e44179861f07f2100c139429183ee00640ab93df035e0fdc1218207048a0d74281834f165a1c9c14884cd0b860ca42e886f3022e57243bd8a13167a511ca97432980322cb42e187270bf6140c35f898329fa4b1416686a90cfa09b4ae495072a690a460d782430e721d6c93582910d820f1c05882e50de60b44b9d97cf29fa611c1fa8f3285231ce496286512f0a5f3c1fa4273a476260a103d5cd02ae00640fb8615069e1c5c148873b26c64aec18783f727be09cc1bb85d10eba0b94ae888b70c26081c70583a706510dde0ab8019165a07dc27786b50bf6142c35d42739e7e4d8c285873b0e2e090c120945727c23d2c1398d971de90c3e38395cc85231a0c17281f70032055c1ae95cd0e2e2cb439386bd09de17e49ef93410cfa1b7c1fb86b50e36133414889832b920ddc106830f13bd1c6e00c8b2d0d6a) (ReplayFast.packedGroup 6 0x14e40c690d521b63ba41e590d7006e08f21e5c55b15b90e2e1c590c6876f3ba4401806a831b43740c6805b07963ba41db815b15ba055483583391c1e3f521e5c05b0e061c3c053804b08ae159c1f290b3218a0f2a22bc0b920d602cc7b9804b0a72016c381870f1006436c053833901a6156c6eb90d702ce3f540d38039264243641f390b307950ede0c6853900b6200c86d8ee9076e41ac2f5845720120ce4069855b25da435c02a94a70fb621b42cb851d1cea067c00c811288af436c1db906b0bd6115c3df87b910a21f64465951288af0edc835853900b62554bf383152772411a1dbc53900b6200c05590731ee65f5c3cb87b5076e4024bf3904707260f1a1dbc05b06720f220c6c0ab014e434c0c6906b1cfe0eda172c13702aa5d347ea82e525d50636869818d1dd202ec1dbc2b121a1063622b8f730a72016c40190db006243742f5815b031a3eb43cb879d0f6a1f6c15b83b71e4a385c9fa9047033e40241cb930c88af436c05980b7016a3ba4868906b07a237f486e418d8bd6056c9568fac80b7016c031c4571ee5016e27f80a70156016c8358e7f21a206340318ee889ff029c055805b20d639fc86884ff0566438a27fd0db098e436405380ab00b641ac73f85b521a1016e0c68ee90062437402d880321b617ac7d6815b0f3a1e843ed88511e4a411c27f90d50ae2130c26386b68ae3200c27b90da89ff063477490dd0062200c7d687a110a21e6495890db0bd6016c2658e7706c243a43e241dd8f363f520c6d0dd00b6200c86d80b301723dcc83585eb031a435426581dd033e069c0d18fd5208e1e6c3c790d90b3e15c4a8441dd81663dcc86d818d21aa132c86e80b920d617ac05d90d1100639dc3d58851072a13fa0c6c18d21ae02ec868805b1006436c0558e591cb60f94244973908aa154c87086470db21b8c0f0418d81663dcc05c906b0176434486e805b21b6029c72c880721aa012c41a84c3098e43641f385a92f8e5f743a5859f208e068c0ee8f4503123f5406080c7031a40242ae8167025d07762f587c9093621443ea8953058a077241ad0db017241ac0598f7321ba016c40191d5109621249538e71256243a47ea86b3000a10ec29c88318a8640240b38c008d6702cc7b980b920d643a47ea80890d66067c0d1859f102f1e3c8234807817241ac0598f731006436c265803d23aa212c42492a710464ac4bcd8bb32dca0224804851d1faa067ca8846b9a08e1adebf090d88d6743a404489210f891ac629c97988c0b02dc132405ba1b6437c02d83d58bc24372031c80321b6438403386d9277d016e86f805b21ae115c7b9806320d602e41ea880721b10f5605c8ee900620f5486d8803293202f486890db0b6b048c251c2ad218d0e5636c90e080c70f5486d880300c63ba405d90d105620ab486990c7102e212c42492a71ce24ac425190d907c6131cbcc93c5093a151c823859f20120e5493f44a3a1b61a1409194e7211e07e491684a3050a0e542da808c8247130c265909b07ce4352031d0db100602ac031884b10fa13dc27e84c3098e132c86c90d52912167c09140638062200c95b806287ab436c40190e30566434405e80bb20d63ba41ea90d907c6131c27b884b109220c473886b687ab438c15990d101763ba405e906b1006436c1ea92d51096211c95b883123ea5f5c35c833d026e392c0a685390c090f5615990d1017a41ac05d8ee921b6200c05586b10d660f5486a8831109621f427b85c90986167ca44483190064a9c95b843f1d625f5c29c9009026e053430245af8a7e437222bc0b70166099202dd0db21be016c86c83ed08ae3dcc05980b71dd2434415982ad102e438c863884b21364adc269883088af16bc3d387ab256e214440b90d1017a02ec22b8ee88b5f437c02d90d907da029c2d78ee9017602e4868906b05660ab487190c721361a14261922729ce43a48478fd52fe607e456a45af906a434405e85ae906b200c40b884b0c834adc03345af80b6436486d88031cb2396c83584570f2e1e743d091f50fb6214427b84fd0986479c2cf85c70b9214e435997c921c6191c86e85af0bc616d60d1904688af41ac018880300c5016e40188111096212495b8e712562016c86880b7017a02ec7b9906b1dd200c4031cfad21b9016e40190db1cb2396c15882b3055a434c87190c700b63dcc26394e7211e07e422b90d500ae019c77480b900c616d48354457aa1239dc2cf85a1033e33fc82340638156029c1f28489005a115c90b86412d51016e863880321b6396405980b51dd241ac870806b1d9e018c09b8e4b211e3f5414d805a90630a5c86a48119006436c27b84c71ee602dc40890d0902f200c40890da902b150486e481390a220466e390e0900f3ba401890db2b52200e86d90dd0fa7120487047c59faa1e6c86c47bd834e48a4bbd47a5890e43823cdc19f03466084823478da9e6411a307c15b21b918166008fd48b6b43a47ea4527a0d63ba4725814d1bf23f5228dc1cb06cf09a41b344238a365c040164413a28a5f1206dd189228e483406d434b8b6a271a0e9c1d31a11053e862834a80570eb438a8da90056104c04d83ad0d4608940969351029e5d9c07695de8827104c30296728057108c0158029002e149a211c019044a108c013809b0e2a0eb43f88c5a8847026c35184dd2af6508c3c684a729a2))) (q (ReplayFast.packedGroup 6 0x44433580b50a1618dc8338560817702ec7ea815121b902ee3078ee9026e00ec72c8e5b008e032400c80792f9a042c05a80bb1b7a04bca3190e1038a206c1c3866b20ce18da05dce5b1cb204dc3078ee90076011c03c801901925f3405a90d7039e437ca8780bb2616436c87090dd0be6179c29f80d328a637e2069c1311b1a518c40d96451bb102ee06481370c1e3ba400c97cd2576300205ac489011b14c495d822b2d7101ce00c810e80c7131c27b405b857e438a01fc019022100ee053805b0e0600fc835803b1ee602cc7748073033e018c09b814d0a4e3f5416e804d05a1018e01d8f7301663ba405b90d100c6437c01f906b21b6179c401806b0f3a1e843ed885103be0b1496a407380763dcc05b90d100c6437c01f906b21b6179c401807310261f7a039c03b1ee601cc05b90d10166018c86f803f20d6436c2f3805b300e076c1e8813721a60ce4293403b80c6437c01f906b21b6179c40180bb09ee212442692b10fb602d4c038089007600c48478ee904ae4344161808c816b034c7ea803f20d602d40cf81a3102d02ee86d84cb01764352069d0db00c6437c01f906b0bce200c01c81a701d2435405d95bb011102ee05a90db0156130c263948921b1019e0aa90dc807f016c05d81fb015641cc7b980b91dd202f486890db1006019c3cc82b105660ab495890d321c6431c942839104f61a14142803f21b102ee05590731ee602e47748031017a434486d8803211e019c146879905660ab495890e3218e00fc045812321b102d6031805b0e1e167c2d9805b016a067c06b8195072e34ec15b90d2816b436c03190df07aa200c03190df016a3dcc05d906b01723ba405e90d101a6016c2e385390226402409a838e81a7190443e40bba1b6018c86f805b0bce02ec86980d32012044c2e388190fbe076c0a290dc8227018c40a90de81d3132cadd8e768177018c86f90db016a3dcc074980707a2434405d8ee90bc64372074c06321be436c2f388030faa1f7c8fa88510b924b5427b87710d9e131c87193b121b21a1415b40b5a1b6018c86f805b016e02d4868906b0bce01cc1c780d381a604d419c85391b7a171c09b88190fbe076a039d0db00c6437c05a906b0bce02cc72581db0fb24adc1db406380b6200c86d818d040a41ac07490d500e63ba41e592e7006e1e5c3cc879d09364ac43ed81d9208e018c73b978903b63dcc2ef80b7210e43442cf83d10312434c063860480c7044c03141d981d24354401807307963ba49738797103a09ac02d90db01ae065ca79838a822703a486a8803040a01cc1e58ee925ce1e5c40e826b20d6016c86d81a303ba411c86c80d7032e167ca84407384d603a4102906b00b602cc7b980730346069c8238fd501ae4c0c0cb8047271a044a039c0e921aa436c0598f7304d6016c0c68e770f46126c03981351a765c34804896d208d01ce86d80b31ee603a486a8e770f521f6c05d90d104d6016c0c6820520d61c3438188031cb2396c86982e507a201cc54d81d917fe49ac8048119151509ae0cf80e921aa436c1358ee907964a34031426b833e03a486a82051006436c05d80b321a23dcc2658e770f56214413590e304fe0e3e15890d281d303a486e42e5a1a241ac74090d281d30b9477480b31ee602ec868805b040a41ac074819f0346411c48f8397094503a61c782e51dd202cc7b9820520d6436c73a87df10a203a42da83e507ce435c86c84c723a903a686d838f040a41ac73a87d7256217ac1728ee901663dcc05d90d101d2022427f84c707ce4362302c135201116d60598f7300b61c0c38780a71cb2396c01d8039211e3f540668f38871f0814835818d00b61c343818e591cb604dc0a28bff20110b96102906b21b601841e590dd0bd60edc3ce87a10fb6214470b881121b207743028f7283bb069c0ee423d9d06436a102c18d00b61c343818e591cb602e4774838f05ca435405380ab1cfe43448398f7301723ba402d880321b608f426184c721b20f9c3a5904709fe39140d28fd5019a01540168205094513fe02d80a7050a0a34144908f218e07ec02b90b304f508f640197d70f324ac4018805b0e061c3c0538e591cb638d4a738089050a0a2411e908f033e431c82381fb00ae0ecc13d81a52166105416f8fc31fa90b9605380ab1cfe43448398f7301723ba402d87030e1e200c86d8e591cb6132c172904709fe4a3471a81a5050a0a347ea908f019a014c77a83b307ba1854a6444ff81720f2e774818d00b61c343818e591cb60e3e09b8bff15b90b9605590731ee6436c26580a71cfe434405c8ee900b6200c11e82e51c690e2e2cf84fe85cb43741728adc847b016c38687030e1e396414282890715063602d90db0a72063486a823d071e3ba4bba87970f3a1e8494a87b5103a1f6c428880b21ae156c86e90092fce411cba380d71faa0f2c8358571866a167c2d684ffaa1243621e5c5eb1c2e0d840cf94f321b10e3e11e818d21aa14e402d880321b602ec05980b9079643447b9906b21ae156c86e90090bd61ef41598fd521c6011c1c787a70f521ee443587db2fce165c0ed90470a3a067c981955a871f016c38190db1cb239dc974819f03460a141449047218e0e3c08a423d847a02e483583cb21ae156c22bd0dd028a40221e5c18d21aa02cc7b9803d21b6132c29c880b105639c495886b2847b) (q (ReplayFast.packedGroup 6 0x3ba4beb87a110a20634be4883d21b2438c2638738831b117c774800b2fae1e7443690dd0a3a112c2ed90df0bc21d142ce405ba1c2437486d800b03d207fc20e818d040a12240e5805b089609942f085db21bd099652c8a610cce206c25e855914bd016e87090dd001605e402d90df1802150480441cb8eaa072c0bc8720840b438486e90db0016435c0ee8a29148a13cc5258757149a016ca7a864a83bb150c6009008831b07a40ff841d0a5e015487081c508be437486d851d001600ec29c9403031a09ac86b84930032042c7a880c1201215a475b820504ca3b3486c863703ba4034be3426b80764c947b9853908be002c72c8e5b0912113477482052fae131c3ce90d910da57bc2cc881b0bd2274c7e486990ed10636a0181e903fe107487090dd21b6002c0c684932d36081413590d9098e3dcc5a7906b0bd6296452d865d14c109ae87081c50076479c6ed95ee831b03d4a01853903d207fc206841d00aa43840e2845f21ba436c28e800b0076122489090d7040a099486c826b016212d4273818c84d712fcbd58ff11bf215a2132c00b2f32131c4178f7310da2d3c2cb82138bd641aa102ca2d1462197451741ffa1ba436c00590d5271a122c8f390d9098a28ac2f090df09d24aec2ea41e9a3b24e440e541dd83ba198453341dd8cba27d20ecce1d21b1072e00585d71486437a0c6d0e10eae194c31b864b0cd5019e2388066827f11bc87040b5afce411a033d83b2fad016e5248a471499002e86d818d001602d483581bd1faa016c033406f89ce436202dc00b016a41ac0de8fd500b6402409f90dc80b7002c09b9497016a41ac7a687570bbe006422f81bd1faa06d482381c100b601ec86e806f0a724d8cba490e10916076441792a710da212c6e390d104ae072c072858b174607747c386370cd50776881896521be168486c41cb8bbe072c2ca41d9a1ae5e6421f90d9133e18da0e5d0e100f600ec72c881b0c96085c6de86c311ea2f3c43a809b06aa438a037c137026604bc014800b026e01ec05a906b292e06f472d806f00b63964245811383821da488d84d71809016e005807b016a41ac09b8e591cb6016ca4b8045003243741bc8fd5027e402490181b503823d3462f8133025e08ac01485ed251e13a42a587690bba13542db405b801602d483580671faa486456e8ee88017072c8048113001643547b980b520d6076486e8add027e3ba47ea921521c2117c244805b0792434a02dd0d70a8607140ee90df2206016a0eed0d70bc2016c4b290d9098e60c20ecc137007602d4835834303d2067c18a9009078e0e0486e8add027e3ba47ea92151b96122482390d70a862f420e5c113016a41ac0ec94791faa019c09b80b520d604bc0138e591cb604cc11597cf28f200ec12b90dd28c607a429981cb1b1e19c453588ee83b3044c05a906b026e43840e28e7f14ca551a0d1c4e72419019e0338ee8831b02d4835813702ab00ec0f44151903643820a6cee90062015429c8e5b07d20fac1f383e51e3e436486b8aa53086489209ac05500da1cec016814f003207a46e5930b27f64812091c5391cb2396c5dd83e521b24c8486b4113a1a202d483581370076044c1328d5104be048c80481e9016a41ac00590d521ba04fc7ea848921ae150c09b90e10db2071400c8f731cb2396c0cf82ad218e07e40ff95c7026a301426191f9026104d60df8e728247002c86a8265007604dc6a890d121c21b640e2825f016a41ac86e804b022600647b98e591cb6048c7ea8039026a18943118219302210749a480d1208e069409884c721b205340a88757270616444da4151883a10643ab93832d220fc4bad9028829b4e0c3f14135816a41ac01d813703d23dcc72d8e59026e02d4835800b21aa0064132803b1aa2097c87081c502463f5401c90d10db2044c0cf8131098604d4097802703fe2f3a09acf730016435408990d1007604dc13290e10db2354424490d71faa00e409884c304be14e499090d907ce4d8c4a6413192760222091c489009651e4064922502224c2ca9683f703fd044e09b803b08be3542069cee90117120c86e400b8016012623b90e080173dcc0058ee9099600f414b94990f422144a61400b9ee6002c0248047211e3f548708619099600f404588230816148c86e408b899602d483581370f4e212c73b84f7033e177cc07400b826e00ec03c8f73099600f4870808b04ae423c30c800b21c61b4439c884b1046221420586730b164372005c0b520d643840e28137007601e40458f7304ae423c06986190032132c01e8e591cb6440c08987e11046101c78e840b07ba002c1ef90d90a3a084410990d714d603949fc8fd525c24b4a089c4cb10961b5427c40d3816a41ac8708619099600f409b80d301d239dc2ef87a7189e1f8441181b3080e102c7ea800b01ca084a069c0b520d600641fc81370076067c0f585df202213dcaad884b1faa208c071840a8117438400c8f73099600f41fc813721a2097c36c80d3208e13e442492b11cee022c0cf82850512431c80884432ab64e0c18d8fd481a71b64265813709f2132c01e884b1092208c9588e770116067c0d2828505123f54863810f0886147430a840a816b02d422b40bb899638a205ad0e1026e02ecba6881b2f9e1cec068807d0c1e3ba401d8e591cb64374a0181511faa011c00c807928ae) (ReplayFast.packedGroup 6 0xec000900902ca07c2000c0e9033e436c86e85e1000a117c0058541022e3ba403587b5023e047483580011879045e86e8541022e03a40cf90db0bc216ec03090d5000a117c005848921ae15a40d48a4502de41aa074d0db21ba17842dd806121aa0154002805b001603a483591f32012150408f806b1dd212240b78569148901ae22f800b00d5047e2a0800b0f6a47d46a585c7208e167c19a406b8f2e01aa074c00500b603a403981cf0c5503a603090d500b60324076406796ba212a030d0dd21b6001422f805b0016018486f85e100ce41ac0749009007e3ba4bba8c590f42067c428818d25bd03a62f0800b0a82047c2e3859f01d2411c0638d4b1ba61efc0cf8851031a13da074c0cb032e067c0dc80e91ee5047e005887f103221343ef84f7042e076a033d0db00c2437c86e85e1001600ec03390090a82047c82381b3066a167c0f585c702de21f477492b72ee9047e03090df21ba436c03390090a8217841fc800508be016c0058d4b03ba1efc90790d710de20643ce859b0b8e5dd42cf85a11dd243640b79227148a4384b4f8f430fb9019e02d803b02ca00fc0f580671dd1018601d806120d6047c091c16f03e1047e02d800507f20184835811f2012436c0058ee92eea1e5c3da881d0ae2411cbf385390245047ea3c803f023d01861fc800500b60184804803f091a13a4920403f8192011c0b3803e80c300140308ee902ff01dc86e90db00b6002c00c810f2f9a067c0658e750e46411a030c11721b643742f581cf00b6002c030977502fe1e743ed81db033e01ca10bc19f03190816774800b16b9077682b880a8353179c1ae9292831b00ec26184cb03172ad47b940678016067c0de928d1ee50016033800521ba435423d90e080cf019c64041238bae167c0058ee92eea1e5c40e95092cae4362033d40321ba016c015400580b6001486e8d71005752e451a40058a7200ac86b800b007643740c68ee908e2019c261818b241e436c0d4906b000a20cc3d097d71ee606f40f74005898600ac86b805500b6002c01d979908764364002938100ca3dcc3cc81232562411c04497e7033e47cc80441a988e2475442592a7256e10ec0028fac80cf00ac86b847100b6002c01d96ab07ce436403397991ee620bc5a793250fb641ac0cf8e7521b5063602a803b00f2016c86e94b90b1a16020c5c00b294e436a015c05500b6396472d88c907ca10b4261818d208e00ac07680270182033406490090316180492896a90e6235c486e418b87ca002c9c484592e72394461190d90a72437cbf385a10f6e4a5c738818b09420e04141944c81db00644a1402b80560714870402b80b6015446483e5085a00ac350800b0076396472d81a901da5d7477481dd0c464384b54921709c613ac15290db06ea4a0c242944d1441077601d80ed2eba098a0d4c05b00aa23241f2802d17020f949c2418d80b60154464807d019644bc1f2842d0d4206340dc937f30c1063602a88c907ca10b435080191d79048e0d981ee80b70374005851d21b6437402d812321ae063480487d303ba3ba410283e5042e287408080fb02fe2dfc55581cf04a2165c433886d0f6a1e74bf397d7203a491c0d442518a72150422a84e921bd085e09190d7040a0f9429790db03ba3ba486e805b031a40243e9800b0076396472d85eb0bc241ac86f84e92e72115490b8539042e411cbf3920f0f3a5f5c80e8f73211e01ec0de83d727e607aa10bc05500fa06cc06590a5022908160ee8ee921b6437402d812321ae063480487d30a3a002c86a938d2eea1e5c3da81d90bd607fc835853904a1076600597750f4221443ce886d0b2e0d8429c81d883bb436c86e805b0fa648540ee90dd21b641ac2f590e10eae348440d836d001a3d0c68d41dda1b6437402d812321ae1f4c90a906b0bd6259c023803b00f203c429783e521c2077412b87571a42206c1b682171a35077687090db1cb2396c868825f0db23ce40f0921709d61b8a0c6d0dd21b61f4c86e90db00b6048c86b820521be17840058a1d01f6059c0ee8ee9031a3872102ce7b271a48720eed0d921be4d0c68b95b12f41063686e90db0906048c86b805b0a3a002c29c855b21be178450e859702ca219c435906b23ea1f6419e877b03bd048e02d90dd21b61474005803b1cb2396c23481dd0a72099410285eb20d6485490c81651c1e3ba47b988df03d60634018819f21aa048c09a426583ba142c86e90db08d210dc02d85670e663202128d7e7066a411a102c1dd0a72437486d846900b614740058a1d0b2e059c43694a71dd1077686e90db08d2016c01d8e591cb61afc29f854303ba437c80480ff01e203eca3c8eab20d617ac4b385d7271a143420482cf1a3a176c1288d2309ca13b487186b50d5e347c0f0866f06ca1bca0ffc5e121be13a42ea41e980165f5c3ce87a10fb621440f4853f0a86437c804947920d617ac79291d5208e131c3a590d883d3002cbeb879d10da1e5c3da80670b2e43642f585e120d6437ca3c874b016a40220c6c80b007a132c347405b88be437486d851d001600ec87081c500b603ec0c691d9156a3dcc7e984451dae07a4436879d2fae3ba424492ba83d314e40058e591cb6165c2cc85e1036e0f5c86f418d80b63f4c02d818d26a5072e1b784da831b016c07d90e108be436c005803b082e103499284891ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x4c949fe8117023e5e340fa411f8d46063c118912f0c51045e01d84d307ce0204bee8ddb2d39044623490dc81db00ec8a340cf80023f540d280c50f2e126c0c440c78186151ca6d94f0816b3d1cb588e6480df012c216843121c2436c91c81e10da21b6487190d104ae43dca9186c4807f436c01d803f07ca01bc0258489086210b46dd8e1d2ca60c649ab835f0d424b14a1190e31f6a4384b1a87570c96437c21186d1129501be037803e811b130c263842d00a23dca037c3e500de594c87190db1dd200047ea80330bbe002c86e8073824624f2037d0db1dd200047ea80330bbe002c22f806521c21e844288067838a00ec27e86d12db6438a023d77525c60d8201fc5f500023f5486a90db21ba11d429185df007e011c0f1806721aa436c86e847500023f542918e1d21b213140e58cfc80cf4d4c023d0d521ba00047ea8523001600ec47090e10eae28fc3258f430c5a54cc51c403f9dd200de24a81d8806343740008fd50a46002c0f18133272a054451f4001a1b60004774806700de4352000c03f00ce033c298803100e601dc01b90d70076000403380cf0a6200c4039816f0be613a406580cd0052004c01080271cb2031cb9c84551ee630ccba48ab5244e072a01fc0010bea019c86a803121b600fc0378ee8807f011c0b78019021500de03390d521ba00c400085df0016118c01f851d0a62033c01b90090a865f6443392950f6a0d74bcc97e721be1e3486c4037800200fc0338531019e4e3495d851d21aa437423180310bbe002c01d94792b6241ac823812f02ce3ba401b80650f321e7441087db17663c94261818a807f436c86e806721aa118c01880010bbe063403784f71dd2212c01f92a72f364022033c06721b501ae09f90dc80cf019c86b90dd0062002c01d8469011a03b44258847256e02d486c81111ee65f5c774803f2012150c035411189a62ad2076c06721ae023407690dd08d200042ef811109ee130c24996aa8223019c04680310002358c03940ed806200647e140b5a1ba11a401880010bbe002c95392b72f3214e44188ee92fae047c7b9408da1ae437423480310002177c01d808d07ce119c86c93251ee6131c08b84f71dd2212c07692a70d61023628e90d721ba11a405a80ed1dd2023486e84690002177c08884f71ee6130c0f440ed8a3a435c86e84690002177c00588310b2e219c43590e1252a212c6e39799087e434486c89650c6d02d6297851d21ae437423480010bbe002c29c859710ce21ac94a884b2f32436406985cd0169034ea9685f2816b016cbd5406780aa437401880010bbe002c01d83e501a6019c774848900f2485407681670a3a402412890db0be61f4c2cb86bf10ce17343da878f0169019e86d80671ee6045c26390d9029b0204271811c826b438c091c6d121c1047601d80b0822f002c86e84832fae1e8442880010bbe13da033d0dd0016436c08b8ee90906019c08841178002122410140d387ca015486e80310002177c005803b004e008406080c92012034c7b99613156a436c0748251023a1efc42881111dd201e490a92890be610c418c9738822300c486d803b156a437400085df0906016a074c00b08be122408b8ee881a7032480480cb208e00841f290dd001600ec063845f09123ba4beb87970f6a352c8e890de818f032480480cb208e030486e80010bbe002c128811d0f72483c3ec879d1e4a41ac90a8ee90f4a5f5a046c205109501be01880010bbe002c0c6977525c64b7a018c00100623dcc0de85f480c311f486e405b898613da018c001006217d201ec7db03b500c602d8ee9006200f486a8055033e000400581e3036606fc82380612012032470794792e92436c0a6806f24fa130c26390d9010212fc8f397dd0b7254b408890511ea501be06990da80c33ba42ef90db21c200c4005848524fa5f5c26184c70f2e1e8486c849b10a25f942cf902321c61b4427e405b807a43540cf8001001600ec72c8e5b21ba436c02d906b03c606cc90a904708be122487090d7038a01848048543018e484c76693210c6e01bc8344061a42a00fc7079479081a04d202dd32f000100f686e83f9033e396472d803d2012016c774803f02ce023202dc00b251a436a01ec03d033e00042ef800b00b614e42a1854121ae437c03081b320d6076c3eb92b10112130c264947721b1018682380c709d200f40cf806101121e8c24d818900c7167c2ee40618996436a02dc19f00b61ea473b90da80b7067c00085df0016483c3ed97e703b6411c0d9906a800b167c3c74001a1ba05fc00290db000217ac835803b0246124a000c00121be018486a805b0016396472d806302ca03a4804416580aa03248f981651c1e51e408888e50e760b740fb85550ba103a600090df21ba03a429c85431c36435a074c17f01d2435a0bfc00121be00ec27490e1038a02c2074d0dd21b6001422f800b242601ac3cb80e900ca3ba2074c0630076048a031c00121be001402d906b00c600fc0bf900880d74a543da843b00120472031d0db20d6000486f806121aa001422f800b1dd201ac08f8f732fae03a43d088510f36018c86c411f801600ec55a811789863a4a035c06b20d503a600580312fae1e643ce92b10fb602249e38f2509861ae2035c19f1dd208f486e4001a1ba436c02d80e9033e0004804803f1dd201ac741906a80d7) (q (ReplayFast.packedGroup 6 0xf8c06390d521ba14fc21d882f254e1f6c425805b1ce9031e01890d907c6011486d85e7098a13dc42580b5816a4a9c21d40c1833e4c9205ac5af008902960198fad2572385a02dc19f00b64c92045c4c521b5021e0629046808b437486f803121b200047ea800b0076436c04485eb1ee601ec83390e3008a3ba4019804709063eb449e90d50f421b4c028885121a2016c9f882b9218d011686e90db0076437c0448f7300f6419c87181cf008a021c86b803121b20f8c04590e0813f1314b72408b8da24ebc953884b12a5021e01d807b23a1011686e800108be11d4234949721aa435c73d817a807f39c438e95088073071401d86d120ce438a01bd31329b239ba018c00100723dcc01b8045011600c486a84d309120542018c03f033e021c823812321be00047ea80c521ba002c1fc85231cca14dc3d687b30f6a126c4378f490312402486d84750bc2306c2cb906b0a72170c0188d72807f022c01c8f73006e011409190df010e411c86e80011faa002c01d809f09a614dc86d90d508ea178429180b50b2e167429c85410e7e00fc80480a523ee068483540b580023f54062800b10d2219c3d787b51cca3d240d09009240641aa045c0391ee600dc022812321be43740008fd50076435c29f808b013e130c26990db21aa202cc1996e48117048c86f90dd21ae14fc0008fd5010e411c06280391ee6002c0cf80b521aa045c26990db0bc221ec2cf90e1204618dc3298a492a8a365201bc12321be125c01b4087810200ec0b290db00723dcc86e84970016178404580c1036a41ac0ed87df10a2200c96a808701020472060c08b00723dcc24b90db006e43742f085bb00023f5498984d321aa14dc29185ed1565022e01c8f73092e436c01b804521ba178404080011faa002c01d819f2626130c26990d50082148c23a84f710964a9c3dc882310d63d1c7a484050816167486b900907ba17a42718c7524c100e60008fd5011600e4835408b80023f540459047034a001a045c497011600dc86f85ad1dd2437406390d708e21394003819f2f2617640609008818f125c045803721be00ec77480810002031c82385ad000e067c71281972f26035c0be80da818f0fb40008fd5034a200c067408b8116138c0008fd5000e069407690468117437486b90db08d2022a05dd0dd00023f54005803b02d601e4009804b025e43549b489168117435c86e80011faa002c86d8007033e0694823808b20120304a8290df0bc202ea060c0011faa002c01d85df027e02ee2a1835d018e219c3ba859a81175e4c2f691f6811300047ea8039834e001a01bd0dd21b200047ea8ee90066002c86d84830bc2019449e8797252a021c01c90d50a463d1c01b90d6810f436427381348073437486d85e11dd2120c00580011faa00cc03287a110a213dc26194890b3e3ba486e90db090600047ea800b006601943cb87a110a247d42f0893d0072435c29f87770b8900e603390e0801360ec032400780123ba486d808b00123ba405d800700ae00047ea8089018a411c03e80c32012030486d8039001600ec93e84c721b242640fc90c703460ae48714009800e00047ea80890186402406290470182047c86d90e10016095c86886d90012078424090dc801301dcbe78dbd2806206c53a4007823e00ec8478007050a0a3416990d0800f4384131908f00023f5404480c5208e030c8048007001202ec08f90db0072002c04387a7254e1f84435820f0422037c098915921ba12040f0866702d6084c2ce413188be122403b90d72f9e14e421d4089817600047ea8039001604c41f3880301123ba493e97d709861e643d780eb0a3a05341318057092610b20a6c14d0261022686d80bb0262200c08f8001009602242448e1d271207840a884d126c62324a6a90e104ae1b64868415187ce53bc8f34089a1b602ec86e8131100600047ea80390016435c04484c302a203ac3d687b3093621bc0b790df0a7e17842cb416f87ce00047ea874b2fba411c2cf948682a3435c86e8131010200ec0a8853f02cb437c27280b082a3436c09880bb07ce0224261851d02a2438460281650da21b6487190d109ce12ec12b952282cb436c86e8803001613f4425886b0e8a166a0a8d0dd00760542044d0db21ba04c440180011faa00e401d80890f56214427b81518bc204fe3e390de8263437486d80011faa00e400590d9098e02243d387b101d61f4c05d800b00023f5401c90db21ba436426381311dd2012c28e80890f56214404184f70ada4c8486b83e5091210c421686a109b904c6241927c8177436c86a804921b6435400580011faa437473b87a70f62148c73280090175047e86d80011faa00e400590dd023e435423a85231cee02ec3d380090775047e86e86cf21b600047ea8039023e436426387d30261047e08f83e521ba1b3c86d80011faa00e400588030246437c2f08131127a130c77491e700961224a77412380761f1a067c0011faa00e400597d724fa130c8f3874b0b3e033c823411fa1ba1b3c86d80011faa00e4041800b21ae11a409884c3098e43641f3811f20d6048c3a585a92fba411c299859f027e3ba40678576827f0f9c1b18c048247436c86b90dd08d21b3c00590df0bc224f427e8ee9108e0d7480485ed1e99047e00585eb12a600f601e884c822f00049b1803b00a2134c1f384330102) (ReplayFast.packedGroup 6 0x579c26c403580062d4a019c04d019606e4085403193ba1dec4f3402b875a026c28d8ea88017566465340099f9208a2003c99920f1000601e906b0072130c01a90d5000e00ac86d803121b2131c7b98c131cb60f94028800b00123ba422f80011faa00cc03287990f5e067c77b9047018a03ac28e911b086500e600580091dd200ac22f80011faa00cc86d80650f42214487090dd09ee13e42f0803921bd00d6015845f00023f540048ee90066002c01a879900d100d60008fd521ba148c00580091dd200c486c83e1005600cc22f90e1006a423c01e906b007620843d78405098613247b9960f033e06d40438e6480570024774802b21aa018401590d500624364045803f0016000401593691faa435486e8523143200240be81270062436402090df07c23ba4019803d20d6101440f8827103a1e8424e93c52fae167c82394f71ee5010601f802b21aa0024774800700023f54005855b0aa605f486e85350a4611f450c403fa1b600c486c802b21aa0024774800b08f25dd402387970f32177c40e803f2a12418486f402b80023f540048ee90066001c00583e5005614e422a965321b613a487190df21ba1784039402ba1b643840008fd500123ba401980070016121403287a110a200ac8048e7b00ce0f5486f402b8016002477490e1090a00047ea803300ca1e5c3da97468013001c01e906b00624364000803b21b64374004804b07ca122403c816b2012094487084810d7e00ac9b1808c80574374003800909120f9401e906b0076012c03c816b2012094400086bf00564d8c037402b800e002424490dd07ca00f4835803b009601e40b5900904a21afc01880010082437cb9c855300564ddc21688c90b6e1a8418c947f09b9010600380090912437401e906b0076012c03c816b2012436c0008fd50bc23d243df885109ed00aeb6180068013437486d8007006243640008fd50016435402083e108ea131429184051072207c412859f103a21b43e5867521c2192c2ce85990bbe14e40ff40078056435c01890d900023f54005805b2f3220cc3d080072e4e3ba2003c03121b200ac86b805b2f324a9c425882f10da20ac4108e71001200f483580450bbe00047ea819f000e3dcc0da81c100f6436c02483e3001600ec95490dd013e165c2cd90d50a3a43846e3864b1036434433a86c318a2095c24f83270052533202dc03d20d6012486b845f01762a92022c03121b200ac86b979910661e8401e906b009200047ea800b2e4e3d3477440098056012486b803d20d600c486c80011faa002c02291f71dd22a940198008808b00f483580490076177c90090db1dd22a9402d402b807a41ac0158045007607ba022d0d721ba00ac01e906b0092177c86d846900b63ba40b5804480b700f4835803121b200047ea800b0066011c03290d50f42214427b84c3098e304c7b94045807a0554835402b80b63ba40cf8539007a41ac02490d721ba11c429f90df0056004c09781e321ae001c7b990db00a2011486a402ba1ae437429f90df00b63ba429c803d20d601240008e591cb601ac01581e3026608ac9ca8533189500ae86b90dd08e200ac02480d500023f54019819f007a41ac01890d921ae0f8c00580071ee601ec0da904721b60314022806521aa1e5c1f4878903e600b2015d0dd000214cc01583da80d714e402d90d700d6012401880892faa4eb42db90dd0a7e437c29c85d6811300f48358049007614e402d90d721ba01ac0f88ee908e200047ea8033033e00c486c83e30016049404480071ee601ec0da9047018a12341f480650f1600b2044c19f0112001c7b94089807a41ac86b90dd0a7e437c29c8031036a16dc2eb406b833e00f483580490002396472d81e3026604bc003848d045600a47b98533223622e426b843280b7067c29c803d20d60124000803b1cb2396c0b58133025e08ac009802900f214cc245800702263dca024d0d720122524804803121b2435c024806b2f3101260008fd5001620bc9079746808b00c486c800b2eea1e5c3d09315103a21443e5950912821aac2cf96bb21c500f6005803b008a436c04485e71ee6012486a803d09864c940cf81db0fb202d40448f730092435401d803d09864c9402880a1075a016c72d83e50d8e10ba01ec0891ee6012486a807b008a436c2f3800b0076029480480c1016a5b6c87182b30572434486380cf29d61b3c0cf803d09f502d686d90d7022200c486c83e3016903060448f7300924354028807b008a436c2f385bb006200047ea800b00761f6442581db03be13ec0cf81a1058a027482390d105320a7406895b1067e528c2d840a5808a436c2f3800b014a434406386cf019e438c06087b90fb2232a060c0011faa030c02490d500b6011400580c0819f02247b9803b0572431c14c82d2818f00047ea804521b6179c27d884b0f723d2486e40a580023f54061804921aa016c02290db0bce002c15990e3014a13ec42587b901835deca7885392532435a052c39521b501260448f73008a436c2f3803121b2002c26280471dd201241fc84f7109a1f6c0ed819f0705016e02290db0bce00c486c80011faa117c02d90d500820f8426284f71096208cbc790dc80b7016c86b845f01123dcc02290db0bce00047ea803b0912437477480a501d2030202dc45f01123dcc02290db0bce00c486c800b0076))) (q (ReplayFast.packedGroup 6 0x1c5c0258129257601544149363009a02d4051405580aa012c09a8e6d1fce3fe202ac04b300a04a4077873b0a16476435292bb0a6619942128411027e05cc00d8348809704d407780bd0e76142c38b805500960136011807b02b21fc4388404b8096013495d840d0a160dec9b180f5005a08fc285804b2576017ca29844909120bfa02fc04b257603bc39d850b00be0d342b3844909120b2c9db405f8096013495d850b06f610349b180f5005a156c02f83c7029e029412d8492814b142c025804d017a0e6c8ec9363257610341bd80f5005a1c5c39d97c710764fec3a393de80bf0e6c05293de80ab012c02692bb081a142c1bd936301ea015405b802c80ab012c226804d265a04d439d8fc9015a149442782431d2d01369b1850b0a62496c098404b80960e6c7e4828f27bd012e7e48055287201342858055116a04d41cd80bd1f921d74090804a80ab0134285853500aa1a7c0268135073603bc05e8fc91cda05043ae804b00be04820a0c73b0e2e0da4a344055809a04d41cd80ef017a1cec285871701520154025cfc90a161d7c7038535009602fa02ad46906d214d2026c04d07360492026c135017a3f240968055002a005c02682ab2ece5744309814108a60b2a02ac0551f9202fc09f92ba8283015439d94ba827f3f24096813501de1cec2858567282a0f942dd84e92e7210bc09f875b0336050c2ec413f8a161c5ca3482cf1dda004a02acfc9025a04d407780bd0e76000c285871702564aec02a80bf027e22dc217802d27f63aa4098c019026104fe3ad813f07ce5a1a090c121015104fe6ff92c1033904d67e486a30b060894096813502560a04317413581de160ca34948b1f7904c6009810a82431a7c16680bf024103be79f82e905ce0b743848fc90e2e50e4077802d26c64aec7fc854f0fca0a040b488f0824b1a7c9ef40ef8e123f2438b87690d3e518c1ce40c7810212b205fd497045a01e205ecfc90e2e537a036c02d2cee042a009c12b0e7602f40368019021e008430b87170e9e145c0098027026220a40148d9704e24f7c8a297c511e90176110805c817b01b405e812b0e765e8c6388013305a006408780210052145c013824709d20ba46cb805b07660ff47d540bd80da145c09582e90052004c01080270e76006408787172f46091c13a84e904820dcc6cb8647017a54fc9ef40bd8032043c13a812b0e765e8c01482410042004c013824709d2090c1b98261228a4f7a058c141099a0492036c027004200a476b806d24660bd405886a129aa31c2058c2e9002600840138003026a0dc4b3a824d1bfd01b6174967500da04ac39d97a30912000c05887152696188cb7380c71bfd02c60958021004e01b4124873b2f4652fc2448517308215940148ed701de5ee44a684b30d4a41cc05880bf146e1e0a036c371025601b40148013004e008439d97a3048e13a41008181016202f413341358e2a109c311879e803b00741ba40b7889a02da098c4492f4619fc2b3412facfe12946d6412789d222aa092ced302b6400208fc3570b4d047608f811c824731bc3bb8c6c807f26dc01f8a8d01ca2a0208fc7e5021e5ce42858c54823b03a40874117914e36ec54c411380ca4f7a088cda50ef632ea07cc0f928dd040e0f385f481f300642bd800d00060c94ae780f90c961cfc3ba91a902061e0495993df2b920d646508065077e17b41fc9319036e16eca2f820b110e06ac92780dd11e64ddcab5410394a603b207cc7750f0228542bf8cc281db190c02240eb8ea22a1a074c50b1cd1037e06f89b3139607544e840df8466215c53d40db8dca1d5c711825b02f217b206bc01906fd03564fe877b13f10346c2d89d70ef6272a067c77b1259031e3ad928b2ef103164808a268187000c547404f809e4cca060c00314b902ee0018a72816f18348fd40b586e20a7a052c0270961028634c8186813f517407c4043877e010a04ec69d07990256047809528c632240329463190102564ca8bfb011e01945fa408f949e34aa046c20d0bf609b496587f90fe6227c406867b057e39e2045c2d9041a4b2c3fc87f3113e203448e876d2ea901168ec80448113153454140878d36055a027c04f0bf901ce501877b148101be95995f9093255aa034d7530c5101962fa806f00d2019434d85ed146e1b9403f807b01020714a17801904aa0924039800d126625844bb892306a21c1c8af40738006444c15a800080df1a6c032912930ca1b5a035c5ff0d8218ea034c5ed2d2e019434d9129116228da032c0652705019e033848708e245ea033d41f1e2101961b19855269a4d5a030d13f055e43e202dc7151d3d013e030804f0d3a12bc1828e1112de1a340c9808f2019013e02d869d00c21d6c032804f0b5a019c3b484a70102104a033c7650df6487a032c7192959018602d84a700fe0a4202dc69d09ba016c34e8061290a3ed434e80610eb61da405b97c480c31a7426e86f9192a016c34e92f51f69016e34e83a500b60b3403082ab0546025402c86e080c3018434e83a50eb650d42ab805b00ca0a6c26e4065859a0e94292869d054e025483386e080c3129c0408e5f29f9016e7ae805b0eb60e9434e961d0b61016e1b28557009d014609b803c80935f04b5c8534808f1de45f94045a722040a020c133206100fe07180e1169100f654e803b8032130201cc4e1013a) (q (ReplayFast.packedGroup 6 0x1cfc9ef95cd2802032c38b934101c603a625c874d0dbe03e2071cb150e2e0194673875d1036000c39d850b26c63cfc95d80dd07660fe4a708b792636041c0db40cb9036000c3ba87810e7e4f7cae6806519ce32cc065874d089e11842c381290f2a46a405283bf0a0a03349f180d58bf2006439f95cd27be0efc3c08cb300ca339ca00830d0cb232849088290819b01944148c2b2d3e0fa44a681b681971e04001877519661cfc38f8741097233bc063c0192b92031c5118a14818f039437440bf8eea146205ed0a119f102de5bd83ff04e502d63bb8094816702543bc883681630834a16945481470b5cb0540a1841a12da00ec01d1e6902560548dc30146346405083cf1b6e00645d28cd1012a029460a8e231b7249348eb870101ba14c4a1283f90ff2223448183851b82616c59740a1814235a2052c0a928c6370a051c0a3014a02a639f956a814755ac52b874f1b2602a46688019174a35a4072850300a2028ca318c1505ae1cbc08c8adf29621fec3e0886110b6058a054c74f1c46518c6c98db90872295c0518c1502320152051c0a314ae164c2be8dc30e9e364a051c0a3014b52e46e140a3814636dc4c585870af635a46c983411e7e086412240a388be18540518a5723de164c2c7857d1ad2370c6d98d931c461ccc9b192bb02d20e6c07485ed08225ce2051d4b92ad50286ab58019174a1d3ca3194b91b26218c60a409580060d4460a406785120a3484b40619fb60c3202bc70b1d2900ae06e802a80a7044c183873d00ae014c087904524da188c12c80610dfa1d6c0338e032d8a19f2030c307021e188c39e811300a6042c065871724da015c3f296a901421e0c20e862304b2095412585750c2a411438b80d703da0c5435e8b4d29ae01841b1881b0b6e025433685d72a9d028620e873718e2035a033c24b0141018605890ff00c2031403384711dfa55c2050c7590dfa1c1470384410c9619446f68e08809f44cc027409781c600c2036c69709b2138404b80c680bf206c001874d0dd61b9ca16405780223f1a02ad49f0e9240ba017c69d0dc1007e018875101a900260759562800f1c5c7e4804b000e4aec9b18f3f00121a8c2e5841500ca007c3ac8603005e3a6c06680f124a2158c189402fb0aa1a8c11888c10059007e0048fc90052172c95d804b0a52593c88a86c680134aec0038fc90e2e007c1f9802f0bda23d44048008805f001c00f83f30d4a4d8c95d804b0a16015c778802f163e489c069402f80ae020400f8467000e0fcc79f9363257600a47e4850b0e2e1d6401787370c12308402f96a91b463b64177402fa576007c02b804b1de20204233800707e61a9479f936300523f249c480a90f1e416c01791b9114e01b4051940b00aa095c05040a38076035c3b0914e80db1bfc82f80190239015e014801f1f924454a1c401fa6c6012c95d963727be00260148fc90e2e0d4ca2d4007a6c63f2438b94df003e015c7e4804b24ba002428583f500da1d3c014803b01ae003448283c51332452c77f814702b6383c003401f8a1614c407a8fc900120fd492e80291f92007c02683e51bae1c0cb50405780ae3b72036d21500f202cc0e44057a4ba00a4285875b0dfa1d6460b883a80134d8c0dc81b3001237ac02b4009a6c6041c0dc80f5020a01f492e804b0052142c38b80bd0146002439b9143007601b48a88dff11da0294177985f03f64fec15492a30d463bca036c02924ba4d8c051803b00fa041407a8009228602f4006806d016a1d744cc8e86816b01f49b1810501ea450c39b8107037200a4285871711da029417781fb1fed029603e81050e6e49746b090b280db4b0c1e2839311d9002695d80a300da4d8c0d9810524ba00a4ba6804b00120294054814b018a4544453938907ca0cc421740a5a6c6028c03681b301ea041492e80292e9a01f40258fc90d46105411880bf0682268a004d363014602f403681b924ba00a4ba6807d009602947de8009043a08ea052c6c5015200ec006877c8147497401480d680db4d8c07a869f24ee607a02fc1fd0c22028202bcfc92872012c363816880ab4b44155404b8e9e012c7e4945b27bd001e1e280068043008c010806c809b00b485990ba80974764014875d0eb21d6c95d964f284100a605e802923b24aec206804b0eb612fc41d404b805202f4077813500964aec20680570e76142c38b81fd02be20a40958ee724160134996826f0d92213a026c04b009a4aec02b813126c500a602f8029009604d41cd80ef017a1cec001850b0e2e4aec0af875f00aa095437280a880bf012c09a850b226a1c5c39d80ef00be07f405e802902be51a40ac912680bf1d7400181531bfd015674782591c0d00a638b802907363f2409287688053000c025804d0a1644d402a80bd00be009401480a31bfe092c025804d00aa02f47a5805e81470934890405f8a161c1439d92bb00be5cfc97b94ba80bf1d6c382873b000602ac9f38dff0caa0cb4199856a80ab142c22884530a62013402a81c502ba381a02ac50b009644d409a842f017a1d6c91380550bb2142c02591350e7614cc10a824680ab1d7c0a1404d826a03bcc0297fd09d201347fd845100aa1d7c3ad85d91c26050c7794055b00a142c38b811b2ce90136c028129009604d407780bd0e76142c38b8829088a103c07e404b826a03bc05e873b0a16) (ReplayFast.packedGroup 6 0x13c20c3c0131bd90606009899882ff004c4bb417d802626c20bdc013188d05be0098cf682d3004c64f416580262d7a0b1c01316a9057e0098b1282bb004c5a1415b802624420acc01319f5055e0098df682ab004c6d64153802637620a8c0131861053e0098bd8829b004c5e2414780262a9a0a1c01315b505060098ae8815f004c05795dd2c5504fe32f80288027573c9ed8065002504f62868054826b021c9ef4013a6324f6cc2d8012824b16c402a4121aa1e015208ec7590d2600cc1a385f50bda06fc9bb853326c640a438583110d11004e0098509041a4af2009c0190bd2004c45e87f51112206c001873f0c3a1bbc17b95c882230c540bb8c52821300645d8410786b64dc2082c04527bd03e62b7802881e71dec05d40ef800603ba076c3bf0075038e1d5810716660f0429980f3174e443c10d40c5841a0bf205ac687018902ce0598051140a52e405a40b3998602d40598cbf28c62f8c00c8b6901c61a740768cb90ef232dc06d957700522c1410685a70ff22234b6a812c81c7324407180b3197e03e4c2d8b0481f302d471180ed197202d408885f928c62f8c2d387f90fe62234a7683850a020fe420180f880e301543ad807081f314c402f40ed816a55fc0598cbe80574b2c3a8820b0055038e00c8b68816b611466040b38eee330a006c00d2a5100de006803681530034c004099801a4c7a04ac00d29b1023e0068958810f003447a4077801a368a038c00d045d01b60069484809300346834045801a4d0201cc00d1e0500ce0068768803f007ca958804804b1cbc72b4021978a0b6463b401fab9a03b4019939100aa01c420b91d92bb201240108a53087a14c48258697155e037426c85010076035c0de84970be60f142dd80250ec241e480b914b028a38cc00f4025882e294c34b84df0c2d008620b85370f064e448ec85d70042008c20b95d9006601c404380f9078a00ec01c4021882e008426f84728043041408384172bb21d9c2398025004100e606b8761229900ce00680391c8e00e41d384172bb2294c21e904b155e03d4036803301c500e69c884172b9a10f4022853108ce1a941d2909f036214441d4810909be47f408e81b1007101c60068077012a10f403882e1038636a203bc07100320ca420b809509be10f4944808f0952584c1704071882e025426f807100ee0dc4aec843d01fe03c4944853108ce023c27090c5047e1c2cb0997d104460972038c0190152026403840a9a33a518c5298782812b1a9434b85a500e1023e20b93c280ab0254092956b00aa55fcb844055824a331c05a8ccd2ad652e40068121024a2f9400c8b6b05ae025405980290152281c0288f8d196a01542be805f2962200498f808f18750156090812517ca281c65a8119016600a42be956b1c46015421c8cc88243518cab540b3aad61d3cab580b302420252059c125015202cc09a83bf140d04d6ab587570032014409b956b016604945b58cb51c4604f404a837317ca04cc16b8119027e17b409a8178827f0494664956b01523334357865b1d3240fc5838ac30d8904f60928cc6826b0c44a9f41318cc600a2096ce23022104a61fc83ff068e00a2054c125025202a4a5c8cce825304a40928a06825710040144099808a02643224121aafe0482094c0b32ad604dc3a7832e824b1dec04a41218eee1dec666411d8c22009c13c80e30676065a08dc611004e005409e860b075d0036ad0800d308d03f6a59983881d71dec02f40c5891e00a2006c7650ec603f403f81c5001a04b4124811a801b047407e81c501d61c6407e801100461c5411a800d0189047607e807f038a093c08dce67056a39f2085ca690ef6282a07ed82b2232568207cd5cf0cd903be57a8b1281d7000c746400d8dee235400682cd0e2a1c4c38c81c5058e5fb472940c58eca1d8c09688fc811f1c9c1de9254805300a471191b88053023c01480ea811f46e47118d31005346e4014957f060500a600c808f121203bc3bb877b03c203e42fc91b928c652e43a78bdd018a00f435f83d309ea1fe43f98029111a1fdc30f8ae118fd03e6077877703c21dec484808f041a616c57f40ef9212023c646839901de616c28740ef811e17e48dc946329721d3c5fd80c50d7e515427a87f90fe6343444687f70c3e2b8404a40eb8ef63212074c07f01024962071c2eb10ed035629f8914819b1e1c6cd40cb862e044405fc0bf168d031e05685da817f320c2f240a5874e170202fcd890053565cc2d8065014a32c40148051200500a60328ca9160600645b3820d014a32c402f8cab0bf2253ca318be10e9e52e416b85a70e5a328c50187f90fe61fdc08c888d0ffe329419083852daa244c1fc8c7b23d249343b387032de600a2052c0191952017c655865d0e7e2c0c5b387531c2a2b2c45e801280bf388cab44029a7863eba009c7750f021dfc66e93db1036000c0098781280203a2009d3db00ca1e0440d877519ce004c0148cb3089e161c0948795235202541df80cd0a0a0354677402980ca339c40d800300524d8c95d8b1501ba0fe4a70801916f1004e9ed80651036000c3ba878119ce500406580bf0e9a1c7c67780c71a66142c014855926c63cfc95d80a5162a569c0cc801300be06148a18b791c823c7a063c7811036000c3ba874d0e3e33bc39f80c71965017e106805e81971e0440d80030eea)))) (q (q (ReplayFast.packedGroup 6 0x77403e40018b964aec02780f50e9e02440268191082a1894036800101fa014402d80d722bd016e0e2938480031d3c07e8051033206440c680d7078a060400081dd2295013e3a7809101fa014402681990a1638ac95d841500a6189406980c9009e07740148e8b22a6016c611819a81930714064821f0769034e07e805100a600040c6915e81234aec20a874f01e201341039384809b26140268199061101f601d80d703da017483d404fa03645740a481451e02485483d404d8322013492e8df8809b05b43ae80c90322142c6fc80ff2576105402698550c0600b4859827900b6424c048404d832237e407f85cb01921d3c959804d0c0e44bc03e815a809b06440b68df92576105407f81670202172c3ae80c903321d3c285804d00fa42cc06c805b0aba157c77c804f0976139c0c380d3031a46c479581e3238d01363a792b3032205b46fc92bb082a03fc0b385cb01920664285815b0046596c026855d0abe513c09081b702fe06740d39093035d0676849819c834f12640428fa31d66078c7ce417f8e9e17b44c7415ba57610543a7850b27e6426403f817f281e06d424c81a702b61a8c7e487e6834f071403d80851f4905b64c2819102da032495d842916c506661e1874f01dd0646a3181910227044cae64191873603ba082cb2b2565030e0a38351018502be0cf84971e824aca049c0932b99027e072803c8127027c1d3806d015e04d4049409f803201b40578d87029a03b49ef81ff041a108408283a7010e4acc04f9553033206ac07281a4813f021c959812903562cac06e81eb0de214dc11c91ba812704141d380930322080404f870f05be01540da969d002e5a4432794052b8d027e0c883a7220a590c00a96910c9e072483481a70bd9024e0c580931b0e001c0c74093a56612646c38105012607fc29c8de310e6222c3bd82032b92068404f93d702522cf2101cd87041a54649eb81292acd080609e8121036a14c40d3965c815f041434b80ae83ff04140cb41fd8a0614aa0fdc0651b0d07e6106942d018907de0958d8681f303e40958f8283eb0534073814283e70534070814281ef17ec0cb81a1031603dcafd41f1830606d20f7c77b016507ae06e816b827a14ca0a5c01916e100f6062942b0709006e0cf813f1b0d000601e915f00023c140e19162800300f48af875701fa111c05c800122c617cc0a581e90ab64552000c03d22be00048aa81e922c500066dd82c912b602ac27583e522be458c2f981c31e0a111c00d816b0002410c1c683c90576453a014c46b005107a6234802883cf11b401441e388e200a20f0c4790051077e242802883bb120401441db88ee00a20ecc4650051075623f80288397162401441c3890600a20e0c57d005106f621c8028837319a401441b78b3e12fa02ac5b300a906d62db80548367129c02a41b1895e01520d4c4ab00a9069e2e780548323064402a41a38eb60152071d37301c503a6074860a80cf0cdc959404b8096019c7bc82871f01019e033828a8283307c3bd8be881ab03540d181412065068e31986ba81ab03548198541236d05062f785410c6a46d2009c013028106261ff8028822f122c195802881df001c6c3409d822e00a2047c7870165020e7ba94e480df0b6416b814e8097425c7b582892139010eab186f52af1003610681ab018a0fe43fc8e190fd6020c2e98294800f4f7c00695cd009600a430a818901de4acc9eb888f1086068c02a8043031601bc04795672576001c9b18c650bea065c90a953d0d0657ec99683fa811f062400693d7110e493cae693dd2541010e07792b3034601540c4800d27ae221c92795cd009600a430a869d0bda17d404e85bb034e559c95089af092e16247a78bb501fa14541f29803008644547e4808e834f001c93d936283472764ae640ef831257344ec80ee8313012c01483f908020c02077c00d2b9a012c01480ef2ace068c31092390311068eae6936301ba1d643498df1000e4aec02a800d110e224492787ef0ffa068c2f685f50b763ab426e84970b461bc417d87428347573400381970eb21a4c6f88f3f2576012c30a818b20523bcc7d58fe7119a34041d1806d04d25724b0c95fa81df015400695cd003257240d880ee8327567c0bd4189adaa24ac0cf40efac06566c054c61f10ba1bbcb0b400dab9a012c014861501de1d649ef86930342065c7e48007001a02a404795672bf601540c487430342065c073959b059a14b442c819f111a23a2077d3df2566082c02580290342065c34f8fc90152015416682a3055609a404180ef29fa062a025d5cd00324f7c4ec8055034657240d98c2b0326012c95d81a9032e0fe40cf838511221ff417e82fb01761bc43bd81a68327559c2828192836703749b195670363039407380fd077e57ea0d4d36301ba4aec1fc85f50a1609dc22687372566310c00181aa834f17e41c28887112253b43fe876f1f6d06961df80fc8327559c0c584032c06064c30f83370bf2067a0d1d3df30b6065c0d0c20d0e85041e26184970932015496e810681df17ec24c941707fe10d2015c7f5101e00aa009c01301dd0086009802080df004c037412f802604ba02ec01300b9067e009866a833b004c38d410d802604320cdc01305d90666009841a832f004c59f419380260bca0c7c0130ced063600984908317004cafc41898026) (q (ReplayFast.packedGroup 6 0x67c04892b28057361c016820d000e246c049800d2bf6062c0428189005609a4b0c96ef0fd2006c49796d2805b246c0cb4003923657340018093001a05a46c380ed00325534016818900a500b6001809302f600340768d8702be0064aa6820d05b205a49ef8011801a361c003811d02520412001c0191b0e00340b495cd02be051c04280072a9a08349ef8129000609a4b0c87e90fda222c421838527ae02bc2674003801a361c0b495cd02be55340038147010a4f7c09480110276083400980010056000c7db802d2566568c938837d1ed60fec7ca402d801a361c00380f703d6028a015c0071b0e4f7c094820d001a00ac95980f703d606aa015c00702520834ad1819f0bf200f455f80dd092e015c2994011841a03f401d80e11a8200f40d5805c801b57349ef95770032001c00f80130002119c0cb800d004601fc008807b014e02b4a17823505a61154025400d9b0e065c003802d08ce00ac00f800125120054013800d0176572401a83770c221154017804f007203a201ac003000e4acc01a85310a661dec1fc80dd01463eda01ac777006a1a742f6810318d63ed2006d5c9032e001c016802b1b0e014495993df0d3a00342f681031f6a0374635853280a3001c01692890056014408d813480a300b401cc05527bd00b60cb802d256600ec07e802b1b0e01440a3954d01c200e2028c77b005a4acc01d80fd0056361c0a6815d03e600e600693de805b065cae4836b1b0e00ec07e802b000e007c0cf801b0bf207e407095fa80571d0cae6802b000e007c076802d0072014402692cb0ff222340328067066e1e140ab406782ba01b46c340518ef600aa01cc0932b3e00aa016c007003e024c02880fd000200ac3bd815503821a9404d8efb00264f7c75180948057024c003801f00260004059815902f65734076802d00a200ac07e886103823d94038402dab9a03b4049817b05b2056400380010166398c00f80131b0e057c1df820d01fa0bdc0e087f90fe622343ff880d10be52f47b28fb7034604f49a3805307f214d407a80650072193401692b3035207c41c4406580ce361a029c17b05b2057c10682f70ff222341c28065033d004e48d801280a303ec5e388808027004c04981930026001c029801f00a24f7c08e95cc80a31d0c6c3819700a201b604692b280a71d0c16c8d87032e083402893df00a64acc59581d92895014e003800100a6043400980931a8d014e3bd805280cf067c00d939e80a7065c02987431b0e083402882d90026024c0038001016606f40cf806503b2512c1b592b280cb0b643538b2b03724acc6a3816e80a7001c00f874300a2004c6c393df2b9a022c08e92b280a3004c07695cc8027361c00380650006006405d891b002657241068051027a4f7c3bd85331f6e14c406e82d707f20becb0587f9256622341c28337033d01469ef95cd1856019400c891b0026030c9ef807d0181013e001816500a205ea017c007000200640e680bb00060e040c0802f00ce170c061806f073d00be0018381078a0604003800100320734ae6802f0b7604849868316805f001c09e803b0a6214cc078805307ce02040018181003202ec000812f00da23443b993df0d52013c0d99145005d013e13e804e80db001c09e803b0a6214cc078805307ce496c84c8019017600046c3888900da39b402793df066e49c2036c007027a14c41fc81b125661ddca2f92390069019648d93df032e57ec036818b1b0e001c03281292b99019603281cf0bea5732032c085015201b46c38007034201f409e8065092e06d40c181ad0f9a1f3c44587eb0c3e4f5c14985f7256609a474a40a980da02a2026c15d009a361a054c14302ba1084042800702b2361cae681a1025201f409e80a9256617ec9eb8abf2dda223c24b83d90fa2523c0da40a9ab9a02860be86de81230214048407d9b0e001cae681290342021407b92b30d2601f40cf80919e82568c24b8269266e54f203ecd87000e00042fc96ed0bda0b04348806280cb001cae681290ef654f441f806500325532026c20d009901b603e806d000e007c6c3800127be065c0c781a1037a067c19b92b30bf63ee44438893260901f60368007003e07649ef8007003e006c6c392c525360cdc3548497256619e42fd88a5032e222c0d0861e80db55dc9ef40678a0e05340b2933902c6170c0f24065827a5b4a02dc13d0249013e09e804e801f140c3938790800f4f7c007807d00325724ae695670ef6016c03280bb10a621746c3880d0ffa001cacf891b0126065c0fa80c4800f57340328d87000e063ca54970b0ea24b2c07e95fb01ba082c106819723560d9c440400f80fa006402f81592a9a003c0bd8007031e5734281872700ca361c02d88532f0601862fc85fb00ce067a02dd5cd000e063c02d923500da57ea007c05f1236003c059850302be0064aa6807d2b9a01946c38093041a0184b0180a90a5501f603e805f2b9a01946c38403185605a203ed5cd2ace01946c3985b003201f407e95c9032e001c050818e80fb0fe4032935303ed01b62b981a480bb067c7df92b280b7039c0fe4055844e17d2027c115009d014e0ca81b480a30d440a7404f836a5a7402a404d80320532007d3df000f001c0fd95cc80031d3c077936303321d3c0c8850b009a0244000800f00ca14c402980fd00a207b402e907f20fa) (ReplayFast.packedGroup 6 0x284021804d00a20c5c01396bd01c2111a021c04b000214c429b813d01461c74045831680270f1400085f52ae6010c025805d003e01b4020840d2d7e1c0437f85331d560c5c02997c909123dc41a2958509320044009918280bb012c00080511d860c5a021d573078a000438e96bd027a012c0b58531011a037400c8043030606d427283e7263a017401380e7088d017602586e501b60172034c3450af2036c074806e80131dec0044041a72e01b200ac5ed000e0172004c0090d5e18c435480352c0a09f45f7400980321dec00486af16ea1ad47e686932c5100263bd80090c7218d400a85f905ae0c54392863100f61dc418e8041116621842a88024808301dc2808001016601a4283809b008240c203dc77b001218e431a82d7062a1c9431880871002032c01680b301221404283853d00d201ea048c77b002a002431a8639010e1c9416b802d016621842fc982f0fe603ec06e928707f21dac2a485230a6e017a043c77b001218d400a872505ae17e445985010fea03ec06e80870a66017a043c7f505ae1c942fc88b301f6148428f86ec80131dec00a82d70012021c02f80f90049021e00a8009027e17e416b87250c62000405981bd0c7e225444d88b30f26140428380c90a7a01ee04d91b480d302cc283850300be05ac0298eab00d246d429e903080d3151429d903a80833aac0b54009808200542fc82d70d6a1c94354806901a620043fa88b30a02002403bc05f0a060092004c2f1062a14c42998779009a03742fa80091612024466b406980820c5435a86af0d522d4403492d900f6021c5874069876233c458891c90179010600a82d70e4a03bc10687f90fe622343ff939f0c6a1db406940158d6a1abc354877b002a338c13e8ce0804b00b405940158ef61abc35a800319e21aa434a863d04d2024c3f9880d2fee311400a87ff0c064d5c4ae82d72b7201a40088a11004a02cc0328076804b0c54318853902320094be486350c720102049c0f70416548a048c3c9239101be87582af2271018e01a93d4809b01fc206800100960354026845d251e17b4416404d881a030c06a852f01ba107c20e83f9018a035c06d80e9017200d400c8dcb014a01340df80f500c617b4be54063803e000402583c900c601bc0368033214e13b4272920b0e061b8c104826901221a640828093017e03fcafa814a812726ac049810321e5041609190f3017e024c081c49915e502460258091007a02fc0818c410ef631ba01ec9ab135a00f404a410381fe2f0a048c04b135202fc04840a582421f1c0da403d814a00f2021c0a50085027e052809e8203029408f4025814a009207fc0a50db90026052800881fb029411b40fb814a509207bc0a507a503ce052899081e30294a0e40ef814a169a076c0a52c45001ea9f800681d3094c00340e782e6001a070c175000d036e12d800681b3029417c40d784b2001a06ac171000d034e052831e8197029419040c9814a0c8a062c0c1003e103403e947481871bf403640c18002012c90a809c809b00040f6804d0bd902ee02a80bb0052077c76040bb9d8a079c7f740af815e02de05b81db03b245d205bd16d005245aa057d0ef055e44ea054c0a9015e076c0f08f10815f3c340ea918a815345b478381df22e1029ebe29572814b0d3c003409781660c3c4dd81d081130e94b50403f925a00fc1dc854d0112025c02f40a3905a03ec99440a180023b0a04dce1d27560492011c3c50045009e04d8027038607a4784409b9e1a45d40f19186812b013c5b08b78804f3c3c0f391768047032c4d5890b01aa440200ac027004600546fd82790d15024e088817718050246586877b16750236274808b800211747308950810b1ddc5f74003aafe000a040c0db000501fe8eb800280fb0f3c001407b9cd6000a038d52b000501be91e800280db493400140678e6a000a032c73300050186398800280bb000c3a7817880af000c3a7812c80ab000c02a8fd9000e0dcc1e482b11fc10156001800706e6093c7eb82bb07923f8200ec0a50039014e001813d0a6210340008e23024e5f2402d4051800236ec1f7404f8ef654c2026d18900c5012e71180028077017cacc800301d600645cd8035181200bc29c805f297200e452081c102c100e60018e23117d00d6a318002805f5654016c74f000500ae16c82d717b5008605b87c280370e941d380de8027004cb5b8a628027170c009400b8af215cc00540138b7e2912008d4b9000500362bc85bd2111001e3ab80038226000c3bd80110286361c006842102fa006c00393df2b9a0d642fa8129083e10340e780210026144c48d90b302ba0134042861f2dda223c44882c10fa21fbc0d682930dca060c1348767243d004e00d95cd000e17b41ac801102860034210801300020e042d5802b25665f1c100810700c6061427490648057573405093de80434f7c0308d8680230034210801b012600ac0a980190176053401093df0022616c026402b8f0e000a00dd5cd003257249ef802f00560efc01d8003001a361c0c5877b0312246c0ae804d038e1a9c9598337003500ae015802c805f00ac00c80032b92567c015801927be000c0068d8703161dec0c4891b075e057404381c7256500b6acf800280570064ae4800301e6361c016820d012600349ef80030056062c0c4877b0286054416b8f6f1656))) (q (ReplayFast.packedGroup 6 0xc0258011006a28345f584f50049001e001800d05ae005c005813f000e03e400085f9000a017c00980b10039001e0038001005d001e00b800b001a000c0038017001604fc001800d025604040048004800f03940e582d7000d002e0008017001a0014001802d0036002c059801f0ef6359c2c28d9b30b630ac5948feb1a85002e00d80170bf2000c00682d7000a004400585730a060054007877b00450056002801100062854c2d8cc513ad002e0008005003601b437e8631005a01d400680350022004c520800b0232616c00a8081185617b459286db026605e402c80d7006e263200dc001002e00340088003003601cc002801f0bf20b5c0088021142a003c011d85b0fe603bc4e54021803e17e4396877b0a060b5c0088cc52876275c20195771465007e01680112171006e002802d002e003439680350006006c27a80b30ef62b7c3f987ff003e242c066802d0022026401c401f805a02cc16b80350022032c3c38d9b30b6020401c80992b221a4c62e80831b4d006e0008005005a005c001800d05ae00d402f877b1ace008c00d80f110021fd49bc801db0b62c9200dc0010132244a00bc001001a00a40088003005a042c00b84f51089005e0f78d9e801b00d40148141006a003400080eb18110036318800d07f204ac201802100390036002985b002e01b403280350022000c0068035002227242b98af0802f001401a80110c62000c00b801b2aee00841fc800d003e2bda010c00529fa036c34e802d05b5006e01a801100060084006840300350086002801f006a616c57b401f800a1dec01a985b15dd007601a801b98061dec5ef4017800a000c00880350256003409f86570011003604f862713d5002600880d0800f04ac0794003aac6000400680050006009c215801b005a004400380610616045a003c001000a000c0068027003a10ac008801b021e00840168035000e387400b803f001201547f692ab03be3afa00bc001001a001c01a8027000a000c2158017079202a200bc011005a012c16a400780020014001800d004e0074215801b006a004405a80db292e001c630802b0be20f24018948d00f2005cb4e8009016e45c2004c001001a001400180270856004400d810f006a002400f803f12f500c60008005001a000c013842b016a001c01a80db07925f14074802112e61954057870b00920252015c04b23121b32013c0010022006c0878021005a0014006800929fa4a6c06d8e1d019e02ea00dc00518560044018800d005a006c00280030012009c04c877b0211009e00080050006003400e842b002200c4016801b006a02541e2916e8043616c002400daac60014016804b002a02042f684ed20550026006802b006a2d145bc872900522dbc01680b3004e17e409f8009037a186c9cd863a801b558c5bc802916de00440188035005a00140068021007202641e48133009e4092015c0012ac600a45b7805f08062d9461580048053000c00240278096052a002c0110009008e000803b1571001653b801900022f0c00280e51b110086000805f0ae602ca00dc001039607045c94005800a006a00fd5fd172100760008020803700645e1400d803200d45a281190165001601a800d00360014042401b8ef60032009c00101d50036002800d006a2fca006c0050f0a00d4617400585ae0014000805f01da0092002c0011b12561c3fd885b2a5e00b43c28daa8003012c02185f500e2001400080e70a65000600280db000a007406b94970002007c22d8013001a009c04b81d30e56008c0de90bf1f4244fc14680df00361a041508045138209a41a586ab00d5009e0028043005600a483b80e9004d00a6002801d0002007c22d8043005241d407482af20d900ae002801f008603a48389441057a1b2c8464027855e41ba011c131027e0d2c00189bc803f0074002807101560044223975d0a69007600280710a66036c298840d24b60074006801301ce0064aeb80a7214d007603680670791004e0068b9f2ae5001600f801300e20034000806d0a62496c29980670e06103476a8493015a0f2441e801d000a5a8496c806d00ce0f2438180710a62003404483a1279a13bc03140138002004c02d97c90926007e000809c8027000404e800102f1003601a800d004e008a006c0130bbe0004011801f001a031c38e813d02d614c420680110056038c02091fc8057004c011800d0002177c38e813d0a620fe4019807d135a012c4d5877902d6037404a803d005626a406c87f9111a240cc2d955c806700cc00080130bbe003438e816b1d560f14008804700d21ab2023c787002500ce000808f0025003600983c521060034011801f009601f400985df0002242c2de8981034604f40b5812100b614c406e87bb07f2004402080e3037600f401989a90d3e55ca020c16b00321cf2006c013078a420c02083c500260004006816b1d56420c4858579008e4222006c013078a420c000804d026e527c009890b0af20034023d03903ae0464023404d80260f1402090828047004c2ef800100da1c04030853300a23aac04e80e701b603a4bae80ab2d7a510436580228027004c17185f50087009c060807e8083004409c40138082010c00940418bea004e00080130c9202ca013c04d0081004e00980270087012c2f6808d00fe045c02680c0804f004c1e2804b0002) (q (ReplayFast.packedGroup 1 0x377c6e780190006001401a8057185630942818d5505ae100c07680fd14de0efc569400b80321e1c00440078032001a000c0011b010026000805f000e) (ReplayFast.packedGroup 0 0x64004804b000e1dec014800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40388 : (runProg 6 (evenMask 217) (s40388,get4 s40388 0) p40388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h23 h64 h79 h84 h96 h104 h108 h110 h116 h127
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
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
  have good : Claims4 f s40388 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R Z7200 u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z4827 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1726,Z5462,Z1726,Z1726⟩,⟨(R u121 Z2535 121),Z5996,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3756,Z7453,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1074,Z4937,Z1074,Z1074⟩,⟨Z1835,(R Z5591 u96 96),Z1835,Z1835⟩,⟨Z2757,Z6492,Z2757,Z2757⟩⟩,⟨⟨Z482,Z4200,(R Z7630 u116 116),Z482⟩,⟨Z1320,(R Z5236 u96 96),Z1320,Z1320⟩,⟨Z2083,Z5657,Z2083,Z2083⟩,⟨(R u121 Z2956 121),(R Z6843 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z598 u108 108),Z4624,(R Z7783 u108 108),(R Z598 u108 108)⟩,⟨Z1447,Z5357,Z1447,Z1447⟩,⟨Z2253,(R Z5782 u127 127),Z2253,Z2253⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6985,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,Z7258,(R u65 Z28 65)⟩,⟨(R u84 Z901 84),Z4845,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1754,Z5499,Z1754,Z1754⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6154 u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z296,Z3801,(R Z7520 u116 116),Z296⟩,⟨Z1123,(R Z4986 u96 96),Z1123,Z1123⟩,⟨(R (R Z1895 u5 5) u39 39),(R (R Z5607 u96 96) u127 127),(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R u126 Z2815 126),(R Z6614 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z4306,Z7659,(R (R Z518 u3 3) u15 15)⟩,⟨Z1364,Z5271,Z1364,Z1364⟩,⟨Z2145,Z5691,Z2145,Z2145⟩,⟨(R u57 Z3021 57),(R Z6865 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z653,Z4704,(R (R Z7808 u104 104) u108 108),Z653⟩,⟨Z1499,Z5392,Z1499,Z1499⟩,⟨Z2310,Z5807,Z2310,Z2310⟩,⟨Z3359,(R Z7020 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,Z7295,(R u1 Z44 1)⟩,⟨(R u84 Z947 84),(R Z4867 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5516 u96 96),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2651,(R Z6280 u108 108),Z2651,Z2651⟩⟩,⟨⟨Z387,Z3861,(R Z7553 u108 108),Z387⟩,⟨Z1182,Z5036,Z1182,Z1182⟩,⟨Z1923,(R Z5623 u96 96),Z1923,Z1923⟩,⟨Z2857,Z6741,Z2857,Z2857⟩⟩,⟨⟨Z551,Z4408,(R (R Z7723 u104 104) u108 108),Z551⟩,⟨Z1387,(R Z5311 u127 127),Z1387,Z1387⟩,⟨Z2196,Z5717,Z2196,Z2196⟩,⟨(R u64 Z3077 64),Z6892,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨Z692,Z4747,(R Z7842 u116 116),Z692⟩,⟨(R Z1576 u15 15),Z5415,(R Z1576 u15 15),(R Z1576 u15 15)⟩,⟨Z2407,(R Z5836 u127 127),Z2407,Z2407⟩,⟨Z3433,Z7070,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3718,Z7369,Z141⟩,⟨(R (R u84 Z1019 84) u116 116),Z4887,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1819,(R Z5565 u127 127),Z1819,Z1819⟩,⟨Z2671,Z6428,Z2671,Z2671⟩⟩,⟨⟨Z452,Z4012,(R Z7595 u116 116),Z452⟩,⟨(R u121 Z1270 121),Z5197,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5639 u96 96),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6799,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z569,(R Z4464 u96 96),(R Z7763 u108 108),Z569⟩,⟨Z1410,(R Z5339 u127 127),Z1410,Z1410⟩,⟨(R Z2236 u108 108),Z5756,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 Z3199 126),Z6923,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z795,Z4788,Z795,Z795⟩,⟨(R u1 Z1666 1),(R Z5433 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2459,Z5858,Z2459,Z2459⟩,⟨Z3491,(R Z7140 u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3585,Z7217,(R u1 Z16 1)⟩,⟨Z859,(R Z4831 u96 96),Z859,Z859⟩,⟨Z1736,(R Z5472 u127 127),Z1736,Z1736⟩,⟨(R u121 Z2544 121),Z6028,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R (R Z269 u5 5) u8 8),Z3776,(R Z7483 u108 108),(R (R Z269 u5 5) u8 8)⟩,⟨Z1079,(R Z4951 u127 127),Z1079,Z1079⟩,⟨Z1848,(R Z5595 u96 96),Z1848,Z1848⟩,⟨Z2766,(R Z6554 u108 108),Z2766,Z2766⟩⟩,⟨⟨Z486,Z4224,Z7636,Z486⟩,⟨Z1331,(R Z5240 u96 96),Z1331,Z1331⟩,⟨(R u57 Z2099 57),Z5665,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2960 121),Z6849,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z4644,(R Z7788 u104 104),(R (R Z621 u5 5) u15 15)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5363,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2257,(R Z5787 u127 127),Z2257,Z2257⟩,⟨Z3317,(R Z6997 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,Z7266,(R u65 Z32 65)⟩,⟨(R u84 Z905 84),Z4850,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1758,Z5504,Z1758,Z1758⟩,⟨(R Z2608 u116 116),Z6212,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3808,Z7531,(R u71 Z319 71)⟩,⟨Z1127,(R (R Z4990 u96 96) u127 127),Z1127,Z1127⟩,⟨Z1900,(R Z5611 u96 96),Z1900,Z1900⟩,⟨Z2825,(R (R Z6674 u104 104) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z529,(R Z4320 u96 96),Z7666,Z529⟩,⟨Z1369,(R Z5284 u127 127),Z1369,Z1369⟩,⟨(R Z2160 u58 58),Z5696,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3031 57),(R (R Z6876 u104 104) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4720 u127 127),(R Z7821 u116 116),(R Z673 u30 30)⟩,⟨(R u126 Z1544 126),Z5398,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2332,Z5814,Z2332,Z2332⟩,⟨Z3376,(R Z7033 u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,Z7323,(R u65 Z64 65)⟩,⟨(R u84 Z997 84),Z4871,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1796,(R (R Z5520 u96 96) u127 127),Z1796,Z1796⟩,⟨Z2657,Z6304,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z415 65),Z3868,Z7569,(R u65 Z415 65)⟩,⟨(R (R Z1208 u8 8) u20 20),Z5040,(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨Z1931,(R Z5627 u96 96),Z1931,Z1931⟩,⟨(R (R Z2875 u87 87) u127 127),Z6754,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨Z555,(R Z4422 u96 96),Z7735,Z555⟩,⟨Z1391,Z5317,Z1391,Z1391⟩,⟨Z2210,(R Z5737 u127 127),Z2210,Z2210⟩,⟨(R u64 Z3090 64),(R Z6896 u104 104),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R Z702 u110 110),Z4769,(R Z7847 u104 104),(R Z702 u110 110)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),Z5420,(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127)⟩,⟨(R (R Z2425 u15 15) u39 39),(R Z5842 u127 127),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3449,Z7081,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z3726,(R (R Z7393 u108 108) u116 116),(R (R Z165 u3 3) u20 20)⟩,⟨Z1023,(R Z4893 u127 127),Z1023,Z1023⟩,⟨Z1823,(R Z5576 u127 127),Z1823,Z1823⟩,⟨Z2678,Z6448,Z2678,Z2678⟩⟩,⟨⟨Z461,(R Z4048 u127 127),Z7599,Z461⟩,⟨(R u121 Z1277 121),Z5206,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2021 71),(R Z5643 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),Z6808,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z575,Z4506,(R Z7768 u116 116),Z575⟩,⟨(R Z1420 u20 20),(R Z5343 u96 96),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R Z2240 u108 108),(R Z5767 u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z6950,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z4799,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u65 Z1694 65),(R Z5437 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2471 64),Z5864,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3530,(R Z7148 u108 108),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,Z7227,(R u65 Z20 65)⟩,⟨(R Z887 u20 20),(R Z4835 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1743,Z5485,Z1743,Z1743⟩,⟨(R u121 Z2551 121),Z6040,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z287,Z3783,Z7492,Z287⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4965 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5599 u96 96),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2771,Z6572,Z2771,Z2771⟩⟩,⟨⟨Z490,Z4248,(R Z7648 u108 108),Z490⟩,⟨Z1339,(R Z5244 u96 96),Z1339,Z1339⟩,⟨(R u121 Z2119 121),Z5673,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2964 121),(R Z6854 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z635,Z4668,(R Z7793 u108 108),Z635⟩,⟨Z1484,(R Z5372 u127 127),Z1484,Z1484⟩,⟨Z2261,Z5794,Z2261,Z2261⟩,⟨Z3327,(R Z7005 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R Z7276 u116 116),(R u1 Z36 1)⟩,⟨Z909,Z4857,Z909,Z909⟩,⟨Z1762,(R Z5508 u127 127),Z1762,Z1762⟩,⟨Z2613,Z6248,Z2613,Z2613⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z3833,(R Z7541 u104 104),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u23 (R u7 Z1137 7) 23),Z5012,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨Z1908,(R Z5615 u96 96),Z1908,Z1908⟩,⟨(R u23 Z2832 23),Z6721,(R u23 Z2832 23),(R u23 Z2832 23)⟩⟩,⟨⟨Z543,Z4360,Z7688,Z543⟩,⟨Z1374,Z5296,Z1374,Z1374⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z5701 u127 127),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u121 Z3046 121),Z6884,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4732 u127 127),(R Z7826 u104 104),(R (R Z678 u30 30) u46 46)⟩,⟨Z1553,(R Z5407 u127 127),Z1553,Z1553⟩,⟨(R Z2342 u110 110),Z5821,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3415,Z7043,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,Z7342,(R u65 Z68 65)⟩,⟨(R u84 Z1002 84),Z4876,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1805,Z5538,Z1805,Z1805⟩,⟨(R Z2661 u116 116),Z6392,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),Z3882,Z7578,(R u65 Z424 65)⟩,⟨(R u84 Z1227 84),Z5049,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1956,(R (R Z5631 u96 96) u127 127),Z1956,Z1956⟩,⟨Z2884,(R Z6760 u108 108),Z2884,Z2884⟩⟩,⟨⟨Z559,(R Z4436 u96 96),(R Z7744 u108 108),Z559⟩,⟨Z1395,Z5323,Z1395,Z1395⟩,⟨Z2215,(R Z5742 u127 127),Z2215,Z2215⟩,⟨(R (R Z3119 u116 116) u128 128),Z6900,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z770,Z4777,Z770,Z770⟩,⟨Z1614,Z5424,Z1614,Z1614⟩,⟨Z2432,Z5848,Z2432,Z2432⟩,⟨Z3456,(R Z7091 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3733,(R Z7421 u116 116),(R u84 Z184 84)⟩,⟨(R u23 Z1038 23),Z4899,(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨Z1827,Z5581,Z1827,Z1827⟩,⟨(R Z2691 u20 20),Z6464,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z470,(R Z4072 u96 96),Z7604,Z470⟩,⟨Z1288,Z5213,Z1288,Z1288⟩,⟨Z2042,(R Z5647 u96 96),Z2042,Z2042⟩,⟨(R u57 Z2947 57),Z6817,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z584,Z4524,(R Z7774 u116 116),Z584⟩,⟨(R u84 Z1428 84),(R Z5347 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2245,Z5772,Z2245,Z2245⟩,⟨Z3231,(R Z6957 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4804,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1701 65),(R Z5441 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z5869,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3550,(R Z7158 u104 104),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,Z7251,(R u65 Z24 65)⟩,⟨(R u84 Z894 84),Z4839,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1750,(R Z5493 u127 127),Z1750,Z1750⟩,⟨Z2576,(R Z6086 u108 108),Z2576,Z2576⟩⟩,⟨⟨Z292,Z3789,(R Z7508 u108 108),Z292⟩,⟨Z1105,(R Z4981 u96 96),Z1105,Z1105⟩,⟨Z1879,(R Z5603 u96 96),Z1879,Z1879⟩,⟨(R u126 Z2807 126),(R Z6588 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z503,(R Z4264 u96 96),Z7653,Z503⟩,⟨Z1347,(R Z5257 u127 127),Z1347,Z1347⟩,⟨(R u121 Z2126 121),(R Z5686 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6859 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z649 u79 79),(R Z4692 u127 127),(R Z7799 u108 108),(R Z649 u79 79)⟩,⟨Z1495,Z5380,Z1495,Z1495⟩,⟨Z2266,Z5800,Z2266,Z2266⟩,⟨Z3352,(R Z7012 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R Z7287 u108 108),(R u1 Z40 1)⟩,⟨Z932,Z4862,Z932,Z932⟩,⟨Z1773,(R Z5512 u96 96),Z1773,Z1773⟩,⟨Z2632,Z6268,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z365 71),Z3854,Z7545,(R u71 Z365 71)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R Z5020 u127 127),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z1919,(R Z5619 u96 96),Z1919,Z1919⟩,⟨(R u23 Z2843 23),Z6733,(R u23 Z2843 23),(R u23 Z2843 23)⟩⟩,⟨⟨Z547,Z4388,(R Z7701 u108 108),Z547⟩,⟨Z1379,Z5305,Z1379,Z1379⟩,⟨Z2189,(R Z5707 u127 127),Z2189,Z2189⟩,⟨(R u121 Z3059 121),Z6888,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z683,(R Z4738 u96 96),(R Z7830 u116 116),Z683⟩,⟨Z1560,(R Z5411 u127 127),Z1560,Z1560⟩,⟨Z2347,(R Z5831 u127 127),Z2347,Z2347⟩,⟨Z3425,Z7056,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3712,Z7362,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1010 84),Z4883,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1815,(R Z5550 u127 127),Z1815,Z1815⟩,⟨Z2665,Z6410,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z431 65),Z3992,Z7591,(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R Z5055 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5635 u96 96),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2897,Z6783,Z2897,Z2897⟩⟩,⟨⟨Z563,(R Z4452 u96 96),(R Z7755 u108 108),Z563⟩,⟨Z1401,(R Z5327 u96 96),Z1401,Z1401⟩,⟨Z2232,(R Z5749 u127 127),Z2232,Z2232⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6909,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z779 u8 8) u15 15),Z4784,(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨(R u64 Z1626 64),Z5429,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5852 u127 127),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3471,(R Z7123 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z189,Z3750,Z7444,Z189⟩,⟨Z1067,(R Z4903 u127 127),Z1067,Z1067⟩,⟨Z1831,(R Z5587 u96 96),Z1831,Z1831⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6480 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z478,Z4116,(R Z7616 u116 116),Z478⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5222 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5651 u96 96) u127 127),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u121 Z2952 121),Z6829,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z594 u108 108),Z4584,Z7779,(R Z594 u108 108)⟩,⟨(R u84 Z1435 84),(R (R Z5351 u96 96) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2249,Z5777,Z2249,Z2249⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6975,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4813 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z5452,Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z5968,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,Z7179,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,Z7203,(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z4828 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1729,(R Z5463 u127 127),Z1729,Z1729⟩,⟨(R u121 Z2538 121),(R Z6016 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z247,Z3757,(R Z7456 u104 104),Z247⟩,⟨(R Z1075 u87 87),(R Z4939 u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1836,(R Z5592 u96 96),Z1836,Z1836⟩,⟨Z2758,Z6500,Z2758,Z2758⟩⟩,⟨⟨Z483,(R Z4204 u96 96),Z7631,Z483⟩,⟨Z1322,(R Z5237 u96 96),Z1322,Z1322⟩,⟨(R u57 Z2086 57),Z5658,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2957 121),(R Z6844 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z599,Z4632,Z7784,Z599⟩,⟨Z1461,Z5360,Z1461,Z1461⟩,⟨Z2254,Z5784,Z2254,Z2254⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6988 u108 108),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,Z7259,(R u65 Z29 65)⟩,⟨(R u84 Z902 84),Z4846,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1755,Z5500,Z1755,Z1755⟩,⟨Z2596,Z6172,Z2596,Z2596⟩⟩,⟨⟨Z297,Z3803,Z7522,Z297⟩,⟨Z1124,(R Z4987 u96 96),Z1124,Z1124⟩,⟨(R (R Z1897 u5 5) u39 39),(R Z5608 u96 96),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u126 Z2816 126),(R Z6640 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4308,Z7661,(R (R Z519 u3 3) u15 15)⟩,⟨Z1365,Z5275,Z1365,Z1365⟩,⟨Z2151,(R Z5692 u127 127),Z2151,Z2151⟩,⟨(R u57 Z3022 57),(R Z6867 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z654,(R Z4708 u127 127),(R (R Z7810 u104 104) u116 116),Z654⟩,⟨(R u126 Z1533 126),Z5395,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5809,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3372,(R Z7023 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,Z7298,(R u1 Z45 1)⟩,⟨(R u84 Z952 84),Z4868,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1792,(R Z5517 u96 96),Z1792,Z1792⟩,⟨Z2652,Z6284,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z389 1),Z3862,(R (R Z7557 u104 104) u108 108),(R u1 Z389 1)⟩,⟨(R u23 Z1184 23),Z5037,(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨Z1924,(R (R Z5624 u96 96) u127 127),Z1924,Z1924⟩,⟨Z2863,(R Z6744 u108 108),Z2863,Z2863⟩⟩,⟨⟨Z552,Z4412,(R (R Z7728 u108 108) u116 116),Z552⟩,⟨Z1388,(R Z5312 u127 127),Z1388,Z1388⟩,⟨Z2198,(R Z5724 u127 127),Z2198,Z2198⟩,⟨(R u64 Z3078 64),Z6893,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z695,Z4748,(R (R Z7843 u104 104) u108 108),Z695⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5416 u127 127),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2413,(R Z5837 u127 127),Z2413,Z2413⟩,⟨Z3441,Z7072,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z3719,(R Z7373 u108 108),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4888 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1820,(R Z5571 u127 127),Z1820,Z1820⟩,⟨Z2672,(R Z6432 u104 104),Z2672,Z2672⟩⟩,⟨⟨Z453,Z4020,Z7596,Z453⟩,⟨(R u121 Z1271 121),Z5198,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2016 71),(R Z5640 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6801 u104 104),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z570,(R (R Z4468 u96 96) u127 127),(R (R Z7764 u108 108) u116 116),Z570⟩,⟨Z1413,(R Z5340 u96 96),Z1413,Z1413⟩,⟨(R Z2237 u108 108),Z5758,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 Z3204 126),Z6934,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z797,Z4796,Z797,Z797⟩,⟨(R u1 Z1672 1),(R Z5434 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,(R Z5859 u127 127),Z2461,Z2461⟩,⟨Z3498,Z7145,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3586,Z7220,(R u1 Z17 1)⟩,⟨Z864,(R Z4832 u96 96),Z864,Z864⟩,⟨Z1738,Z5476,Z1738,Z1738⟩,⟨(R u121 Z2547 121),Z6030,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),Z3778,(R (R Z7484 u108 108) u116 116),(R (R Z270 u5 5) u8 8)⟩,⟨Z1082,(R Z4953 u96 96),Z1082,Z1082⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5596 u96 96),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2767,(R Z6556 u108 108),Z2767,Z2767⟩⟩,⟨⟨Z487,Z4236,(R Z7639 u108 108),Z487⟩,⟨Z1336,(R Z5241 u96 96),Z1336,Z1336⟩,⟨(R u121 Z2112 121),Z5670,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2961 121),Z6850,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z4648 u127 127),(R (R Z7789 u104 104) u116 116),(R (R Z625 u5 5) u15 15)⟩,⟨Z1476,Z5366,Z1476,Z1476⟩,⟨Z2258,(R Z5788 u127 127),Z2258,Z2258⟩,⟨Z3319,(R Z6999 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,(R Z7267 u104 104),(R u65 Z33 65)⟩,⟨(R u84 Z906 84),Z4852,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1759,(R Z5505 u127 127),Z1759,Z1759⟩,⟨(R Z2610 u116 116),(R Z6216 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3818,(R Z7537 u116 116),(R u71 Z322 71)⟩,⟨Z1128,Z4995,Z1128,Z1128⟩,⟨Z1902,(R Z5612 u96 96),Z1902,Z1902⟩,⟨Z2826,(R Z6680 u104 104),Z2826,Z2826⟩⟩,⟨⟨Z535,Z4350,Z7667,Z535⟩,⟨Z1370,Z5289,Z1370,Z1370⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5697 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),(R Z6877 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4724,Z7822,(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),Z5401,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2334,(R Z5815 u127 127),Z2334,Z2334⟩,⟨Z3380,Z7037,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,Z7325,(R u65 Z65 65)⟩,⟨(R u84 Z998 84),Z4873,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1797,Z5524,Z1797,Z1797⟩,⟨Z2658,Z6316,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z418 65),Z3875,Z7571,(R u65 Z418 65)⟩,⟨(R u84 Z1220 84),(R Z5041 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1937,(R Z5628 u96 96),Z1937,Z1937⟩,⟨(R (R Z2876 u87 87) u127 127),Z6755,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z556,(R Z4424 u96 96),(R Z7737 u108 108),Z556⟩,⟨Z1392,Z5318,Z1392,Z1392⟩,⟨Z2212,Z5738,Z2212,Z2212⟩,⟨Z3091,(R Z6897 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R Z703 u110 110),(R Z4771 u96 96),(R (R Z7849 u108 108) u116 116),(R Z703 u110 110)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5421,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R (R Z2426 u15 15) u39 39),Z5843,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3451,Z7086,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),Z3727,Z7413,(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u23 Z1025 23),Z4894,(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨Z1824,Z5577,Z1824,Z1824⟩,⟨Z2680,Z6452,Z2680,Z2680⟩⟩,⟨⟨Z462,Z4060,(R Z7601 u108 108),Z462⟩,⟨(R u121 Z1279 121),(R Z5207 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2022 71),(R Z5644 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2941 57),Z6809,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z577,Z4508,Z7769,Z577⟩,⟨(R u84 Z1422 84),(R Z5344 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2241,Z5768,Z2241,Z2241⟩,⟨(R u64 Z3219 64),Z6952,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z806 u79 79),(R Z4800 u96 96),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u65 Z1695 65),(R Z5438 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2472,(R Z5865 u127 127),Z2472,Z2472⟩,⟨Z3531,Z7149,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,Z7229,(R u65 Z21 65)⟩,⟨(R Z888 u20 20),(R Z4836 u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1744,Z5486,Z1744,Z1744⟩,⟨Z2556,Z6052,Z2556,Z2556⟩⟩,⟨⟨Z288,Z3784,Z7502,Z288⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4966 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z5600 u96 96),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u126 Z2800 126),Z6576,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z491,(R Z4252 u127 127),(R Z7650 u116 116),Z491⟩,⟨Z1340,(R Z5245 u96 96),Z1340,Z1340⟩,⟨(R u121 Z2121 121),Z5678,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6855,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z644,(R Z4672 u127 127),Z7795,Z644⟩,⟨Z1485,Z5373,Z1485,Z1485⟩,⟨Z2262,(R Z5795 u127 127),Z2262,Z2262⟩,⟨Z3339,(R Z7007 u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,Z7277,(R u1 Z37 1)⟩,⟨Z910,(R Z4858 u127 127),Z910,Z910⟩,⟨Z1763,(R Z5509 u96 96),Z1763,Z1763⟩,⟨Z2619,Z6252,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z361 71),Z3835,(R Z7542 u108 108),(R u71 Z361 71)⟩,⟨(R u23 (R u7 Z1139 7) 23),Z5014,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z1909,(R (R Z5616 u96 96) u127 127),Z1909,Z1909⟩,⟨(R u23 Z2834 23),Z6725,(R u23 Z2834 23),(R u23 Z2834 23)⟩⟩,⟨⟨(R Z544 u79 79),Z4364,(R Z7692 u104 104),(R Z544 u79 79)⟩,⟨Z1375,(R Z5297 u127 127),Z1375,Z1375⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z5704 u127 127),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u121 Z3047 121),Z6885,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z679,Z4734,(R Z7827 u108 108),Z679⟩,⟨Z1554,Z5408,Z1554,Z1554⟩,⟨(R Z2344 u110 110),(R Z5822 u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3420,Z7044,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3707,Z7353,(R u65 Z69 65)⟩,⟨(R u84 Z1004 84),Z4880,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1808,(R Z5541 u127 127),Z1808,Z1808⟩,⟨(R Z2662 u116 116),(R Z6394 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),Z3976,Z7588,(R u65 Z427 65)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5050 u127 127),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z1957,(R Z5632 u96 96),Z1957,Z1957⟩,⟨Z2888,(R Z6762 u116 116),Z2888,Z2888⟩⟩,⟨⟨Z560,(R Z4440 u96 96),(R Z7750 u108 108),Z560⟩,⟨Z1397,Z5324,Z1397,Z1397⟩,⟨Z2226,Z5745,Z2226,Z2226⟩,⟨(R (R Z3120 u108 108) u128 128),Z6903,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z771,Z4778,Z771,Z771⟩,⟨(R u64 Z1616 64),Z5425,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2438,(R Z5849 u127 127),Z2438,Z2438⟩,⟨Z3458,Z7092,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z185,Z3737,Z7434,Z185⟩,⟨Z1054,(R Z4900 u127 127),Z1054,Z1054⟩,⟨Z1828,Z5582,Z1828,Z1828⟩,⟨(R Z2692 u20 20),Z6468,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z472,Z4084,Z7612,Z472⟩,⟨Z1290,Z5218,Z1290,Z1290⟩,⟨Z2044,(R Z5648 u96 96),Z2044,Z2044⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6819,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z586,Z4532,Z7775,Z586⟩,⟨(R u84 Z1429 84),(R Z5348 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2246,(R Z5773 u127 127),Z2246,Z2246⟩,⟨(R Z3237 u61 61),Z6961,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z811,Z4810,Z811,Z811⟩,⟨(R u65 Z1703 65),(R (R Z5442 u96 96) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z5870 u127 127),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3563,(R (R Z7163 u104 104) u108 108),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R Z7252 u104 104),(R u65 Z25 65)⟩,⟨Z895,Z4840,Z895,Z895⟩,⟨Z1751,Z5495,Z1751,Z1751⟩,⟨(R (R Z2581 u54 54) u58 58),Z6092,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z293,Z3792,(R Z7510 u116 116),Z293⟩,⟨Z1108,(R Z4982 u96 96),Z1108,Z1108⟩,⟨Z1888,(R Z5604 u96 96),Z1888,Z1888⟩,⟨(R u126 Z2809 126),Z6592,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z4266,Z7654,(R (R Z514 u3 3) u15 15)⟩,⟨Z1349,Z5266,Z1349,Z1349⟩,⟨(R u121 Z2128 121),Z5687,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,(R Z6861 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z650,Z4696,(R Z7801 u116 116),Z650⟩,⟨Z1496,(R Z5381 u127 127),Z1496,Z1496⟩,⟨Z2267,(R Z5801 u127 127),Z2267,Z2267⟩,⟨Z3353,Z7015,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R (R Z7288 u108 108) u116 116),(R u1 Z41 1)⟩,⟨(R u23 Z935 23),Z4863,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5513 u96 96),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2634,Z6272,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z366 71),Z3858,(R Z7547 u104 104),(R u71 Z366 71)⟩,⟨(R u23 (R u7 Z1146 7) 23),Z5022,(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z1920,(R Z5620 u96 96),Z1920,Z1920⟩,⟨(R Z2846 u39 39),Z6738,(R Z2846 u39 39),(R Z2846 u39 39)⟩⟩,⟨⟨Z548,Z4392,(R Z7703 u116 116),Z548⟩,⟨Z1381,(R Z5306 u127 127),Z1381,Z1381⟩,⟨Z2191,Z5712,Z2191,Z2191⟩,⟨(R u121 Z3060 121),Z6889,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z684,Z4742,Z7831,Z684⟩,⟨(R u23 Z1562 23),Z5412,(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨Z2401,Z5833,Z2401,Z2401⟩,⟨Z3427,Z7059,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3713,Z7363,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1013 84),Z4884,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1816,Z5551,Z1816,Z1816⟩,⟨Z2667,Z6412,Z2667,Z2667⟩⟩,⟨⟨Z436,Z3996,(R Z7592 u104 104),Z436⟩,⟨(R u57 Z1248 57),(R Z5056 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5636 u96 96),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2908,Z6784,Z2908,Z2908⟩⟩,⟨⟨Z564,(R Z4456 u96 96),(R Z7757 u116 116),Z564⟩,⟨Z1404,Z5331,Z1404,Z1404⟩,⟨Z2233,Z5750,Z2233,Z2233⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6911,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),Z4785,(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨(R Z1627 u30 30),(R Z5430 u127 127),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5854,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3472,Z7128,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3752,(R Z7448 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1070 u87 87),(R Z4924 u96 96),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1832,(R Z5588 u96 96),Z1832,Z1832⟩,⟨(R (R Z2741 u54 54) u61 61),Z6484,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z479,(R Z4120 u127 127),(R Z7621 u116 116),Z479⟩,⟨(R (R Z1313 u30 30) u58 58),Z5231,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2054 u8 8) u39 39),(R (R Z5652 u96 96) u127 127),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u121 Z2953 121),Z6832,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z595 u108 108),Z4604,(R Z7780 u116 116),(R Z595 u108 108)⟩,⟨Z1436,Z5352,Z1436,Z1436⟩,⟨Z2250,(R Z5778 u127 127),Z2250,Z2250⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6976,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4824,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1715,(R Z5453 u127 127),Z1715,Z1715⟩,⟨(R u57 Z2512 57),Z5980,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,Z7192,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3579,Z7204,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z4829 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1734,Z5464,Z1734,Z1734⟩,⟨(R u121 Z2541 121),Z6020,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z267,Z3763,(R Z7457 u108 108),Z267⟩,⟨Z1076,Z4949,Z1076,Z1076⟩,⟨Z1837,(R Z5593 u96 96),Z1837,Z1837⟩,⟨Z2761,(R Z6518 u108 108),Z2761,Z2761⟩⟩,⟨⟨Z484,Z4206,Z7633,Z484⟩,⟨Z1326,(R Z5238 u96 96),Z1326,Z1326⟩,⟨(R u57 Z2089 57),Z5661,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2958 121),(R Z6846 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z609,Z4636,(R Z7785 u116 116),Z609⟩,⟨(R (R Z1469 u30 30) u61 61),Z5361,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2255,(R Z5785 u127 127),Z2255,Z2255⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6990 u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R Z7261 u108 108),(R u65 Z30 65)⟩,⟨(R u84 Z903 84),Z4847,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1756,(R Z5502 u127 127),Z1756,Z1756⟩,⟨Z2605,Z6188,Z2605,Z2605⟩⟩,⟨⟨Z298,Z3805,(R Z7527 u108 108),Z298⟩,⟨Z1125,(R Z4988 u96 96),Z1125,Z1125⟩,⟨Z1898,(R Z5609 u96 96),Z1898,Z1898⟩,⟨(R u126 Z2818 126),Z6644,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z522,(R Z4312 u127 127),(R Z7663 u108 108),Z522⟩,⟨Z1367,(R Z5276 u127 127),Z1367,Z1367⟩,⟨(R (R Z2157 u46 46) u58 58),Z5693,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z6868,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z657,Z4712,(R (R Z7813 u108 108) u116 116),Z657⟩,⟨(R u126 Z1535 126),(R Z5396 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5810 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3373,(R Z7025 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3679,(R Z7316 u108 108),(R u65 Z62 65)⟩,⟨Z958,Z4869,Z958,Z958⟩,⟨Z1793,(R Z5518 u96 96),Z1793,Z1793⟩,⟨Z2655,(R Z6288 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z392 1),Z3864,(R Z7561 u108 108),(R u1 Z392 1)⟩,⟨(R u23 Z1191 23),Z5038,(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨Z1925,(R Z5625 u96 96),Z1925,Z1925⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z6746 u116 116),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨Z553,Z4416,(R Z7729 u108 108),Z553⟩,⟨Z1389,(R Z5314 u96 96),Z1389,Z1389⟩,⟨Z2204,(R Z5731 u127 127),Z2204,Z2204⟩,⟨(R u64 Z3088 64),Z6894,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R Z700 u110 110),Z4749,(R (R (R Z7844 u104 104) u108 108) u116 116),(R Z700 u110 110)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z5417 u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R Z2422 u39 39),Z5839,(R Z2422 u39 39),(R Z2422 u39 39)⟩,⟨Z3443,Z7073,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z3722,Z7377,(R (R Z163 u3 3) u8 8)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4891,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1821,Z5573,Z1821,Z1821⟩,⟨Z2674,Z6440,Z2674,Z2674⟩⟩,⟨⟨Z456,Z4024,Z7597,Z456⟩,⟨(R u121 Z1274 121),Z5199,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2018 71),(R Z5641 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6802 u108 108),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z573,Z4472,(R Z7765 u108 108),Z573⟩,⟨(R Z1415 u20 20),(R Z5341 u96 96),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R Z2238 u108 108),Z5759,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3206 126),Z6937,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z799,Z4797,Z799,Z799⟩,⟨(R u65 Z1689 65),(R Z5435 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2462 64),Z5860,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3505,Z7146,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3589,Z7221,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z882,(R Z4833 u96 96),Z882,Z882⟩,⟨Z1740,Z5479,Z1740,Z1740⟩,⟨(R u121 Z2548 121),Z6032,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R (R Z271 u5 5) u8 8),Z3780,(R Z7488 u116 116),(R (R Z271 u5 5) u8 8)⟩,⟨Z1088,Z4956,Z1088,Z1088⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5597 u96 96) u127 127),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2769,(R Z6562 u116 116),Z2769,Z2769⟩⟩,⟨⟨Z488,Z4240,(R Z7641 u116 116),Z488⟩,⟨Z1337,(R Z5242 u96 96),Z1337,Z1337⟩,⟨(R u121 Z2115 121),(R Z5671 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2962 121),(R Z6851 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z631,Z4656,(R Z7791 u108 108),Z631⟩,⟨Z1479,Z5367,Z1479,Z1479⟩,⟨Z2259,Z5789,Z2259,Z2259⟩,⟨Z3321,Z7000,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R Z7268 u108 108),(R u65 Z34 65)⟩,⟨Z907,Z4853,Z907,Z907⟩,⟨Z1760,Z5506,Z1760,Z1760⟩,⟨Z2611,Z6224,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z326 71),Z3823,Z7538,(R u71 Z326 71)⟩,⟨(R u23 (R u7 Z1132 7) 23),Z5000,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z1903,(R Z5613 u96 96),Z1903,Z1903⟩,⟨Z2827,(R Z6690 u108 108),Z2827,Z2827⟩⟩,⟨⟨(R Z540 u79 79),Z4352,Z7672,(R Z540 u79 79)⟩,⟨Z1372,Z5290,Z1372,Z1372⟩,⟨(R (R Z2162 u46 46) u58 58),Z5699,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),(R Z6878 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4728 u127 127),(R (R Z7823 u104 104) u108 108),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),(R Z5402 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2336,(R Z5816 u127 127),Z2336,Z2336⟩,⟨Z3412,Z7038,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3692,Z7329,(R u65 Z66 65)⟩,⟨(R u84 Z999 84),Z4874,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1799,Z5534,Z1799,Z1799⟩,⟨Z2659,(R Z6386 u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z421 65),Z3880,Z7575,(R u65 Z421 65)⟩,⟨(R u84 Z1221 84),Z5045,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5629 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6757,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z557,(R Z4428 u96 96),Z7738,Z557⟩,⟨Z1393,Z5319,Z1393,Z1393⟩,⟨Z2213,Z5739,Z2213,Z2213⟩,⟨(R Z3095 u58 58),Z6898,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R Z704 u110 110),Z4774,(R (R Z7851 u108 108) u116 116),(R Z704 u110 110)⟩,⟨Z1611,Z5422,Z1611,Z1611⟩,⟨Z2428,Z5844,Z2428,Z2428⟩,⟨Z3454,Z7088,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3729,Z7416,(R u84 Z181 84)⟩,⟨Z1032,Z4896,Z1032,Z1032⟩,⟨Z1825,Z5578,Z1825,Z1825⟩,⟨Z2683,Z6456,Z2683,Z2683⟩⟩,⟨⟨Z467,Z4064,Z7602,Z467⟩,⟨(R u121 Z1280 121),Z5208,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2023 71),(R Z5645 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),Z6811,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z578,(R Z4510 u127 127),(R Z7771 u104 104),Z578⟩,⟨Z1423,(R Z5345 u96 96),Z1423,Z1423⟩,⟨Z2243,Z5769,Z2243,Z2243⟩,⟨(R u64 Z3220 64),(R Z6955 u108 108),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z4801,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u65 Z1698 65),(R Z5439 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),Z5866,(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128)⟩,⟨Z3533,(R Z7150 u116 116),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,Z7238,(R u65 Z22 65)⟩,⟨(R u84 Z891 84),(R (R Z4837 u96 96) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1746,(R Z5487 u127 127),Z1746,Z1746⟩,⟨Z2560,Z6056,Z2560,Z2560⟩⟩,⟨⟨Z289,Z3786,Z7503,Z289⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4979 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z5601 u96 96),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u126 Z2803 126),Z6580,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z492,Z4256,Z7651,Z492⟩,⟨Z1341,(R (R Z5246 u96 96) u127 127),Z1341,Z1341⟩,⟨(R u121 Z2123 121),(R Z5679 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6856,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z646 u79 79),Z4686,(R Z7796 u116 116),(R Z646 u79 79)⟩,⟨Z1487,Z5376,Z1487,Z1487⟩,⟨Z2263,Z5797,Z2263,Z2263⟩,⟨Z3341,Z7009,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R Z7278 u104 104),(R u1 Z38 1)⟩,⟨Z915,Z4859,Z915,Z915⟩,⟨Z1764,(R Z5510 u96 96),Z1764,Z1764⟩,⟨Z2620,Z6256,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z362 71),Z3837,Z7543,(R u71 Z362 71)⟩,⟨(R u23 (R u7 Z1141 7) 23),Z5018,(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z1911,(R Z5617 u96 96),Z1911,Z1911⟩,⟨Z2836,Z6731,Z2836,Z2836⟩⟩,⟨⟨(R Z545 u79 79),(R Z4368 u127 127),Z7694,(R Z545 u79 79)⟩,⟨Z1376,Z5301,Z1376,Z1376⟩,⟨(R Z2187 u110 110),Z5705,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z3048 121),Z6886,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z680,Z4735,(R (R Z7828 u108 108) u116 116),Z680⟩,⟨Z1557,Z5409,Z1557,Z1557⟩,⟨(R Z2345 u110 110),Z5826,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3422,(R Z7049 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R Z7358 u108 108),(R u65 Z70 65)⟩,⟨(R u84 Z1007 84),Z4881,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1813,Z5545,Z1813,Z1813⟩,⟨(R Z2663 u116 116),Z6404,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z3984,Z7589,(R u65 Z428 65)⟩,⟨Z1235,(R Z5053 u127 127),Z1235,Z1235⟩,⟨Z1960,(R Z5633 u96 96),Z1960,Z1960⟩,⟨(R u64 Z2895 64),Z6766,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z561,(R Z4442 u96 96),(R Z7752 u116 116),Z561⟩,⟨Z1398,Z5325,Z1398,Z1398⟩,⟨Z2228,(R Z5746 u127 127),Z2228,Z2228⟩,⟨(R (R Z3121 u108 108) u116 116),Z6905,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z774,Z4782,Z774,Z774⟩,⟨Z1623,Z5426,Z1623,Z1623⟩,⟨(R Z2449 u79 79),Z5850,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3469,Z7097,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3738,Z7437,(R u84 Z186 84)⟩,⟨Z1056,Z4901,Z1056,Z1056⟩,⟨Z1829,(R Z5583 u127 127),Z1829,Z1829⟩,⟨Z2719,Z6472,Z2719,Z2719⟩⟩,⟨⟨Z473,Z4100,(R Z7614 u108 108),Z473⟩,⟨Z1302,Z5220,Z1302,Z1302⟩,⟨Z2047,(R (R Z5649 u96 96) u127 127),Z2047,Z2047⟩,⟨(R u121 Z2950 121),Z6820,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z589,Z4544,(R Z7777 u104 104),Z589⟩,⟨Z1430,(R Z5349 u96 96),Z1430,Z1430⟩,⟨Z2247,Z5774,Z2247,Z2247⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6972,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4811,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z5447,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R Z5871 u127 127),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128)⟩,⟨Z3564,(R (R Z7168 u108 108) u116 116),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R Z7253 u108 108),(R u65 Z26 65)⟩,⟨Z897,Z4842,Z897,Z897⟩,⟨Z1752,Z5497,Z1752,Z1752⟩,⟨(R (R Z2582 u54 54) u58 58),Z6124,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z294,Z3795,Z7515,Z294⟩,⟨Z1114,(R Z4984 u96 96),Z1114,Z1114⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5605 u96 96),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u126 Z2812 126),(R Z6596 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z4276,(R Z7656 u108 108),(R (R Z515 u3 3) u15 15)⟩,⟨Z1358,(R Z5267 u127 127),Z1358,Z1358⟩,⟨Z2136,Z5688,Z2136,Z2136⟩,⟨(R u57 Z3019 57),Z6863,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4700,(R Z7804 u108 108),(R Z651 u79 79)⟩,⟨Z1497,Z5388,Z1497,Z1497⟩,⟨Z2268,Z5805,Z2268,Z2268⟩,⟨Z3355,Z7016,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,(R Z7289 u108 108),(R u1 Z42 1)⟩,⟨(R (R Z941 u3 3) u20 20),Z4865,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5514 u96 96),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2635,(R Z6276 u104 104),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z368 71),Z3859,(R Z7548 u108 108),(R u71 Z368 71)⟩,⟨(R u23 (R u7 Z1148 7) 23),Z5027,(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z1921,(R Z5621 u96 96),Z1921,Z1921⟩,⟨Z2852,Z6739,Z2852,Z2852⟩⟩,⟨⟨Z549,Z4396,(R Z7708 u108 108),Z549⟩,⟨Z1384,Z5308,Z1384,Z1384⟩,⟨Z2193,Z5715,Z2193,Z2193⟩,⟨(R Z3069 u127 127),Z6890,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z689,Z4745,(R (R Z7833 u104 104) u108 108),Z689⟩,⟨Z1566,Z5413,Z1566,Z1566⟩,⟨Z2402,(R Z5834 u127 127),Z2402,Z2402⟩,⟨Z3428,(R Z7064 u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3715,(R Z7366 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1017 84),Z4885,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1817,(R Z5558 u127 127),Z1817,Z1817⟩,⟨Z2668,Z6416,Z2668,Z2668⟩⟩,⟨⟨Z440,(R Z4000 u96 96),(R Z7593 u108 108),Z440⟩,⟨(R u121 Z1265 121),(R Z5195 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z5637 u96 96) u127 127),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6789 u108 108),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z565,(R Z4460 u96 96),(R (R Z7759 u104 104) u108 108),Z565⟩,⟨Z1406,Z5336,Z1406,Z1406⟩,⟨Z2234,(R Z5752 u127 127),Z2234,Z2234⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6912 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z4786 u96 96),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1659,(R Z5431 u96 96),Z1659,Z1659⟩,⟨(R (R Z2453 u79 79) u127 127),Z5855,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3473,(R Z7133 u108 108),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3753,(R Z7449 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1072 u87 87),Z4930,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z1833,(R Z5589 u96 96),Z1833,Z1833⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6486 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z480,Z4192,Z7622,Z480⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5234 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5653,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u121 Z2954 121),(R Z6837 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z596 u108 108),Z4616,Z7781,(R Z596 u108 108)⟩,⟨(R u84 Z1440 84),Z5353,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2251,Z5780,Z2251,Z2251⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6978 u108 108),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4825 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1723,Z5455,Z1723,Z1723⟩,⟨(R u57 Z2515 57),Z5984,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3570,Z7193,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3583,(R Z7211 u108 108),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z4830 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1735,Z5471,Z1735,Z1735⟩,⟨(R u121 Z2542 121),(R Z6024 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3775,Z7458,(R (R Z268 u5 5) u8 8)⟩,⟨Z1077,Z4950,Z1077,Z1077⟩,⟨Z1838,(R Z5594 u96 96),Z1838,Z1838⟩,⟨Z2764,Z6536,Z2764,Z2764⟩⟩,⟨⟨Z485,Z4220,Z7634,Z485⟩,⟨Z1328,(R Z5239 u96 96),Z1328,Z1328⟩,⟨(R u57 Z2095 57),Z5663,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2959 121),Z6848,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z4640,(R (R Z7787 u104 104) u108 108),(R (R Z620 u5 5) u15 15)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5362 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2256,Z5786,Z2256,Z2256⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6992,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,Z7262,(R u65 Z31 65)⟩,⟨(R u84 Z904 84),(R Z4848 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1757,Z5503,Z1757,Z1757⟩,⟨(R Z2607 u116 116),Z6200,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3806,(R Z7529 u116 116),(R u71 Z318 71)⟩,⟨Z1126,(R Z4989 u96 96),Z1126,Z1126⟩,⟨Z1899,(R Z5610 u96 96),Z1899,Z1899⟩,⟨Z2821,(R Z6658 u108 108),Z2821,Z2821⟩⟩,⟨⟨Z523,Z4316,(R Z7665 u116 116),Z523⟩,⟨Z1368,Z5283,Z1368,Z1368⟩,⟨(R (R Z2159 u46 46) u58 58),Z5695,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),(R (R Z6874 u104 104) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z663,Z4716,(R Z7817 u116 116),Z663⟩,⟨(R u126 Z1536 126),Z5397,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5813 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3375,(R (R Z7032 u108 108) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,Z7322,(R u65 Z63 65)⟩,⟨(R Z969 u87 87),Z4870,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1794,(R Z5519 u96 96),Z1794,Z1794⟩,⟨Z2656,Z6292,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z398 1),Z3866,Z7568,(R u1 Z398 1)⟩,⟨Z1197,Z5039,Z1197,Z1197⟩,⟨Z1928,(R Z5626 u96 96),Z1928,Z1928⟩,⟨(R Z2874 u87 87),Z6749,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨Z554,(R Z4420 u127 127),Z7734,Z554⟩,⟨Z1390,Z5316,Z1390,Z1390⟩,⟨Z2207,Z5736,Z2207,Z2207⟩,⟨(R u64 Z3089 64),Z6895,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R Z701 u110 110),(R Z4750 u127 127),(R (R Z7845 u104 104) u108 108),(R Z701 u110 110)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),Z5419,(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127)⟩,⟨(R (R Z2423 u15 15) u39 39),Z5841,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3445,(R Z7078 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z3725,(R (R Z7388 u104 104) u108 108),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4892,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1822,Z5575,Z1822,Z1822⟩,⟨Z2677,(R Z6442 u116 116),Z2677,Z2677⟩⟩,⟨⟨Z459,Z4044,Z7598,Z459⟩,⟨(R u121 Z1276 121),Z5201,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2019 71),(R (R Z5642 u96 96) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),Z6806,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z574,Z4488,(R Z7766 u116 116),Z574⟩,⟨(R Z1419 u20 20),(R Z5342 u96 96),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R Z2239 u108 108),(R Z5760 u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u126 Z3208 126),Z6949,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z802,(R Z4798 u127 127),Z802,Z802⟩,⟨(R u65 Z1692 65),(R Z5436 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,(R Z5862 u127 127),Z2463,Z2463⟩,⟨Z3527,(R Z7147 u104 104),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R Z7223 u108 108),(R u65 Z19 65)⟩,⟨(R Z885 u20 20),(R Z4834 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1741,(R Z5480 u127 127),Z1741,Z1741⟩,⟨(R u121 Z2550 121),Z6036,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z286,Z3782,Z7491,Z286⟩,⟨(R (R Z1098 u30 30) u54 54),Z4964,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5598 u96 96),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2770,(R Z6564 u116 116),Z2770,Z2770⟩⟩,⟨⟨Z489,Z4246,Z7643,Z489⟩,⟨Z1338,(R Z5243 u96 96),Z1338,Z1338⟩,⟨(R u121 Z2117 121),Z5672,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),(R Z6852 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z632,Z4664,(R (R Z7792 u108 108) u116 116),Z632⟩,⟨Z1481,Z5371,Z1481,Z1481⟩,⟨Z2260,Z5793,Z2260,Z2260⟩,⟨Z3326,Z7001,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3647,(R Z7274 u108 108),Z35⟩,⟨Z908,Z4854,Z908,Z908⟩,⟨Z1761,(R Z5507 u127 127),Z1761,Z1761⟩,⟨(R Z2612 u116 116),Z6244,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3830,Z7539,(R u71 Z329 71)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R Z5011 u127 127),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z1905,(R Z5614 u96 96),Z1905,Z1905⟩,⟨Z2830,Z6713,Z2830,Z2830⟩⟩,⟨⟨(R Z541 u79 79),Z4356,(R Z7674 u108 108),(R Z541 u79 79)⟩,⟨Z1373,(R Z5291 u127 127),Z1373,Z1373⟩,⟨Z2171,Z5700,Z2171,Z2171⟩,⟨(R u57 Z3034 57),(R (R Z6879 u108 108) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4730 u127 127),(R (R Z7825 u104 104) u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1547 u96 96),Z5405,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2339,Z5819,Z2339,Z2339⟩,⟨Z3413,Z7041,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3694,Z7334,(R u65 Z67 65)⟩,⟨(R u84 Z1001 84),(R Z4875 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1803,Z5537,Z1803,Z1803⟩,⟨(R Z2660 u116 116),Z6390,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),Z3881,Z7577,(R u65 Z422 65)⟩,⟨Z1224,(R Z5046 u127 127),Z1224,Z1224⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5630 u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2878,Z6758,Z2878,Z2878⟩⟩,⟨⟨Z558,(R Z4432 u96 96),(R Z7739 u116 116),Z558⟩,⟨Z1394,Z5320,Z1394,Z1394⟩,⟨Z2214,Z5741,Z2214,Z2214⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z6899 u116 116),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z758,Z4775,(R Z7852 u116 116),Z758⟩,⟨Z1612,Z5423,Z1612,Z1612⟩,⟨Z2429,(R Z5846 u127 127),Z2429,Z2429⟩,⟨Z3455,(R Z7090 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3732,(R Z7418 u104 104),(R u84 Z183 84)⟩,⟨(R u23 Z1034 23),(R Z4897 u127 127),(R u23 Z1034 23),(R u23 Z1034 23)⟩,⟨Z1826,(R Z5580 u127 127),Z1826,Z1826⟩,⟨(R Z2689 u20 20),Z6460,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z469,Z4068,(R Z7603 u116 116),Z469⟩,⟨Z1282,(R Z5209 u96 96),Z1282,Z1282⟩,⟨Z2041,(R (R Z5646 u96 96) u127 127),Z2041,Z2041⟩,⟨(R u57 Z2946 57),Z6812,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z583,(R Z4512 u127 127),(R Z7772 u108 108),Z583⟩,⟨Z1424,(R Z5346 u96 96),Z1424,Z1424⟩,⟨Z2244,Z5771,Z2244,Z2244⟩,⟨(R u64 Z3221 64),Z6956,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z4803,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u65 Z1700 65),(R Z5440 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z5868 u127 127),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3534,(R Z7156 u116 116),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3606,Z7248,(R u65 Z23 65)⟩,⟨(R u84 Z892 84),Z4838,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1749,Z5492,Z1749,Z1749⟩,⟨Z2563,Z6068,Z2563,Z2563⟩⟩,⟨⟨Z291,Z3787,Z7505,Z291⟩,⟨Z1103,(R Z4980 u96 96),Z1103,Z1103⟩,⟨Z1871,(R Z5602 u96 96),Z1871,Z1871⟩,⟨(R u126 Z2806 126),(R Z6584 u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z493,Z4260,Z7652,Z493⟩,⟨Z1346,Z5256,Z1346,Z1346⟩,⟨(R u121 Z2125 121),Z5680,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6858 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z647 u79 79),Z4688,(R Z7798 u104 104),(R Z647 u79 79)⟩,⟨Z1490,Z5379,Z1490,Z1490⟩,⟨Z2264,Z5799,Z2264,Z2264⟩,⟨Z3351,Z7010,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R (R Z7283 u104 104) u108 108),(R u1 Z39 1)⟩,⟨Z917,Z4861,Z917,Z917⟩,⟨Z1765,(R Z5511 u96 96),Z1765,Z1765⟩,⟨Z2623,Z6260,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z363 71),Z3840,(R Z7544 u116 116),(R u71 Z363 71)⟩,⟨(R u23 (R u7 Z1143 7) 23),Z5019,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z1914,(R Z5618 u96 96),Z1914,Z1914⟩,⟨(R u23 Z2838 23),Z6732,(R u23 Z2838 23),(R u23 Z2838 23)⟩⟩,⟨⟨Z546,(R Z4372 u96 96),Z7696,Z546⟩,⟨Z1378,(R Z5302 u127 127),Z1378,Z1378⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z5706 u127 127),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R u121 Z3058 121),Z6887,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z681,Z4736,(R Z7829 u108 108),Z681⟩,⟨(R u23 Z1558 23),Z5410,(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨(R Z2346 u110 110),(R Z5827 u127 127),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3424,Z7053,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R Z7360 u116 116),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),(R Z4882 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1814,Z5549,Z1814,Z1814⟩,⟨(R Z2664 u116 116),Z6408,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),Z3988,Z7590,(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),Z5054,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1969,(R Z5634 u96 96),Z1969,Z1969⟩,⟨(R u64 Z2896 64),Z6772,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z562,(R Z4448 u96 96),Z7753,Z562⟩,⟨Z1400,(R Z5326 u127 127),Z1400,Z1400⟩,⟨Z2230,Z5748,Z2230,Z2230⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z6906,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z777,(R Z4783 u127 127),Z777,Z777⟩,⟨(R u64 Z1625 64),Z5427,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5851 u127 127),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3470,(R Z7102 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3739,(R Z7439 u104 104),(R u84 Z187 84)⟩,⟨Z1058,(R Z4902 u127 127),Z1058,Z1058⟩,⟨Z1830,(R Z5586 u127 127),Z1830,Z1830⟩,⟨Z2735,(R Z6476 u104 104),Z2735,Z2735⟩⟩,⟨⟨Z476,Z4104,Z7615,Z476⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5221 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5650 u96 96),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u121 Z2951 121),Z6822,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z593,Z4548,(R Z7778 u108 108),Z593⟩,⟨(R u84 Z1434 84),(R Z5350 u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2248,Z5776,Z2248,Z2248⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6973,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4812 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,Z5451,Z1706,Z1706⟩,⟨Z2507,(R Z5872 u127 127),Z2507,Z2507⟩,⟨Z3566,Z7173,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R Z7255 u116 116),(R u65 Z27 65)⟩,⟨Z899,Z4843,Z899,Z899⟩,⟨Z1753,(R Z5498 u127 127),Z1753,Z1753⟩,⟨(R (R Z2585 u54 54) u58 58),Z6136,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z295,Z3799,(R Z7518 u108 108),Z295⟩,⟨Z1115,(R Z4985 u96 96),Z1115,Z1115⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z5606 u96 96),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u126 Z2813 126),Z6600,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z517 u3 3),Z4304,(R Z7658 u116 116),(R Z517 u3 3)⟩,⟨Z1363,Z5268,Z1363,Z1363⟩,⟨Z2140,Z5689,Z2140,Z2140⟩,⟨(R u57 Z3020 57),(R Z6864 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z652,Z4702,(R Z7806 u116 116),Z652⟩,⟨Z1498,Z5391,Z1498,Z1498⟩,⟨Z2295,(R Z5806 u127 127),Z2295,Z2295⟩,⟨Z3357,(R Z7018 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3674,(R Z7292 u116 116),(R u1 Z43 1)⟩,⟨(R u84 Z945 84),Z4866,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z5515 u96 96),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2637,(R Z6278 u108 108),Z2637,Z2637⟩⟩,⟨⟨(R Z386 u104 104),Z3860,(R Z7550 u116 116),(R Z386 u104 104)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R Z5028 u127 127),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨Z1922,(R Z5622 u96 96),Z1922,Z1922⟩,⟨Z2854,Z6740,Z2854,Z2854⟩⟩,⟨⟨Z550,Z4404,(R Z7716 u116 116),Z550⟩,⟨Z1385,(R Z5309 u127 127),Z1385,Z1385⟩,⟨Z2194,(R Z5716 u127 127),Z2194,Z2194⟩,⟨Z3071,Z6891,Z3071,Z3071⟩⟩,⟨⟨Z690,Z4746,Z7841,Z690⟩,⟨(R u23 Z1568 23),(R Z5414 u127 127),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2404,Z5835,Z2404,Z2404⟩,⟨Z3430,Z7067,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3716,(R Z7368 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4886,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1818,Z5559,Z1818,Z1818⟩,⟨Z2669,Z6424,Z2669,Z2669⟩⟩,⟨⟨Z450,Z4004,Z7594,Z450⟩,⟨(R u121 Z1268 121),Z5196,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z1975 u110 110),(R Z5638 u96 96),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6791 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z566,(R Z4462 u96 96),(R (R Z7761 u104 104) u116 116),Z566⟩,⟨Z1407,Z5338,Z1407,Z1407⟩,⟨Z2235,Z5754,Z2235,Z2235⟩,⟨(R u126 Z3197 126),Z6920,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z783 u8 8) u15 15),Z4787,(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨(R u1 Z1663 1),(R Z5432 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,(R Z5856 u127 127),Z2454,Z2454⟩,⟨Z3475,Z7137,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3754,(R Z7451 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1073 u87 87),(R Z4936 u127 127),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z1834,(R Z5590 u96 96),Z1834,Z1834⟩,⟨Z2746,(R Z6488 u116 116),Z2746,Z2746⟩⟩,⟨⟨Z481,Z4196,(R (R Z7628 u108 108) u116 116),Z481⟩,⟨Z1319,(R Z5235 u96 96),Z1319,Z1319⟩,⟨(R Z2056 u8 8),Z5656,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u121 Z2955 121),Z6839,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4620 u127 127),(R Z7782 u104 104),(R Z597 u108 108)⟩,⟨(R Z1443 u96 96),Z5356,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2252,Z5781,Z2252,Z2252⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6980 u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4826 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,Z5456,Z1724,Z1724⟩,⟨(R u57 Z2518 57),Z5992,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,(R Z7198 u108 108),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40388 ok40388)
