import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s38866 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473749) (lf 1044909887320358920) (lf 90117)) (node (lf 12148056197) (lf 1117019160485757030) (lf 891802890870751264) (lf 12148056197)) (node (lf 47833655337027) (lf 1116991671688036404) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500738633) (lf 1130514566271811592) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10268844169) (lf 85772108619804) (lf 855760899175350284) (lf 10268844169)) (node (lf 103915460059301) (lf 1035930179077980218) (lf 882806686598234160) (lf 103915460059301)) (node (lf 6375989323) (lf 8412724203990356328502) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 137999715434522) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 1053936877918584843) (lf 999880487445151764) (lf 1812127763)) (node (lf 31339772698647) (lf 8264952078723155656732) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 1035951066443415624) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523604031) (lf 138001057775664) (lf 8523604031) (lf 8523604031))) (node (node (lf 1286173) (lf 9329164360) (lf 738672804677025814) (lf 1286173)) (node (lf 1548469) (lf 837764093523214380) (lf 1548469) (lf 1548469)) (node (lf 1859683) (lf 9150611998930776129622) (lf 1859683) (lf 1859683)) (node (lf 3326247) (lf 6124985639985762959368) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597573) (lf 3391845) (lf 8560181037701221892104) (lf 1597573)) (node (lf 12282355879) (lf 963856092365504540) (lf 1044942872669356064) (lf 12282355879)) (node (lf 8486466157489704943750) (lf 963869284760207412) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630363545429098570) (lf 1103475376589717516) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000834017453136398098442) (lf 112160387719244) (lf 6789167508031340363788) (lf 81000834017453136398098442)) (node (lf 3154468903) (lf 981896879154085964) (lf 8781541992974418231352) (lf 3154468903)) (node (lf 1843407) (lf 1035930175722291258) (lf 1843407) (lf 1843407)) (node (lf 1728691) (lf 138000118136864) (lf 1728691) (lf 1728691))) (node (node (lf 117108257235091) (lf 1116991672695062580) (lf 8191093040436098662420) (lf 117108257235091)) (node (lf 135802505322663) (lf 837755301054070812) (lf 135802505322663) (lf 135802505322663)) (node (lf 1794139) (lf 9150539935839179931724) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 1130512370872401982) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 963886877818667092) (lf 6789149499130388987926) (lf 1302559)) (node (lf 12819292335) (lf 8412634126500250615852) (lf 12819292335) (lf 12819292335)) (node (lf 57731139018789) (lf 9150639022727563657306) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391797) (lf 6789077433839769534472) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 3506539) (lf 7453151215494289850380) (lf 4630585349)) (node (lf 127555698213028) (lf 1035922482496585772) (lf 8191246171619522560036) (lf 127555698213028)) (node (lf 99739700883462732043010058) (lf 1116991672091082804) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726093) (lf 1103472078591655956) (lf 15906726093) (lf 15906726093))) (node (node (lf 385055) (lf 128653062135914) (lf 8560117989505461846028) (lf 385055)) (node (lf 1369121227842879504) (lf 1117010365533585494) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134467) (lf 8412724206189379584058) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 1130496975964553252) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044239291965446) (lf 102259413696523) (lf 882786895388868628) (lf 10256777044239291965446)) (node (lf 12416639157) (lf 8265105201110486532124) (lf 12416639157) (lf 12416639157)) (node (lf 14832853149) (lf 9150611993433217990732) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 1103503967784779846) (lf 3244303) (lf 3244303))) (node (node (lf 53328528777233) (lf 117656804900950) (lf 7453376400973216923670) (lf 53328528777233)) (node (lf 14161584323) (lf 8634058105779951190060) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 1053967665586847844) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506491) (lf 882780298318970888) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3449251) (lf 8781325796003048243212) (lf 1105927)) (node (lf 102815948431523) (lf 100065759264822) (lf 8560172046994641551398) (lf 102815948431523)) (node (lf 182524098199620) (lf 8633995060882726027318) (lf 182524098199620) (lf 182524098199620)) (node (lf 110621361574202983892762670) (lf 1130493676490096662) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695903) (lf 1116978477548142603) (lf 675621311187435540) (lf 1695903)) (node (lf 31339638464533) (lf 126454038773862) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641470487) (lf 112158642372680) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056427) (lf 1103490771497566246) (lf 2056427) (lf 2056427))) (node (node (lf 101715094462601) (lf 112159246352456) (lf 8560172037099036901396) (lf 101715094462601)) (node (lf 1414164371814629402) (lf 9150620974244193681436) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658223678075989245982) (lf 1008922873220038740) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293467) (lf 630578716367486984) (lf 3293467) (lf 3293467))) (node (node (lf 11476983971) (lf 1117015861950873696) (lf 828752495148040218) (lf 11476983971)) (node (lf 55531042086981) (lf 1116987274044571692) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 1103472077786349576) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457353) (lf 7305658325498614562824) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548871) (lf 3424599) (lf 8191183105831576469512) (lf 548871)) (node (lf 8412526040113556504708) (lf 126452293746699) (lf 828755793682972704) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 8412634130898297126964) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257893) (lf 1130531058946473992) (lf 15638257893) (lf 15638257893))) (node (node (lf 221195) (lf 94568201674796) (lf 999876089398689804) (lf 221195)) (node (lf 103915460010125) (lf 112160387203144) (lf 999906875724562480) (lf 103915460010125)) (node (lf 7449862223) (lf 1008906380545622070) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 138001057775642) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 1116987274916986924) (lf 765693303332274196) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 810733703289798684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950551) (lf 1053967664244621384) (lf 16711950551) (lf 16711950551)) (node (lf 1040481) (lf 134703462531120) (lf 1040481) (lf 1040481))) (node (node (lf 18143888187405) (lf 963882479772155980) (lf 855766396733489174) (lf 18143888187405)) (node (lf 12685058205) (lf 8633913990591875072044) (lf 12685058205) (lf 12685058205)) (node (lf 7181492323) (lf 1035945570495938646) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 7010429355525432049672) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 3539301) (lf 8560289124092278980616) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1035913686403563548) (lf 1044946171204288544) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 8412724202890844700724) (lf 57729259970569) (lf 57729259970569)) (node (lf 13355938164155175485482) (lf 1130507969470382092) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 95118293049477) (lf 117657945825366) (lf 8191120057635816423436) (lf 95118293049477)) (node (lf 7449468967) (lf 1117004867975446604) (lf 8560181067388035842110) (lf 7449468967)) (node (lf 123159128408208) (lf 8486421110491804434490) (lf 123159128408208) (lf 123159128408208)) (node (lf 2007253) (lf 134703328296992) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670533) (lf 98965375664180) (lf 6789149498030877360148) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 1116978477548503068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275482) (lf 9150548943038434689100) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211529) (lf 1103490773510832196) (lf 3211529) (lf 3211529))) (node (node (lf 6375612447) (lf 1117009263874179083) (lf 7231889371298733047830) (lf 6375612447)) (node (lf 12752224440) (lf 918828890439909420) (lf 12752224440) (lf 12752224440)) (node (lf 1603338648727093284) (lf 8634103170363527299168) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3522869) (lf 8191029983444245594120) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483200005) (lf 3260783) (lf 675616911664529420) (lf 2483200005)) (node (lf 127555698196616) (lf 819754098428919860) (lf 828753594659766310) (lf 127555698196616)) (node (lf 120410416455883) (lf 9150422830154240180278) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941677) (lf 137998641790996) (lf 1941677) (lf 1941677))) (node (node (lf 1187979) (lf 10201653374) (lf 8191237151226128269324) (lf 1187979)) (node (lf 3691421747) (lf 1035947771264024666) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1008908579568877626) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 1130511269615927332) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615985504407) (lf 954865384912748602) (lf 1071938082557001748) (lf 100615985504407)) (node (lf 12416639129) (lf 8486484144393913319452) (lf 12416639129) (lf 12416639129)) (node (lf 14832804045) (lf 9150639015030982262860) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 1103512763877933126) (lf 3195157) (lf 3195157))) (node (node (lf 1297089471455674384) (lf 1008926172627337306) (lf 8560289131788860375062) (lf 1297089471455674384)) (node (lf 15235342531) (lf 8486511174787770613804) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798918) (lf 1117019159881777254) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277119) (lf 6272631650169745866760) (lf 3277119) (lf 3277119)))) (node (node (node (lf 581639) (lf 3187075) (lf 828739301008424972) (lf 581639)) (node (lf 8633913991695816810658) (lf 981884784526180406) (lf 8560199068592405823526) (lf 8633913991695816810658)) (node (lf 13758980293) (lf 8043735279319965663286) (lf 13758980293) (lf 13758980293)) (node (lf 16040911055) (lf 137998776008726) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140957193) (lf 810742494416699403) (lf 7453160227091591118868) (lf 1140957193)) (node (lf 1387139475112755220) (lf 774704902646890524) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 12618104422856248672326) (lf 116556688949320) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056413) (lf 1130531060959739942) (lf 2056413) (lf 2056413))) (node (node (lf 10268876937) (lf 119856096297032) (lf 8560181044298291658772) (lf 10268876937)) (node (lf 105016045559979) (lf 1116978477951549468) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245099727) (lf 1026937271729553492) (lf 122610245099727) (lf 122610245099727)) (node (lf 3490077) (lf 6272523563778688778248) (lf 3490077) (lf 3490077))) (node (node (lf 1351717) (lf 123153758814219) (lf 909818389160312858) (lf 1351717)) (node (lf 125908377182403) (lf 9150404814656219037748) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 1103475376321282056) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244363) (lf 8781397851398063046664) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3473755) (lf 7453340364479616499720) (lf 286739)) (node (lf 56628540137507) (lf 128652189614186) (lf 108856349163552) (lf 56628540137507)) (node (lf 98531217821735768226848774) (lf 8265096207105371308084) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1908967) (lf 1130484879725854732) (lf 1908967) (lf 1908967))) (node (node (lf 1400971) (lf 100065759813686) (lf 7305649320498383061004) (lf 1400971)) (node (lf 1062944631225090188) (lf 123155503644744) (lf 8191210153817619808312) (lf 1062944631225090188)) (node (lf 1958095) (lf 8634112154473037873206) (lf 1958095) (lf 1958095)) (node (lf 2023651) (lf 134703462531098) (lf 2023651) (lf 2023651))) (node (node (lf 945853788350218387) (lf 837768496066019380) (lf 909808493555613716) (lf 945853788350218387)) (node (lf 105015777091751) (lf 8264961085922410414108) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101239449) (lf 1117019159478976584) (lf 15101239449) (lf 15101239449)) (node (lf 3195139) (lf 138003608223792) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 1026932874555457612) (lf 1044917583901622294) (lf 103914386137229)) (node (lf 69823216705591) (lf 954857684640268332) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789603) (lf 8486511200076538052698) (lf 15369789603) (lf 15369789603)) (node (lf 3506477) (lf 8191020976244990836744) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335443) (lf 3457383) (lf 6051198665889813790732) (lf 1335443)) (node (lf 12416508041) (lf 810742501127651372) (lf 8191102056431446442020) (lf 12416508041)) (node (lf 1477237857281687560) (lf 1008905281033994292) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 129207851638955) (lf 1103492968776024076) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7527046280383705464964) (lf 119856969113690) (lf 882782497342357516) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 1026937273474383956) (lf 8560199086184591867974) (lf 16040452267)) (node (lf 6107619411) (lf 9150539925943575281722) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 134705073340448) (lf 8121147495) (lf 8121147495))) (node (node (lf 7822230220957885309074) (lf 1008906378532012043) (lf 8191102047635353419796) (lf 7822230220957885309074)) (node (lf 9076653868811560468630) (lf 8412634117704157593628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 981896877409255500) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326217) (lf 1103503967650562116) (lf 3326217) (lf 3326217))) (node (node (lf 4228112407) (lf 981902375571374166) (lf 8191183113528157863958) (lf 4228112407)) (node (lf 1540280) (lf 954857687458938924) (lf 1540280) (lf 1540280)) (node (lf 9003074085041039229124) (lf 9150621011627589025888) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178809) (lf 747672307484540936) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11074084997) (lf 3359091) (lf 6272568601973985820684) (lf 11074084997)) (node (lf 58827831877675) (lf 963869286505037876) (lf 7305739406784581795878) (lf 58827831877675)) (node (lf 129207314768067) (lf 1008906378532159542) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 1130525562193559572) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 954848891969896476) (lf 8560181039900245147660) (lf 1695889)) (node (lf 12550840499) (lf 1035951069798908000) (lf 12550840499) (lf 12550840499)) (node (lf 186922681532436) (lf 9150620990736868098106) (lf 186922681532436) (lf 186922681532436)) (node (lf 2039929) (lf 1130525563267301412) (lf 2039929) (lf 2039929))) (node (node (lf 6715326495144419672198) (lf 1008908580441292858) (lf 8560117993903508357140) (lf 6715326495144419672198)) (node (lf 1515673) (lf 8486511165991677591580) (lf 1515673) (lf 1515673)) (node (lf 1826911) (lf 9150548947436481200212) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 1130531063375659082) (lf 3227927) (lf 3227927))) (node (node (lf 2885984291) (lf 1117012563684425818) (lf 3221487642) (lf 2885984291)) (node (lf 1613893) (lf 8486529189186280128556) (lf 1613893) (lf 1613893)) (node (lf 128108608643271) (lf 1103463281693196296) (lf 128108608643271) (lf 128108608643271)) (node (lf 3195205) (lf 7305649318299359805448) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3383707) (lf 909804095509053452) (lf 1630343)) (node (lf 8633913991695749628042) (lf 1053942378564239414) (lf 7305739408983605051434) (lf 8633913991695749628042)) (node (lf 14832738501) (lf 9150539923744552026166) (lf 14832738501) (lf 14832738501)) (node (lf 1958125) (lf 1130512368188047382) (lf 1958125) (lf 1958125))) (node (node (lf 3288473609) (lf 954857688062918700) (lf 738671705165348884) (lf 3288473609)) (node (lf 103916265447573) (lf 8412490002516081475612) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967038103) (lf 1035945568885194824) (lf 14967038103) (lf 14967038103)) (node (lf 2007229) (lf 1130504672948715562) (lf 2007229) (lf 2007229))) (node (node (lf 32437539397651) (lf 125351037042699) (lf 8781559987581718446100) (lf 32437539397651)) (node (lf 1126004373065261234) (lf 8264952087519248678956) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1008928926708908190) (lf 1053958869493825620) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244321) (lf 7305541231908302716936) (lf 3244321) (lf 3244321))) (node (node (lf 10773348927598900822020) (lf 1053967666459263076) (lf 882806686598234138) (lf 10773348927598900822020)) (node (lf 125908377182341) (lf 9150422829054728552500) (lf 125908377182341) (lf 125908377182341)) (node (lf 8781695141208057757862) (lf 1103483072902791176) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375437) (lf 7305676339897124077576) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 8191237149027105013768) (lf 1106053)) (node (lf 10847144912193109417990) (lf 819740904289386524) (lf 999900278654697504) (lf 10847144912193109417990)) (node (lf 963883583311200390) (lf 954862085505450036) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16712016101) (lf 137998104789004) (lf 16712016101) (lf 16712016101))) (node (node (lf 42334217805837) (lf 10201653320) (lf 6789149493632830849036) (lf 42334217805837)) (node (lf 3288719403) (lf 136349643374664) (lf 8781532985775163473976) (lf 3288719403)) (node (lf 14966972615) (lf 1053942376819408950) (lf 14966972615) (lf 14966972615)) (node (lf 2056403) (lf 138004279394330) (lf 2056403) (lf 2056403))) (node (node (lf 46732801187861) (lf 963869282075574283) (lf 6272631656766815633428) (lf 46732801187861)) (node (lf 105015642841255) (lf 837755297430192156) (lf 105015642841255) (lf 105015642841255)) (node (lf 123159665344664) (lf 136347898544200) (lf 123159665344664) (lf 123159665344664)) (node (lf 3260675) (lf 1103490772705525816) (lf 3260675) (lf 3260675))) (node (node (lf 120958896808084) (lf 1117004867103031372) (lf 6789140491931134230550) (lf 120958896808084)) (node (lf 96114251522628260181950494) (lf 1116987273641525292) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772442819) (lf 1026940570264436826) (lf 15772442819) (lf 15772442819)) (node (lf 3244337) (lf 675614713043927048) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3359083) (lf 6789068428839538032652) (lf 1089541)) (node (lf 15637880997) (lf 963864888458526764) (lf 909817289648767012) (lf 15637880997)) (node (lf 50032947060803) (lf 9150620987438333214772) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224435015574619766954) (lf 1130534357749841932) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 253969) (lf 125354527252580) (lf 7231952416195958210572) (lf 253969)) (node (lf 1071961176664260774) (lf 116558434123860) (lf 8781695125257353756746) (lf 1071961176664260774)) (node (lf 14698586323) (lf 963872583295090746) (lf 14698586323) (lf 14698586323)) (node (lf 8523800663) (lf 134706147213344) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 1116992771199516683) (lf 6789167512429386874900) (lf 1237015)) (node (lf 1405189058262908980) (lf 8634031075386093895708) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1126021967331868874) (lf 9150593979034708475980) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260685) (lf 1103512763743715396) (lf 3260685) (lf 3260685))) (node (node (lf 14966579351) (lf 1008923973604081750) (lf 7453367393773962166294) (lf 14966579351)) (node (lf 5033746499) (lf 9150548925446248644652) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041038983332) (lf 1117015861346893920) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359035) (lf 909801896485797896) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3539315) (lf 7305586270103599759372) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 1035926880543096884) (lf 8781478932684030279718) (lf 90068884478223274941366282)) (node (lf 8634058123378647646346) (lf 7822338321638029361206) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826438324303) (lf 1130534358286712852) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302663) (lf 1008892084880637963) (lf 8781559983183671934988) (lf 1302663)) (node (lf 12550824099) (lf 1117018062114979940) (lf 12550824099) (lf 12550824099)) (node (lf 14832803989) (lf 1116994970625966138) (lf 14832803989) (lf 14832803989)) (node (lf 16712130793) (lf 1103483074916057126) (lf 16712130793) (lf 16712130793))) (node (node (lf 7896026205551422750854) (lf 1116994970222805003) (lf 7453340371076686266388) (lf 7896026205551422750854)) (node (lf 1531963) (lf 8486529180390187106332) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 8412724220483030745172) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 1103512765488545886) (lf 3162395) (lf 3162395))) (node (node (lf 11208532131) (lf 1026943867054456843) (lf 111055640723482) (lf 11208532131)) (node (lf 46734412161093) (lf 9150620983040286703660) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805324288199) (lf 134699301421064) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260743) (lf 747672308155727880) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205138888510980100) (lf 112159246352395) (lf 738667307118886924) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 954865385785163834) (lf 8191246174918057443370) (lf 24741897609229)) (node (lf 15906480269) (lf 963870384271835190) (lf 15906480269) (lf 15906480269)) (node (lf 974947) (lf 1103509462121775126) (lf 974947) (lf 974947))) (node (node (lf 1187977) (lf 981879286095626284) (lf 855765297221812244) (lf 1187977)) (node (lf 1499191) (lf 774704906270769180) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 1008926169741606984) (lf 135804653068487) (lf 135804653068487)) (node (lf 1126034063100707004) (lf 1130514568553513002) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 85231410240267290920763402) (lf 136348502523976) (lf 855766396733440022) (lf 85231410240267290920763402)) (node (lf 1548475) (lf 810742499382820908) (lf 1548475) (lf 1548475)) (node (lf 6510338081) (lf 9150566962934502342742) (lf 6510338081) (lf 6510338081)) (node (lf 3211559) (lf 5534689829625983565832) (lf 3211559) (lf 3211559))) (node (node (lf 125905692565667) (lf 125352782102539) (lf 891820483057057818) (lf 125905692565667)) (node (lf 1026937276495052932) (lf 963869282075738164) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908841) (lf 1130511267736879112) (lf 1908841) (lf 1908841)) (node (lf 3539277) (lf 828737101985349640) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 7231952413996934955016) (lf 155653)) (node (lf 15369412773) (lf 1117019159478976523) (lf 828753594659684384) (lf 15369412773)) (node (lf 56629748359235) (lf 98964502806580) (lf 56629748359235) (lf 56629748359235)) (node (lf 13282196222757368004680) (lf 1103503963624030216) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 684626317392527492) (lf 85772107743243) (lf 882782497342226444) (lf 684626317392527492)) (node (lf 95119232770189) (lf 1053944577587494970) (lf 891813885987192880) (lf 95119232770189)) (node (lf 7449731147) (lf 8486511180285328752694) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 137999849668634) (lf 679987) (lf 679987))) (node (node (lf 3422740499) (lf 1053936880133685292) (lf 1044916484389945364) (lf 3422740499)) (node (lf 30239992635415) (lf 8412526031313100505116) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101255893) (lf 1117015860944044104) (lf 15101255893) (lf 15101255893)) (node (lf 69826438225983) (lf 138001460478000) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888236565) (lf 954875280248963148) (lf 747680004065984534) (lf 18143888236565)) (node (lf 1548461) (lf 7896044227642150830124) (lf 1548461) (lf 1548461)) (node (lf 6913040483) (lf 1026938371241181270) (lf 6913040483) (lf 6913040483)) (node (lf 3162411) (lf 6272559592575707807752) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1138823) (lf 3424613) (lf 8781541966586139164680) (lf 1138823)) (node (lf 15503581351) (lf 981870490875019292) (lf 909835981346619424) (lf 15503581351)) (node (lf 57729259987013) (lf 8265123228703135580212) (lf 57729259987013) (lf 57729259987013)) (node (lf 1630363545429098538) (lf 1130496974353940492) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 95117487743109) (lf 116558434197588) (lf 7010528436916257636364) (lf 95117487743109)) (node (lf 4228243499) (lf 1026932875427872844) (lf 8560199078488010473528) (lf 4228243499)) (node (lf 1843405) (lf 1116994970222919738) (lf 1843405) (lf 1843405)) (node (lf 9224480056518695862450) (lf 16442064928) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108525670547) (lf 1116991671687872523) (lf 8560027921910960783380) (lf 117108525670547)) (node (lf 135802505322647) (lf 918820090991411228) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909905947) (lf 954875279644983372) (lf 52232909905947) (lf 52232909905947)) (node (lf 3449251) (lf 1130514569895690302) (lf 3449251) (lf 3449251))) (node (node (lf 2214846491) (lf 981901276059746388) (lf 7231871356900223533078) (lf 2214846491)) (node (lf 12819292319) (lf 8486421102795223040044) (lf 12819292319) (lf 12819292319)) (node (lf 1603338648727339076) (lf 1053962168028708954) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3424565) (lf 7231799291609604079624) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409392645) (lf 3539307) (lf 8191020978444014092300) (lf 1409392645)) (node (lf 127554490237064) (lf 1053936881006100524) (lf 8560181053094384680996) (lf 127554490237064)) (node (lf 99740291179273090748661770) (lf 7527109351664846848054) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726061) (lf 1103473178103300116) (lf 15906726061) (lf 15906726061))) (node (node (lf 647199) (lf 136349643374599) (lf 7231979437793722482700) (lf 647199)) (node (lf 167129056133136) (lf 117657945751638) (lf 167129056133136) (lf 167129056133136)) (node (lf 14430134419) (lf 8486511182484352008250) (lf 14430134419) (lf 14430134419)) (node (lf 16712130791) (lf 134701180649508) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279781031942) (lf 102263910105146) (lf 891794094777827348) (lf 84023517546408279781031942)) (node (lf 1515703) (lf 9150548916650155622428) (lf 1515703) (lf 1515703)) (node (lf 15101305045) (lf 1026932873683042380) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 1130525565549002822) (lf 3260687) (lf 3260687))) (node (node (lf 1297054836638056464) (lf 117657073336406) (lf 8191246163922941165590) (lf 1297054836638056464)) (node (lf 15235326147) (lf 9150566939844758159404) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 1117018060370149476) (lf 56631493189671) (lf 56631493189671)) (node (lf 3522875) (lf 891787497707929608) (lf 3522875) (lf 3522875)))) (node (node (node (lf 73735) (lf 3473785) (lf 738667307118837772) (lf 73735)) (node (lf 129205167038635) (lf 918834389742878774) (lf 7453376409769309945894) (lf 129205167038635)) (node (lf 182524098199564) (lf 9150503894947532996662) (lf 182524098199564) (lf 182524098199564)) (node (lf 16040943847) (lf 1130494776001740822) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695919) (lf 1116978478823964700) (lf 6789077440436839301140) (lf 1695919)) (node (lf 1387139475112869924) (lf 1117021360649863274) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 47834326425623) (lf 1008922871206674504) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056411) (lf 1130512369261789222) (lf 2056411) (lf 2056411))) (node (node (lf 10268893321) (lf 112159514787912) (lf 8781532965983954173972) (lf 10268893321)) (node (lf 1414164371814563866) (lf 1035913684658733084) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025195735) (lf 8486529211176512684116) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326235) (lf 630578716770140168) (lf 3326235) (lf 3326235))) (node (node (lf 12013887651) (lf 1117015860944044043) (lf 891802890870751258) (lf 12013887651)) (node (lf 97926090784102505085681668) (lf 819754093060210740) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127008828350631) (lf 1130493675550572552) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490121) (lf 7453232278088559411208) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 155659) (lf 3490135) (lf 8560117987306438590472) (lf 155659)) (node (lf 1368103) (lf 126453166358630) (lf 909820588183601184) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 8486421107193269551156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835916005) (lf 1103512759717183496) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 352267) (lf 98966248153140) (lf 1044912086343483404) (lf 352267)) (node (lf 130303739076749) (lf 116558433779784) (lf 1044942872669356080) (lf 130303739076749)) (node (lf 1695947) (lf 8486529194683838267446) (lf 1695947) (lf 1695947)) (node (lf 2007251) (lf 138001460477978) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 94566456066055) (lf 855765297221861396) (lf 14161191059)) (node (lf 105015777091763) (lf 7527091322972686172188) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101255833) (lf 1117018059967332424) (lf 15101255833) (lf 15101255833)) (node (lf 991329) (lf 138001997414448) (lf 991329) (lf 991329))) (node (node (lf 1279039888305635340) (lf 1008918473160097803) (lf 882787994900365334) (lf 1279039888305635340)) (node (lf 12684992669) (lf 9150422824656682041388) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 9150639020528540401750) (lf 15504023779) (lf 15504023779)) (node (lf 3375405) (lf 7231790284410349322248) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3359079) (lf 5534689831825006821388) (lf 1204363)) (node (lf 12416508069) (lf 1053928084913078300) (lf 1044957166320730144) (lf 12416508069)) (node (lf 1477237857281687620) (lf 8486511179185817124916) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 131407411962059) (lf 1103489670241091596) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112711552966797) (lf 117657945423883) (lf 8560054939110678544396) (lf 112711552966797)) (node (lf 7449600047) (lf 112160387612748) (lf 8191246189211708604484) (lf 7449600047)) (node (lf 1728595) (lf 9150503897146556252218) (lf 1728595) (lf 1728595)) (node (lf 2007221) (lf 134703462531104) (lf 2007221) (lf 2007221))) (node (node (lf 117110136348821) (lf 837769595577647158) (lf 7231871355800711905300) (lf 117110136348821)) (node (lf 9076653869361651925142) (lf 85770363273244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224209946) (lf 963882478899740748) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227913) (lf 1130512371275055172) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 1117009265149542484) (lf 882787994900496406) (lf 2080595991)) (node (lf 12752224440) (lf 8265096202707324796972) (lf 12752224440) (lf 12752224440)) (node (lf 128108474425541) (lf 9150612004428334268512) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359031) (lf 8559964864919107715080) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 675616912067182604) (lf 4630683653)) (node (lf 1400875) (lf 98966247637044) (lf 891803990382477350) (lf 1400875)) (node (lf 120410282221763) (lf 837769594705231926) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676941) (lf 1103483073708097556) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187975) (lf 10201579531) (lf 8560172032700990390284) (lf 1187975)) (node (lf 3959857203) (lf 1053962169773539418) (lf 3959857203) (lf 3959857203)) (node (lf 186922681647172) (lf 8486529196882861523002) (lf 186922681647172) (lf 186922681647172)) (node (lf 16577781943) (lf 1130512369127571492) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782161559) (lf 963872580610506763) (lf 7231952420594004721684) (lf 118209782161559)) (node (lf 1515701) (lf 9150566931048665137180) (lf 1515701) (lf 1515701)) (node (lf 14832803997) (lf 1053954471447314508) (lf 14832803997) (lf 14832803997)) (node (lf 3227925) (lf 1130534361642156102) (lf 3227925) (lf 3227925))) (node (node (lf 1297089471455658000) (lf 1026940571136852058) (lf 90162369658906) (lf 1297089471455658000)) (node (lf 14161633475) (lf 8634085127377715462188) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 1117021358905032810) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309887) (lf 738665108900970504) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122439) (lf 3219847) (lf 855760899175301132) (lf 1122439)) (node (lf 8633859947400709554314) (lf 1008906382290452534) (lf 8781559997477323096102) (lf 8633859947400709554314)) (node (lf 14832738507) (lf 8265096208204882935862) (lf 14832738507) (lf 14832738507)) (node (lf 16040911023) (lf 1103489670912180246) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731789) (lf 837764098019508268) (lf 8191029990041315360788) (lf 2214731789)) (node (lf 103915996995733) (lf 7895981168451274506268) (lf 103915996995733) (lf 103915996995733)) (node (lf 12618104422856248672278) (lf 981902372551442504) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056381) (lf 1130534359494672422) (lf 2056381) (lf 2056381))) (node (node (lf 12416393365) (lf 123154362794056) (lf 8781541973183208931348) (lf 12416393365)) (node (lf 103916399648939) (lf 810742495758942252) (lf 103916399648939) (lf 103916399648939)) (node (lf 1008928926708973774) (lf 9150621005030519259220) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3522845) (lf 630578717843881992) (lf 3522845) (lf 3522845))) (node (node (lf 55528894275619) (lf 123154631475296) (lf 999890383049900058) (lf 55528894275619)) (node (lf 125908377247941) (lf 819754096684089396) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805189808295) (lf 1130496974085505032) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260747) (lf 765686706665242632) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548883) (lf 3490139) (lf 8781505937789120135176) (lf 548883)) (node (lf 56628540203047) (lf 136347898544139) (lf 127550328537120) (lf 56628540203047)) (node (lf 98531217821735768159698950) (lf 8412670159695316156468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016103) (lf 1103464381473275916) (lf 16712016103) (lf 16712016103))) (node (node (lf 1663115) (lf 102264783036474) (lf 7453223273088327909388) (lf 1663115)) (node (lf 1062952877763674252) (lf 125354526933064) (lf 7305793459875714990136) (lf 1062952877763674252)) (node (lf 13893198023) (lf 9150620988537844842550) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 138001997414426) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 98960878764043) (lf 999880487445200916) (lf 1220629)) (node (lf 105015777091735) (lf 8486322014807327686684) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711852185) (lf 126452293746760) (lf 16711852185) (lf 16711852185)) (node (lf 3219847) (lf 138004279394352) (lf 3219847) (lf 3219847))) (node (node (lf 121506572181645) (lf 1035940073810214988) (lf 6125057705276382412822) (lf 121506572181645)) (node (lf 11732412989545260630046) (lf 963864884029227052) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772475619) (lf 9150593986731289870426) (lf 15772475619) (lf 15772475619)) (node (lf 3522861) (lf 8559955857719852957704) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3506535) (lf 6124985642184786214924) (lf 1597587)) (node (lf 15637880999) (lf 94568201125932) (lf 7453250307880231714852) (lf 15637880999)) (node (lf 1477237857281671176) (lf 8486529193584326639668) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 9224444023324234498250) (lf 1103503963892465676) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 7527046286980976582794) (lf 123155503964256) (lf 891789696731316236) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 1035944472729141332) (lf 8781560015069509140550) (lf 12819226791)) (node (lf 5839151171) (lf 954865384040333370) (lf 5839151171) (lf 5839151171)) (node (lf 8121147479) (lf 138003608223776) (lf 8121147479) (lf 8121147479))) (node (node (lf 7822230218758660702340) (lf 1008906381418037302) (lf 8560036929110215540756) (lf 7822230218758660702340)) (node (lf 1515577) (lf 9150503880653881835548) (lf 1515577) (lf 1515577)) (node (lf 1126021967399051474) (lf 8412724216084984234060) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3178765) (lf 1130525565414785092) (lf 3178765) (lf 3178765))) (node (node (lf 6375596055) (lf 981902375839809622) (lf 8560117995003019984918) (lf 6375596055)) (node (lf 1597507) (lf 8043744281021662281772) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 1035951068054077536) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227961) (lf 765686706262458376) (lf 3227961) (lf 3227961)))) (node (node (node (lf 13221568645) (lf 3391859) (lf 675616913140924428) (lf 13221568645)) (node (lf 32438747488291) (lf 981883685014552628) (lf 7453313359374526644262) (lf 32438747488291)) (node (lf 8043708269824413548682) (lf 1026920777310076982) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324327) (lf 1103509461987557396) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302667) (lf 963856087935844363) (lf 8781541968785162420236) (lf 1302667)) (node (lf 12550856883) (lf 1053965468308422752) (lf 12550856883) (lf 12550856883)) (node (lf 14295916741) (lf 1035930177333149754) (lf 14295916741) (lf 14295916741)) (node (lf 8121147449) (lf 1130534359360454692) (lf 8121147449) (lf 8121147449))) (node (node (lf 7895918115861830975622) (lf 1026922976333217803) (lf 8781478922788425629716) (lf 7895918115861830975622)) (node (lf 2039993) (lf 8634085118581622439964) (lf 2039993) (lf 2039993)) (node (lf 53332690034775) (lf 963886876946251860) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 1130534361910591562) (lf 3277079) (lf 3277079))) (node (node (lf 2886000675) (lf 119855223881739) (lf 104457765650458) (lf 2886000675)) (node (lf 46734143692867) (lf 9150611975841031946284) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108608643239) (lf 1130484879457419272) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162439) (lf 8191093033839028895752) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 3473791) (lf 999876089398640652) (lf 1122313)) (node (lf 1417261) (lf 1116992773347541046) (lf 7453313361573549899818) (lf 1417261)) (node (lf 15906480325) (lf 954863185017077814) (lf 15906480325) (lf 15906480325)) (node (lf 1958121) (lf 1130514567211335702) (lf 1958121) (lf 1958121))) (node (node (lf 3288604689) (lf 963864887317676076) (lf 747678904554307604) (lf 3288604689)) (node (lf 101716973625493) (lf 8486276978811053899804) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430036119) (lf 1053959967663112264) (lf 14430036119) (lf 14430036119)) (node (lf 1941725) (lf 1130507971483648042) (lf 1941725) (lf 1941725))) (node (node (lf 50031738724379) (lf 126453166161992) (lf 8560289130689348747284) (lf 50031738724379)) (node (lf 1126004373065261226) (lf 8412526040109193527340) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1008928926440472734) (lf 1117009264277127252) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277089) (lf 7453115184498247565320) (lf 3277089) (lf 3277089))) (node (node (lf 11611185315) (lf 1117018060974129252) (lf 891813885987192858) (lf 11611185315)) (node (lf 1026937276964839618) (lf 837768495193604148) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9076843046387410583718) (lf 1130504670667014152) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440973) (lf 7453250292487068925960) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138821) (lf 3342687) (lf 8560172030501967134728) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 85772108103708) (lf 1044936275599491104) (lf 88859811120685952352403462)) (node (lf 1035941177349128326) (lf 8043744285419708792884) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2040041) (lf 1103472078054785036) (lf 2040041) (lf 2040041))) (node (node (lf 80999653353768227677749252) (lf 10201686088) (lf 7231871351402665394188) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 10201579592) (lf 7453376419664914595896) (lf 3288719399)) (node (lf 16040714439) (lf 1116992771602710582) (lf 16040714439) (lf 16040714439)) (node (lf 2056371) (lf 138004682096666) (lf 2056371) (lf 2056371))) (node (node (lf 10182836931262867980292) (lf 981883683873701940) (lf 738671705970737172) (lf 10182836931262867980292)) (node (lf 105015642841239) (lf 8264979100320919928860) (lf 105015642841239) (lf 105015642841239)) (node (lf 136353804877976) (lf 8265096220299510841420) (lf 136353804877976) (lf 136353804877976)) (node (lf 3285391) (lf 1130534360702631992) (lf 3285391) (lf 3285391))) (node (node (lf 120958896808076) (lf 112159515197516) (lf 7231862349700968775702) (lf 120958896808076)) (node (lf 12819325111) (lf 94566456295468) (lf 12819325111) (lf 12819325111)) (node (lf 15772442787) (lf 8634112174264247173210) (lf 15772442787) (lf 15772442787)) (node (lf 3260721) (lf 6124994647185017716744) (lf 3260721) (lf 3260721)))) (node (node (node (lf 872488965) (lf 3391851) (lf 7010429357724455305228) (lf 872488965)) (node (lf 15637717129) (lf 981879286968041516) (lf 1044925280483147812) (lf 15637717129)) (node (lf 58829979623499) (lf 1035926878798266420) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444022773874507946) (lf 137998641610772) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 385041) (lf 126454038847590) (lf 7305739392490930634764) (lf 385041)) (node (lf 1369121227842879504) (lf 981902376712224854) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916739) (lf 8265123232001670463546) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 138004682096672) (lf 8523800631) (lf 8523800631))) (node (node (lf 47832446984211) (lf 1116992772475125814) (lf 7231889370199221420052) (lf 47832446984211)) (node (lf 171531867463734) (lf 9150539909450900865052) (lf 171531867463734) (lf 171531867463734)) (node (lf 15101305051) (lf 1008918475173527628) (lf 15101305051) (lf 15101305051)) (node (lf 3293453) (lf 1130534361507938372) (lf 3293453) (lf 3293453))) (node (node (lf 14966841503) (lf 1026938371845161046) (lf 8191237156723686408214) (lf 14966841503)) (node (lf 6644392003) (lf 963864886713696300) (lf 6644392003) (lf 6644392003)) (node (lf 1892455) (lf 9150621013826612281444) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 1044909887320178696) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 7453160222693544607756) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 1053941279052611636) (lf 8191210143922015158310) (lf 90068884532267570048622602)) (node (lf 8634058124478159274122) (lf 8265060179407863906358) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503516619794991923246) (lf 137998775828502) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433735) (lf 1026906486007955484) (lf 8560289126291302236172) (lf 1433735)) (node (lf 12550824083) (lf 125354527146084) (lf 12550824083) (lf 12550824083)) (node (lf 14295802005) (lf 1008918473160097864) (lf 14295802005) (lf 14295802005)) (node (lf 16712130745) (lf 1130504672680280102) (lf 16712130745) (lf 16712130745))) (node (node (lf 84122774184073) (lf 1116994971498381370) (lf 7305793440084505690132) (lf 84122774184073)) (node (lf 34638576050203) (lf 9150611967044938924060) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451407) (lf 8486511196778003169364) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195163) (lf 1130534363252768862) (lf 3195163) (lf 3195163))) (node (node (lf 11476967587) (lf 1035951068658057312) (lf 127550328406042) (lf 11476967587)) (node (lf 55530505183301) (lf 1035922480751755308) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288167) (lf 137997836304392) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293511) (lf 6789149491433807593480) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188989885118226438) (lf 117656804573195) (lf 747674506507845644) (lf 1188989885118226438)) (node (lf 26941055082509) (lf 963872585039921210) (lf 8560181056392919564330) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 8265123229802647207990) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 1103512760656707606) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 1026915282100977708) (lf 882786895388688404) (lf 1204243)) (node (lf 31339772796967) (lf 7527082315773431414812) (lf 31339772796967) (lf 31339772796967)) (node (lf 122609976533143) (lf 1117012562409111624) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800671) (lf 1130525563669954602) (lf 8523800671) (lf 8523800671))) (node (node (lf 85232590831888008332066826) (lf 136348770959432) (lf 882787994900316182) (lf 85232590831888008332066826)) (node (lf 12685107381) (lf 7527091331768779194412) (lf 12685107381) (lf 12685107381)) (node (lf 15101321437) (lf 981902374967394390) (lf 15101321437) (lf 15101321437)) (node (lf 3227943) (lf 666607513386516488) (lf 3227943) (lf 3227943))) (node (node (lf 12148121765) (lf 125353654730852) (lf 909835981346619418) (lf 12148121765)) (node (lf 8412670172895966150788) (lf 1008905279020531764) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755045) (lf 1103490769484300296) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375445) (lf 882780298319101960) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 7305739390291907379208) (lf 286725)) (node (lf 15369281669) (lf 1117019160754192486) (lf 882796790993436704) (lf 15369281669)) (node (lf 47834058006599) (lf 7822338320538517733428) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361843598311524) (lf 1130525561388253192) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1138699) (lf 85772108652572) (lf 891789696731185164) (lf 1138699)) (node (lf 130303739125925) (lf 1116994972370796602) (lf 909828284765110320) (lf 130303739125925)) (node (lf 6375989319) (lf 8634085132875273601078) (lf 6375989319) (lf 6375989319)) (node (lf 1666396739890462770) (lf 138000118136858) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5570224147) (lf 1116987274648551468) (lf 738671705165398036) (lf 5570224147)) (node (lf 34638307581975) (lf 8486313007608072929308) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711868629) (lf 123153758814280) (lf 16711868629) (lf 16711868629)) (node (lf 14093884494345342271550) (lf 134703328297008) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 18143888236557) (lf 963882479503720524) (lf 82466593570838) (lf 18143888236557)) (node (lf 1548445) (lf 8043618180232095678508) (lf 1548445) (lf 1548445)) (node (lf 7181475939) (lf 8634112172065223917654) (lf 7181475939) (lf 7181475939)) (node (lf 3195179) (lf 666607514862911496) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204359) (lf 3457381) (lf 8191264170624869285896) (lf 1204359)) (node (lf 15503646887) (lf 1008892088639291420) (lf 999907975236206624) (lf 15503646887)) (node (lf 40136939708425) (lf 9150566944242804670516) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545428901930) (lf 134699570036748) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 95118293082253) (lf 116558433779723) (lf 7305676342096147333132) (lf 95118293082253)) (node (lf 7449468971) (lf 1035940074682630220) (lf 8560289150480558047288) (lf 7449468971)) (node (lf 1679505) (lf 102263037689914) (lf 1679505) (lf 1679505)) (node (lf 2040053) (lf 16844718112) (lf 2040053) (lf 2040053))) (node (node (lf 117108525703317) (lf 1116991672963498036) (lf 6272640663966070390804) (lf 117108525703317)) (node (lf 135801968320663) (lf 963856087936204828) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909840411) (lf 8412679180088710447180) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 1130525565012131902) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 1008922873824018516) (lf 7305658333195195957270) (lf 2214846487)) (node (lf 860289795624386718) (lf 8633995055385167888428) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1603338648727339044) (lf 1117012562812010586) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3473717) (lf 7305586267904576503816) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 8559955859918876213260) (lf 2483134469)) (node (lf 1044936279761125512) (lf 1116987275789402156) (lf 8560289139485441769508) (lf 1044936279761125512)) (node (lf 99740291233317385855918090) (lf 8264979114614571089974) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1941733) (lf 1130494775867523092) (lf 1941733) (lf 1941733))) (node (node (lf 647215) (lf 136349643497592) (lf 8191210129628363997196) (lf 647215)) (node (lf 167129056116752) (lf 1008926173499752538) (lf 167129056116752) (lf 167129056116752)) (node (lf 14698569923) (lf 8634085135074296856634) (lf 14698569923) (lf 14698569923)) (node (lf 16712130775) (lf 137999715532836) (lf 16712130775) (lf 16712130775))) (node (node (lf 100615582834835) (lf 918836587893719098) (lf 909808493555744788) (lf 100615582834835)) (node (lf 12416639129) (lf 963856090620674076) (lf 12416639129) (lf 12416639129)) (node (lf 15101305037) (lf 9150621000632472748108) (lf 15101305037) (lf 15101305037)) (node (lf 3293455) (lf 1103509465343000646) (lf 3293455) (lf 3293455))) (node (node (lf 10625756950164884652048) (lf 1008926172358901850) (lf 8560181045397803286550) (lf 10625756950164884652048)) (node (lf 13624729795) (lf 981879285223211052) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 9150639029324633423974) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162431) (lf 909801896485847048) (lf 3162431) (lf 3162431)))) (node (node (node (lf 188423) (lf 3506553) (lf 747674506507796492) (lf 188423)) (node (lf 102816082649251) (lf 954863186761908278) (lf 8191246172719034187814) (lf 102816082649251)) (node (lf 1495237412451287052) (lf 918834387998048310) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040943823) (lf 1130496975025029142) (lf 16040943823) (lf 16040943823))) (node (node (lf 7600842271574581133446) (lf 85770362912779) (lf 7231799298206673846292) (lf 7600842271574581133446)) (node (lf 1387139475112869908) (lf 128653062029418) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 65427317907527) (lf 1053958868151468104) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056379) (lf 1130514568285077542) (lf 2056379) (lf 2056379))) (node (node (lf 12416393367) (lf 117656804573256) (lf 7453376399873705295892) (lf 12416393367)) (node (lf 1414162721943142426) (lf 9150638988642703196188) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195727) (lf 8634103163766457532500) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375389) (lf 6051162634893771505672) (lf 3375389) (lf 3375389))) (node (node (lf 15235113123) (lf 1117015862219309152) (lf 828753594659684378) (lf 15235113123)) (node (lf 117111747289283) (lf 8264961099116549947444) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941383) (lf 1103473177297993736) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162443) (lf 8191102041038283653128) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286731) (lf 3359067) (lf 8781478916191355863048) (lf 286731)) (node (lf 30239724199971) (lf 1117021358502264843) (lf 101158828245024) (lf 30239724199971)) (node (lf 98531217785703672605851654) (lf 9150503893848021368884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257893) (lf 1130534357481406472) (lf 15638257893) (lf 15638257893))) (node (node (lf 614411) (lf 98966248185908) (lf 6789140486433576091660) (lf 614411)) (node (lf 846771849111306380) (lf 117657945423944) (lf 999907975236206640) (lf 846771849111306380)) (node (lf 1695943) (lf 9150611981338590085174) (lf 1695943) (lf 1695943)) (node (lf 2007219) (lf 134703328296986) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 94566456066059) (lf 882786895388737556) (lf 12013723795)) (node (lf 101717107957927) (lf 7822239228152575868956) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711868569) (lf 125352782102600) (lf 16711868569) (lf 16711868569)) (node (lf 3162371) (lf 138002265882672) (lf 3162371) (lf 3162371))) (node (node (lf 1279038238836817932) (lf 1026932874287022156) (lf 891795194289324054) (lf 1279038238836817932)) (node (lf 1564735) (lf 837764097147093036) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 1117010363788755030) (lf 15772459235) (lf 15772459235)) (node (lf 3440941) (lf 7305577260705321746440) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3408231) (lf 666609712409772044) (lf 1335435)) (node (lf 11208532105) (lf 1116978479696379932) (lf 6789149506826970382372) (lf 11208532105)) (node (lf 1477220814650114056) (lf 8634085131775761973300) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 131407411962027) (lf 1103490769752735756) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 6346382602072256233604) (lf 119856969080922) (lf 8781415867995595816972) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 963886878691082324) (lf 8560181070686570725444) (lf 11745452199)) (node (lf 5839167571) (lf 918836587021303866) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 138001997414432) (lf 2023543) (lf 2023543))) (node (node (lf 6641530511650192507012) (lf 981884783653765174) (lf 7305658332095684329492) (lf 6641530511650192507012)) (node (lf 9076626847213796245654) (lf 7896125283639350624284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558295504352788506) (lf 8486484170782192386124) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260681) (lf 1103492972534120516) (lf 3260681) (lf 3260681))) (node (node (lf 4228112411) (lf 116556688949259) (lf 7231952421693516349462) (lf 4228112411)) (node (lf 1556668) (lf 8634031084182186917932) (lf 1556668) (lf 1556668)) (node (lf 125909316706469) (lf 1026943868799320160) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408183) (lf 8781325793804024987656) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 6051207673089068548108) (lf 9463472261)) (node (lf 32438747504683) (lf 918833290231250996) (lf 7010591501604692099110) (lf 32438747504683)) (node (lf 129206375243971) (lf 918834384642572342) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906676909) (lf 1103489670777962516) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302673) (lf 837755301926486044) (lf 7453376395475658784780) (lf 1302673)) (node (lf 3959873587) (lf 1117012564556841050) (lf 3959873587) (lf 3959873587)) (node (lf 186922681647124) (lf 9150611983537613340730) (lf 186922681647124) (lf 186922681647124)) (node (lf 16577650871) (lf 1130514568150859812) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615985488019) (lf 963872584167505978) (lf 7305739396888977145876) (lf 100615985488019)) (node (lf 16711622837) (lf 981870489130188828) (lf 16711622837) (lf 16711622837)) (node (lf 14832738461) (lf 1117004866230616140) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 1103503968053215306) (lf 3162391) (lf 3162391))) (node (node (lf 1335331) (lf 1117012563415990362) (lf 91262015504410) (lf 1335331)) (node (lf 15235375299) (lf 9150593961442522431532) (lf 15235375299) (lf 15235375299)) (node (lf 108203214755541699262988326) (lf 1103458883646619656) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3350935) (lf 6789140484234552836104) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 3416479) (lf 882782497342177292) (lf 1237127)) (node (lf 8633913991695816810634) (lf 1026920780799967286) (lf 1044928579018031146) (lf 8633913991695816810634)) (node (lf 13758980237) (lf 8486457137089800208438) (lf 13758980237) (lf 13758980237)) (node (lf 1076488969238724782) (lf 1130511268676403222) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3288473613) (lf 94567328710700) (lf 8559964871516177481748) (lf 3288473613)) (node (lf 99517816152213) (lf 8043555121041219354652) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967038151) (lf 1008923970718318664) (lf 14967038151) (lf 14967038151)) (node (lf 2007277) (lf 134701583302698) (lf 2007277) (lf 2007277))) (node (node (lf 12416393353) (lf 123151745351691) (lf 8191264177221939052564) (lf 12416393353)) (node (lf 105015911276715) (lf 7527082324569524437036) (lf 105015911276715) (lf 105015911276715)) (node (lf 8265145767599913156766) (lf 1035944470984310868) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178785) (lf 6789032397843495747592) (lf 3178785) (lf 3178785))) (node (node (lf 55528894341157) (lf 1035953267681312868) (lf 891806189405683738) (lf 55528894341157)) (node (lf 117111747289221) (lf 837768491569725492) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266394310) (lf 134699301601288) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293515) (lf 6789167505832317108232) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548899) (lf 3539291) (lf 7305793433487435923464) (lf 548899)) (node (lf 10846928735012479320070) (lf 136348771008632) (lf 882806686598234144) (lf 10846928735012479320070)) (node (lf 127008023044291) (lf 8634031088580233429044) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712016101) (lf 137998104739852) (lf 16712016101) (lf 16712016101))) (node (node (lf 1155085) (lf 102264782405643) (lf 8191093036038052151308) (lf 1155085)) (node (lf 1062952877763625100) (lf 126454038577224) (lf 8191237175415384080440) (lf 1062952877763625100)) (node (lf 14966972619) (lf 1035927978309894198) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 138002265882650) (lf 2023603) (lf 2023603))) (node (node (lf 46731190509587) (lf 918833285130780683) (lf 1044916484389994516) (lf 46731190509587)) (node (lf 101717107859607) (lf 9150404801462079504412) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950489) (lf 1117021358502264904) (lf 16711950489) (lf 16711950489)) (node (lf 3227907) (lf 138004682096688) (lf 3227907) (lf 3227907))) (node (node (lf 103364630315148) (lf 1053954470104891403) (lf 6272631657866327261206) (lf 103364630315148)) (node (lf 11732696719070832476190) (lf 1008900880974020652) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15504007363) (lf 1008926171754922074) (lf 15504007363) (lf 15504007363)) (node (lf 3178801) (lf 8781316786604770230280) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3309929) (lf 6272559594774731063308) (lf 1597603)) (node (lf 15637733513) (lf 918828892184739884) (lf 8560054952304818077732) (lf 15637733513)) (node (lf 1663051) (lf 9150611980239078457396) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234498218) (lf 1130525561656688652) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 7527046286980775231620) (lf 123155503644683) (lf 999876089398820876) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 1053958871238656084) (lf 8560289158177139441734) (lf 16040452263)) (node (lf 6107586627) (lf 8265105217603160948794) (lf 6107586627) (lf 6107586627)) (node (lf 8121147447) (lf 134705744511008) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822230220957683957892) (lf 1035927979182309430) (lf 8781397857995132813332) (lf 7822230220957683957892)) (node (lf 66524279136309) (lf 918820094346887196) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126021967399051466) (lf 8486511192379956658252) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3195149) (lf 1103509465208782916) (lf 3195149) (lf 3195149))) (node (node (lf 6375858207) (lf 1008923973335646294) (lf 7231979443291280621590) (lf 6375858207)) (node (lf 4765294659) (lf 8412679162496524402732) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 9150639026026098540640) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277113) (lf 882780298318921736) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10000375941) (lf 3424627) (lf 6789077436038792790028) (lf 10000375941)) (node (lf 58827831894059) (lf 1008905282778824756) (lf 8191183122324250886182) (lf 58827831894059)) (node (lf 8634004080183119200394) (lf 1116992771199664182) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076833871) (lf 1130531059751780372) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433739) (lf 963856091493089308) (lf 8191264172823892541452) (lf 1433739)) (node (lf 12282388643) (lf 1117015863091724384) (lf 12282388643) (lf 12282388643)) (node (lf 14295916693) (lf 9150639005135377612858) (lf 14295916693) (lf 14295916693)) (node (lf 8121032761) (lf 1130496976098770982) (lf 8121032761) (lf 8121032761))) (node (node (lf 7896026202252887867526) (lf 1035930178205564986) (lf 7231979442191768993812) (lf 7896026202252887867526)) (node (lf 16711622809) (lf 9150593952646429409308) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701915) (lf 9150566961834990714964) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 1103509466953613406) (lf 3293463) (lf 3293463))) (node (node (lf 3422871587) (lf 119856096591962) (lf 107756703186970) (lf 3422871587)) (node (lf 55530236715075) (lf 1026915281496997932) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407277777095) (lf 1103464381204840456) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211591) (lf 8781388844198808289288) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188959098322862084) (lf 10201653259) (lf 1044912086343434252) (lf 1188959098322862084)) (node (lf 26941055131685) (lf 100065759707190) (lf 8560118005998136262698) (lf 26941055131685)) (node (lf 13758931085) (lf 8265105215404137693238) (lf 13758931085) (lf 13758931085)) (node (lf 1941737) (lf 1103503964563554326) (lf 1941737) (lf 1941737))) (node (node (lf 9731940489) (lf 963864887586111532) (lf 765693303332225044) (lf 9731940489)) (node (lf 9002857885867424759972) (lf 8633850931400998748188) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631495) (lf 1117010363385823304) (lf 122609976631495) (lf 122609976631495)) (node (lf 1941693) (lf 1130511270018580522) (lf 1941693) (lf 1941693))) (node (node (lf 50031738740763) (lf 128649974579211) (lf 82465519779862) (lf 50031738740763)) (node (lf 1126003273486450858) (lf 8486313016404165951532) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1004422578034032798) (lf 8265123247394833252438) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195173) (lf 8190984947447971807240) (lf 3195173) (lf 3195173))) (node (node (lf 12148056227) (lf 1117018059967332363) (lf 909828284765110298) (lf 12148056227)) (node (lf 954875284410613892) (lf 918833285130944564) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266164902) (lf 1103486371437723656) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457357) (lf 8191120055436793167880) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 7453376393276635529224) (lf 1204357)) (node (lf 12282290339) (lf 918820096091717660) (lf 891820483057057824) (lf 12282290339)) (node (lf 1035945575395639430) (lf 8265105214304626065460) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 1130493675819008012) (lf 1925227) (lf 1925227))) (node (node (lf 81000833945388945089052676) (lf 112160387686476) (lf 7305658327697637818380) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 954875281389813836) (lf 8191246182614638837816) (lf 4228259887)) (node (lf 16040845519) (lf 963872580610621498) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 137999715434528) (lf 1859795) (lf 1859795))) (node (node (lf 10182981046450943836164) (lf 1026919677798285323) (lf 6789140490831622602772) (lf 10182981046450943836164)) (node (lf 100617327796375) (lf 8486340029205837201436) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354475983000) (lf 8486457149184428113996) (lf 136354475983000) (lf 136354475983000)) (node (lf 3293443) (lf 1103489673596534846) (lf 3293443) (lf 3293443))) (node (node (lf 990895282651824268) (lf 963886877550231636) (lf 8191093041535610290198) (lf 990895282651824268)) (node (lf 12819325103) (lf 7822338316140471222316) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 9150621008329054142554) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 6272568599774962565128) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 3441003) (lf 7231790286609372577804) (lf 1409359877)) (node (lf 15637880969) (lf 1008900884732313644) (lf 7231952429390097743908) (lf 15637880969)) (node (lf 58829979639883) (lf 9150639001836842729524) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941739) (lf 134700106776596) (lf 1941739) (lf 1941739))) (node (node (lf 647185) (lf 126454038577163) (lf 7453313345080875483148) (lf 647185)) (node (lf 167129056133164) (lf 1035945572240769110) (lf 167129056133164) (lf 167129056133164)) (node (lf 14295916691) (lf 9150566947541339553850) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 1130494776941264932) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256632915856606773254) (lf 100064618856502) (lf 8560054943508725055508) (lf 10256632915856606773254)) (node (lf 171531867463732) (lf 954848891365916700) (lf 171531867463732) (lf 171531867463732)) (node (lf 14832853205) (lf 8486529206778466173004) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 1103492972668338246) (lf 3162383) (lf 3162383))) (node (node (lf 122058542669974) (lf 1035945571099918422) (lf 8560172038198548529174) (lf 122058542669974)) (node (lf 13356277955) (lf 8412697176895033917484) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 1035953267077333092) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440955) (lf 74770012176392) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 8191029985643268849676) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 1116991673835913268) (lf 7305793449980110340134) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 8412634131997808754742) (lf 1679437) (lf 1679437)) (node (lf 13503584176538449985582) (lf 134700240994326) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1695879) (lf 1026906486276390940) (lf 675621309711040532) (lf 1695879)) (node (lf 6863008549520194945170) (lf 1053968766843306086) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9003002017000365523092) (lf 1035940071326974024) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712016057) (lf 1130507971215212582) (lf 16712016057) (lf 16712016057))) (node (node (lf 101715094462613) (lf 102263037575179) (lf 7453367392674450538516) (lf 101715094462613)) (node (lf 32439015923739) (lf 1026906485403975708) (lf 32439015923739) (lf 32439015923739)) (node (lf 105785658228184424664121374) (lf 8634085149367948017748) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244315) (lf 5460866824533992112136) (lf 3244315) (lf 3244315))) (node (node (lf 12013838499) (lf 1035951066443415563) (lf 765702099425329178) (lf 12013838499)) (node (lf 55531042054213) (lf 9150638997438796218412) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 134699301470216) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342663) (lf 7010510420318724866056) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9731907717) (lf 123154362793995) (lf 765688905285763084) (lf 9731907717)) (node (lf 1351106279510458404) (lf 1008908581313708090) (lf 8191264189316566958122) (lf 1351106279510458404)) (node (lf 1695823) (lf 9150566945342316298294) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 1130534358420930582) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 1035922481624170540) (lf 891794094777647124) (lf 1543675923)) (node (lf 34638441930791) (lf 7822230220953321111580) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653068439) (lf 119855223881800) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523735135) (lf 1130531061228175402) (lf 8523735135) (lf 8523735135))) (node (node (lf 85232590957989897477251082) (lf 9060728904) (lf 891795194289274902) (lf 85232590957989897477251082)) (node (lf 12685107373) (lf 9150404810258172526636) (lf 12685107373) (lf 12685107373)) (node (lf 1843423) (lf 9150593984532266614870) (lf 1843423) (lf 1843423)) (node (lf 3260711) (lf 666607513789169672) (lf 3260711) (lf 3260711))) (node (node (lf 11611185285) (lf 1053968763756265479) (lf 1071967769371164698) (lf 11611185285)) (node (lf 1026937276964839556) (lf 1026919677798449204) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 57731273498697) (lf 1130512367248523272) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391829) (lf 891787497708060680) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 7453313342881852227592) (lf 548869)) (node (lf 125905692565637) (lf 126452897923174) (lf 891803990382395424) (lf 125905692565637)) (node (lf 56630151028807) (lf 8265060178308352278580) (lf 56630151028807) (lf 56630151028807)) (node (lf 1621361843598295112) (lf 1103509461182251016) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 106507) (lf 94568201642028) (lf 909804095509102604) (lf 106507)) (node (lf 103915460059277) (lf 102264782962746) (lf 1044936275599491120) (lf 103915460059277)) (node (lf 7449731143) (lf 9150593966940080570422) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 16844718106) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 1116987273641295883) (lf 747678904554356756) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 9150395794262824747036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150809) (lf 1035953265466703944) (lf 14430150809) (lf 14430150809)) (node (lf 1040505) (lf 138001863180336) (lf 1040505) (lf 1040505))) (node (node (lf 15944730714125) (lf 963882476215304203) (lf 828744798566613014) (lf 15944730714125)) (node (lf 12685058221) (lf 8486340038001930223660) (lf 12685058221) (lf 12685058221)) (node (lf 6778806339) (lf 9150621006130030886998) (lf 6778806339) (lf 6778806339)) (node (lf 3244331) (lf 6789068426640514777096) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 3506533) (lf 8560199052099731406856) (lf 1335431)) (node (lf 127005875298467) (lf 1026906487148806172) (lf 1044943972181000224) (lf 127005875298467)) (node (lf 57729259986953) (lf 981883683269722164) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630361895557480490) (lf 137998104920076) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112710479126669) (lf 116558434230356) (lf 7453250294686092181516) (lf 112710479126669)) (node (lf 4228243495) (lf 1053954473192144972) (lf 8781650079365475319864) (lf 4228243495)) (node (lf 1843345) (lf 8265060181606887161914) (lf 1843345) (lf 1843345)) (node (lf 2007269) (lf 138001460477984) (lf 2007269) (lf 2007269))) (node (node (lf 117108257235077) (lf 98964502642699) (lf 747678905225494548) (lf 117108257235077)) (node (lf 7010591510958326464662) (lf 1008892084880998428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275530) (lf 8486466156383682871372) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178761) (lf 1130534361105285182) (lf 3178761) (lf 3178761))) (node (node (lf 4228128799) (lf 1026937272333533268) (lf 765694403246637078) (lf 4228128799)) (node (lf 12819341497) (lf 9150503889449974857772) (lf 12819341497) (lf 12819341497)) (node (lf 1603336999258325028) (lf 8486529217773582450784) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506485) (lf 7453160220494521352200) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630618117) (lf 3244399) (lf 8781316788803793485836) (lf 4630618117)) (node (lf 127555698213000) (lf 94568201568300) (lf 6789167522324991524902) (lf 127555698213000)) (node (lf 99740291233317385788735498) (lf 8486340043499488362550) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941709) (lf 134700106907668) (lf 1941709) (lf 1941709))) (node (node (lf 81605370723245044590002182) (lf 136349643530360) (lf 7305793435686459179020) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 1026940572009267290) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 9150593969139103825978) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 1103489671851704356) (lf 16712130743) (lf 16712130743))) (node (node (lf 118207768879251) (lf 954865381221548043) (lf 1044916484390125588) (lf 118207768879251)) (node (lf 16711622839) (lf 8265123215508996046876) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 1035940072937799756) (lf 15101304989) (lf 15101304989)) (node (lf 3326223) (lf 1130531063107223622) (lf 3326223) (lf 3326223))) (node (node (lf 10625756950164884652048) (lf 1008926169741606923) (lf 8560199059796312801302) (lf 10625756950164884652048)) (node (lf 14161600707) (lf 8412724198492798189612) (lf 14161600707) (lf 14161600707)) (node (lf 65427854647335) (lf 1053968765098475622) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244351) (lf 1044909887320227848) (lf 3244351) (lf 3244351)))) (node (node (node (lf 319495) (lf 3539321) (lf 765688905285713932) (lf 319495)) (node (lf 6862972516324592599178) (lf 963870386016665654) (lf 8560181054193896308774) (lf 6862972516324592599178)) (node (lf 182524098150412) (lf 7896161326730020814902) (lf 182524098150412) (lf 182524098150412)) (node (lf 16040943791) (lf 134700241125398) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 85771236130844) (lf 7305586274501646270484) (lf 1187857)) (node (lf 1387137825643986964) (lf 136349643423864) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 1117009263874179144) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056429) (lf 1130525563401519142) (lf 2056429) (lf 2056429))) (node (node (lf 101715094446217) (lf 117657073008712) (lf 8191246162823429537812) (lf 101715094446217)) (node (lf 105016045559987) (lf 1053928083168247836) (lf 105016045559987) (lf 105016045559987)) (node (lf 123710025195679) (lf 9150611997831264501844) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440925) (lf 6124949611188743929864) (lf 3440925) (lf 3440925))) (node (node (lf 8338730055520019054755) (lf 123154363039840) (lf 891803990382395418) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 8633895980591412068404) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 1130494775062216712) (lf 135805726941351) (lf 135805726941351)) (node (lf 3195211) (lf 8560036922513145774088) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548875) (lf 3440987) (lf 7305766411889671651336) (lf 548875)) (node (lf 56628003266595) (lf 1117021359777448042) (lf 107756703318048) (lf 56628003266595)) (node (lf 98531217821732469624815622) (lf 918833288486420532) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016103) (lf 1103463281961631756) (lf 16712016103) (lf 16712016103))) (node (node (lf 1155211) (lf 100065759780918) (lf 7231862344203410636812) (lf 1155211)) (node (lf 1062952877763674276) (lf 119856968712264) (lf 1044946171204288560) (lf 1062952877763674276)) (node (lf 1827023) (lf 1026920779055136822) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 138001863180314) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 94567329153068) (lf 891794094777696276) (lf 14161207443)) (node (lf 101717107957911) (lf 7896026204447548293148) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950549) (lf 1053968763756265544) (lf 16711950549) (lf 16711950549)) (node (lf 3187075) (lf 134705073340464) (lf 3187075) (lf 3187075))) (node (node (lf 1279039888305586188) (lf 1026932871938015243) (lf 999881586956828694) (lf 1279039888305586188)) (node (lf 34638576148527) (lf 918828887084433452) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789635) (lf 8412724223781565628506) (lf 15369789635) (lf 15369789635)) (node (lf 3457325) (lf 7453151213295266594824) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3424615) (lf 666609712812425228) (lf 1597579)) (node (lf 15637733541) (lf 85772108546076) (lf 7305658340891777351716) (lf 15637733541)) (node (lf 12101532526851584983048) (lf 9150593965840568942644) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 131407411765419) (lf 1130512367516958732) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7526974222789667537028) (lf 119856968712203) (lf 828739301008605196) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 981901277200597076) (lf 8560289157077627813956) (lf 12819226795)) (node (lf 6107603027) (lf 8265096210403906191418) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 138002265882656) (lf 8523817079) (lf 8523817079))) (node (node (lf 7822122132367603810436) (lf 1008906381149601846) (lf 7453232284685629177876) (lf 7822122132367603810436)) (node (lf 9076653869361651826838) (lf 8265060165114212745244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287405265141786) (lf 9150566957436944203852) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293449) (lf 1130514570298343492) (lf 3293449) (lf 3293449))) (node (node (lf 6375596059) (lf 116557561708628) (lf 7305739397988488773654) (lf 6375596059)) (node (lf 1556664) (lf 9150539918246993887276) (lf 1556664) (lf 1556664)) (node (lf 128108474179749) (lf 8634112177562782056544) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424567) (lf 74768938385416) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 6124994649384040972300) (lf 10000343173)) (node (lf 32438613270563) (lf 954862087250280500) (lf 7231952430489609371686) (lf 32438613270563)) (node (lf 129207314784459) (lf 963870381587365942) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906480301) (lf 1103490770289606676) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433745) (lf 85771235688476) (lf 8191246158425383026700) (lf 1433745)) (node (lf 12282405043) (lf 119856969007194) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 1026922978078392378) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1117028512710705334) (lf 1103503965503078436) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118209782145171) (lf 981886982677020730) (lf 7453313349478921994260) (lf 118209782145171)) (node (lf 16711622837) (lf 8412724189696705167388) (lf 16711622837) (lf 16711622837)) (node (lf 8265136760400524181660) (lf 8265105231896812109908) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211543) (lf 1130525565817438282) (lf 3211543) (lf 3211543))) (node (node (lf 2617548835) (lf 1117012562409111563) (lf 93461307195418) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 1008900882987483180) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 1130480481410842632) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3547567) (lf 7231862342004387381256) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3359103) (lf 891789696731136012) (lf 1368199)) (node (lf 8633913990596238000266) (lf 1035927980054724662) (lf 7231952432688632627242) (lf 8633913990596238000266)) (node (lf 112713566560397) (lf 8634031089679745056822) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960233) (lf 1103490770423824406) (lf 16040960233) (lf 16040960233))) (node (node (lf 2214731785) (lf 918828887084204043) (lf 8781325800401094754324) (lf 2214731785)) (node (lf 103916265447589) (lf 8264916049926136627228) (lf 103916265447589) (lf 103916265447589)) (node (lf 16577716439) (lf 1026938369496236104) (lf 16577716439) (lf 16577716439)) (node (lf 2007261) (lf 138000118186026) (lf 2007261) (lf 2007261))) (node (node (lf 828746454143238280) (lf 125353386082376) (lf 8560199058696801173524) (lf 828746454143238280)) (node (lf 9224227824150620029098) (lf 7822230229749414133804) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008928926708973726) (lf 9150639019429028773972) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3211553) (lf 7231754255613330292744) (lf 3211553) (lf 3211553))) (node (node (lf 55528894275589) (lf 1053967664244621323) (lf 127550328537114) (lf 55528894275589)) (node (lf 125907840311429) (lf 8264979113515059462196) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266394278) (lf 137997836484616) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342667) (lf 7010528434717234380808) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 7453367386077380771848) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 774704908015599644) (lf 891813885987192864) (lf 10847144907794593103878)) (node (lf 127008023109831) (lf 9150539922645040398388) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908965) (lf 134699569905676) (lf 1908965) (lf 1908965))) (node (node (lf 42334217707533) (lf 102264783069242) (lf 8560027917512914272268) (lf 42334217707533)) (node (lf 1433647) (lf 128653061865544) (lf 8560172056890246201400) (lf 1433647)) (node (lf 16040714443) (lf 9150639002936354357302) (lf 16040714443) (lf 16040714443)) (node (lf 2056419) (lf 138003608223770) (lf 2056419) (lf 2056419))) (node (node (lf 46731190509573) (lf 954862082686615563) (lf 1071938082556870676) (lf 46731190509573)) (node (lf 135802102669463) (lf 819740902544556060) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354475983060) (lf 128651317035080) (lf 136354475983060) (lf 136354475983060)) (node (lf 3252619) (lf 1103489673193881656) (lf 3252619) (lf 3252619))) (node (node (lf 120956816359564) (lf 1117004865827602443) (lf 738672805482364950) (lf 120956816359564)) (node (lf 11732696719070564040734) (lf 1026915279751938092) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15504007331) (lf 9150612001129799385178) (lf 15504007331) (lf 15504007331)) (node (lf 3211569) (lf 675614712641273864) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 666609713886167052) (lf 7158066364012550996100)) (node (lf 12416491657) (lf 954857689203769388) (lf 8781415881189735350308) (lf 12416491657)) (node (lf 50033081294923) (lf 1026919679543509044) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224444023324234301610) (lf 1130531059214909452) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 139275) (lf 125354527219812) (lf 1044912086343614476) (lf 139275)) (node (lf 16040583343) (lf 1117009266021957716) (lf 8560289160376162697290) (lf 16040583343)) (node (lf 14430150867) (lf 9150548933142830039098) (lf 14430150867) (lf 14430150867)) (node (lf 8523800679) (lf 138004279394336) (lf 8523800679) (lf 8523800679))) (node (node (lf 7822230220957885309060) (lf 1053942377691824182) (lf 765693303735009300) (lf 7822230220957885309060)) (node (lf 171527639580724) (lf 8265096193911231774748) (lf 171527639580724) (lf 171527639580724)) (node (lf 1126020867820241098) (lf 8634085144969901506636) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3244301) (lf 1130531062973005892) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 1008923970718318603) (lf 8191210135125922136086) (lf 12819095703)) (node (lf 5033730115) (lf 8634040091381441675308) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 1053965466563592288) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309881) (lf 891787497707880456) (lf 3309881) (lf 3309881)))) (node (node (node (lf 11074117765) (lf 3506547) (lf 7231799293808627335180) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 1026919681288339508) (lf 8560118003799113007142) (lf 90067113590792198824411146)) (node (lf 8634058124478226456714) (lf 100064014434358) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61030076833839) (lf 1103512760522489876) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695883) (lf 981870489734168604) (lf 8560199054298754662412) (lf 1695883)) (node (lf 12282388627) (lf 123155503890528) (lf 12282388627) (lf 12282388627)) (node (lf 14832804037) (lf 1053944575842664506) (lf 14832804037) (lf 14832804037)) (node (lf 1693419988264484920) (lf 137999849750566) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 7896026205551489900678) (lf 1053944576715079738) (lf 7305766418486741418004) (lf 7896026205551489900678)) (node (lf 16711622809) (lf 1008892086894460956) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701911) (lf 981901275455766612) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326231) (lf 1130531064717836382) (lf 3326231) (lf 3326231))) (node (node (lf 6644097059) (lf 1026943869403299936) (lf 108856349032474) (lf 6644097059)) (node (lf 46734412128323) (lf 8634112148975479734316) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407277777063) (lf 1130485978969063432) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227975) (lf 6272640657369000624136) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205138888510980100) (lf 102263909990407) (lf 1071933684510310412) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 102264782520378) (lf 7305766430581369323562) (lf 26941055131661)) (node (lf 14832738445) (lf 9150548930943806783542) (lf 14832738445) (lf 14832738445)) (node (lf 15973843176) (lf 1130525562327777302) (lf 15973843176) (lf 15973843176))) (node (node (lf 1187981) (lf 981879282806915079) (lf 81367081893908) (lf 1187981)) (node (lf 9002857885867424759956) (lf 9150359765465805717532) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 117656200593480) (lf 118211661586583) (lf 118211661586583)) (node (lf 1810621) (lf 1130512369530224682) (lf 1810621) (lf 1810621))) (node (node (lf 50031738707987) (lf 128652189450312) (lf 828744798566563862) (lf 50031738707987)) (node (lf 1126004372998078634) (lf 9150395803058917769260) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 8486484176279750525014) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 8559919828922833928200) (lf 3162407) (lf 3162407))) (node (node (lf 15369281699) (lf 1117018061242564708) (lf 999900278654697498) (lf 15369281699)) (node (lf 1026932878448541828) (lf 954862082686779444) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 1103489669972656136) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490125) (lf 8560054936911655288840) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 8191246156226359771144) (lf 1335429)) (node (lf 15503515811) (lf 954848893110747164) (lf 999906875724562464) (lf 15503515811)) (node (lf 1035945575865442438) (lf 9150548929844295155764) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 61030076604459) (lf 1130494775330652172) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 112160387203083) (lf 7453232280287582666764) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 963882480644571212) (lf 8560181064089500958776) (lf 7449485359)) (node (lf 1695949) (lf 1008908577555415098) (lf 1695949) (lf 1695949)) (node (lf 1859763) (lf 137999849668640) (lf 1859763) (lf 1859763))) (node (node (lf 86321931657363) (lf 1053941275965161483) (lf 7305649324896429572116) (lf 86321931657363)) (node (lf 105015642742935) (lf 9150422815860589019164) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354475966616) (lf 8634031101774372962380) (lf 136354475966616) (lf 136354475966616)) (node (lf 3318163) (lf 1130511271360757822) (lf 3318163) (lf 3318163))) (node (node (lf 990895282651824268) (lf 963886874261880843) (lf 8560027923010472411158) (lf 990895282651824268)) (node (lf 12819325087) (lf 8265060173910305767468) (lf 12819325087) (lf 12819325087)) (node (lf 57731139264581) (lf 1035947769519194202) (lf 57731139264581) (lf 57731139264581)) (node (lf 3375413) (lf 675614714117668872) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483101701) (lf 3457387) (lf 7305577262904345001996) (lf 2483101701)) (node (lf 101166211170440) (lf 1026915283241828396) (lf 8560118002699601379364) (lf 101166211170440)) (node (lf 58829979607107) (lf 1053941277307781172) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726117) (lf 137998641659924) (lf 15906726117) (lf 15906726117))) (node (node (lf 253963) (lf 126454038880358) (lf 8191183108030599725068) (lf 253963)) (node (lf 1369121227842879504) (lf 1053959970750283862) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698602707) (lf 981886981804605498) (lf 14698602707) (lf 14698602707)) (node (lf 7986798647) (lf 1103475378200330276) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777031044682629126) (lf 100064887291958) (lf 828743699055116308) (lf 10256777031044682629126)) (node (lf 12416639157) (lf 8043744272225569259548) (lf 12416639157) (lf 12416639157)) (node (lf 14832853197) (lf 8634103159368411021388) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 1130514570432561222) (lf 3211535) (lf 3211535))) (node (node (lf 53328528793629) (lf 1117010364661170262) (lf 8781532967083465801750) (lf 53328528793629)) (node (lf 13624713411) (lf 8486484153190006341676) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 9150639028225121796196) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473723) (lf 828737101985218568) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 8559964867118130970636) (lf 13221798021)) (node (lf 102816082665643) (lf 98966248079412) (lf 8191237165519779430438) (lf 102816082665643)) (node (lf 42336231399437) (lf 8486421108292781178934) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584176538181550126) (lf 137998775877654) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433759) (lf 1116978477548142599) (lf 6272568606372032331796) (lf 1433759)) (node (lf 1482805) (lf 1117019161626607718) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1117004865827602504) (lf 1761367) (lf 1761367)) (node (lf 1121531563521933496) (lf 1130511269750145062) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10268893333) (lf 102263910547514) (lf 8191237155624174780436) (lf 10268893333)) (node (lf 1414164371814629418) (lf 8634112140179386712092) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658228184424395685918) (lf 9150593983432754987092) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277083) (lf 5534653800828964536328) (lf 3277083) (lf 3277083))) (node (node (lf 15235063971) (lf 1053965465221333003) (lf 90163174998042) (lf 15235063971)) (node (lf 55530236715013) (lf 1053936879261270060) (lf 55530236715013) (lf 55530236715013)) (node (lf 131407143526599) (lf 137997836353544) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408201) (lf 7231871349203642138632) (lf 3408201) (lf 3408201)))) (node (node (node (lf 10268778629) (lf 136348502523915) (lf 828739301008474124) (lf 10268778629)) (node (lf 1351104630041640972) (lf 1026922979823222842) (lf 8560199070791429079082) (lf 1351104630041640972)) (node (lf 5302214727) (lf 981884782781349942) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 16844587034) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 1053936879865249836) (lf 909808493555564564) (lf 1812111379)) (node (lf 34638441930775) (lf 7896017197248293535772) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804116066455) (lf 1026943867054456904) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523735103) (lf 1130534359763107882) (lf 8523735103) (lf 8523735103))) (node (node (lf 85232590957989897410068490) (lf 8456306699) (lf 999881586956779542) (lf 85232590957989897410068490)) (node (lf 12685107357) (lf 819749698637578284) (lf 12685107357) (lf 12685107357)) (node (lf 1843421) (lf 1008923972731666518) (lf 1843421) (lf 1843421)) (node (lf 3309863) (lf 6051198663690790535176) (lf 3309863) (lf 3309863))) (node (node (lf 15369347237) (lf 1053968765970890854) (lf 828752495148040224) (lf 15369347237)) (node (lf 1630279) (lf 1035926877187407924) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 1103492968507588616) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424597) (lf 909801896485978120) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p38866 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c5414c81bb1eb64d040db8e7d00ca3aec07980c70e7a1c3c97b490b84e60aea0b8c6eb0dca05c415983a506220ec20b8cf1b03d63c545c18e0d01e20a0c77f8eeb03a6019c48581811d36015c5db808f015e0a64045827305761e54387847508da1c343c18f3b1ea6095c02083b702e2005a3a4c7490eed4d160d5813ca5ef09cc97b533b85660cb2485c90b1d752e0e3738b8292173c6c0f5828312163bfa97bc79505754bae17c82bb25ee0852961c8690eed3c6e5e081ea9cb321ac3ad4bc18dd61b9c37286e105260a5404882af17692ede0f586eb0dce1b9437080c9019e03dc1498295176b076c1384bb390d21f4a5d2c0c7170b1d6c38dc86b0e7d00260bd875b0ebe1c4c38d873f0fd6031c0048440970708ec33b4af58ebe212c3f5476d8eda0712576c0c726921db20f5c1eb26a1242e5768f1483d73c541ae8eff03d609d476982771c72015c04782991d764d545768181015a4cfc17c831306223a6c73e8eeb0202074c4854aed853203cc9aa81c30ee61c6c3cd82c29217019c09e82150ea71d4c425877c91f304f403a88f78e9a1d264348726887f21ac3a441eb83d610fc37188f9269a1b8434c868f019a06ec0db8f5b1cfa3a6c0808aed1ea64bf447b443f8dd61b9421f885491ef3d2c28084e7176510fe1ae8eff0dc61b940f58b850dc22f0412a88f911ee4d340458b8283d74d341ae8eff01161b9437081eb1216243c5c68bdf04aa10fc57a8b83819e038c5c14b8990e2214221fc6e30dc21a6434781bb036e3d6c73e8e9b0a4a3d4c97e843f1e952bd61ae8eff03d60d7477f86e5171a1b845ef825512164d340458f1515d606ec7ad8ebb268203cc9a54aeb8dca4d4a42ac3a506860ec221fc5010873139c5dd435d8dca1b8419bc09126ad07ae0f58aeb269a022c19b80cf01aa038c14b82b31dd63c540338854866f1b941d2831326a109a6236845683d739f40328aeb269a07ac06780d501c60a5c1578f151dfe022c42a41eb86ba3d6c73e8aeb269a4cec5da86e50dc61b8434d868f074a0be41a18f1b065a01bc10e82691dfe3a6c08081ef03d60ecc19b8f530673024c97543378dc210fc481843883d71d3c38987110e9a1c3c3998101011601940f58039002e0744769805b00ae08b472c8e391c1a03a40c3809a83df019409e41eb80ca1d343a7870f0e261ec4388833704120ce40f78ed303d6005a19bc2df066d07be104833903de3b4a21cce9b0dca1b8421f83b908722e247a58ba502e6126457a80a701c90ce6383833886bb0d742928e9a97073c5442ad3471d751c8e38f877e86bb15642a8933b176a1b9437186e10d321a3c7a9809325fa4d642808eff17062edc2c28621107a1c8c42a835d1d351bee245845a86bb148c1ae86fb25852bae37586e90dc61b8434c868f019a034c07081bb036e3d6c74d8ebb0ab214949a28f5325fa115c2808aeb08da066a41dc86d10754d6e3bf80c70e3e1d129acc6e50dc24d5e157826ca6ab068c74d534d8dca06849a69353874a0d0c9a8c6eb07614d3e0e98214a69b068437180e3269a3d6c2ba8e9b035613c473e534d835e3a6a9a5c2bb018e1e549a4c8690e794d1e37180f305761e543cd870f0e361cf43b980c726823d6c2b88577038e4d1474d4aed9d363aec9a2934101121bac37486e30a4a2bb40bd819b03321d7c02a80b10e3611743f58441076e11d479d53458302060c0c28e591c724d0e02a80aca6831b8c370848509023d2c97e8f52a67f1b9499ec0cd019e0e9299dc617264b1b9c33b4bbd84064bea5dacbd5176a1c1c5e94bb5a6764c943718bbd176a2f5299dc6e3177a2f545e38555264b4c947ad4bb58ab22ed299cc4910cd94cb699687b8814f0e14053533782960cb23d0c86d0f414cce3559332a66b1af420484e8a6670b3c17b533183ba00da3d5c8710f554cbe0928198a65b21c43cf532b895e1332994c53f0df14c9e42a8684901b1d9c3ffc8610ffd1d9640688710ec94c8e3529322a64b15f45e3870917a94c8e30d86dea643204c40e87c0a63f1fec98ec87110194c6e37a83ac976b14245da531989d21fec403c871100d4c5e372837106e60b64135531585ca1c963d3872510061332989c37926230d4c1d847a390c21e8a987c3790759029e2a680a703354b5634b868925a94c361c286f8a6170abc1335309855a09aa983c4ad09954c1600e803307e94c0e1b892f50122076c157826aa603076c140826689eb13ec27a8110a5ff0bb4084812ca5c70f1497152fd8126124c1e2845aa5f71aac1a5838105e94be615f92f78eee21a43ca43758dca0df41ba52f58dca0dd23e2c8690f894bce1c186f8a5e301c420d86c908314bbe3ec85d990961d4a2e8c5d10bb21a8a0efc0d701ba00da0eec1dd03be1a8a976c07109261062975c49508b54ba6362856aa5cf127407252e58dc21b9466b52e38126124c229457b8af61be2970ce010a4a381296cc093077e4b6296fc48d0adf01c41de841a8ad715bc070856aa5bb01ac246841aa5b701ac07c8082a5b311a42458452a5af123420c52d5870a4b4e2a686f8a5a30ac413652cf83c2099a312c43b0c494b3642f882190da2082965c6990d16193c964c5450df14b1e21d852ca58b17a496052c38b0a1a12437c87110dd12f625d84bd006d4b060f082ad04514afe2a992bd8962149a95dc4090855) (ReplayFast.packedGroup 6 0x4d2a6e3c0f31d411c4e0db89031df614940d7808d00ce09cc38980c701ce03c40768deb1c46056e0ad819c8e2709cc04680670dca1cfc3a087130e2e1d6c3f3877b0432085c17c8011002a4cfc1d2817b088203540c0845d013202cc7114d9b836e1b943708ca181220abc1368271272e0e940f9831304821bac11e83b097af1de45dfc86b0f0919660b88e0d10aa06fc0db865896bf022c0db89030dc21b8c97e8e951dca3d3c0d7848916bd2e1e026808293fb4da43bd465992060a7c32c84830c3e196c42387170ef627f47738b4980ce4e224fec6e70dc61b8433b861113fa366c9c485251d05196604586e10dc64bf414f8ee500ce4e243bd87170e821962481c4992719196637086e325fa3a5414f848d271a3d3c24481af1206031a0dfc17110aa383437386e50d2e1a3c2fb8b49037e023c32c827304ea19dc30d80f704d22e1c30f82511e7e3b346508057047602c47008475084a3cba5c3c6e1177d19665a48659037e38349c8868f0d2e17dc0b8885504d21bac373824b051e0a7c37086770c3608ec5c3861f177f371c3838dc4970f3b94700938901e24be232cc1bf1692022c706868f0d2e17dc42a81710dca1b8c3708bbf170e2f5c5ed861f0cb209a47728e9502ea2d7e5c1890381e63aba0dfcb49011638349c8868f0d2e17dc0db817110aa0a7c37586e90dca1b8c5e0819b26ba4e3c13b80ed177e2e1c5af8af301c605cc4818e831cfe2f240df8b82a71f022c70f8e151c324e2407981a326b5240e37286e30dc2240c5df8b8717ae2bcc30f84a302e6115c74a535d8dc61b8423e8489090e4d747a1809308ae128c2b84b5f853e1b943718bbf271e2e1a5a4ce0d27221a3c34b85f702e2215414f86e327464e5c76a8ef71bd6121c078939d1c4600ec9cf84251dea4b6477c8e231d0a4d5c37586e90dc61b840cd8ea1030a4ea45af843b16914ea60d18185274f031c04e93a58e7a21a4399539da74a4e8c70693971bd63bdc047939d084a3bd407b847500b202c29d2d3a31c1a4e5c6f58ef70dd61ba43738bc1051e07fc047939d00ae109477a80f708ea0ff405784db03314e5e37286e101220abc136939717814e8e0db86eb0dca4e8c15783a506260ec29d1ce0d272205c442a829f0dd61b9c76a80f902b619dc11d828f1d82073c10b87770e1e1e540ce8e23274303b413d82be833b023c02680ac82b701b437586e9033a020c0ad8198833b1bac374804d009e06729cfc03b0e3e01e410b8727002a1c3c3e9840c84d3122c134535d8906121c79f47218fba031c39087468e3f1ddc3bf870f0e3e1c9c3ed935ca73b38349cb808f272205c442a829f1daa3bdc6f5848701e203dc9ce80e304d23be41dc840d0fa61f6c387871f0e4e1dfc03c8005042d4e760db8e8526ae01b437283a501ca0be424782191df61dec0d7939b8e2e4e663a080c6a72f023c0db86e50dc20abc13683a505060c4c11f5395818e1cf43a0870f0e2e1c9c3eb935da6ba01e29c9c85b0fad4e3e0db86e5074a0be416187950e1e1cf43bb80c704324e3a9c8c06700d23b8a9c7c1751d054e2e0e68270a713074c10b538589e6107a134c08f0dc61b84134485590aa4e146f780ef1d494e169a886e7270308f433b4aeb8772139c2094855a712023c0b893871c1a3b5c15480670dca1b8442a80df034206dc7348e870112031c3a087170ef64e2c1808f0127023c4c2df8217039a074c1388eee90ab4e240478e0d1dae05c49ca88551dde2bac06d80e3271e4e149c9538f83a64e1c15480670dc61b847439391042e16ec2e28f0b25fa4e3c78680c70c3e1cfc38987e7271a3c4429284470766106a9c6c6e327194e469c382a900ce1dec38b87412721215637586e5055e21529cac0891d0d4e4e73493870552019c37280c70e821c5c3bd938b05f20c041d28f01055e3bbc0e982170b7e3c4c9c0c239047a4e029c5c0670dca1b8410a934f039a3bbc1578270a71305c49c38e0d1dae0aa40338bc11c4e0d740438eef27124e2c9c8d385018d4e3e3718e87035e3c449c6c4fb0ae94e2e0e980870552019c37586e30dc21cfc3a087130e2e1e143bd82170b7e17147898f0b25fa3c3430f825904f23b1411c83b0a713389c0758ea4a70f1b8c3708483090e3c3497e8f0aa70b3a1c0d18ea4a7070d0c19649038dc2243c481865311f94e067528ec51bde4d34734537f82023a129bece9325fa3a529bdc075000604f29bcc09b26ef0aec9bac73526e721ac3cb537181264dbe24580e4a6cf4d9c063536d90b61d429b5c75126d3216c3a053678e86176409e536585824d8e38f879ca6c34d7c74b81b31cb54d7e0d581af1ced4d76003840ca6b308bc33b53578112022c74253558ca62dd29a9c8690e994d36032803f01de4d2603a9347818e4d2439352f789ce050a78dc0f3018e1cf438787951d930a7c161475f90961d7a706c6eb0dce0ec41198676976f3b246f184251d9507ae37286e11c1905c637586e70dca1b840f58f1b011e05c45db82b3051e38360f08270976f05c47698eeb039e019c0f582730dd61b9c3728bb7017203040d08f15051e0abc97583a4976f3c540b88eeb03d609cc37586e7051e3a6c0448bb7170603cc75d4bb78dca0abc3708f1b011e09c40138bb708fa4d0407281bb1eb52e0e14d8067269505c60b881a11e3607ac1418eff0116)) (q (ReplayFast.packedGroup 6 0x3b9c2f98065053203cc97e934b09023b9242ac485090221529a1c6e5036e0c4c1d2419d81ea067271fc0cd01a64d0a70ace3f270238440c18e14a70306240c28e3a9c7f38fc73f81871c312e0e1a88b82970f05cc4234b83a71a01ac9c0815b056e0d749c28b83019a03b40798b871c314e369c0815b06ba371c5c1c2b70536082c03386970d1e1b849c280e1037619b430885f326ae0ffc5c1934b1dc6120477d53858dca1952992c06d036e4c925c1c2b70536019c3708b8308fa19b42dd92f927114e060ad82b70dca068432a532586260542423c2cb108d1c6e063871b0f091e0e43487829de3398401d80749dc71b8c3708ef925fa3bda765c091055e1b94370826d04e62e0a760c6e30dc2115c730845d0076027275ec067269e08642e28ef69c3b216c3bd4ca18ee22ede42d872a96bf060c0e1490380ce328242acee525fa3b8a387c065018e4dac0a1424f82023a0a0adc24f1c1a2d7c772817110aa056c9a8870f1daa022c37086e325fa3b8c2438e63053e1b9c4818e9e849f4d443739385049d211e171932d06c11c5e43887b8849f1b9c12786768e1f024c37286e30dc20abc13880351d7919561a183a4849f2d7c0b88855053e1b8c370823d049e4bf47668e0101e200fc32a82bf00ce1e6438b872b00e91956139827506ba3be2127c23d16be05c442a829f049e3b347658ec1090e17146f18ecb00ce1b8c13492d91c3a2edc9cf424f82e221545af8067053e38340e7824f1c0206fc078803f042e1ddc15ec70f0e4e01d2127c17110aa2d7c70682bd108e17142458e61010e09ec32a824e908f215476081cf00ce05c414f8847042d3b0607880ed04d2373a423c7770e1e1ccc04988550dc61b84760826909164b646e784571bf2021c13d8047108d3b063bb870f0e4e3a7601f8074908f117404f469b8ef61c5c423865a857b2d7c0ad86e50dc61b8415e869b1ce639940498ec08d370af45af815b10aa38340b886e50dc61b8434b868f1d3a024c97e85f70d363b54760c2af04e200d49a88ebd88b60d0c648c0e107491a6e37086e325fa1a6c3478ec1065a3af41578ef71de217141808c909d831b8437192fd06a20d0c75e82af1dee171456e4ebd8dc21b8c97e80930dca1a6434783a501c206ec22d8501006a09c477b8efb0b8a139c6c24e9d8dca1b8477c8ee501220abc136827326a23abc1a180f3034a3a541d2808903762e0c2448f4e857b4d4437382bd0ced398637186e101264bf422b846d1c5d0af60458b5f02b605c442a829f1c1a1b8c3708e611dca398c74f92fd057a121c7714e6190aa08f46e3823901162d7c0ad8171053e1b8c370938104ea39847668e9d25fa069476584871d81371e07980f11bbd2d7e42a935116be03cc0789325047a377a5afc1711b8e187c75e935116be120c0468855053e3b040d2938104ea3a7699282391d394e060e98da29d83019c14f935c9b8f3af49a88b5f00ce05c4241808d10aa0a7c9c0835d1b8e3a840d280c70e821c5c3bd938d1bd608f411b8efd1d8216fc0e78216a71b019c0d280c70e821c5c3bd873d0e1e1c9c9a68ec100ea08e40028efd0b7e085a9c2c2390ced371e1ae8dc6a70309cc75e935116be05c4241808d10aa1b9c9c28b8301e603c49c08ddea70b06940d58e7e9d7b4d445af8171090602340ad88550dca1b8475e8e6501220abc13682731cbe03cc72d81a317053af6046829f0c3e074c992823d0472375c73080f104ea368e12c878526e60afa5afcb5f26a1328601e807496bf383474f81711c1a21540ad8e630906023414f86e7120719dc15ec1a5047a08e46f3934d1d79056e70686e50dc206dc650815a837f3b942e28f3e82b705c442a829f1c1a1b8c3709357271a056c0df8ee501260af4134848b25b2387c22b8edf04ee011c22e82bf26ea027a32ec86b0e690af607682691c3d06fe0b88e0d036e06fc0ad824f271a4d5c42a829f0dc61b8403385bf057a4bf44818b5f1ea23d3c13a8489035e3b3411d8e0101e24d7215ec1710b8a074c42a829f1e7e0af49d5865582e2171442a86e50dc619543298269178238bc5e28b8d01da05d45c142bd82e2171442a827704d238ba12dc2f9269d093e37186e11d063a542e292fd1d25056e0df85bb1c1a05c40ad8e830b8a3a4c036848d2709056e0b8938d036e06fc42a8e0d02b64d5c30f86e30dc24e5c30f86e30dc23b9c48193911dc616f4774824f2762368a127c61f09060a7c12782bd0e7a1e0c12c825b03a205d475e80c7047603c46f3424f8c3e120c14f86e50dc209d475e823b1bce03c416187950e1e21149d9865d049e1c1c30d8cd482b705c49c6861f090606dc9ab81bf10aa0a7c03381d30b8a4e749d6815b275e366c9d9c73d0f06031c0ba825ca75f1b9c37186e12765056e13980e701e603c4076815b275d4ece6d186772763186c3838da082b7056c6ef53af9c5e240c71a53ad83a6187c14f93ab84b21e0c15ec70f0f2a0af29d1c5a517131a145c4881ea73b05c49c6861f0dc61b849cbc525271f1bf46d1538d836e4d5c0df817110aa0a7c70686e30dc23b5474280670b8a3bdc97e89031b8e3be477d848326d306bc9aec0c70e7a366e38786598f2a0b0a0dfc1b702e2215414f8e0d0dc61b840df92fd120619646cd8ed51df63a1477c84890e2702346e38067036e240c77d81af0e26) (q (ReplayFast.packedGroup 6 0x1d3612793d101c2037c37586e90dc61b9c370874d091212042428e7126823b8c33693e50bd23cfc7a3826925b239840cd82931e56061413b842915d11d361278e0d049e4f449ab81a100c61d34768d35d1cfb4fb414e8ef28e9b093c9f280e101be1b8433685e927a24d5c0d0806326a239f412781b727a2068403180731cca4dfc3a693909d3f4f4477e8e7d85324d72738c6e30dc21204242937c9cdb1b8c3708481090a3c8c97e8f209cb7396c15482ab1db9396e77582a71e4d093e1278e51836e4ee25dac70306b60e52127ce45049e068406f80d300c61b843728e5b1cc639dc0448bb527be39447328271006a39b473e82a91d3e038406c85bb0b8a106c7384e6d849e396c7228e7701c21b8406f8e6327be2ed404481a100c619b42dd8e6d1d760a6c7344ebba6b6085a728c24f1c8a39dc9ef8e63176a396c04481a101c2037c03186e10542394473e866d0b763a7e10b877f10321d140638e6d81e239a2728c24f1cc60a847228e7727be396c37186e11ca239cc292861f271d39465da80e101a6018c37186e125fa116c73883b3077e17147368425081a1f6c40c877f042d39160dd93b8976b037c06986e10dca07340e982711cc9093e9dd8bb5049e3a9a71dc29b01c2037c370866d0b76366c10b4bb5849e2ed471d829b1d4938ee07080df01a6018c37086e51d4a03c471d8ebb0cda16ec161879910b61dec10b9389271538ee328815a90db06ec753485390da214c342473b8e761dfa5dace9f049f4ee40dd8bb51dce093c07781a101c2037c03186970d1e1b849a8815b0cda19cc77485f30e9a01d49f48039007600f476f8e1f1c8a11d41de84db07e91d36393872b10d2216c3a68771027e500c0e44bb5837603bc03194051c761dc43b9885b10961cac3a8877b0f3601d40d08063000604fc26f80e101be03640318e51176a3c44150938909ce16ec20f8f0a9ca303bc7404e3b81de068403181c3030238ec3a688690e4e1e5403a8039007601047288e8185360b0a728c0cd01a6389c9fe8f069c77068407781c303020724a0286eb076206ec06680d300c638ec08081851ca204fc3cc940310b638d4768872b00ae02bc03a804108ea3cca71dce811d2e500c09f80fb01fa38ec02d82f302d604b2a02c6e50dd60ec407781a101be034c03186e11d3a1c9c395886910b61d343b887990392070c7288e8705360aec139827504da3a12728c181037606840808183030a04fca018f111c6a394414d82bb04e638faa01c6e30aa6155c1a88ace9d3b018c74e540186b60e4a9ffcbb70f314fe6080808927f205e29fec475015d4fee031807aa7f31b8c3ae875b10b621ac3a8876f027e071426f85770ad54fde0b58198a7eb03bc14d88f8a7e719b478a53f185363a1a9f7c29d1ddd4f8e03993e2a7db0a8c14c8f02a7d717a433653e980c64ef242ac6e30dc221529f3c2ab1dfd4f9607080df0dc2175c33653e381de371c752538ba7163a8247cc06326f620643bf82150022001447c537b80c61cbc3aa937aa7c312249a049fd93fa08629efc6e30dc212042428e7325fa39c2762d36d0eb91e2640c8788976b1b843728ec51dde02445da53dd80da06e42788152a7b7116c78653d9820e4c929ebc74708221f763e687dc8ec320643b053a5a74a031a9eac73f018d2e161ad80c7170a05e29e9ceef06b63c0a9e8c09126994f3e65081c2a79b2edc39b53cb820204f29e4c70b1a094f1e25885530a514f160458256a76f19a434b868f091a17b29a6c6e10dca4d323ddc86d0f754ed603180ef034a070c09e936d0ee11cee40c873aa69b078415682709d17296c55acab5023228aa5f3c8190e392bb69db8dca838f2bb40e34ae58e8a031a3fec86d0ff92b2e16582e495070b2c1b047af856219da0f5d3b90f5e3a1c0f5815b0dd60ec4741829b00ce4ec437186e1270a03840d081bb1cfe4e7474b80f325fa3a540468481269507ae5c18bc1011e4ec437586e703d64d44115828e8f73216c3bd934e8f5f1ebc3dc4a7184ba1e14435879705851ee637086e526a20d4454147afa6a23a2c9d8827306ba1ebc5f387b910e21e7c37186e106664e141a89343034206ec73f8e5b1d0a4d5c74b824d276a376c5728a7115960d042ad8a5b269a4f0616582e29d174eec74553b38e0e30f23d7c2cd05f24eec5f387bd10c21ebc3dc88710f3e09cc37086e51d160d749d883a51d0a06dc72d93b30d764f041808e8906a20d2c743827505c6296a9e0c6eb27860c1a9d9c6eb276607a49e093c386660ec29e0c6e11d120b8c1a58c3e97cf4eec5f353bfa69e366e6cd8776a77b10a40208078a7770e349dcc6eb07594ede3858db697cf0d8416682cb17cd4ed611b93b39d0e09d47404be78dc24d441a1834b17cd4ec615b815aa75f0b341c88360a75b11d405853ab9d0a187c74a52e1a5c2376a9cfcbc30ab22ee25c1cb8326a14e7634b868f0dc24e5e33686110be54e3624880e4a7030a6414d8ed4a5ef12742b84ef180ca3bec77b937f03664bda5c1c35d0dc22e0c0ad82b726864e1407081a1037619b49ab8611270208c42f48dc7058a1e6442d872b271a39946eb8e770532018c778934aa71b371c032939105324d2c7788f431c0a4e347ab539180ca37ac77e8ef7271b109c03d4ef1890a12046fe8ef11e7d4e0637186970d1e1b847318ed51d3e) (ReplayFast.packedGroup 6 0x4f840d7808914e2095c3c34a7181e23c323ced3b11e451e1e03186e10dca02449a682711dca009c01a81cd05523aec2dd841b037d10f6031934e857b3d4c0d78b8084af035c01185251ea64f840d7808900c61b84372934d04e23b940ed82a91d9a031c01f82bd0e79008e044824f00c61b8c37080230f3a10f404992fd092e3bac22d8f431df60efc7998041084a09a471a80e90e9a0a5c15a8f111dce09dc0e9825700f22edc3c3474d8126125c37186e10e9910f63ce80230112018c7a78ee3052e0ad415b82b11e223b9c7928efb01e2074c0d68f2b1e863cdc21e8a709e6f018c0638ebb0e7a16ec43492df0e4e19cc79993bd1ead3cae23f8ebb0b8219cc7ab4ee389221e747a780230112093c03986e50ce63c441298f571df63b8c0d6935f1e4a4d0c1d28f01863e091a771c29901e21b8433685bb00c639dc7a18bb51dce074c9c48ebb0ef610f442d878704b939de078847f10d91e763ce80e301aa14940d7802301121b8c3708f0125fa115c2348673094639dc7718f2b08523d1a771c427084a3cda3ebc063090a4e6c3eb4e2781e203a471347d780c61f5c3bd840d084a4e2476f4eaf8a4a06bc04480631c463b8c77a80e9007612147574f01856a0a5c0318f0d1dca03c433586731ea23acc79f92df1e5e0104214872b00f13ace07884850b8221b2757c4251cf93a862128e5e8f3b14940d78089049e018c37084910cda16ec1298e6d1df23c34078829905861e643ce885b10321dec3a29389018e3b942428bb51e7d39b637186e11cd939de3728ca50aaa327a736c0930e9b116c014873484a71b84372809104e2009c12947358dc61b84049935b08ad094e37586e70dc21b94048826d04e203940ed8f00804705cc0bb82530e9a008c06d82b70e6a3c92011ce77049e1b940118f25074a0be49da8eb29c5320643ce82c280471b84372835b0e6a3bec013802304e11d360b981750112018c3a68ea1052e0adc1588e291de639b478180e9007609dc9d2809a9d43124412786e30dc23a84049845708b6129401480e49d431d34292825302ee05cc12786e51ce63c8c1d282f9276a3aba3a6c5250dc61b84372835b1d42009c011802901b60374138874c84a701b4129873526ae3c9239ac24f0dd61b9c37086e506b63bec04882b104da09c40ed84912681094e0368ea104a64d5c74f425380da3a84292817702e605d4044824f00c61b8c37083ff090a4df4248937f1c523c8c074803b0126115c22d845d0766027439b873510b621ac38a873f002e094c063537f89221a5c34786e10dca0adc33983a50cda0c7c2f9537d80da093c37186e109223ba477c8ef30126115c15b935b894a03929abc2b726864d42750c525049e1bac37386e10dca0d6c7508e7f01220ac4136827103b63bac79f848d26830394780c0f705293bae37280910dc20ac413880350dc6125c22d4ea186b612141ff85250112018c37186e109223ba477c8ea11c46024c22b80ef007611749f793a89dd3124434b868f0dc202449a682b1272d3ade33985f29d5b2ed47854ea581e23c42730c2691c6938a67928e290a4a3982711cefb1c4614941348ef8849f4f8c12747478e8e031a739ce770a4a39ca74fc6e30dc23c8479292fd0a4a3c8a73fcee30a4a3bea73ec0c70e7a21a439380789ce3136c0af851e9c8b117422b4e3f80c604fa0f5c1eb27563a6a70cc61f088d335e15193e696331cf4434872700c61d46020842500f11d3622d8ef8849f093c0d080e101be018c370874d1d0e1d4478181b7037638347348f110cda4f945da81010b763c4c7858427090a139c09f92ef08211d4612793d10e9a3bbc74380e101be1bac37486e506b61d449c38f1527ca2ed47898f0b084e11fc78682691d4a066c713818516311d4612793d10e9a3bbc743835b01c2037c37186e10dca1d4478592fd1e1a2ed478a861f0dfe335a5dac6e127d51d4612793d126ae1d3477782a30342018c063874110b61f5c07080d30dc61b843a88f13084e2ed420683b307724f6a5dac0e101be1b842dd85bd27e51d463a1884b0f921d0442d87510e9a3a1c12793d11dde0d6c0d080630dd61b9c9f28f151d4a2ed478881b91cd2040409e93f905fe06040c181851e023924713822b051e38fa5dad3d11dde2e061518bb490db109c72f474d90da0a7407086e101be3914373824f27ca19b42f485bb0e9a4f449ab81a10dd61b9473f8ea11d6e3ab41ad84271cbe11fc75782690526386413b8b809cbf018c9ca486d9c8a093c07080df0dc219b42f485bb27ca1d349e893570342018c4368ea11d4e3adc7568eb3053206dc21384851cbe031c27393d69c8b38341274e3784ea0aea3a6c24f0e9a3832717c73d018d1d36722874d04ee09cc12793e501c2037c370866d0bd24f449ab81a100c639c47178f471d3e38dc23f82691ea139c63a682990e571cac42d8799058539861348f229c5f0334069806300f64fa403a84271e5600e49d68e2e8e9b093c07080df0dc219b42f493e50e9a4f440398efb037606e473e8e6505864ffc9c84e458dce093c07080df0dc219b42f4874d27a24d5c0d080630dd6398414982691c8a3bec77b8ef9037611fc73e934a9c8b1b9c12786eb27a2398414982690e9a0a64722824f01c2037c370866d0bd24f449ab81a100c63d0c7a7847f269539863758b830759)))) (q (q (ReplayFast.packedGroup 6 0x18c3c393691dcd10f601181710532093c0be86e5054b0adc1d282f904a7018c9df4171849e05f437282b7074a0be403184910ce61d340b88efd04a62ed418f87c91dee109c71142538046093c0be82b7092205c433986e10cda16ec3a68ef90dca0e9417c808900c61a5c3478ed50f0e17cc9c089fd0e264d820bec25327a205f404480631da2008a129c25302fa02240318e5b0549094e0be808900c6094c9f682a5818e1cf443487950586008a129c491049e094c0bb8ef284a705f47138022837f0a749ae417d835a068c753407b84720ea2011c02300f6056a0b8c2af04a501ee0118089049e018c37086e509220adc12983a50cda3bbc17c85bb00f63ab476b878705423c440d789fc80f7093c15b874d1e1a1244370866d0b7619cc7898063084e0ee4206807b0fa5008e04480631e0606b40be8f150556031c3a187451096206440b884d02e23c2c24680711e063c5415581ad004610f478885610e06137c32f85bb083d05c678181ad0112018c0be8f150556031c39f886b0fce008c12786e3037e4f447778e1f054a05c20dfce35091e1e1a0becf03035a12440be93d1056a3ab47778a710ce6109c789417d89223c0c0d680230112093c03186e30dca06fc063873f10d61d6c0be8f0b02ee10f49e98cd71e2105f678181ad004602241ff8ee91dde4f4c538817f02fa109407d80ff020206047838e491cd2057c02e84db025d10f612786e30879214e2e4882d90a620b2713c29d1c4d38d61ff868f0d2e17dc3718f031dae3c5478887030b8a367a03dc86900f529c6044806327da031c39f886b0eb61cf443487270496008c9e98a709c4f0224031935c9c470ffc77d8ef91cca0ee477884e70eae1f742054e1f9e063c5437186e506b61c0c65f4171804602247ad8efb02e23d3c70cc3b91c3101ee393807a93fb27f40634e1585424d3a66bc701197d2e063ea8b1990d61f9a22bc09308ad29c60bf800300f1158638185608ea3031c9b5813e8047008c371824f0ea209a23ebc31f07491f2637182688f3b1b8c370845b8126116a3c3c6e3049e09a23a8c48f004502860d6808901411bee031800700f110f627685748573123c2ba42a5891e09a62be857084af0c1447c41bf853a0a9c76b41778562094a050c101060a1c3a011c023014205dc0df817102b63c920b8c257011206b40b8425781d239820b8cf5b054a1b8437192fd1e86121c0498063018e1cf443487331e2209a424581711c6906fe01180a11eb61b84371817725fa3d0c243809301123bec9a68ee70552171415c81bf1e4a06b412b42b981423a9212bc2570dc21b8c97e8e5f1e85095e37086e325fa3d0c21292d91e6505de0508ea501423d3c0bb8f250046056a0dfc24f00c61b843728091269a0abc1ae8ee704e20e9413982a9039a0be410a877710d21e5415d8f1082ef02840118f5b090602240d680631e220aac9ae40a180463834050417184ee39141ca40a182ee1e1c0118177014206fc15c817101261b8c37080e308b60efc1d9829725fa4f840d7808900c6031c39e88690e4e095c3eb85c50ea23b7a15cc24b071a0ae212bc15b1e4106fe0bb824f091639b2050c0231c1a008c050817102ee024c9f081af01121b8c37081bf04ae038c14b82af08b63a7c76e8f03077e17140788ea11e3d095e0df81770dc61b8404986e5087905c60b88f26837f028437086e302ee4bf401193e1035e02240318eff1daa3bcc15482570df64e6c0df425780463bfc76a82a902ee024c37186e101c6116c1df8eae837f1dec154824f0dca0e9417c8ebc814305dc049802327c206bc04480630dc61b840df80e3052e116c1df80a127a239fc77a8eef008210940788e7c814305dc04986e30dc206fc071845b006a0a5c06d86e504ae09bc050878784d2389a050c27300461a3c37086e302ee4bf4049845b077e00cc22b93e1035e022412780630dd61ba43728699018e1cf43a1886910961c9c3e487870e0609a4050839905f2128c6648553197214040a8815f0336385459040a18112018c063873d10d21ccc37080930dc6115c22e817301423b0470f85c505791e1e0318f4b0ea23cea12bc0231dfe095c0748e22837f05dc01193e1035e022403186e30df606fc9e88e7f19ae031c96c8b191de91bee049824f0dc21b9407380e91c4609c4013936e837f008c1c68e5b0dc21b8c0bb809327c206bc04480630dca031c39e88690e6606fc12b843d84e200d437d43958076027a12bc70300464f8404481af071a396c03180c70e8a20644268e7f1daa171432f41bf8126022437186e10dca3bfc136827104e600d40ed84591da61174236803f013e38e20bbc52504ae1e7429281771df2095c14b80231ea64f840d7808900c60d6c3818f0d01e2031c3a1884b0f920e520bbc257052e008c2928f5327c206bc0448063055e3c8c786870301e2031c3a1884b0f920e5401193e1011206bc12b829700c6149478680f1018e1cfc435871101aa4d347728f53055e3c8c38180e301b605dc15e85bb037e4b7c7978041083e106c26f83b3002e0844279870f1ce50af606387451032213432f4257804614947a982571df20a949f081af0112018c15e8a71018d0af601185251ea6095c77c82a5049e1b943a0885b0ef60af479183a505f210f47068ee4857b1d0c42587c90579095e01185251ea6) (ReplayFast.packedGroup 6 0xb2c1af4ee3a19a170486b4edf827e176438c4edd891a12a276bc6750df13b560c886f89da703dc0c98477015d3b461de83f49d9b00d41fb4ecb8d4a1be2760c29b0b7e4be410b4ebd89ce050a75dc03104113ace27881569d5f03cc4814ead86b20e92753c5490df107760ee82088adf126c2b74ea58e3a1e7a750c1b7020e0542148c2b709360392146c2910dea0a3274fc5af07f13a66274880b9016214274bc1a31d1f1ce43b981c29d0f1cac03a4e7f976e01d273bc0f708ea02c2739c3bd07f139b632182929cd34d943974e6591ee01d2731c3c307821a8a5f3c28b17cd398603a88f71c91242e48580ac9c7f0a641614903853209d40e889029c5f152c70cc38503351ee60288082865f09cc3dc4327864e1a54197474d80ce1d32004c08d00112bae043937893fb019c75d487180ce27f2435c0eb275121a6027808290c3023473b485b85363aca38fc0690e3d21660468e1881430a9c050485789022baa427c6e5260504f60d2813c909b069471f484b834a4fd21cac0870729211601192e080eb018c03a407780c601da0bcc08902f108560338214813f021c04f4259811609620bdc08902f505fe044817e881f01a4207440d80d2103204dc0870135110e0468442881701a4205441380d2104a208c0690821086e033821a8433019c10c414380ca050a09fc065027d05060328140888302342204445811a111204ec08701390976045825c888f0234223483f90c24c9a417c861105d2026430880890472184411471590b61c523d9c85b0f651d2e42d874a903b21a4717470d90d21c323f2c86910891f3e43487e48f871f3c3e147a98f9e1ea23c9c7cf0f251dae3e7876a90272074409480b903a202a401c81d10051fde40e87f68fc720743f14769903a1da241cc84f107d20c642788308feb213c3fa47e1909e1f82412c84f10491c76438871c906f21c441c482b90e220aa3e6c7cd106d206e3e6881a903320644264835903220d23dbc8190f6d205e42588168f6b212c3da477390961dca388c86b0e211f4643587d08eeb21ac3ba468590b21a12428c8570d091c764288684802f1c7400b47198e32005a38ac715002d1c4638880168e1b1c3400b4e5f81de215603188549cb70d6c0d682a3072538560338e149c93040403293448fdf068c3f74e45a7624e1271dc091261138e6048930a9c6b016c97f4e2781224c02711c07125ad114e0498452816b023c05a40b1811e02c22d9c6a70b65387e03792c488ab024c22a44598126116231ac6e10c6908a6037822884e3024413842678122099a135c09104d509b6048826c9c1b0244967426f812209ba1b8c6e506e114ce37185328c731b8431c45358dc614d229bc6e30a6d14c63718530883701c420d415180da05420abc06d02ad05660368158815f023c05740ad811e02b2059c08f01650556036815482a701b40a945b18d4e16c22dcc6a70b7116d635385b48b6f1a9c2db44dd8d52137231bc6e10c6d18ee370863a8c671b8431942f78d560bda17ac6ab05e91b7e35286de86ef1b941bb43738dca0dca1b7c6e506dd14e63718538883b01c420e441f80e2107a20cc071083105760ae93d89c130f149764e0580de4b02700c0231c0937f60118e009bf3008c6fe4df3804637e26f7c0231be537ae0118dee9bcf008c6f54de38046379a6efc0231bc5376e0118dde9baf008c6eb4dd38046374a6e7c0231b9d368e0118dda99af008c7044be785121be25dac04d01ea020a538c2b72719240e0458da291f3163c1e74855a79e01d23f7c08901fe060c0bc47e78c821be23c7c84f0f1d1f4e14e82c28f9703c448147c987060a3a0cbc64b0df106560cb86f703291f1e3e38185030641023e3d087030e44423dcc29d058303cc1604785a6e61e123c3c1ad00ce0c149e5442180e210823bfc5710ae612fc29b477b90321f2a03cc2a700ce06b403c94008ec31d843bf4777860223e23adc7cd0fdd1d6643487588e9b4d3c12892f88e8b005c5f3877e827b03f409e408380d6020a3a1c06500ce398a3a0c03507f51cfe30886768e7b0514088471b8e36097239ac09125a11c4e11e8e98887b014c96d42a584ea4d2a12dc2b10cd9085e0338216849f019c71d40c78e86031a0f5c48d01c902e624780e480f31ee43e34023a7721c4c03c825b017203049dc8023049e018c37086e51d063a1c0f5809106ba0abc1388273074a073497541eb8046096c05c80c12772093c37281eb054a3a1212dc24f04b61cd421e8e0c8e6b096c03cd3b900463a0c743829b00f2056a12dd3b904b61c4e12786e505660e94188935084b74f8c12d802327e23a0a12dc0231d0e3a54741825b08fa12043c38e9684b7008c74a808d2772093c03186e5018e3b2c3a081eb1d0a216c15b877b04b60e922b0c063269110f60378497056a1cd203cc6e10dc64bf40118063092e3bac3ce83bf1d1e3a1c7498e831d0a010421280f100f21c9c4348777271217043398e9883d7008c0f5425397661c9a011d3e3004505f672c87d480474ee40ad93b9004611f412786e10dca0adc1d2866d05f205f43a68225018a11f43c3843d04a62154773443d9e1a1204788417d856e11f412781710e9a3be424087871df505de1a4832882e311f40bb402382fa056c0be824f0dc21b9415b83a5092219b4112802302e20a6421e84910112)) (q (ReplayFast.packedGroup 6 0x5cc87ad1f722fe0c048f5499b91124c8a49fc0d5005a184c114493b8126023c017801b0c2a0fe433a847a9267222426f93231123035c06980930d2615cc29c488d911a2244499490f9112035406994230dee47d2448c709127d22361d5893b0a2a22421d5d41f22162224487870b0756511ca1494370e0e27ac38380d5011e00b4251899b01325124a25906887572224487870b288e5134a14870713d6222488580d501a6024c015801b0122223429b83a50d3a0eac37a83810c7204d487a488d8e0e128c4ea899b02e60354047802d1119512ea2586d50452184483a544d91125072a25d06920920c04832544982e62752446c099111a412436a830120ea41943088228a88f0e141d8485190a2511640184caa887200c42854418c8a1be2a0dc88901aa034c8fac3a5075147c63318676911b024c047802f003641a48fa845f07ea47c2444c88d23a20d44444490f8e0e243a86ed07d28360d6c86e543f8b4a50ee41287a4a64f07fc14651d1870650ba7a5c2c905c922364468f4aa1ef0e14047943aa1031c1c4af4f4b86a2225a446c351069622341c28f4a8cb34c9c32c488d86a22214015835100360d2c09682730126023c048802d20fa094484090f723a223044468ef5041222e40f69062a1030d441a5802b003604b483e80d501a6023c840543da20a0614818508186b60e9484051d184ee06248e850f7811e40b413b90f6a1bb023c86e941aa85716142d250f5a0fa094406a80d3074a50aca0d507d812243d483e8185030e442283ed0f5011e024481a818320f950ee2a3819aa873161412886228a4f10ec2935437812650c629e9430914f22144468119114d50d63d388032745477e3d488049e97023c015801b1e9606528eec08f0122418c8ee827723bd50be0478091285d50c625c8536a1bb50c418290dd22ea0624824543393ca1c2450a5431811e4734879818920c950be3248292a85b20e43df51cf904a168a87ac08f0122419c8e7818921e950ae49b8391142124b64ea839112594c0623f9300a837023c87cd08121f1442e01580d302a2059406a83a5075d4206a0d910b030e4202a14c70711cd43e687c91d2a7371aac9cd54278392509673f8770a847024ca10c4bf0a6d507e383893ea83b1bdc1d850f9a1f20624835541b8306061481d41e383c607943515419a7be0e2c057541788fe0ee42098b81088d1c3603381cf0e19505624183b90b8a104aa09c1010ea1504622a845b0a7e04daa07c08d09022072a06c0ed01e63d8aa05c61d04d5502624d841e89f3430402191508793130427c83c90d4526362c285a692df4ffc97a496192de25841ee898c92df0f841ec896ea80f0a6c14f9134a80b149422054038bd208a2a00ce7f0e6d026e9e6809aa7ff024415780e4a7fb03c403a53f981fa0404816475180ca1d429e2c6cb0d451e1614c82bb0f0a4f129fac29903a209d412c53f3890e16f4206537784f64ddc04f53f189da4fbe24c841e87fb124c1fe53ed8a060fd29f5c39b05a60dba9f3c54d0156067a9f2c5830b494e8e25684cca6bb20ac40f4a098b064e8a501c5430df1277636386150dbd04de25f8532826304dc00e8130917b4d745018a090e12277428a88bca7c7159422a53e18562389a1fec3c508350fce1f9802107f94f7e07b80b0a7b70efc1fa53d98d2216ca9ebc7a905c54f4e3fa8464a79f0b4497a53cb8ffa20842d1867f099514be2ac852ea77f12e426e53bd87d613729ddc14b276b1b3428053ad8d9a0caa9d5c7ff09a14ea63ff84caa74b1a742d985b100be0f041fa539b87021be23c5c8370f154e5e9968acaa72b1b340a5832aa723098c1ba538f8b1a18ca9c5c53f089e14c29c4c5410a654e1e044808d269a12bc40787ff09994e162c8858f006d4dfe25c8530a6fb0df437c5379823206329b9c79304fd4dbe3448632a6d71fd4408536985960d929b0c1db04d54d7e046808b26ad4d763838a08a6b7123c25380e4a6af1614313534f86a61b7a9a6c4af0a594d1603387db27261c8c9a1d3992683003410b5327811a120c40e530b8a7e14da984c3bd083120b641685caa6070164057439986b60e62980c3b9084e4b6a97fc06509ce215c9778142a5f30104078842900ed4bb62c98632a5d72b943bd8392a5cf151c0cf52e18082109496dc40d04a601da843d2db1f8a03a484352db81de03ac7b952d7809a02ba968c569097e14c2967c64f08f53c0e04d8f0303894b160d8830503dd4b0625f853b0ac614c28fec4f102b13bd631f8ef48bcb00ec0c2809c8bbf177c2f286a29eb7152c37c4f5787920f1c3514b8581160a8c5c2471b81160a8c1ad871a9ea70c143c3875304293d4673183f49e9f123420d4f4b8266152c0cd4ed59daa02b27a3c5c50cb53d0e36a833a9e7f0b3c17a4f3ba3fa17148fd4f3789321082799c18503853cbe03681b701c93cae32086389e4f18f437c476da6a61db2792c58d0b613c8e17e80789e4303a401d80749e3f038c2544f158a4205fa789c39f01c93bde0dd8ef69e2319940724f0d89e6056234dc69b169129c60db806d14e13c2e279815300661062783c1c5013a3c0e32e876e9dff00740414efb84123be630b824686370c8c18d86a29def0adc9734ef58b1a18e2779c74b0e6d3bc63a982189ddf18f431c4ca199420712774c3bd1dcf13b424c84189dcb) (q (ReplayFast.packedGroup 6 0x19cc8a78ed722a611fc1dc82a90b8a1fb430e861f227209c41be826a9dab24bc90a8ed528f5485649780710a2e136c90a923da47a10a4212929ea47b4a4c2139296a42b01ac0388673111a037406c90b90ae64a5285cc07100de10940209251242e4a0c1548ef981de3a1a76ac5072916109c212946501ba032c25489c11daa3be274fc02900323a7a77cc427084a137c037806b0052006485c8ef907f142e6037806d00c2493c94b91ad242a19cc07781a525324a0403a8487055217145db93991e2f506c00784129dab032c00c803b007e523478b90b9247a11dc5f38ed4a91f0644056548d805200641fc8475218216bc846548b89be0374065807100da46bc90b84a901de47cc080884d0bb21cb403a803b008242ec23a9292a913137c28b54878472447aa42c03b28020272779c1891de5475ea4291d7030e4212a42c189030641baa41c92f0a39520601e80fd1cca2132a3fc92f28f54ef625b8549277951f630486c9284551ee38588c4a8f3073c9f5547780520064323864507ed51d60b584db0a3d51ce06e80d90ae52e065c08440a8e30e9c37c546f81ba00a4a30546d87721102a35c1ab282551a630b83f8a8cf1c2c500546581ba036403586e30ae23802490c905124207b44f94faf9ec63df47ae81851ef53d8ea328f63030e3ebaa32c18903063d82a31c1ed0b513bce04e8ef302395186323863d08a9517e14d8ff8a5b7005400292daa8bb19142d8545b8b06168aa2cc4ad2669515e1c183b0a8ab1b1ca29c3470dbd084e74e872704262072970c3b525c13a9675282e2a8a30cf49f24f89804a00640978389026501e6036806b1ef201bc7c080db004e0e0c1bc83a704ce3e247c18f7b060a01e2a27c21b0ea6050a994c6e301ba032c25489c1265149961788a07870a04b24e0c0dd0196191c254496b8d8a24f61a99322869b0d34099492f8c36513c1aa93e712d624bc384893c92d7036406e850d0ae6499436f86c3138225ac2048a069383270438489b4940f281c38489da92d725f4384896aa4cb01c4037806d253a470c1809264a89f22cc38488c8a7cf1b1c36f52d387164f9a449c38925a5222e44593c1112551362a086f8a897477c56554499176226420488a8a84701c4037941f8b1617ca405c6bd10164cd2318c62f0c6217b2a0dc29b26894fae14d89fc8e3f1c7c10b53e184e209ac16993db86fa0dc29ebc16302a54c560e792d18552085a953c1df08354a4624d841a8faf0acc3eb525b81a2033c33651f5877e114a8f5c29f01da4e623f6c4430cb620643f6517f815a02c487ac37f25a54386292817ea1bb01940d98ae4a147130484dc3cd0d454206150821a889314fc22492d0a0d71714834c61f0d3541261f8805b0b6d272624b862b079a11524e1c839102126e641b879e93670de49f5459f8f3e1ea438e88670b3e1b5a4d0ca57144e266e08c8ab09313220445181191115257e2c285891a79254637283790df1253e25b894d8d9a1a8a4a4c3dd128b16142d1467b8cf619f498a493f897e14c41fe850092770f6c30085a292670f749e5492b8dea1bcc488c19b0332015405848f58b1a3bd49f0863291d7118446ac7f7104d23362d985b100be4f6a44bc8370c41224602c80b4911b4a648068425254121de7ed924f084a4942275d24724a6187c92c43ab8b0a169419ed3d7105107ee0fd828c822f474400bc3ab002e42044ad4115a4ea430413b9286802f0eac44688891266005c991892b2216035c06a80d30d8a1b0c448890f25d225344aa83a512be27244ab866d0ca647ac17f92a6802f0eac00b894d0a1a225a00bc3ab111a254449586c1002e0e1404781950336044c2a585411292253c25693a30aa61fec40384ea802f0eac00b8513112d005e1d5888d119a24ac26f888912661b44475910b01ae0354069802f0056006c4a48419002e04d41c091f4802f023c04880172056437c13b90e0802f137c4a8887701ae034c049808f010a024408b8119022a24441c082f70d42005c04c8187128a4c2c4a7856d0aa643d200bd05120aa413c82c905b03a60ee400b87b70679223628a88968757223446a83ab21ee23d428a888491eb222449990f70a1e23d2487c09301221a4477748f58056006c28a812f22160354069893a8757235487b888d0756222448488e30946442c06a80d30126023c04889990132243c1288a0f1dea24fc47a89d0927f27dc4cc80d501a6023c017801b286e26ac1fd83a5142a0f841c890c2921f442c06a80d3011e0244850905105fe0e9485148f582e6412483482ff074a41aa46ac3ab11aa50ca473c8390c4923564449447127e239c4448933111a442c47a94370a0a243c46a48f591ce222447a88d512cf1b1499148f5927e239c4448933111a442c06a80d30056006c47a890f0a1a04bc49dc3a521b9243e06b80d3136615b48bf48f5911224cc885808f005e006c487889111ea268436f89671276262404c83d907ea266a49dc53f1275266e82b90b90602426a49fc0d70192024c2a8893f0a6a14fc254493f9112239c99186c5136626e42aa89c291cf239c1c2941a926703540168229127e24b636186de91cf137c44688892216035c06a80d3005a24cc2b6899b0d8608a41d289c921ea47ac1c8892d02e6239a8f5d291236e0c0492d49c9a3d627242ab89d4a3d7154c2ac89eaa2ff) (ReplayFast.packedGroup 6 0x752271c02900320fe432583f483ab008c014801903aa487c27189e189b6075e1fc81d707e9138e0b5921883af192c44941d580e201b4012801901de0754955929d2386136c0b581a5026604bc179818113b649020eac0ef00de01b4213857f13c2140c288850f09b622a443a88c52376497c20484050d66138c36b885d03aa075c14d928893c3008c4f092af1e624a54500c16b13cf3e2476b49e181de008c014801907f20fd4325845d08ea224c0b591f7140242fa4edcca11d39275e219892f134b26944f049b5a016108c80149a58e0e279a490c6dd120921f630b83f689df01c427791670afa21f247fc07121fa443c0ca88ff207d21f621984ef10fa17e406e80cb0952185c30889d713b624bc4f086b10dae218c42e87e1100e10ac1e883dd134a152426e84ab096e4cd44da487d80e2459c06e80d922d215f449789e10bfe18044ed89d728fa15ca277c43301ba032c037806d09de1094213892122c244cc87691730afa21f4254846908ea45bc822847f1dab00ec0748ed4924313bc21289210fda01ac6e9873a924313bc212857d1242457c889911121d64402888c02900320fd41fb86090a225122875c0ef08ba11d48218a01830a5212490c06f00da018401480190a0615f489890eb22be142c9f68e9f222611a489080ef1d3a21d48b6803f039e1ca41dc910102021c4247fc185110113be27788ff0a1224ba47fc4ef00d601bc7c08f91086623fc28589e112423e4c2e0860113b651f44eb492189de137c03587d91ef923fe2be88b28e4301ac0378f8105363e120ebc1a513f907560eb81d50e3913be0358f910afa01aca398f908867037406c80cb00e201bc036806b00c215dc47f892f08663e347bc8f91095211743908f7d034a13bc28b856d0a92148425c84dd08d211d41f58f8f1eba023423f83b91242110407586730eb63e14a03874689df01ac0378f811f2201c47c68577125e00a400c84df0a0e13bc3ec8f93084617047c583f92846519a3ecc06d00d63de40d2806f1f0201c47c680610ce63e147ca940701e6121c2e287d90826003c00987508fb31f649c985d92732002c09f472181ba032c254845d00d601bc7c0806d1ef201c47c680610a3e14742a493bd09be12dc26e8f7d08d211d40d28f8f1eba023423f80eb124219cc7c28f95280e1c84a0a492180d601bc7c080711f1a3e4c49085c113db27b450044338aee519449788ff00e201ac219900500d601c46fd8577138205ac28f8a0789b221fe01280190df24e6c50344338866444443f51278ca217e433b5111925e147c26c946513821aa401280191c97499437c49f381ba032c01280190952270444986a90a92392a43fc433125e23fc893806f00da01ac7ed8fa1225e069428f851d2016136c26f8673200640347fc83b5090e1714079941b082510ce49788ff224e05ac03580dd225e402c7fc80f300de3f6c339900d0b8a121ca2f806d1f42069480480d900c227cc385882710fe1f8c21983b527324e4c20984df0ae527ce49788ff224e4444037806d00d601847ed8fa1034a44bc385900b10fe19cca2f900d1ff2121c2e280f315ca519c40c86090cb650ac4f9512f80d623fc0378fdb125e00a400c84230b82400c26d851707f251f4a33512780d651ec0b58fbea22307a4037806b2222090a88bc58b0b6527b62ff860113d94446a32892f224a05ac28f86a909b23b5c8889116a24b07a4037806b047d445e0128019140d44460f4806f00d60bc411f4893804a00640998865825e1aac44945c78fc621922e1c29b00c24f549f587110b8e170c08181050e3a217436b88c4a21302244354e4ba4ca3b5a12bc2a704ad23fe47f8e4b125e05ac482c8c511931c1c46448ff81ba032c47f8905084a109c8b084a908d211d48b79045011a11fc01d80e900da43b403791331dab451c14d911500c206949a44921877211fc06e80d90b7615cc2b884df0a422e04209490591fe392c49780dd01b2032c03880290032459c8b484a90852456c48294670ae651f41fc8507118a180445b49058bfa17fc4f983eb0beb0d4428f45f18bea1a442f848ff9c96519449780dd019623fc25489c100e2450c76a81e90e16248437b8477207e0a5413d8904924301c43858e4f1dae185c1c1939b124143be236903e9dab01c4a4348ffa8ca109439d87ed8052006435486a707f2393239dc0dd019612a433989c111fe458c8a080f10e761fb48ae846b12a11fb6037912b0b8a0aa4243806d21ca037406584a908ba036c0308027011a0ee43f6861d0c3e44ec1358273269606ac87d473b80de44ac8b185c50552121c22e80db004e1cec8ae83b90fda187430f827122751cee037912b228203c48b182a908ba036c013846b08da3b5c81e838304ce44ec13b8b490e760e5247fc45d08d211d42388ed706f223fc1c18ed4a1d340bc0d2902a91ff01bc8939033070601bc89a912f01b6009c1338637224a09dc30f88fe9dab01b40308ed521de452488b9171208e03c414d81a5011a11fc86fc03b26913b56036806b00c2121c86f9087222243a48a29041034a021c01d8ed4a1bf1714154848701b601b40308027011a0ee43f6861d0c3e09ac86f9035226e442401d80e9034a3b5603a8bb723d5392ea3280dd01b6032c038806f004e3b548a68e4b225212a4212842708ba452c8a8846908e2))))) (q (q (q (ReplayFast.packedGroup 6 0x13542bb857f0eea03bc0d4887f229a3c6437c888f115a0e1c89783d523e6061485d48ad804a006409a85110259223e077818107a921fe2bf802300e201b443f8e4f21ce1be41d391430e76455a43fc02310fb009400c816b12c2392a3bac02300e2009400c910f242e3aac0b58e4a89ab0d3421481d7004601c426a8775244e01c4887887b82d627ca3bac1d700e2485a26ac13b069a010421481d700f2075403884d5247a19cc85c92a089ab06a407780dd019612a4038806109aa45a447f867322d6122403a8727281e20748b2808721dd135606e80cb0952008c2a8816b11661dd444984d509b2141445485530a6622b23bac16b12c20a1443f473b860a212a1eacca100e90a16012801909b204bc2a3851e82770d3421481d707aa1cec09d81d3039e19d406d80710032009c93d9243050a0bcc135863f04111cee038867522d10f5603c80710cea48f20f8c72700e904ee1a680410852075c0ea807100da0184012801902d619d48e281b3138215dc91380ef10ea01d4394872d0eea1dcc0e28181025e04b428182df05e60d044549243111e04ec0f883d50e21027e13d809e869b01c403c81d72526456c0b58023069a27cc03892ad02d621ec46286db269d0d36038807903ae4a4c8ad816b004a006439d887b118a143c1a6487b8bf217fc30088bb116e19143f6c58b0b611cee03c81d700e215fc949915b02d63ca40118a01255911be14d886a83af109c21281d5090a01e4038806f00d6018443e81b309ce075c91e924f0ce6223494085c501e23c5c90a41d783aa01e4212842710fa01bc0eb816b22561cec285887b2281075e0ea8079084a109c237887d09ce06cc24284a30e7621d4011806f00c227cc0eb92608e77008c3f6873b22c121f603691ad21ca46f40b5806d00de468c33991bf0b8a184445d446f88de21f448d86112891260e17c88709237075403c842508de246c0b58982923701b487284e71235260e43e842500f20754037806d235a493c43d928090fb11bc212807903aa037406584df123621f428584a892371214011806f00da01843f690e522561cec0d9857f226a450481e8087242921f623780230fab258406e80cb095215fc28189e688df109c21281d5090a01e4038806f00da018491e9161237a49840b581b309ce21d40ebd215251501e60ea80dd019601b401480191236075c23783f509b61f5403c842721da139c25493ed0a2222a203cc06b005200641fa84db1ba6135c277947700f21be23eac029003221f4237c91b03aa1544038806d0052009400c846f09b6260c0b583f902660bcc3ea85b30dba146c4d186990d1e14024d1c91b134611ba4d3c06d00d606a40d98f988fab05ac34b89a688df128c0358dd303ae13bc1e881d500da11bc2738f79084e1cec876446f80d6374c0ea81d709de0f4423784270e761f52108c4130022084438747d588de1214037806d226643b4234847522de41140468ed488df01ac22e848500de01b40308f791f0211bc234847503663e3c7ae83b9139a3e4c2e088570faa2c6422085251ef52736035806f1f0201843398f951f0a50549c991ea88df021c0468f5d08de3e3a4e2c1cf042923fe0378071225a0a6c8a144d380e201b434e86910a01075e038806b1bf2246c26988ff09b605ac0eb48ff8afe01c40358df909de51dc37c80cb00520064251941907ea144447f44d380e201ac6fc891b03aa154406e80cb00da12a423884691346439c8b281b309023a7c2698531139a44944e249cd83aa154448d807100da01ac6fc80dd019612a44d190e7036611a48b284811d3e11c4269853108ea438c932870b1399499603891258a4a43f2871c51311fd3a7e03580711bf2037406584a9134611d481f8e9f06ae23fa74fc06b00e23e34043806d21ce01bc89680610a2e137c90a9142934705ac4d3491b87a20754014801924ca438c1fa83f908d23a7c03580712536154403791f30a6a14944d18617048a07a410184d11236402e40287a905d13a7e87181d5252a01ac014801907ea11a48038475252e402c74f91251f994a5e035806d1f4206cc0378fdb090a01842e088571ff25034a0d529583aa1214014801921c60fd4234806f00da01842139295254646cc92b808d0366139c90a9286a52b00a400c946921c70754038806d09b6453487184850366139c037912900da438c0358f8700c205bc43a9215227d1d5e3ab881b0abd4996014801909ae11c41fa487b890a01840d984e710f64856078829b103a1d44393800300e947de038806b1bf21be28b3c02500320e1c1c5812ca2bb171498a515383a627f28a7d43b0b5145261508b48a28b03c4038806f245e427401f827b28020e520ebc0290032075a89bc54507e944d6065801928324f7c898c6490df144be0658019291d448670e8216a22701ac6f550eb87060a524f0c0db00d6009c139826713c23d9413a8f6893c309dc13d8fc893af09e47f544ef8052006435486a707f107564eb84ef00e201ac014801903aa15f42bf8e012012407c0b590eb2052108c4f050eb80d605ac7008e03140319d443f49a789b6269a4f0c9e12031269e449898389b6138a4b0c02500321aac3548132886725844c183db134d07564eb84ef03aa10cc288850f120910ce2128429004601c42be857f256a4a747a08a0083ab275c27784330afa) (ReplayFast.packedGroup 6 0x46e035807100da3e9403c812f1f86069407e813f0eaa4d8c2ec874f00d601c47e180dd019612a44e0811b069e010c0258f7108ea40521a7c45d0cba01ac038834d1ee2032c00c80ad04e601bc038806b1fc23ff414d82c0869b06241a6411b88ba10fc32e806b00e201b47d28fc301fa01bc7f08dfb1bf2044c06d80610032009c0c092d30a9a0d3c7b8847508da405480e804b076e046c201808d0e320b7c7f881cf04ce09ac7e8837f04123b5c79244038116074c388434f80860d36075809c85e31d2c3ae41d7805200642a1913683ab01ac038806d1f4a069407e806f1fc207540e2877126da4b141d3900e83ab01c403581831f6d065e0c48f06825f04bc2bb806b00e201b47d28dfb1bf201e406e802900323f0c0d281970afe075428884a307ea44d480a8f7100961354219818901d616c40e2858d0ede115432e901d08be02720eac8c9118a143c25188a300e201ac0148019113a0fd41ec9014832f01e4035807100da3e940978fc30aee01bc7f090051bf637e42518ffd032e0c14807857f074e3b5a0cbc06b00e201b47d280cb00c200640d280f3027a4db43b881c5030206240578f70827716c434e84dc825f01ac0389005025e01c40358351200904be26f83530a3901e606e80cb00e201ac0ea8079027604bc25489c103ae065c1788f8d00d601c46fc816b140e224a178c06f00da01ac24282f1069a3f7c7d1901b0366139c7e08ffb0b820a6c07993450826003c00a93ea869b0bc41428485032e037406584a908ba2704037806b00c2108c7c9816b1f8e3f9c80088930536136437c834f1eee021c023886b1f750bc6142806d00d621ec7bc8f7d09ce1f62108c549096e13720ebc0dd025e032c254813b00f20754038806f00da01ac03080191bde37c47c390051fb63e848018485136a06cc27383b50ce6517c4468ff90b8a104c3ee82f11eda3b4c2368ed7200e44bc83582871fd904be09d807903aa01c403581d7025e08447e1806b1f8201ac7de806b00da3e642738f7d02d6108c7e389a7050a12142bf81970aa20a6c20186f904720d3c1a6940d0ee9100e37a887e85e3021c14d80ed0e8d0846097813b00d63efa097c1d7027601e40ea807100d606a40978def1be23e1c8029003090a26d41da857f04220bc47b682f3225e06441c388ac85e301ac030808701d6517c3a3421180d601c4802806d1f42139c24287dd08261714339900c825f075c09d81d500e201ac0cb857f025e3e34108902105e201c40358df91dad0bce17986f8869f459c897421180d601c46fc821105e21be2108c0db00e201ac013863d0c9219c4a378ffd04d6408c80e829b1fe212242df9068825f01e409d857f03aa075c038806f0e42100c0978503042221f42fc85c109ce26f433885f0842304ec0cb857f03aa0a14201821105e711e489a421185e604ec03582111eed0bce0ea8079027615fc14281d70e42065c76b412f80f204ec2bf840300d604bc7c5842309aa11e41088f5c825f075c03c81d50aa2009400c816b02660bcc09785f90b820d3c28d84d30b6a27b434cc07100de1b242f9412f82d604ec0ea806d00d604bc26f84e70a361b747d5412f82d6075403c813b0afe100c14281d70e4201ac097851b0d32406c3ea847904223dba34cc57f0806128c26a45c38536221a26ac6450865100e0ea828500f204ec0eb8721032e1be2142c55101ba01c4036806b00521a6434786e31bae1e7428084e7108a26c20cbc06b004a006435586a91ba205ac099412f80d6009400c86a50dba142428a850f1f26406c66b899d025e0f741ec85471376065c4c24211827601ac012801904221b7428a850f069e04cc7c9421181d6021c03c813b03ae07540d4872110fa121403582111f16406c0b582391f9e3fec0e7804527d6100c2e1421181d6021c0ea80790276075c0d4872110fa139c242806b00c20ed40238285047240047c9829b02d61d1c2e187dd04210a16037806b04861c8443e84e700d613547c28ded222605ac1428ed6910f0a847f544d5876a03ac043848503521544035806105361d1c3ee84130b8a21fc14a84d504f619cc7ea487f8dce1bb43798ed690fb01b40358dd71baa3e8c2118fab0afe3b5a390c06d00d621f439082f11ef121f603584231f160bc6178838511591c8627380db00d6009c39082ef10fa08e47c98f7702d622b47c4916706fe140c800826711e609dc7fb487d80d60a2489782391f251c862738551090a06a4065801910fa5064236887f0e420bc40c888ac8e4306a403580610e423e147c780f3011a4d2a43fc6f10dd61bd406d80cb00d600640138273225e45fc7bf8f8504ce09d47c1487d90fa1bd406d806b004e3e147fd8fcb1ed605ac17888ad22ce0dfc26a826713ad21f637b86eb0dea01ac079829b069a1dd443e8f8a8eeb1bd403584d507160e1c4568f5d1ef6021ca0944d591e6134c28185b711e20f7447d434d80d627841bd837f115a3dfc13d8f5c83af04ec03c81d500e201bc036806b004a00647f08fdb1f363e047ef84e702d6108c7f3857f03ae0bc47c49167047204b4281912f06fe23cc4f08fd883af01ac0378de51bc63b5a09dc07100de008c0eb834d085204ec928912d1dc2499c0b586dd050a3b5c0b5806f00e2459c11c912f110e48bc84e827b249504ee1a6804103ae008c0ea80710276)) (q (ReplayFast.packedGroup 6 0x13641778f5e880b1214036806b1bae032c00c81d728323e8c22e846d1f2e0ed47d380ff030614942208af502f50bbe036806b004615f47d489a71f3215dc03c80eb031201ac011806d00de3e6c08d848500c23e7c14d81c6850b1bd4a3b887c842301b403580891f2d008e219807909a6046c2138425050a04f408980dd019601bc030802305de12a4108851f0dba48849308405251513562a484dc804710cc03c84d310ea046c212803d050a03f403780610aee15f434c80ef0e32497c202802309a91c6608d843309ce22a428489048d3301bc030921f240a06cc24284e7242a483a271c68b0d0e1402269c285086604f408d807909c60bbc38c851f125e1a642a884d28e33044c065806b003212dc26e854b0a9222040578f628d3301ac36e85050d32228c4e088bb0b6222dc1ee85fd20350bbe177851c89c70a14219813d023601ac38c88c50dba1424454857d09ce40642119028850b10cc09e8921050911e625784ca850b10cc08d8721050a143c28282ef88f224ba142c13d0e421b6c27783d10866046c038806d005200641fc83f509c6228ca1194490a1224bc2a8828509a614042d984ab099620143d482ef08e21be2177c1e9027a01e4177898906fe222a390c433118a1c6621988c8832f010c0cb471585364dda388c5010a2d1c362bf86f886d30da471345b5834a03cc3a844d98112021c0358f6101120234065806b003250642368fb889ab069407e84d526da1dc40e281892161008e077802303ae399426ac43f2511075e27781d68967021c046909e88670d4409e4405834a03bc07e87cb05361c9c5db9353258621342048405268504f6035806d027a01e408984b3086617640b78fbf10ea01ac0368fa1034a046c4da806f1fb601c4030867328be22347fc848701e6031a219c06b027a046c03c806d1f4203f4089816f1f7e069409f84df09ce10cca4144b380f201ac036813d1f4201bc7ed8df11bde046c03081d71eda12cc22e8469200e11fc1dc8fbf041b010c04380fd034a0d3407587370e664db438a881d041a07ba259c0dd019600a400c84a907ea140c219c06b00da04f47d0811b00f2044c0b788a909ce15f480441d7a8ee0374065801908ea12a4a0c81d70df104f609e80ef01e2483209ec079007a01d40388433027a48f2219c13d086511e627388a8827b01ac03c811300da05bc394865d007a03740658479095222cc22e8475096604f42a8947e8967461c1a6905488f31cb43b9807900da15dc2be813d230e46c40d481c5030645da09ec06b00f2044c036816f10ea1c9c9a9811b01fa04f490c843f83661006273813e827b01e407e872726a61ca401e811b00de0184426813d034a100427384050e224954106881c8867046c212806f249e1cbc9b187270fca4b0c06d807100d6009c339888d2502121c2e2829f057e2d2432d8273281649ba1e9c1b303dd04be2148f28823701c4097921100f201c4097921702360f4c8eb8079023604bc038921707a6060403792070f961cbc9b1829b01e2032c00c890a87a701c4036918d01fa01bc90387cb0e4e1ca421f865d01e200f408e84c90866487421483d907a6489c04e908504724804386808d10f211b4911443380e200a400c83f508ba11d404e908487770dfc0cc434f81de01d2179c7cb05364d1a0eac1a501de0f52097c12f034a01b403881a322f904be08d807901de00f406e80cb00e2075425489c108ba04bc179834f077647dc2a4854d08e2475c468843308520f7446d84790e6e0d3430b90d088f303bc01e8e7e886701c486391f91d2e0d32201c34d279a1f2a1ddc11300e201b435386ef09de39bc7948e2d033e03f40c48ef307ba236a1a7c0dd01962704254807100da018423a846d08ee47dc35486a51cde3ca479e8429011a3d1428b867309be3c247a4848324290bce06e80cb0952046c038806b1bf201e40378ee105e6427423a847724ba3b5c214926685e701b4038806f234a03f477080dd019612a422e89c101de00f40358df903120d3477987370e7213249b68773109a071426f8517125e154c37c93290a9a235a097c0dd01960754254845d023601e4038806f025e0bcc1a79251249608e48a2434f81de00f403880750e521cbc32e9363069a3a0485942f3825e037406581d50952117408d807901de00f403882f308520c0c86842f3825e037406581d50952117408d807901de00f4038806f05e64274181d40106990bce09780dd01960754254845d023601e4077803d00e201d439387290eb219741a68303218e11a4179430380e20c0c1ac87ef20dd0c0e06d806f00d6389c12142f381de00f4038806d00c201d4393872926a64b0c32e834d20b2433485280fd109a04f4150840316920c0ca0784b30776202a097c0dd01960754254811b00f203bc01e847508da04bc42a41d5823601e4077803d284a15dc08d807901de01c40e291d7030606040658019015e151423a846d025e0752144c57d0a610756038806b1bf23a44179412f8196060400c80ad030603bc01e807100de01b40308287051247ec8f191ed23f2479c8be83b71d3a03f42018728823701c40358df900f2032c03680191bf640147d280fd025e3f0c0d2813f26da1dc408d857f03aa03ac7b882f3094650620eac57f0aee01ac038806d1f4a06946fd8df9038a07540c482f31ee1) (q (ReplayFast.packedGroup 6 0x216242bc06910ad23a62a0853491b714f4201434d80860d323ebc1b70fad235e15a9402918b03dca0c48bb8a8204da1cac0e90729220604486e10dc6023474a92fd1d26022c74293d11d063bac74d86970d1e2202456c63f271d0da6157836890ff0ab4706486b8c9218f4323878b10d60344058889d00421162435c6490c7a191c3c5889d08ad1e2e44388bb016102de31e80b68cdf015c10440b7816e22b4043808d0c8a19bc86a886b10fe1e2c3388463118a4362468c6110835232622b845509720efc26e48ad8c8a02dc435866f10fe1e2c0468087011622b4854867108c642b4462c7f1106e4d7c37e89f8915b21ac324887f0f16117437a86f30dda1b9c0468087011605e43388ed70916118c22a87f1078a22b245dc01f004209ac0718454915b17c441b88bd0b12189a454c5c50e3d02de435866f115203dc324878b0dea1bcc37686e708ba02c402680b3030202dc00080bf011a022c456927d1fe6482c03a872d0ee622de2bc81c4915b11740588057009a05e476b8242915321ac07b878b08ba192405880211147122c22a489d8dea1bcc449c5330d424bd243fc78b011a021c045887e911702240459368910f033c068826b006a115243fc87f0c8a27bc0f6827f0f221fdc23283db12e919be43588870cde022c0468087214e1e2c324845d01ee021c045808d214e000405f80b301620604026920b1cbe3fca337c8870c9205e444580cf04d600d40ed8089011a021c83880d10112023407a91e90486184433788bd08363cea445c86b0c92221c445888f810e02340449070911b0ac4072488b8f16117437a80b1003e09ac15783ac910f21ac3c5864908ba1bd404480870116125422a803500420f341e2888727be419a443c089010e05e4137826b019e0abc15880b106e241dc83790650d2a22062e285f7117921fe324890090fb07b413f478b8c8a1e2c323898e8f17191c3c5487ba6be07b443cd37310851e2e3248087011623bc31e81ed132a09fc3c5935e90eb0b4c194486b8c7a247c322891d26be21043fb808d010e191c48a84650c9223a404588430f2621ac2d0827e90d7191448e863d123e4d7c41e88230b0a191c48a85a307b6244a42ac81d001e102a3ecc69f0be51f562c6863f0b651f2e078871e8e9308643a480748f3b0b441bd83708eeb03dc059471fa5b61c7a3a5c49d0e4306ec2b8471983a6420238ac05b02691a661f0898c8ceb04641f08e4c8b871af435986b91b9113be68983db1a8d13666b583e11a89026e01d809a89a7058c5da446f839e0a9c10a443381ea4b5a202cbc707c22eaa201c4b90a650f563518e630607165c01b42f3a5060bbe1de8e22850b29d452f833515cd08461d2837925e9075e2ea929082f3078471d413d854e0bf4438409b81d2026c03a411b8c821664226863281bb151c1c5913081b700f49fe40d983b208a203ccec502fd0186029808280471714968400980da01ac011811b050a00240308f9901ba032c254842500f201b4238918a80f31094179842700da01ac6eb8ed72321018600482850046046c03c80d9007a109417980db027a0184036806b1bae270437c406188ba01b4037806108e211ac8d1905722f646e4043847f08de46aa09ec0db08ee1094179842700da01ac6eb81d71dae46f206dc0dd019612a206cc28501ba032c2548079004601b403580d91ebe0624021808700de3e6c00482850236036c030802708ba0d3439987590f9e270409e847108d63e8c7d383b51f2e11fc22180ff034621ac0bc861d0b860d64138413d80d601b46ea8dd70df103660118009050a046c035806d1baa375c06e80cb0952075c23b8fa31dae108c7d54009850a008c08d807901ba0364065806f00da01ac09e84250096108c7cd8f991f5612a4339845d1f3e3eb4079829b090e08442368f971f4e03fc0c181a30012149429085711f510846035806d00de3e6c7cf829b1f32117410880611ebe21ac7cb413d827a0a14036806b0046375c08d807901ba036c065806f00c2009c1778f9b1f3208447d184a903ae11742348f5f1f4e010c0c4847f07720d3439987590f9e110c30e8f9701fe068c435817905420d641388f9c85df109c01e806d00d6375c06e80cb00de12a422e82ef03ae0c0c8c19191209608e407491850e2a4602181c06d00d6375c0eb80dd019612a422e8427007a03bc1ea830320bd0f56036806b1bae075c06e80cb0952117411c867307aa03bc01e806f00da01d43938729258619741a6904f22ba41821eac03d00de01b482691930806465a177c06d01b601bc8c591a3237a03bc33991ab237e0a6c3e585c50e4e1cbc961936316924c543e991a923360da48da4285804604f408d8079050a109421382ef05e615fc036806b1bae1be4a3b867523790bce03684ef1cd50bbe2be806d05de0bcc0d381a9074e46da179c06d231e06d41d3918885df109401e857d00da01ac6eb806f00c20bbc8c59183231e075c242904b230a021c074829b26910bbe21384250afa01bc036806101de0f5417782f32376468c24291ab22f60a6c3e58089268d0bce036806b1bae01bc03081d708d2413c82e905b090a0234179905285df032c03680290032506482f82ef20ad0f56077803d0aee06241ea42efa7da4442142c57d00da01ac0118dd7023601e46ea8f991f52269c142870d080a) (ReplayFast.packedGroup 6 0x3ddc6d44da78232369a7d6c6e517be2f743848bcb1efb0de47bbc53b1d9532867c18ca11a910f2e1e5909a9edb04643838d4b1b4f37044d983e11ed9336e61f87070e1230f46168ca18d4a3e82202cfc7080932065f087091799301e0f48e94880b301c08c8ef31d06077c21a8fbf080a3ddc3848fad0dee14ec1b992f5071a0b1c34a869f05a6336c04c8ca11b56320435d8ffb05ca1e943cf88390f563c641838da70416183c2f94cdb8e123cec7be81ed0f4a20944c683dd19b53eb60ef8ef3180e3ddc20284351f7e04643728fad013232847f383d906f23b2c6854fad9de63a0c37284351f9e16140f689b306f2254476586870d12318c16482e70f4a209441c85a51e3218842fc8fad1a893f3e3728ff71a813dde202843503be3bcc6038fbf02323f6437b92f5058e1a541698f77013232847e782e520071e94800c7f508c53f3e1998fce9eef350c7bb81ed0f4a20944c68ffd87ba33827ecc405086a077c7798c071f7e3f6404c8ca11ff33fb46e14fd99fda3532202c43503be3bcc6038fbf02323f647fc86f70a764bd416386951ffa1c245e68405178e16147fd82e50f4a20942d185f9269d3ff65f08bd507c23f547fdc33326453fe60ef8ef3180e10d47df8fd902321b947fc83e113660de47658b7d05924f0c7eacfd505c93fe63728bd31fef0de47654fed8d4a25427f3c11908ca1fcc3ff84cf095614ca7eccba9174e1c243528fa1173d3efe08c870b0e0e3f647df8099194236b429d8fe6994307b41f08ca09fcf0de44494fbf9a8626cc2c281ed1eee1e9441288391f7e16927ecc70702322f545d489b307c22dfc4e08fd59d261e9a7e7d3231b85301e6038fc79dd6228a7d0c53b12a13c662c486530c41301e0ef84351f4214ec78b8c070b0a0f847e38f189f433e840ef86e5086a0de47658c35181a2ddc2c283e11f8f026423287f30fe2208c41b85a31f7f449c3104fbd813211927ddc70b123d3eb632885ec9f43077c21a8f8b0b0a1c1c5bc8c0f01320f8423287f3104624ec6014f8b8e0e30da3c5c78b1f130dfc0cd4f8797621c245d54ef383be3bca43ccf8710f21c1c6b848798e0e348c5d888791ad13e1e3838c18965f2cd43848b2e9f0b2d743848b4e92431c2c4904f6d97be3db404c93d30f493e0e69b87091a953db65ef8f6d19313dfe3d482e69efb3ddc3848c5b1eda2e7a7bbcba918ca3db60f68f6385920b9a7a9cd390e12353279ecdc30e1236aa79dcd330e12350a78ccb790e122dc2603cc0f0e12301a78bcc370e1230a2783c3791e070b4c1cd837084bf097c4a8487983da026443c93569de7221c245845507962d242544eeb879a0efc770c6170b613aae1fa85b6939b015c05741df805227340ef8eaa9dab50ec1734eab86fa3aaa769c82710521ea44018e9f9d3e0b9a762c2250be53aae147829300ae03dc0574e9f8d06133a749c80309a1328634c826191aa11920efc02903be09842458455079619d45a4c53b0a6519d64a787090e1635ca0efc1df04c33a4430d8b48840f1c246da41df840e00a413081df0c2e2d22103c029139a081c2458455006600841df81350cea36fc6e58c3d1a922d941f08709023239347498db48ceb1c2c3838db71b8230fc6a58b670cea3a4a103c2070a763a4c12fc68b0a65081e130825f0052273424584550066008409a82071d2e328408c8e9b96d21c245aa4ca188aa0efc12584351d3636ac69c8db90b0a4d5c1f0883d22be1c0437e915522c60db412d83cb0dca14cc65086ef190e0b2435d883f095a35f436490a29d371c246e18d4d26ae0f849d5883c9d2f31043848c2e840f098412f824b086a1c2c3838c3116ae36b408c9357107a1e8c4e08ca11911077e0ef80331145077e2c586090b6616c410383bf03be115274ac58b0c1216ca749c53b1c953a463078b84969319dc245825a95ff183c5a44afb95f62bfc742c3e1260d3a0e1e2849308a927362a089cc805300a41be846d052539fe1c689888ecb1d949a64e4b8dca4df2713c823131927b6245845a93af20f441189448053275c014407ba6420d92014c9ed1c96389c1c1849f08da129414a802900f5389e06f80e11c4d39be01980210265392e72586769cbf133c727c803104d392e24b82b11c4d38ee1e683bf0b6138b60f281db0b65389e138803508b5383642f87a10ffa0b946e9c683099932861cd93e08053116c01493fe8fdb182c3f64b858d864d3a5a4c6c30bd92bd608c8a2e95d700dc16d8a0789861a8a500c4af269a4c7c26549f38986053c9da49ef88d63b2a3b2c76526f127b612f8093093e116c014846b0dca4bcc34684a51e264f6a4f3d369265a4f02314c5890ca618a24f0c3dd260d275e29f85330d1614fc37192f2939b14cc34586e326f9270619a8f4a937b1ea47a549bb907e20f24dad3b3187d26c62ff8da6934f402c26849a38e1230624cecc190e0e305a4cac6170b71263e0f082ad04e126261c183ac930b185c2d9497583fa0a524b0c4ad275220f24a7cd5f0e0e3582490c70716ad247e3838c3092371c1c52f49158d5e1ad45f5490b81d63c0a482c1b923f924060d68b848e3706b438d48ff81da2baa0cbc0eb032d23ee0d992fe87330a8c1cc48f5854e3d4a04fc0f910d10116022809e91e71bd447a48f1835e4382477c6a9129d14be258852e8fa703cc3e9485988fe)))) (q (q (ReplayFast.packedGroup 6 0x3fe468c81ed07ba22723c5c6e50f161fdc1bc846b1b511fde0ef82608f17077c6d382618916115a0efc26103be191c322886b0c921e2c3fb8879175a35c468f8b391aca026438387091ade357428a83f319ca04c455a83db207921e60ef86490c8e1e2c1308879167a1c1c3848b3b166e145450f48798fee077c130843510f2224c2c2889703da23ac04c846307b6339c674870919c61454545495f89ce410a475c6471a4634843848d1b0a2a2a7244bc6491f0e2ebc28a8a36912719146b48d670e12356428a8ab090f31fdc13081df0c8e191432484350e0e348c6b48bb1013207b443c89b318e60b2419a900305c521e612588788fef077c32486470f160984322886b086a2dbc6028c1515fa306460980990b0a0fcc5fb83db08ca43243f886fd112d1016125935684c3077c3238649086a1e2c130840516ce1c1c5b2870916a6145451544058c8e1bcc1eb87f7112610146a58f830e0e352428a8aa69127191c32286f31a7e02647f383d91a111fde3248bdf0e0e1c245ee8bcb0a2a290a1ebcc3f0e0e1c2461e8c2d0a2a296a130c4350fee224c13088eb07ad180e1aa86de87af077c32486470f1619141eb8b5d1f0a1c1c5ad8515144d0f5e13087f71126077c32486470f163a0c43586f3086a046404c8fe707ae0f644af87070e1226f457d8ae90b76183c36186df06aa04c481f9043208a12142068603106a1f6a574c64515d2341c62985890d6e3c64164883d0a1220fc2568cee95d3191467f49bd8c8a342a4afc1df0de61fdc4498261086a02647f383d90c8a3432130c8930fee077c32486470f1619141308b31166a16140f68707165e2ccc57d8b2316160f7416486bb131a207c38e84ad0a122cb2130c7f71126077c32486470c8a10d408c8ae912be07b444e83dd04c23a443838cde937712b438e42618c8e19244dd8afb189a337416482611e3126ee38386471a8a3c646e9883c92bf046421a8f3b0e0e350457d8c5d05921aec579895f0c1e1b0c36f84cd066626f4402495f92be26ec69e4af3895a14246924ae98c8e19146a181ed1ffa227608c8ed31319224e3fb81df0c92191c3c58893113a2be43838e9115ed227644e8ae907c21fdc21a811916092ba60ef86490c8e1e2c3fb889317521c1c7488ba6913b077c324864517aa1c1c3848bd3178e145451f48938c9210d44498585113a0f845b68af315f23c6441e88230b4617f45744b6d886a04641f08b05a7561fcc2304afb85a626cc1cd86c7068e05e41944af19d26209a44ec6470c922e8c5d48f19107a208c6428b8e9127191c322864917422f545788bd102323c6441e87ff172e0f6426847f783be1924323878b10d610d444987f7113a2c243838e91160d227621a81df0c9221ac32286470f16224c3fb889d15f60f842c2809908ca1fcc3f88823106e1a649ab862104ea2db437a8a5f16070d441d84afb886a21ac3fb8647181e1c1c7488c0c913b30dc3838e9118691fde323889d0b0a2c0c1f08b7316122c1478c883d1082208c3ff87f70b463f3c2fc934f0d8a2bea5b9c3e10b0a026423287f30fe2208c41b869926ae188413a8cdb16db1bf485a4b03913a191c6078c0b1e3220f44118c8517e922763238645181230dc6198b031e32026442087f717f9224e0ef86490c8e191421a8b7316da2de41f088931f7e1c1c5c28b76912719243228b730b0a224c5ba8621107a208c2d185fd16d51e2e379878b11393f3e2c48fcf07c2168c23285fb01322c1a7e7c6471f8f303c3838c0c97fb11941ec8bfc9f7f183c3838b769f5b0b2435f871c9d8b0b2417149bb93763c6212fc6cb1d89077e0ef853f04bd3e867f68e9b92423a6a43ac17910e9374e3d187ff1ba60b9a7bec3dd1a053db67f68c809de71b542d24da99d96128c74b4da78e0e1c2c2518c3099b730ec6018c858bfa2522608c6c70c36514a449d35516f1118e23288d50b4d10161f080991fcd098641e87a305cd077e77988930dca10140ef8b3d0e0e1c2459d8f7d166d077e20281df1ae21b9438387091ade0de4765853b1ab9077e7e384051de63a0c0ef86e5086a321460882610e1226cc1bc8cdb0b0a369c0f68da901323db4765853b18d64bd416486951f421fcc2314fa18f46208c17185a5066617e436f4f6d8dca0de46d387091b5202644d9889318e219d4164853b0df23db431086fd1c663b3c7bbc05701693db641e87a31ec74f0c1714da99a423ddc68d4da7975e3ddc7c34cdb9ace3ddc6ac4261880a10d40ef8e831de632146088d23176235a404c81ed19d20f6c130898c9823306460b87090d4a3e846084c858dca1b4433a870713660de429d8c19176235a463986f90b0a07b416486b5066a1a34343868905c60dbc3d2879f071a209441c87ab060e1694310820b0b7e19442fb8d6c880b3bcc4498405190a2d9c3838b650d4a1c247d08b52990b3f1c0ef8ef31126101464286e5086a336c6d383791b523d8c475c1ed07c223ac34c4f639f0a3ddc5ad4da9965e3ddc5994da78dca2bdc57c87091efa2bba66dc8930e0e26cc57c8b3516ba2c5c0f682c9066a0cf619e869899430b2419a82e2990b2c243728707160e1c247be8b00912715041bf8892880b3f1c0ef8ef3080a336c08c86e5086a3db46508fad0132369c38489b306f236a40f683e11fce119429d87f3190a1e8c7b14da99b7e) (q (ReplayFast.packedGroup 6 0x29e7c282070b0a079c09582d91f0a029c38386751f9e2f3c25781ed080a21d4644859f8d6a167a202c1e71afe1acc7528f071911029e2c281e702560b647c280a71e0e2fd462e84ab0e0e19d42cf8c888403165c10f85f2825704ac383820085ef029c17b4201880a0b641008c30880b0b641bf8c310d5640343ce840488930f9426e412b85b23e141bf81e7025630ba16cc70b1f0a079c16c83718e12141c57342d986fe3c0c38484491f0a0b64801837f0a42213c1b892f50ad636346208dcb17c2326c1cf81790aa612c42c281ed05921b040ac92310d0a46743d4830105c511267c284491742029e1bf8d09109e2dcc97a8179014d11263848f8503ce369417bc4b917e90b6616c820186fe04ae095834b05ed07d60fa8201006d0b6638581e79f0a26cc79e8f8506fe415c82d905d1b7236d45e68c2f0b0a07b40f386a10d1a1a7c16c82d3190e40342248d391a3e1a642a08537103e10d47418837105e188432889bc83cf3e1482e8bcd20b630bc0f68db50b0a36e482b837f03ce347c2248f07190d112616486bb0d0a1ea47b141e79f0a2f340f68db50b0a27946dc837f08923c1c97a884f16e634e46438179014e1a6416486bb1afa26ec40f40a786fe4bd40f2803506e20e7c2a088bb097e15a429b81e7014e115282ecf850e120dfc5818ae688930dfc97a8b7303ca05e41b8839f109e3424053900d03ce1a2c2248bf4910f1b341a493368f3b0b44355837f0f3a221c97a505b85a20dfc42792faa0af3e1433a504f8f9e1cca4ebc9d71ff5167e16483350e3a21442cf885d05c6168436b4ea585920cd4752501b83da2ee2806c6471125402e8ef84ce9dc33b843cf4db7a8762632202c4051b6d40269b58460a00f510c26744059b2a34ec2028d60a0070dfc0188b729ffb0f746914ffb8b0a188a5fac54106fe4e2429b8bf511313fe60f683aa928b133c72789449fef17f49f24fe783da3b12202c43b07c211e44008839080a4bd27eccf5708412ef672785a893673e144d982d117793f3e6ca870717413a4e00f80311d253efe1ec8fd49f4306640cd8f8780aa04ca7c2c37f26213e0e1ab85189efb1af47b6c4ad10a123a60688572910f1504372839f12a224ac06888870efe23a279dc0e109513bae26086a29dc34c742944e978dbe1b1428c4e9382660662609c6b719e126ce4d98541182536a624a84549a7f0f649834c15868a4e52604c6451d29301e32285b8936721e44d98da9180e1c2c5d08c15095e1c2438582071a320f646048dc1099530563858f52980f36a44d98f07182a301c68f8d931b6a34e468183d90876374c2654c078e0e36542578707040e322469f82c90d6a0cd423c86450ff6201438e87a90b120b8c6038db29c97217c36b4dd388c237063fa88009b53305433a4da780a6090a6b2c6a70b164f126a6c617040a16e269fcd3b07b23412692c59103ee16da68fcd93095e357a5fac0d317e9226624a857284cb002444c41e7804e079c13280e49a1300b45b94d078d5e1ad43588c94972f2e5c26e4ce599ca309c2a98c2099cb155c2aa8c1a99b70dc41b98091190b0b6416d803698eb2afc21d8a9e93db27b423d4c5d8d661ad463a4c538c8a3b82626c3eb187f0efc22a4c2d866a29aa60ac54b18270dfc605c6a70dca5102604cd4d180b10ec2304bfd8c1624b25fbc5f30bde126c20c4bf581be06ec98b49b38d4e192c4494875873626cc366834310e9184e309892c97a30f342d84bcb877e11625e3c05501592eb63688206974719247254b398dca2ce2598c66b0ced00a6598802904c12e866c987091b492e5e092851c971f1b2c2cb86a2970b15642aa8d7c96eb1b2428e402996da00a24decb730d2a26f25b9d2f506e20abc1354b6f866a29b25b6c6a90c8e15244a84b3985a623ba598c8db00512cbe2888a9895d31e8c41182e715d2169a596cad90a223cf2591c70716112c1696686d695fb0f6c6824afb8b2207dc2d94af38c8a162c30485b095db087c2cb81e695d30f4408984dc905f36e478c8db08b9720f441785ca956b14f425c89ef80be1fde02d84dc8f17191477540298fee00a41bc86e513dd077e30d8353048100a601481df0f1619d2558c4ad07ba2524a228826954f0f8444e4a5b895a35e24f7c64713dd0836033820c805300a40ef864704c1290e280851a937b18442f6446b8e1636b2014c1df0f1600a4352846b0dca1fdc4498fa10dee27ba44bc3dd0995224e37290f48053077c449846b03be00a43c586e51d360dfc43c82610a9a1be424592d908b600d40108209112e320479e81ed1d8e0f744dacd1911d71c2468148978e0e1c2c6d68d05179e07b41ee8ec690f33eec74b486b80be0fe22a7c3e1279511ae0ef889308d5081e5768707040d11ae0c081df0dca0de4235878b1d9627bc2a7478b89460982235c1df08d600a40c089b5023221ac383870917ba36fc6da84a308ae11643c58d4890d711ac0ef8029136a04640c08dc117be372c3858db70946115c22c8d4b0f1703440198021077e0f8404c80b3026a40f2235c1df11261fdc01484a310f21e2c23583790dca27bc3848c811e7a07b47be889c88d71fdc01484a310f21e2c235886b1ed921e63c581df00520984251887911273bac4f648798e161c1c6d68bcf03da22741ee8d048053077c014826090d70de4372846b1d96) (ReplayFast.packedGroup 6 0x451629d914483f319340fc421380ce084a3a6c06526cd095612a874c93b703bc4ed51a9834a43ba8d2c77d0e5a01d40028216a3470224a35519d8946198c22a519b82322b2a1c3c3870df1261602e83f4873b19144c2434b80b201740ca42f58c8a185c1ce838904060d2c17a5193811e024c23d518f812614da8c5c6cb044a053c196432b865608ac1985185a01a416a0a2c1450659460e34986950221195632283ef1a990e761ce854d0c2e19141c292d50b6211d40cd439d8c8a185c353865503fe3a542d986970b1a0e728adc6cb044a2fda07ac0f50161453e2c783e90b6142b61288ee48cab453c8c0915b15e6195485684db0329456e35386450c2e453c2a5915aa30319141f88d4ca2b70e1433b915b0df2128437090a30759458e34f86910655453e8a786170c8a1a9c755916315e616c434b839d870a0e746f3517f9cb21ca28bec385073945ee0b18326a2ef179c351516b870a4b9a8b3c4af099d458e32a8e770a8e38628afc16b02d2091a755c6450b1a2334755515d8c2e191474a858b044a45541028ed08cab1954322861722b70e1480080f70335455e24584a8a2ab1b2c2f946558c8a185c8a786f72002033c06683b10caa0eb28a7c6450d4e1b941bf8f5b0c8a185c3539143014e16342d88e770d4e19148a180a70b1a185c2d8930506fe2c0c775819483f316440fc85b29f0b198c33582709dd701740994d93970a3e146c9493b8d9a3baa2e1c5c3127509f6128827ca28b158c09b4dcfa47e430413c927486bb37ac1ae8dcea2871b941bf839ca26f10246c648678f52219c36b51358cc618d2503c6c9140d3aae8408eaaa263024497a5093a12648e413b9232a227024c889512f8dc640344a6512d891e15ca895c4550b1e23324a6c4bf1299449e3bf8534a24b09441af4f3b819a3cea6f3d00124b619da6c5c05f0b612e0e322860923e10d761ae8b8304ee379a6bcc1db04dd213e6bc884f1b15444e1df8036a2230efc87ac48b08a53aae45686450b1a415c00f80351d5543be07e813ea1cb1e2c22950e3851e0eb4870c2af04e1436661e8b76a1730cb419481b702a542ce34e8536905f033441750ad89464f7a44cc8990a6d428e15b866ca137126420d505da0ba2f82840c58d0c8a22b431c81db20ad41de2a084c72712296e6d4853685b30b6452d8d54a0df05240de506b8d96403435150698c8a09bc82b88aca0c3043c3514c3d97e2094461e505d9b96094466c505b8d9a281a17ac5b30d3e0bd282bc6390cce099a806c2d5201939de02c8e76a01b0b5c01b5003891e12a27d5cfab09ce4082800c4a9092219da7d0c06724293e162ab8d789ec733543298cd0823f047c0ca4f138d9a130c16b86a29dab12c42ac93349d4b1b3499b4db782960c9a6d6c6a10651294e529855914a1362629294168b3f167c004870712f934e62a38eca9a5f042408586a291771abc45d4d1f85ae0ca2684c54d259d317616582c918891c6e0e9871a936702940cd493b8d6236221cec5470df10cf61ce8f1285cb190c370854725e50b6e1c580a5052504961bf82db20b60cf44d982e51e060492172c503014d049609282e506fe4f0c383893b1a9632645ef8d1707b60b240f68601137b453c171493b8b0a26f46328c791276315a4dec5850d6a0b2462e8bc51a122eec4de881e98bb0b2435a858503da3fe4752860119ee12c467e42e5814e144448d4125814e151c1bf84b918ba14dc0cc819b058e10d40898125012a0ec4199891b0e0e291c1728d2f0f4a352c68b88250c02347a697cff905ca18043d2900119c121d63838a74867b0dfc78182db1b5a34e4053837f0a1e14449e1833d058e2b8c54c8d2f14890cf61bf8c5d15c6161419e8a99148a07b469782c918c610ec1ed85a7104621d2697c1ed06e20f6c554433d9a5e2f0c63e8cfb03da0cf26d6c0a705b6416c287851114b934e6354900c92771acc3008b051275347e1ed94629a132ea449d8b9a813709ec04d4c5d814e0dfc25c8b73006a151c46d93e30a6d2fd65ec81ed18712dbe1de841c92df1284253896e95fb16143104979848e1ee4120484f887634a22cfc00912f10eee2c2859e85b70eec16d82d1109d1e761f0879c93874f0c1b8484f814e151c1bf884f1f4126f6258871c93770d2c1d8484fa7ee0ec21ddc0a70a8e0dfc4278b7307760ec40b592fb1d2526ce25180a691771ae435d8c76905f03442ba479d87ba337a19ec2c907b60dc216cc4af09623542095c9c3258d029e05389b302563e146d587071b59079e5b78a5682571c2c0538f8513663cf2053cf85040e0cf40f3812b014e0b4c16382d90e0e2f3c6448b6d03da0cd469d8afd06e336dc171433d82561e720f3c2d903ce04ac05382d30d1a0b1c7c287070cea2f3c644900d03da0cd419e8d3a85b3029c1688f8510f104ae16c812a85ef07b476a898c85b31c2c7c281e706e2079c2a58f8506fe0b649978a4485b30dfc7c280a7058e0b442c281e70d422fd416c854b03da2ba440787091742363495f8b6d08763d4a16cc54b265e2972053c0a702573e1410340a7814e0b6441787070256141c56b412b905e1c1c16c8f07179e04ac0f6882f0b0a0b6405382f71f0a31743838d7f1f9e32242588ea490eb20f4313824b25e920be16c879d9f0a0dfc5818ad48d3312ec5fb44058d921a8c181c5950605))) (q (ReplayFast.packedGroup 6 0x3da61b99219002d0dce0488372911308942f9869f0651215e048834311120dce1bc837286f702441bd93ce82fb215c0be88f0921f3da47e4827b1fd51dfe4878e911f6e023c7b8877f21ee238c0c28fc2921f403c8118353121d408e4fb90158bfa25ea3bfca1513ee37e406b80d3012600bc00d89e520461dfc2b8853f286e26641fd89ab07c24052811cfb70126407c930855713a226fc25f8538921f17e436f80d701aa00b448786c70cda08a481185bf1fc1403e50280d5005a17e46088229126a3f841a980d501a6024436f90050d2a084417e900ea76700d401982dca30f192c2d8497d92fa461a9d5c4c526153bd604880931de94ea63838c02a71f1bc41d84395a79a0e529c4c20b047d29265248a65023228629bec0fd036604fa9bbc7071ad14dce23388d50b514dae34082e284a7094c2054b579712168a179c2f316ad4d9e0e7829b042d4c0e23a9302a6ab04645944d5f96aa04646af53478d4e1aa4739534395aa4cde3848ae6a66729740f68ad8a65f0884123532d94a2288408c8aaca6530b2c990c25106c94c7e1bc83a8a6331aa41c58f5aa62f13b4704530d871a0d7a766c01f1d994bfe02a80b4a5f707fc32685b2a30b461401b52db893a1254976447988561f7c23c52d780c601940348fa4a5ab018c0788299018d4b4e37986f5033539a67348e9ca5a31aa4371853d0df103d602680f4a59f015c9ef52cda60e12b498c52c587220b341af45278962149a89ac59322694ae632585b8a567198c97652af8de21bbc0cc52ad8312060c8324dad8d2636b2454c48711514aae0748076a5470ac413852a1891a107a94dc6170fa949ae1a18225048149a61ed85a2a4c7475493492b10b8a4ae28ead1d524c616f493551d58b8216fc9595115a22a061c0c19082a22b41b40c491d4a1fb43f481f50f3a1e640ca883d0fb030a443287ed10f030a43f2879d0f3030a441a881d115208a061488151db8312061c8ed529993ee24240f68924a52f2f9c73b478589b61e1294ac7730f354a2e034840710394a263838adaa507040409f5281820205ea0f1c1e304cd498680f8525203944061a183ae839750940e547858f0a144404a916b0a1e498451647858f0a136c0c281890aee15f48808f7b83523dea8b9d17309ce45a27bdc03b01d6509a3c2c4db0f0a06140c48f7aa4f709dc14c82baa2f3069c8bc4c3f891630fa93bc6490c8e2e6404c8cdea4e30264522525f803a497a937c2cd06c1055e0dc8156a47b0c7c18a83ae8f0b03e491e41d183a209d43c25265a06e40c44819034a4c31c1c517525f80660fda92ec03500660b74731524b81160a64152523d8a22018291cc58b0c1616ca027c04f02653bfe0ab8155019a3bfa919c493078a1082918d345081a48be0079221802a27f23f0c6450fc13bee31f8efaa43f1224330521987060ea290acbb5047d1f2632487c8a423113c985520f82323d2a905c343048d28d651a8a25944a2e9a5cfc0f11cd201da3a0c05f0e8208225a9c38516052d3e2e7900d1d492d0602f8208963719a42f74a3596362e7c28a8a3496371c245d44b018c7a19da577c203181128963838ba88b9f165420a85f285e70bcc37a870726222d52270c6f507610bce1798b010702483a179c5cf05e60ccc9058b1b05961c1c5aa8e910c3630445a886df0cee2c4435b86910d8a12443288391168228942898b2728122cdc20484ad09c22d3c0ff81f715de214c5a990a304de094493b48538b62415c2348eaa89c3160c2708852a41b164c2f7520b86663cfe1bc83b08b9f0bcc2e78e9a9b9f122c33286329067199431a461987460eba2e7c3330b9e2d3c30c93d90dbd173e7488b510d6e0ccc2c1861b0b9e1b7c12488330d8a01cc59387e31682138420484308b9f3a445a883530c36077c33b86df0416194436285cf164e10245a047e18c2e19da216c38104063cfa179c2f30c364832179c2f306122d3c908842d164e13862fe860116a23a445aa442d95de1c1c5aa8353241609240ce8dce8613302430b86770b6616e4248858d0cda496c15a824104860d4403042f3a422485474d8b5103d22bbc1a9861b18221b7c33b8b110d221b143288b4106122d3c10185b116020f4473b92df05922c9c17184090f4a0bcc85d87e104ee10b493880731c0a091a184c6b70b064c441bc838116362c04165839127821e7c43787ab0e3a1c142708308a42b3a4490652118706483e9888e9aa4170d4c748920aa41b1c1c5aa520ba8aa38141205205867e4cca79fc33f1e7d46c62c28825107246c42d251fd80be444a8fdd3210a5147e6125827921251f2e14d87ca9cfb018c73e51f7807a03fc0c180ef02f645fc03b40b981f201ac0dd80b8a3db024415680e4881711fc1dc840a84db03fc0d1817a83cb09b413381e50c653af60d98ebca3d703e42be9002a3d303dc245846d015e00842294efb8b1a18d200cc06f00d600640138efb047d1f7e3fe87dea3cf082412151bf81e201da4bec6dd232125963178454925f24bc4b2855712f946f62a5930c934b1bd41d448b3916626928ddd2512373139c92a51b785961c728dac2cf25f522ce459861b00de01ac1ab8246a3633fec0f4824b051d46b63248676a35702bc14a4745839e1d142374399835a0e6289ac63d226934260558d0893770e044dd4d4d8c8a3532022c0ed0089) (q (ReplayFast.packedGroup 6 0xb7c047802b003638bc096442d85be005c047802b003604cc0ca8e31085a237430088ce917f22e489a85fb117d10b671880170122264489a842c932338c400b86d10a3e0b7c00d802b0266023c0ca88a71cda264400b86d1094625dc28d8963228a10ec4b44991802e1b44300851f0a3627c42519145132210ec4e54e318036005c368802f0bf2147c28d84a327da2bcc7184e6d8126023c3e390fe9c63191477a80d701aa19b433b4a118a920fac8c949738e161c1c4f548858c8a3bd425180d701aa00bc00d86770cda162c57983f50a06456a216c42d002e18042fd8972885b1c1c4fd4139811e024473640178272005ca19437b8dc6035c0698093224d005e00b802f0056006c0168e91254d0dde047819511090d0613c8277223504e600b80d7005e04e428484188273128c4cc91d11212024409c9135141e005c049808f003600b487b88e301320d044e8843b214e38c4128895b06f60ddc2a189510c8a4a64104909286ef24944718093011e00ac00d89ab026a0464820434181ae00bc8a2841884d30de48984139802e00bc00d802d00564a9a00bc377002e09a421681392046281200bc01706ed07ee34a869f0bd904e62fc813900e60ddc1a0801786f6023c04881fb002d0d061a08719844a091a1bbc13900e617e438c91d1142204e48e88719068601cc06b80d5003600b42fc824904123bd41bb4b818076181c95587cd8f9a1cc2508c01b005a1b2c112941f23cd282e04c84668e3324d438c49ff87060de400b4719918e17e406a80d30122515438c934e910b41f44424955a87a43c249bd0792396061c8824309a14619da12fc645061104e609c8ef504be243e06b80d506ef19b43f0437581220b4c1ba4373830e41ea12fc373027217e42c5825e86e704e477a80d706e60ddc85187e08be7475c87e437786e604e42fc895506ee005c49b85f306f22424487899384560ec24aac0d501a602443ec8210921f023c048890f12aa3d9413a8f6a92ab09dc13c8fca86e70dcc09c45f38c8a162c36185f3222e08ac36f4373811e02441b99327002d24de1168c0886ef023c04893268273032400d813906ee020c49acfc901aa034c1d2890186f22c0a3ecc6950fb11c6634a871891fb40c42d0903c8fd315cc3bfc53b0a6d0dde13489f701221dfc89a83768eff283c50a80d701aa006c048802d0bf23c1c8e8895b121209444dd9299041249ac502866d0ca648da1bbd015140909a62fc9454827309a409c8377182228121bbc26906ee17f4608897a86ef30444fb426982721dfc2fc826906ee17049a78a0486ef035406b80d301220ddc33688570d3e1c661088fc886ef0354016822901263f8c23f808f1ece3ec40488fd700d2034c3f48fe90b7a27fc31b863b0c86190434f88fd132608441bb8099012e24047ee43779f62034c01580ff02023e047cd815f02a109a6348869501aa00b411480d3012208441bb826910ae1c6449b485781260244777471993fe28444ab85c107223f72134d10b01aa00b411480d70122187433682690e321fa42e0893514160e444aa47e99fae187c7f447199fde187c809426981aa00b4114809320223e9c7f191d5060a24d209cc0d501a6024442b81390d2a1b2c1084139970209a438c813910ae1dfc06a80d301221fa434e869f0a0208446088593012628544e88a0f137e139c812843b1332128c7db47e9970209a438c813910ae1dfc06a80d3003600b42fc85f30fd21a8418c8501074a47441bd8e91253208244df84e71fa51fa62fc80910be6215c06a80d30fd12e0642b8b811d2250ca5c0c0d501a6024c04885f90a7614dc349869d0d4217cc3f4c22504211c662dd877f0126023c017801b0e321fa47af8fa704d21484a1b8b8107f23e8a5c0c3b908fe108c22f8b81081909a606b80d304d11fa642b85f909e21fa2780c18503891fa606b80d3012600ac0ac85730aea0c7c29d90b322a91c6642b8093012217e438c8fb31fe63e747fa85250fd11c6642b8093011e17e47cb87e90e323dcc7b085251ee91c662fc88570fd21dfc069809300561c647dc9025090a06bc780815102b2143450a85550a162792780c5bb0126021417c831f1fc60a847b488708e3317e442b87e90efe034c015871908763c040ac86cb06260c7c8aa85930dbe283a780cf9f0fd303540698093005602443f4821102a2056428686a10a7227423f4c0930d960c4c18f91550d3a14e436f89d08e331dfc1dc847f10ae16ec069802b1e023ea422087e927263874209840d09be108c0ac82f9063e1c647ef4fa9877211fc2dd80d300563e7c0ac8fa90f021f7420684231f6a149480c4f9f877211fc2dd80d501a600ac04884df08261f6c3918fa904220e940a8836702ca0ec2780c77f0b763e7c42b85bb0efe034c017802b00360fe478087db0e463ea40a8850702b13c061dc847f0b76034c01585f90826137c0ac83131e013ea617c831f0e323ec42928fe49f3f0ee423f80d3005e00ac00d84410fd24e4c20984df02a60fe4a1b851313a13e5e3bf8fa91f2e0a647cf4f9989b60fe27cbc0931f4e0ee47cb84850a4a023c7af80851f323fac2204f99835e1214034875b0e8e03ac7cc4feb81263e9c0478f5f005e006c22e845f07ee3e8a7b4c0ed1ffd215e42b8f689f930dcc08b4f698bf23da27dbc70913c93da67b486cb1111) (ReplayFast.packedGroup 6 0x6e48169043090241041e2862f04e2116c1ac8f1485834d4c05e8027206606841c9903b0582410c0dc825720550e4e0db81bb205e40ac9fc9043109a120426f923320810b0624083fd2081009e81b865f207208c499382c126a60e4c0d081b7058a40ac9fc903f21ba04fc823802711ad197e16093530fca197c81f47e586660b141d7465f85821f941c993090b7617a482390dd205606dc0dc903b20861c0c244829f0cbd4c2607080df0452362601a841a88033b2482342c5834206dc0dd902b27f2100482142c187261c9c3ca93091eba08b4817903720620b147029035053209d416042c5846a40dc81780f31d92411c06f85bb043e17a42f3903f0fa60b1471f903b04e640d40db81bb04d618c4815902d2086187482084e71b114c269849045045e40dc81893cb81e23a72984d0370726038406f80f125f24fec74e903d084e40c481f80d90bd24c2482384f321ba40aa1c9c393045618621c9d031206e4f347ae803f05f2068407880750e4e1f149a993cb072640ea9e5c1b7260240aa1c9c0f1053a39a41c9827304ea4f2a9e6c2310c314f2e81a835910fd4f161179030a77b150c26e53b5a07e16ec20f4fb1890e1224241903f1f62410a86ed3b521ba40ba9dad03b05564c9c118902f206e40e407982ff05861e649b69300a64f4c9c817534781e240da86ec1bb205a410c0448e29891240dc14f80f31c524372980ce49205907867ae903b053a03bc8989031007e39a41398275206a078470f8e0504d640fc2dd862f26024102993cf5d01de40ec81b87d30f3244c45db8e9d20614c561619036a26308ac1d7495f853e40da148c071002e03949ff82b3206a40cc81b808b03a60a440788fb927d5009e0f0903503b240c40168027262a17a4898895f207d4c5626f803524c240fc273904325d306ec826526189361082206c40d0b7638143dbc7b720693d0e0db8158881b109c1dc80c5081a1f7439880bb27f51ede14c90368efb498481d902f034a1edc8198f430efa17649fc81ee9e87414c4e247b7a05e06941598235208a005c05c904309ce05043aa87b71e85002e17f81cf054e08543be8e1d0bb24e6400581eea4c30e3491bc333075d483632285b2a3cf08c481c4ef19de20502148c0170b8216fc81f8291208d406607180df0e0640628ecc35b02fd086e0d88065060a47649cc870f1c3a004410d51d980160034a2751d58116074c9f551cba08e121c244903f09da410a8cbc1a5034e454e815831f207544c689880f91eb944c62f4903f0bae4114073803f084e01dc3979363206e38de14c8e36a0c30c7c0ac810d20c1449e14c82751cd1446e5d9935308220be418f81412055104670f8e05207e16ec2eb84112217109c8225105837618bc87fc7e90ae943f630e8270a1e31df42ec93f9027d42ce11b9038a127004410b507d8c2222f25c2c707170941ee0d3829d103941e681b80e7069e3a7400290311f464fac1179032a0e30ad40f0862f27c1408e0b18f5d017a031423e814b02921d24811903e8e930be47088e0f26124a8420c903d0b761b2c7ab8041063a1d2481950679c124102829c29b206d41362488f9ca047121480ccf9d2085405624390139fa60adc823501180de38447078e9d00ea40c401c81d9008200dc731903ca01f0c7c8194fff8372054a7f9c29b1fe53a0674090329feb09d481a495f9dee257a7e9c4851fa6410a7b3c01104291f6e7b385c50fb61c8c98a4ff3846a40ca7f7c16308793fae033874713fa1d6c00a84469fd3022c8a94fa3834206a40d290431f4640aa7f2c08b011a40d4820848b27fd07c610c8871258600040f842a985521714243865104160ffc028823b01f217c445e8083046e40e40b1902f205603cc0d2830110e13f7e079902e9fbb40f461fc469187d3f5e33990449fa711fc82080930171366e6cd82169f9716fc1b68e39811240b232dc61d0cb50db614d806713fa2b94a3c934b039a074c40c903104e640d432d83691c7218741b68b729f9306b48164fb9a05a3ede0d1902e9f6b410c7d9c1a9205d3ec698b90408df71f6c39786fb27e53ea60db8fa389e23e7e2478f9d8afa15ca7cdc2b712ae428a7cbc487208e3bdc25289c89ed713c48214f6983a63da4011903e9ed3074c154823b206209d410b85bb07fa410430f8259177e1e5c160902e9ecf17141da848708253d969cb8a829257191c4954f6181f209227afc87902323a6a777c0d9049139b664087071c631c2c5e74e2f9c5e09e413a90529c5f413413b91969323264455c4c1389fe1a8a518d00d2759285e51b8a17023228c257ac4891039284602e813493f701649a349f18cc648324e5c4271701264657a8a5e92af1a7c316821092534d3c2be8928926b18f4333867692531b14349848f25d215cc9088f3a91bb1ae460948b18a2a14342b54885919a0fca216c01f006a0fe200bc42d126a22c42fc80170e0e1c2c44289ea8e4b1c9417348c187a2461a45fc0d701aa19b2458c0170e0e22c44fd48a18c962842216c9bb085a005c383892891370944049808f012202648539067087605cc4ab442d85be005c015801b085a50dc46e8181025a26444508647142222e4300889a9163005c30089809143005c04888b1114210ec4608ef5117d2646049808f0f8e39b48ec818920e1237600b808f11ba0654a1448dd885a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x410c2428481207e4104152d261054a304a3dbc0111c22383c3cd903f0f6e11fc82047b7894a129c4e486a309fa15ca3cdc4fb24c115760ab817d03821e6c98a41c1804a00ac00880e72719055e81681ad071a0e4c819810d02fa03ec012802b00620044823815701ce0394246848f091640fc82190410b8a1c0c29281c110921fac90f8859092b18742f190348383123c821848b2082149405e875f102e05ec2ae81c1205d055e823902d035a0e4c8198067011205f424a87b727324e4c0ab84df09e640fc2e285eba442104a0abd02d011205f40d683932066019c3db8ae5103200cc0ab90430bd6171420e903e8bd71c0c0be921f0c3a17aa0abc393206640b404481ad0f6e00cc79b903f0b8a055c09e903882af1f940b281568fcb0e4c81985c5205a02240be81ad13051ede0868489090e120c821903f208213d49194495a08e0e4c8198067006616ec3db86910d9217ac24a84871c4640fa24ac61d0b76411c81681ad071a02240be8033003a00940188ae5018e20643b986610e06410c3f2849525b618ec37a864319b6099a3f2c1ad002215cc2bb81c9205d17ae81681ad071a0e4c819810d02fa00c42f547b78b76411c81681ad071a0e4c819810f021a05f40188e111c1e1a8c2c985eb8bc640d47f4810d006612242439043207e13d471145e384e24f6c1354393a47a043c08680311c22383c1148393207e178c2f586a28727043c0868031045240b40be83928efb111c1ac90fc8727383c7088393058b411c2438069011240bc81b81a31e350a8e9b18ec882fb0a5c0be895f208e00c416282a30cc608a23a9c011087e04fc82184df1f39178607c8f5d084e4fea151c2f9054640fc16280c1017603ec81b829d20760c7c188902b207240b42f08f5d045a1df481845e183de39842ec803f0e5a15b681893fb045e442a151c2c50bc20b5c151903b063e1d4c2b64787807e39940f74753806617a493084c302210a8e16b817d058a00cc7088e0f05560a8c82390350bd218b482d92608cbf009401580f903d51786162803111ae15b20bec17d0adb257c823446f91e241020bec491052e00c40be82710f6d05f60158297004a0b14019801d1c22383c642817d0cda0e4e2f0917682fb00cc1ac82c5052e03ec008810f098e130c815845b205a410433685bb0bd240fc0be857520850b0688284c70ae90a9624b862b2821095e0328067201e40aa0ebc1cd207e01a4817806b0022123c07c8fa303ae08ec3399031208e40dc243829f01e6095c2e282a484af40bc81b80f30ce6411c14f8487047640c407c806900d6004412b82a5a06647b481a808b0549095e817903701e619cc8238487047640c483e947883af41140eb91eb0c8e19da0ebc06b091e03e4008801701ca15f48178fa3039a40fc15a82b1206640d42b985c12292137c27890f12055073677383c5077a004424c84ed0afa47ac2b686470a7e11ea0dbc0210105009e26f8418802340dc0088f5d205e03cc0139033053606dc82280670342033412b903103ae073c160843d010623f4603802112e20e4c3cc87951c3a207410b81cd0b764b7481f4393a05e03cc0138e808583009c0088f5d036e095c0b6824084af40bc079802720660a6c0d080cd046e1ee481c82c30f324db470e816320560c047b381ee83af06dc0088f5d004e09040eb816d0879075e01390332062073c0db824100223d7481780f305364114066903d084640fc0b6808300424b742dd8d9a836f40bc0139033206e0a6c07982572086075c71c81b684af095c0dc902a84af40b40dd903b004e40cc18287870ea6095a0ebc48503ae40fa12bd03b004e40cc0088f5d047611bc81841b780223d7411d9031004e40cc03381a1018e2b942ec8723036e095c81541b7804e40cc0db903b047a40e417e89c484af4fe40088f5d004e40cc0d081ef060208f481c4011804e40cc03381a10022411412b903b036e06ec817902b205a4fe482180ef01120b0481f81d70726176442684df05de40dc81e829b00824d221c9c011208a095c81d81bb208640bc07782c1207e075c8168089004e40cc03381a10726031a0ebc4890902411c0eb90408727009c162d05320650b0612b903b205a02240dd9043036e40ac0139033034212142738fa1206d095e12b903683af0f140eb425784ae40ac81780ef205a02240dc9043002241140139033054e019c0d086730fa6411c57a879484af009c81981a1268e095a008d3470022009c81981a1058240fc2e0842724620a9c81d82c511ee4fea160c3932082023401390330582410c00881a10cbe4fa403a903d000a4b7c2dd93eb206d197e013903300ce06843939053281d0e4e1e2802720660b042fc80e107fa382497885bb072640f4020842900ee1c9c9619149206a50442c9862f0bdd0e4e70483fd078a03842348f3b1d06140ca3085931109004607080bd1f62411c1609043090a120481f9041078a004421483fd207a11a48ce8f3a80233ec482380bd0582410c242903f00221c9c2409041078a01dc01c8041207a382423493ed1e750b060139033034206e40dd902b04ae40ea0e6c0c5004e40cc2e084850432410c0dc81bb20560c1481d4011a5861d649a980c5004e40cc16085bb2292085c10c9035039a00441c9902b060a40ec0dd902f2086213424084df20cd0e4e0d080e101be) (ReplayFast.packedGroup 6 0x4432f85bb04460abc81b9033206a3f7c8ea413f827e3d7408780152056051c10ad03b060a0bfc8f39032828f04fc7ae847d00660094015801101f2039415b91cb1c4504fe05e80c308fa04f42dd8015205605f407d80330832137c09f85d9234a40cc2f481439f62411a013c027027d04f60198f4e821f123400a902b02fa00cc00884190836137c2dd810f1eba197c81781a504463bc4819410fa06e00cc20c84df0836005481580fb09da410c0d981430bb23f7c2dd8015205605f48d290330bd2411c8168489234504363ae8e1d03a60c1410a401582fa03ec0198e111c1e0434087902d011200547dc813d208e0adc15882b5206e40ec81a90331fbe0d6c0338393028e40fc3cd9043054a410447884811749051e00a813d208e0ad48198147056240d40e9817d206e085c2e09045056e40ec70a82fd207240b41ad8fdf047207448184147802a04f482382b52066019c81682b720760ac481a835b03a640dc7ef8fb901c602240be80fb00661de470e8bbf1cb24e6412e817f08fe18740a34393802a04f482382b520660ac481a81d3206e3f7c15b903b01c640b4087810d02fa384470785bb0bbe40fc2ba8761042d04f609e9036828f148422d9040827b051c81f813d206600540718033044613cc2104147828e3d74031902d1fbe3ee4044817d090e2b949b181579fbe3b220a3d02d002a04f481982b320760ab481a835b1fbe07441169030827b3f7c7dc801501c640b4044817d0066055c8218489028e3d74191903f07263f7ca3c8fe9206240d4157903b027a42ca191cfdf0b8a51e41549030828f3ee4033902d011205f45728723028e40fc0118291800a4d220a3c01501c600447858033028e10620abcfb100ce3f7c7dc8015205a0224087810d02fa00cc5728723052240ec7dc902d011205f400a80e3006600440ab903f0b8a21c409e82f92072059475942919fbe038c06782af1f9640d482281d31ed2008c7ae903f00223844707829109f641142e8842082af13ec20c4015a05e005481f8323208e00cc0ab8489208613ec7114157a05a068c24a8015207e00cc0ab83938b76106a0abc3932066019c816808902fa00ac0128011092a03940738ae51032031c3af845520820c8c8238157207603ec019887105f20e941ac817f0a42196c22d401588aa4104191904700560094008849501ca039c0ab903b072640cc033902d0112043c0be80fb00661714243902f0346031c5728fa910e24d144fe875f1032410c3f582f9002a187420986610ab23ab40bf44558646411c241802b004a004424a80e501ce055c81d83932066019c8168089021a05f407d8455207e13f40a784f5074a410c1ac81af174a23c227ec455207e0c8c8238483086a00ac0128011092a0394073815720760e4c819902d021e05f407d8033084216ec38d90ff208511561919047072640cc2e2877c864700ac0128011092a0394073815720760e4c8198067205a0224087810d02fa00cc7088e0f08aa187431590410fca0c8c3db86a30c5a255c81a82f9029e074c70a87791c3a2efc58c939904ba05d42ae4323892a383c7088011021a043c0ab903b08aa18ac820802b004a0394073902d02fa03ec19184ff074a0d6481b82c30f2e3964478904309fa0b023f2ce0f1c220044086810f02ae40ec22a862b208216ec2ef877d207d18ae315862f09fe1a8a22ac02b004a004424a80e502ae40ec087810d0066384470790a30b76177c81f877d2082129422a477d80560094008849501ca039c0ab903b072640cc816817d01f611fc38d8fa920851c6e0338089035e21c406382f90ebe0e941ac88f08abb18742c9844724c20ee481f44ff8646084224ac49d092a40d423e80d102ae40ec1c99033205a05f4015848d14e2123c81f9047208617140d78fe8893b40bc0799036892b40b47db848b205a02240be847d072640cc03380c70ebe1d1c3ad833901f600c4820849504e20d64478848f20851256820904708fa02240be80670e8e1d6c57288190c3a22b424a8525208612647a3903e892b11f4019801d088e11141db845d07ee40f219cc47d01f600c424d849d092e40fc82190410a4a23c41dc877c82af0e4c8198067205a0224086817d01f600c41c681ad02ae07042ae875f067211f424d849d092e1d1c81f904320821d6c29288f107720d6c24a8446867315743af8157038240b40d6838d072640cc044810f021a05f401880111c22383c19c85bb0bbe40fc2ba90350bc613fc30e862f2086410424285251fd515d60d6817d01f600cc0e9835b1fd245240bf847f0ef214848208bbf08b6187412e44ff8bc618b431786a30d921fa42ba43398056009400880e50aba1d7c0ab81c1205a06b41c683932066043c08680fb006600c43db84ff0e3641043f285e3067240d429091d88e3700cc0ab84ff0f3640fc0e0902d011205f40d683932066019c086810f0056009400880e50f6e1d1c3ad83b90cda019c0088e111c1e187422385210aea1a8c316871a8aeb13f42ba44ff82ae0704816808902fa06b41c9903300ce00cc086810f0056009400880e50f6e1d1c3ad855d0ebe0e3407d80311c22383c821881720821494478835b206a178c316861d0d46111c1dc903f09fe498240bd02d0fca1fae22d84550a7e14ca3f2c0670c3a18bc38dc71b20691ede7088e0f0f6e)) (q (ReplayFast.packedGroup 6 0x29c4823829f090e055c3ca8fa3103905f607c8fdf00164114817806b002206940be8237046240c481981cf0b82070481d8fe5202a4faa0e0c8f5205905f61d79039205e069407c8fdf0016411403580111fca05f4819824120a6170418082a9202621c20bec01100d603e47f2800b208a005c81782b30172039482184911c52411a0abcfdf0585002e81b85f91fae411c0ab902b205e03e40eb9043091208ec81881a500ca01ac0088fdf1fe608d411e903320720c044e2800b1c3a40ec7f2939882af17e40ab84df04763f5c818904702c613cc21e903f046a40f43ed903282af003400893d6828f13cc0a9413f836606d48a9410da06e04341d7413d86920eba086c311232e0be47ef8073001a0c7c1908319205605bc9bd9363021a0ddc808810f8e4e4d4c980410d9fbe38fa063d127206902f62c685b681431e0c05e80a1206902f62419037011a3f7c05e8e05063e095c8158027103902f65d9808d0022384470785bb0bba174c2ed903f00d20ee4209881d09be418487440a18c3e40dc9fa93c480f30044037872f26c6005c07282b5206e055c8234025a05e3d7403c8025206d01e6050800d005a006c0178093002e4104822847f207e17549534025804a02f406180c5002201bc819877710961cec00482f920764fec39683a50ee64fe48168359039215dc03c40a1a05e3d7481b80a12066031c81d810d0afa0be48178f5d004a030c23e80111c22383c2b9857109be1b3429084bf27f240b40a0874f0eaa39643bd936302fe396c1ac9035065e078a086cf5d004a02f406281e12262411481885d71cd238147fa40c7a05e3d7405090330afa004423e857309be009405e800d27f240b403c8359109a0e942ec831906421cb480840a1804a0044425873b05f240ec1d2835927f240b49ad8079818611f42b9874b09be148403c884c804b0ad415b90330e7640ea006c00d2059008e2e28015a68a48bc209400d801a40fc00a902b00ca05f404481ab018e40cc81b813f1fbe16ec011904309ce12143a387dd0bd5008e050903b0056009409f8023208e031c00a9183001a40fc086847f20823e5c75b410d814240ec0159037021a00940088fdf028e039400a902b03560224032817d01f600cc00e93d51cb2043c17c83a506b232140bf81110a4204f2050d037018e40cc00a902b060a02820a3c0230922411a09fc023208e124481b80152056031c819813f060a40ec17c810d00660074012802b0022051c00a902b1c1e384400891830046411c81b810d027e0be40639033060a40ec180903903d6410c015802501ca3f7c0d5817d011201940e093d51cb203ec008925b074a18bc1ac846e83d700ac01280e500660074018925b1f360e941d38c8515d60b0497a41c1802a40ac0639033027e0c1481d82f9206e04340119047001a40fc019801d004a00ac008847d08fe0394820925b0c5e051e1d28c85042104fe81b810d018e40cc006903f002a40ac050903b021e3f4c7ae884b205d043e81b8fdf0046411c00a902b03560224006903f02fa03ec008870f09be139c8269042814304347ef8023208e031c8198015205606ac044800d207e01940be8025005600c4008810f27aa02840a381c11cb22c6426f84e7206a0d64821833904e2039430e862f20820ee42238521105d043e00a902b004a00ac008847d01ca03e47ae873b205d04367ef8023208e031c8198015205606ac006903f02fa03ec00882b7056240ec81a830506b604340a3817f090a1484821857d25ed008e24e800d207e121c0639033002a40ac0d5808900ca05f45728723206e0c8c01182911eb9031e24e810f027e005481581ab0112003481f817d03d6411c06382ad056640d481d814705fe40e41198231208a3d742de886c818f022400a902b035605f4032810f027e031c2ec800d207e03ec018801104520be416b870f1d7a044426f9043098e0ae20f5c089002a40ac0d5817d00ca043c09f80c70bb203ec01882b504520be40f7413f801a40fc00a8025005600c4008847d090e12148239043056a08a407282d70222131c09ec4c3105d043e006903f02fa0b1408782b3093a005481581ab001a40fc07d8025005600442eb8491208a03942f0872726a61d4a087c49d206e0054815903b021e41142eb9047027a0194006903f090e06ac0be808915ca1dec07d870f09be04fc0188147206a07041ac826704e6003481f8487002a40ac0d5808900ca05f49a541c1802a40ac04481ab02fa01949754147802a40ac04481ab02fa0194572877b1cb504fe156903520320e6209ec01520560bfc1199038821f40ec006903f002a40ac012802b002217e408782b5038204f423e80e50bc203e48178727206e4d4c72482f903c104f600a800d0bf2043c15a81c10b7640ac0d5808900ca05f407d80c70bb207bc00a902b03560224006903f02fa0bfc81c823110da3d72087d18303f617b434e8110801b0054815806502fa04f409f800d206617a4823902d011206ac0878ae526c63b2481b410f827a00348198223004a00ac00880e703d5003600a902b001a009e0d2902e801b40dc00a902b028e3d7409e85bb02fa03ec0198fdf001a126c8d285d9004d00360be813f027a16ec00a902b021e0c1481d90471fbe0db4161800d22421e620a3c10f002a40ac10a8015205640bc0d2813f027a) (q (ReplayFast.packedGroup 6 0x1d3481e903105f20052000c00701ce40dc395800701ce002c7ae80751f72000481b800f2056001c07380d100163d74031881d27324d247d087271c3a001426f93fb042e10249da401583b2001c06780cb0192002c7ae800d045216ec01b9113077a4104117903f10c24112008c00b1eba010400380e7001601d47ae400f8046009481b800f2066008c26f8f6b053612147d9800701ce0052007c023000e039c064800b1eba0034008800f02a21b3418e806d0e4e4042036c06d207e002c7ae9037002200340078151063e40ec14e802309be001c0738063176601bc822842727ba410c242813f10a901be3e2800b1eba00440068151063e40ec14e82f9000e039c031822f20624f748218485027e492ca078397206a41043819071208d01b62798022801f008c012800701ce002c7ae800f0e4e3a742b6400f82ca2ecc011814b206e137c0058f5d00da410c242800f053e0a6482384112069003e0058f5d206e001c07380cf001e16ec777822f1c0a031c818400f890a2ecc00380e700163d740318413001e3ecc40e406d801a2412011c00701ce03240058f5d001a00440ac9037004640cc18f8325063a40ec14e872b2021008e036903f004640dc14d800b1eba01b481f800d002205640a9902305f2001c073821903e2058496180bf208a1c9c83c902e80db00340088159000e039c068800b1eba38447078749206e388c9509053053a1654365815720650096279903e800f0094003903f00e240dc03790330536002c7ae8fdf00c60044246806d1fae005c07282b1206a022c03c93991fd22edc2dd92f925be40f203cc06d000e40fc038848d00223f5c00b80e5056e01e2036c007207e01b42dd92a1028e3ed427d90e880db01b48209047000e40fc246801100e2051c03c93ff206a187c0379033004a40dc14d869a828f40dc037903305363f7c036904100163d740318659208d01e67e4903a80db001c81f83fd0b7601bc003903f206e01b481d802520660a6c7ef8e0909be086c0be406d800e40fc1e2848d004a01c481b806f20663f7c00893ff206a388c1fe85bb23aa13cc98b902b0366410a012c007207e01c40088fb1208e0094821848120824dc433583fc804b3ec4823806d2056002c012406d800e40fc0068011028e001c81f800d0022408c7864007801a004403680c30382001c26f815320460562036cfb900de40cc01190370536002c7ae8fdf001a00440e0800709be056417c81f08047171403c4007838201b4011847f090a41040039042804740dc037903305363f7c00ac015004601e62e08fd7208d001e247800b1eba00449b88007084a15f403c4007a06e01bc819829b00163d747ef88a9208e3f5c15885c1206a45243c092c30fba1c9c2078007237d070681b806f20660a6c0058f5d1fbe40ac0e085bb039a411c7eb8161090a02820e6d03700de40cc815829b1fbe0044243802309be139c7cf9042838340dc03790330536002c7ae8fdf00c6070482385c5090e22f414889fc838340ac81b806f2066002c7ae8fd70b82109c45e87cb10b60286012904280f340f423484a880df02841569035056a411c81b8fdf00163d740e0904500de40c44818e370c3a187c3cc9041176e30fc97c903c80df40dc05081c1208a01bc0058f5d056a411c7ef822307fa40fc764842726c61bea037c1d9206e002c7ae80a1055a40d415a904701c60354037800d2082187c03c92f9207a017c01b83bd078640fc31d84270b7a088c68741c181420ab481a82b5208e40dc0e0903f0bba0ff40e6904083830284156903501160acc81d82b5208e0a5c81b8fdf00163d740318487038207448208c3f077e11a430e8efb07ee3f2402f8ae520621e249fa41d181420ab481a82b5208e40dc0e6cfdf0c3e08bc93241c181420ab481a8297206e002c7ae903d008210947ef800b1eba08bc03b90310e5e09d49b240a180de00449b890410382028481f41c180de004424680e5005e005c82285dd1e9d0286037903700220284821848f23da039481a80171fae411c30f8017208a40d47ef89032789028681b800b1eba02842138fd7208e3ecc14f8fdf00163d740318658814311fc046806f206e3f7c0058f5d038241147eb9047053e028473e803f278902860058f5d036a40ec050872727f5070681b8fdf00163d74008801701ca124482382a30df505f6279902a82c3109c38f4157a0c240ea035c29f2731002e81b800b208a005c03580111fbe03e40ab848d01ca0a5c0b0904702fa08b481980670b7e3ee40e68ec920861e649b184891c3a4d04572417d801641140b09047002e01ac07c801102ae1234072903102fa40cc11882b3075d05f60059045052e3f7c81785bf039e085c7608e1d04ea1e6481a87d3055e40ea0b0c00b208a005c03580f90022055c24680e51fbe003415a82b1056e40cc81a903b02fa40c4120926503a2095417c8305205605840a8417d8016411400b806b01f200440ab848d01ca0adc81d82b520660ac481a8237205a3c8c81c4157a07e055c07c800b208a005c03580110b8216f48199047056a4e320abd03f02fa40ac07c800b208a005c03580110382055c045808d117a40d4820848b01ca47b415885f0838312140eb904282af40bc0e0903b053a01a47ef907b0f2a055a0e0c06901f23f7c0059045002e40bc03580111fca) (ReplayFast.packedGroup 6 0x207c41487170f261ea4038481986a250720f1c6330c720ac40f1413b8c960fac2a4813a88d71c1c23547eb8fd6255240bc98f051d1fae49b81890306418a3becce50efa308a3f4d0c10312486a3f2d31b0ced187e19c81190c3d1f7e3838cf68fbb484c85b818523dd177e35985de8fb7022c043808d214d1f2e49d91848f8b131c3e240cb8a8e032a3e2c4c5006d1ede2ac80788b6f1c5450885b68f373dfc148479783fe4a6a12cc1d3054209623cac26d22fe0d3a3c4cfab20511e1e3c381ab034a06c48e947878f0e068c0d691888f0f45e48ba478380ee165401e8000892f125c4b2478199ba34741ee8d3c8efb30c42ac8c1c8ef715542a98cf68b3716642cd840e8ef31aa4753433186620d147ff4029805215023bbc1a9036646421a0c34100010d3e01e834e8ec3022c04390a48ebf03bc07490848ea70f84578810e8bdf1a5434f85ee8e97046425683e1200d1d2606088c88e7f1bd439f442ba60e1f7c21541f98dea07e239ec73b0b062e2239dc5fd0b0649a2398c4b10aa6202a395c5fd104e1f8c95d471f85ae1cf20fcc1ff0c2e4a6c0fc8676863b477c99541f987161bd40ff86170c6207e418e471b8c2247c2022c04526ea4e82387d1db2116060c83a46fb83fe301c33b81f90faa0c7627e831c8d5f00cc01081348d37053c088465f82e612bc8fd926e81ab0354806865e8cc32fcc5908119196507f60f981fd006d0aee07982bb252a072232fc6cd267628c232dcb2b0c022d72326d44b265518ee55b8a2d02322972318c1ff132918ae26891df0585187e8ef82e68bd70f64037413789e204da2f0c4b10ab213a22efc6b50d5e31e22eec7091b19176e45d86c1193517666c98da4881f048409380368733068c20742c185820e622eac1a323ed174e22593aa8ba303b493d45cf81164b522e5c63d1b9d170e23f946c83d71a240f540c58d9203122d1c16910d111262a4844886bb2f041ae459580764aaa2bac6c90b9d09b60c1826c8adb0d1430c446f8da211ba2aec64921d5150629e937e8a4f18fc79244ff8c7a4aca27ec0f7260513ee32490e289eb18f482b449d8cd2467224ac6eb033511de371894c88df1abc2e1445585aa2e3a1e3c3bd078e1372223cceb19fa155c67c44218c6618e424d888c8823016c998440f81d63c02206c1ab250510063ee873100e90af697183c50832451476e41b5836a1c0c15e41eb8d221a7c34b81ea867f160c2fd833e879b0ef41fb43a78c924c621ccc0a70c9e224a1cbc6c3283e08ac88b433f867e4c1a0a9c51502a50e4e19f89e0870f19249794377870a4c421b7d15d15e50db63548a0286b70fac579433fa39e200219cc11909a10cbe2d2943b05850c8e043806301d2437a18ec295051a0df495143058c2e4bea17fc05d1f31095612a8e2f20a10bf602e84db260a04ca162c61524190b0e16582e6825710ec09586208583190444942b987360b4c9ca40bd8c7e02f2156c1ed10421e849b585a48553005434e921085470a8c70c42a5834a0712151c5410a8e1d2a148c5830d7a1a1212ec2cb1379095e2fd945084ab0254717919504f6469a11aca291566046452c422f8232269a111c4812809086e0cd8055033108661a48221074236da10bc623285a0d7a10ac25b21460dba108c5b11e4a163c4f641fb8706192496841f180aa02ba0f7c61528a907ae7ab841c83c31c2c69d41d99b2636e20ebc03504ce09bc158811a83a311dc76b41cd82d2027a0e0c649125505f61e68458818f1c2c06386d682c3191c96441578c9225d20a8c4b70976456a0a3c63d256644d4971863082871b84793413f8cce3c42087c3e10b4504361f684d481970e2c0cc40c78d661abc6ca8d7b0a162b3a062c595082a17b2061c33f0751030601980210259001600290b7212e09d485540bf9e3216242e540a1810e0a6413b934a80f310ec804852680e30b2c0f6932904a221f40c382e680df0464a2584d080db1aac1c3406b84a24b12013c54b172d009630085a8804706ec2b94015889e3caa008c0f70159003e1bf86e50d523d6a006c64d03fe3a52005c0f300d5001e1c283ac800b001493682792475001613d82772469000e1c092048003003417c80052066002c7ae8001018a001c0739037053e0a640019047206a40fc7eb8e05081a17e42dd85e720824b843188fdc801b003c815800b1eba000400380e7206e0a7c0019047207e3f5c213810f27f5001682980008007000414e903b053240d414f9047053640cc06280c1000e039c06880c900163d740068e111c1e17a470f831906423f6426f901122361c9a000c00100160014820902f002a40fc007902b1eba008c81980030e4e4d4c9618e0907fa137c2dd909310990016007902b0016120c2408004800740bc0119033001e40ac0058f5d000e000400a903f01ce01d40088003207a4b7c17785bb09be46942ec884c8047008c0008015207e009481881d911ae050a012c00b1eba40dc00380e71d3a031c3979363206e008c0008015207e001c0738e1f0801008e00082f9004640cc007902b00163d74817884b206d008e17c80c3001e40ac00380e700163d74011903127f21e1a011c22b205e002c0868f5c802b003c815800b090e1214002c0a1208d0006007902b004e00048198e39206e003c815800701ce002c7ae8063269200e40018041007e)))) (q (q (ReplayFast.packedGroup 6 0x11de0bb83b086bb0d749dc43278d4e1b842c68f12863319948fa4147895e12b40a38c1a82930d141d18149064d051e34184af095a187c59f40d58006051c06a86450bf20d0c3f0945704be400424880f92202496c1d882cf048e163429388f31d560c6419087fd23e90a4e4e68292882f005c2fc85b90b660fc44ba4415806e25d418fc3e728b9035606a81470da2000c17a8645002e17e428f851d229e0fac09d92b90b62149c7a7805b1c6a25d44f9814f0d9a0cac3f0925b12990356368800301aa191428b80170bf2453c1f5813b0b6216442074227894a127c07240d58006051c2fc822707de0f9c24f80d4844f0d140a586450b62149c8b183a126721f820a3c0030da22bcc604805f0b161b2c2dd864505f2005c2fc8415082e11dc8a78bf712ae089c11687fd09ee00dc0a3856b17964edc9dc8dfd01f6380420c831f1bf223ec6eb447786de105e579858b0bf20f9c8ad441595e6302402f858b0d96191435380170bf2105c59784150a3e453c25b898327720e8c44480f901ee0d7220ac50718120d14365801715e6017c2fc89bd0b16105c32286a707ea4e9420a93bb1e760ebc2b8831908ed2cbe2fc86cb0b16105c5798c0900be0fac1f3851f01ab005c4ab834502964e5406a83a3094a039258dd2a10eea42ea49fc6e5127d26c630089b095d714ec37c4003800623c6478870711f905de00b85f90dea19dc2488176938b1c1c4d2c70b1b6523f668685ff1b7923c62fd86010e0e344a475c03504cd23a64d2867683cb079431b44178cd2105c2f64889802e17e459880e490db2d745ea80991a8520fe06688e88ffb1aa437184b90d4513de35484bd13050cb637a867682ef129c07240038d96005c2fc822502ee15d41a1800328ae090438c805112ae0cb427b9351271e077227bc69d09ee4552208c41109b9126e02f8da682ef089436585f90686515c935871900a205dc24d87ab937608220bbc3430bf21c649358051044a1b2c00b814502ee15b4040830307422c6c072474b9806180461b472599d218046b445ef95b6180454d449b80620b5485c41778692089436580170bf205dc44483270bde126c0a4866b01ca020438c45f783760392202caeb15950b3e1cd931e828b0b5c0a241f58e0e2d72001c2cf000607d4083832c87030e8c0724307895a046439241f583ea46d20b0c4c1080901b61dd8d1918aa1ff44758ca31a32342c5978b29059a0e44673883f19f601b4600886d02c22e644e282e70f3e1c5c772824b04a2451468a82a9226a1d2a0b0c16105230ccca2b4161907e33ec29d83830dc6192437c86890d0e1a2c0368c01059a0e4435d920f0f3e1ea443787ab0e2e0c1c772820b0496451429985370f9233d42a8843503d212b4148870511fa344432885f71a2901b641f8cfb0a761b8c355838127360584036814324ee1e7466f8b991a2a094496287bf0fea119a41fc2cd0d7605cc25793af0f7a1f0441f88130b0616149a68d1111e234525d9c7171dc91ff61dd838516062a623d6c4af20162b2a1ddc3bb17660cd438387ac87771c1c5d98c23194a0eec64293c88f5b26ec60143bba79234341dd838d15ea2a6a1ddcce9059a2cac35a87fd0f5a217c18386d7041617e42fd8d130776142c54d43bb99d233dc28d84ad16060d441d789bb04820da460191350776345a3fec7a10f761ff4907926f180605cc67286ab070233f467b86e31d0a05846704ce582e6451467e4cdd8e0e4f2266dc707190b144454d4c238e0e2d4c54d4c13871a001a5e0c4470aaa15646764bbf871602ac2a6819a97671c1c62b4ba58e0e34325cbc03f03a917de2fb92ec8e931d246d44b8f859601ee128807a91fb0b8c1d587a50bf220e447e91ac971310d429b4b4f86a2515a57ec6a923792bd61a883ae80f710ec258817300f614b2132c3a70d52152c132437f8e163402132c37f04c92bae0b98ee0946316043114a0384a24d5a4f6c2250aea260a4e4ce270f7927164e28c0082a31a740a849c583da2e6249bc93714351f161bc8b030a351a062d386810c3d002600487c48f9700243e5459b8012166a208c009082107f600481fc881f002420740d580120352210c00908410c0e0048302880b002420249bd80122d3a09fc009027d269e0049370932b00248fe4983801241aa4bac009270925c60048aea92df00248894965801244ba19ec0090679257e004896e92af002480641f5801207d21eac00907a92556004935a929b002477b40e58012039201bc009006d12f600484bc927f151c1bf80dd0286049249dc4af201524de08c8a4a925f0f84544492b87c2187a482c4ad0d7a160c42845f79c1217da3a5ccdf19ea344459486bd0b061d2a481d17321d923f63288afc8a9f153c72548f782320cd432648f583da04649958801100a20943d482e705d21a0477948f1886a13fa18ec119063a0b0a1b0c38d06c123263858cfe91670fc482484dc915302d4448805701792236673879d1a1521c621a8fbc90db4d5467347e78a7e1f9a3bcc53f089e14d22cfc3b507c50e4e323877884cb050c053401987ba160c1c9400980120ccca2b89bb003100262cf896b04ca1454004892f1165218629e93be90b7148422948598ac624fa42ac199118a0652425c38b015621263278294905f06a40e2406d8c9201b23a9c5830ea51e4e1ee8f6c80e3) (ReplayFast.packedGroup 6 0x8fa229c83308a527369cf8be0938b2b04566855915cd25de3848a9a92d3152423d49638a864bca158c2b104cd250e02e83f891db08dc1d8487590ea29ca467ccdd1369226e4bb8963128623b4467889b12d127060788e868ef750241e744479782111c3bd8d04937b00f401d8000839303bc0e449b187b234fc21d8dd292930f74578894892eb09445d7497181c63242011c1bb0046038c1d248fd87ba2ef44f048ef92ea255c47748e9897223a41df853684ff07a413f48fb87ba0cfa33fc67f099d23de371944c91d312e452d88da91cf0b8c33e86d69193192414782951c0a4852448c07327110a4e30b829287771b441dd47e78dc61f9a429c3831365176e35985da8bc31ae42f0481788d63cf23e2c03320ed12563748494863f163c18f4449897611223dbc64510a50d1e1a383a88e8b019c3a240a181da028205fc653017d072e07781ca89f70e0c27d43978c160e5a15ec48d0579084632582108f0302548fc474b8c920db21fdc05d07f51bee1ee83db153919965da82948c630e140cc45ef859a4c822f5c0170bf21a4c10084bc84cb1b94132445985362e7a1c5ca23087628aa0abc5250f2902a61c580a902ad028e051815686ff205c12141f3803e07cc8d543739dde091a159c1ed0fd5096e87992ad06e6473210ac03508b1080e124824701b20ad415988e8819b033c06683a5000d06d624481b483f319fc2d3406f8e162c42006cdc108c900264dd806f001a002466d406f99ba002610185ff001a1444004870715c10036006806f03f233741c586490012000c36885f905ea0eec8a1868d0cee128410a41f9801a01bc2fc81f904b60a4e32486fa84b7192400480030da217e41dd837d094619dc92d84a104b60a4c14741f980de192400680090bf20dfc2fd86fb119100360378009001a07e432480090bf219dc25090a3000d07e632485ff0c0217bc2f581f91ac517be32485ff0c0207e461945eb8c9217ac0fcc1f90c6207fc27e82948bd717fc300800319160cd416485ea801b17bc17a8009001917be004800d00de19242fc86fa80df01bc2f78cdd040601bc2f7c01706f2129c250833d075917ae2ff860116b204647ea84a308cf0f643c042038bfe00244e2406f80de000c36883bb001217e410183d717fe2dac5f18bed04a2162432282cd0cee194410b83911805080e10180030da201bc17a83ba840701bc101870719d1080e03780030da20eec10180090fc2128c25087750e0e2e6c8518b2b19c22bd408c8099045d01be03785ff00121c1c61d406f80de002438382f50c0223f2037c0090406119c2ff86010bf201bc3838d6c80df1c1c1648335094617ac32284a1225617bc5b1833500de199447b83d91a5a4b0469345ef963a32a408c8fbe8bd72d6466585eb1a79119e2ff8003188e31b458982cb0232128c62f83d90daa3f52101ccdd0012080c17a800c840717fc00482030e1630aa101c009001a17fc00185f904060cd43f086510e16356c6d78cc317922d44128806f023227041e887a528ba20e451842038e16320a006c70b13610026006820319b60022101ccdd001b080c00685ee8407080c2f78aef1812002435486450a8625446bc8af305ea17e42c584f7112207a428186770ca219a462685110aca1d2c38386d508ce2d9c59a8b0915f22c845a68ec504a2239c3d2446788ce0f5c6138bf3181e2de421d877f84a20264853446787a23b143d2879f0fea1c5c3bf84670132291a3bfca351a9634c4656817326511d2e2fc858b09ee000c3838c7917d631fc6258c65162e2dfc5c78c988407080c3a4c7070cb71c2c56b42038bde240432d86d105ea17e4004858b09ee1c1c604820315e6191428386770cd23134a18870b040e3f3c49088791a762f3c66487c51afd196e00187248bdf1c1c004865b0a2217ba2b2c5430972236c29b85650e91196e300846a845f04c4000414787b208ba004c65b001a196c6048af300be1b4432286a70bf200241bc895108e20fd458183b1045615d428d40098cb62bcc0018c09028e30fc10183d105ea1d2c004877f09461edc3838c191aa635c459e8bb11966355c69187c5859201ea3dbcc6918b231cc63787b718cd1dfe3688674801330242fc864515f62bcc02f86d1002e00243bf85168e97196c57986d105ea13f4001874b0ce9051e32d800d028d132e1648306828f25c436887c512e2196c60481e915e60f4417a8645000617e41018c3f11f6128c9d2877f137a1c1c36a81470996200440287f50f523b146078b0914162de24dec70718f22fac6258993962e260e165830691f7196c5798c0904060f4417a88fa92e317e432d858b0d923024579805f002e191435389830dca0de457d8971132615d24c1c65b18122bcc1e882f50006080c27e874b11f71b44383870b0daa21e4490806f19911d2e2fc86c918122bcc02f86a709460fd42ba925d045a0d72392c7070e163222332d19b023250d232dc331174a26ec332890106622d4c23587070daa128c392865b0e96350c2f58cce86630cc433246838dea2c0a332c7070bdd0cc600186d10c0224041dd432986620ca22b8c58b283e0ef45fb431184920c4412144f787d6461a013c511004d105e10281f7006d104600e83f1082e17e48a786a7002e16c434e86970d22104206ac30f1ea1000e06a800306861f8488082b70746)) (q (ReplayFast.packedGroup 6 0x1c1c6018c0f184234b461d83db0812207c413858310561f8c2e68891085d07ce38382b6826f00148da825f034205e42819289000604dc0f98707047d090637d892e847f291c5178ab911ea2b3a0f9c707132230646078753187502e600291b504be06840bc80b90a2207cc3838d1683e7000c285846f175102e612f9289000a46d405c850302f206842378003175105e6308926a8173097c944800503420d0c00191b502f202e20d0c34328ad05e612f83f302621c1c4c8911d229619ec0f68b2f172102e600291b5123500160bc80050daa02e20bcc291017100160f9823f0cc602e419989bb04be18441248241033a05e400286630da20684480806d0a1614443838bb117762f545588bde847f07cc05c83330c220cb41d841f383e6144412f8901137602e4383823f191e0cd461b423f9376142c15b8335047e2dfa15bcc21181e30ec60c8d0f067d08fe19a81ed189631cc4c98c7883e726ec05c81a18e0e31da05cc25f047e07cc30880b90c9247441c1855d169e46b45da84a70942198c33580e5075a0e7c1bf40b983e618442bb82b70cc619ac05c835112022bd4943921b171e1cd41d2811524ea068414c82ba81730adc0f986110172198c12f8651137610e428187750bbe1b5c42f87070c4a2b6a15bc1f30c2219dc196863d1606129c2508775056e34cc0028cb288731c1c2a742b783e618443f241f38172097c41d87c9070615745a788c903e619446838b4f07061b5c73f885f0f761e844108863049619244dd870715b634c48d88ee525ca0db44c882b704c632645b3920f1ae10ade7a58c4a83e70e0c8e88649094e12848f481f30afe0eb40ad833d28e24dbc87040b984be02e411fc5f9001218f433b866311e102e605c91d10f9215745a78bb5047e18448d68243094e1284331898f067a262205cc83b0c222cc4581835112022bd44ff832d0bae4a1c5c78241247e43043eb82b7017217a413d91b30e0e142c9528439253d2cc641d86111662198c38389bb0aca153e12f813113222b6c1f9912322c2153c0f68d0f181d2cc641d86111376097c33b863d0eea1594098870713222b6c8919147000209ec2a748e98dc233922e9c4b90ba51ede29e88e8804f141c01345db89be176a22cc6730f6d078e37081e282c300bc0b041dd937607720dac2ab0369009e2898026817f1adc05f423f90761f24702855d086608fc1a88649070609cc4dd825f03f62bac09883f30e0e2b6c4c88dd11c8e393472180411a1e3ff422c483b99f2097c5984625948e20ec1568005181e309c1eb824b0c492cc668386d710be20844dd8d3d12022cc41dd4d3da51234d66838ba98dae217c41087071a5a0ab45d44d3381220cf419b4ba997b62ea45cd4b318a221c1c5988d3112660ab45d84ba98e762ea2698c9bb1a5b34b461d4b318e0e2cc46b44cf99376097c67c4d2d9376303c39d8c0296431c2c5904d1d8e0e303a643c7071321198616f83e10b5220a43d48ec50cc2321c1744d1b8d521b8432189628cc34f0417489910cc20b3e1a282ce9a2f2d7461b8003191235a22a7cb7f1752153c5d84d0f87c20f6c6744cfb81f24002598cb5d191230da590cb2116610f2e9d983ca99f3341c36886d710be1e84383870b0e4a21e440b8fe7179d339677a80bd064e23ba66ec861081e147218cc58d0c7e18e418c8efa90b312b48db41378d9a14ec09b885899b70e146544ccb86864862477c3f107d223ba488c547070a2442659c707148d32b67b0900090b314ec42c4ca9868a0ec264dc343047e48f40b74c91868a45ea645c38511ed322608c867b8cf6383436b4c8782322c5a642cdc11f79320e6188335191131de3688284872b0e54790471182ca1c425ebcd2101322eba12cce1517ae0962637cacd08762aa231bd23324c218da636c43b08c531a60b98acc98cf1c2c69a46c18d8231dc35e8c928d831afc3608d8698b72ee404c8d2898ab1af44464c4da26e3462623c43d0485223620485a489eb2dd4446445388a613d2619c09926e5308e2fe8db098374454883800097ff169c4c685831b892fb62f984271f5d2fae2c1810e97c71b4428f4341868244625e4c01b179118d609f8634979300bc1fc91929783215c34e918e8a9f1ad42a743c987fa150484d83c927dd043e1f08e5f021d18ce1fe8633174b00d45d24b8f9eee3d84059492f951624bc549446796ea2e3c2ff8466977b21a41244b51894e1ee22e4cf6319b116962c185c926ba16924bacd6f12ea32c20ebc59903ae2d425d2c59909e92e7e317826e973b344c68c85fb1a192e3e2ff86011ac5175e2eb824896eb2dd46b383d907ba35025bac3db07ba348211dc23b010240025b5c69d10ae12f2575c6e315d52d663618b7492cf14644b3851e8c67106c94883fd01c6079227ac63d09ea18ca2e9c53d08a214da1bdc5d30a7e0dec01b4b51889a3caa59fcf530e0e078244cc7091b61140675089710e4214022ecc8990a6507666c981d90bb2154c6c64b3588762b32598cd5907b234ca597c3db07ba2e72590c3db07ba346a58ec251163d2c4e741913507f92c463858c5a8aab2a3c54d855515212bc60d18da2853b0a744e04aef8cee12945388110946b17cc7d78425222a000451a818521f5296e1fe9291115928d68868425221d28c601983f89457326c3848c8690672e9468545d78bae) (q (ReplayFast.packedGroup 6 0x291c52f81ed000616741998a8705961b4ca23850315860ae416a8acf0962282457086cb02f2027c10442d594be07b454d84b90dc61aa4001859d047e08240188455025a2b8443093e507a21caa15cca2f150e007c01082b9159e05cc52f81ed0b3a2a6c16a8b410cde128c555809907b641b216aca9b158605e4570841d0812478a15ccab5047f128c00242198e0e196c00ac9bb0e0e0054285829105a2144400182191832308460183dd15620cfc11f83d68433142c167821917762be45c68bb10d6612b408c82cb099a0c1c3fd81e9236e05e42c18bda8433142c1678003094607b42ce80051eee1d0410c82b919722d1469582cb12550ae647e8ca513062caa10ccd53167a33a469180991a1e432ca31872b0c2235b202dc05b0411005638382d505a20a4400a86d10e163f3c43c8675124223d45e7401585aa0b4414880030da20ccc19882b9043a0864133870b10f219d44908bcf199204640f6862b065e0f842c085851a760054103433185aa0b441488f070e161b4443c867512422f3c6bf8cc903da260a16dc65313ad0b5638386d110f23c1c14882d51c620b4419982910a0e000c36886d30e163f3c4908d7f199205cc25882cb0ada0b6c196c3af0742089a16dc56b000a3ddc69d809920ea41cc30884470e7a36ca16ac507097214f42b685d885a30e149e1421d85aa087475242af85f2451c89e80010ba21e645db8e1d1c2a44cc1168f211f250996261869a81bf037c070866c82370f9408d844d0ef5027e01882d5043a42e2037c05307f100964dd806f013e0ccca238024813f009404f8bbf013e128c19641f385b60cf2054c15d0331027e15786a9004a0e142a5814316a602a413281f3074e4ee44b893b102b619b40cc8611013e335a054c02516a60abc35483850a96050c0038331074e2e8c054815b267e25c404190a30c22335a157c2af004a2d4c5f142af804a0abc2ce838503e6001c1f982d1127e0e7c1b6c68d12bd0b460128007288e15dc0548b530b3a0e14a1781810776033404182d1047246b466b8a7101ba39e475a8f351c0e0f7c0ea42d18a8e0e1474984fa855f00941c281f3285e1b445a9874903c22d4c37083850a8e001c06e868b0d0e1a242e589b30a8e0abc0728f2f033206ec737841b148507ce16880250662029c38381f31c6210bc5d6433185a2009409280cd12210b460f08d34804b26ec012870706621c2c641425787060b42012c02500df002430086d10b3a01ba012c9bb0e0e00941b6833104ae193c1c18b6d004a1524354870b12421be49688cc91b2a05cc6d187131d110db619886d106da19d46448920885f3fe43858c5c85a3113c3f3868b2615095e1b6825705a214441b687070a06177c36b885f055a291a1b6cfbb0663128c012432d84ae3eea168c2d10e0e0cb457c8c8917610cb638382ad10be0cb41b68c8918e50cb6156885f06da2c5a168c707122a306436b885f1266300a12bc7071c6207b42ae40258b3a26ec012416185a24e4205cc03302c1009605c802504ae17ec00481e118cd095e05c854f004a00140f4832d05920cd412b8c6703c21c2c1d58d36865b02e40128b1081730cc42a78025000a07a4196842f066602e419a945712022c2c6308b7b188610e6038942a885f153c012800503d210e43838c64865b07842a78025000a07a421780b9066a240462f8c430b060cbc288832c885f153c012800503d210e462f86b1085d153e0128d1c86db1ad436b402586620092037c1e10e0e2e72012c70700de0db42a7833518ee1c9400281e9066a1b44480806d07b60094413880306721444639454f8a9e3eea2ebc05b1d7604b22a7c00503d231dc5a78f7718060f6c01288271006144460c8741222a13421b6c70700de00142a7836d03d2157638586d10e4a0b2412b83ab1b660784103436d86da1572277cecd16810db600281e90bae13bc308862507062d3c3248b5119ae0db2312c00503d2175c27786111eee10e45bf809921820d4453a44ef992a3b143d2882509de16a22ebc25705960b24625890114e9157600281e90cc231cc1648257075635b40f08d708a9f1c1c601800503d20f6c012882510c6245436b442f960a4f92037c70700de17ec00481e116c501be5918707085e153c19a8a190a2201ba2a7cb230e0e00140f48b1708730b2435a886705c510be00281e908720cd4586806f14320f8428585a9161e10bc4134439800a07a458b8ec50f4a209468785a8885f200c742437f87c2133a196cb0b02323162157c63d01be0abc31a42bb813210ec86b40b9866a298a002c00504be11ac05c85fb0e0e0024002863d0e36269211fc9bb1876078631e871a817302e41c18707000a2c0c32d40b9800a1c1c0f08707000a02e4368870b1d362f3c0f680991a0a0f6c9b941f38e1630c209bc9bb1f7502e636889bb10f2001605c8005236a2d3c001825f02f214441f9850b026e08fc0f987071b062d746a1886d1b7a34346b4840902320f6486380010d5e10720f9c25f07e61c1c0f98d231a56338447d8d4683e7343c0f982b717b62eec19f8bb0856f07b404c908e847f2d3c97f8433193507ce5a28af916562d8c3959462826f07cc7c540b9800a02e41999457000646d412f8179026e1dd49448333047e1c1c54d8a47145e2aac5708ac3081207b41ed8099211e2dbc848423f88de) (ReplayFast.packedGroup 6 0xc8404f8de70b1a114a04fc549042101f611286110d9605e40a2842f12f2027c03e8208827704ec2c884f6859f0c24167831d182200546d5833315e61824604805f065708942ba89572316105a18ecc11002a36ac0f1c6170d9a1a9c3228f0704be1f84248831d0f1613042c7831f03c6379a18ec2050d9a105c4ab8327029e428c19542cf8612304400a8dab065a0c7460880151b560ccc28b8127824e0b3a196c6cb15e618241cd431d861230446be8db1081215ac60881d9002a36ac17a8645179a185c19d86450c2e2bec783825f0fc24a341028321002249e413b90ce86130c74199837506120f7c196437b8c8a185c57d865506f50f7e322861715f612fc36686a70dc63c1c12f87e1040a12441e483df0b1627b21efcde7214619b41bd82211a3d0f262c68458873708942b84341975e2ee457b898317150c8639a862d173e41a2184c31d06ea1a9c371833309720c841a086170c8a46048a78afb12ae00dc4b28d650792053c4f991630ad20c221a0c6cd09721a9c31f858d11d20c9c59c81e308a2105a190cc11063a0dd40938333059f1b8c25c86450c2e453c8c089571aca379c80082cf075e03e41908246824f12e432583eb0a3a3494430802719ba049c1a0437598220d1a18ecc11063a21e209dc31f081e04ea18ec37516a630441ba83470e1236945b48f0704be185c3228cd903d20e6c18e8d72873708140fb914f081e12f438f841686eb304499b421187d608421a3c015102d0d06225833e867707ac5b785b085ab124c21042d38c161b7a15cc2d305710b3e25c853d0c7e16343fe85d31166255a15cc5b10b66017c3e542af84122d043fb425587ce0fbc4ab42199da616a20f2cb65023235ba09ccd6b02322d82069cbaf02322bda048cb2719da2fec64f898319c50146047801b012200b494c890904120d0200ac01500a2304406988c681b70e0c09c40518666515c19980d303ca511c60889bb002a095431d814b246e08641708a4501b630444dd863b0b3a014456f8a990bfa2b8c21c8a2c84ab0ccca2b833303ca511c7838c1101a626ec00a825516ee052c61e83af066e08640988c170b3a30041ee913b09460fca10cc619074226ec6088b771e0e167460080511872089c2fe8c0d07b6086212ac33303ca511c7838c11002a09545c58b1f03da052c66a80db196222741ee8ca281b73c1c6088503196e30447838cd90d72167465180510b92036c66842558666079430c94471e0e304406989bb002a09541d7838d07420cdc15c813106760b0c3d2879f104a1c5c7728975059e18440bc84a31eee11dc15742cf97fe089c3ce42b987420e3416586191e0e30442ce82cf05861e943cf88250e2e2a0c02894471376089c16a856502e60ae45e142cfa88e140c6088619137607a40bc82270aca0b3a19dcc1103d207b40bc8b9907be2ebc4a48bdc85ab2d847fb8b28859f07b45fa8b99177227345e185830962202a12ac33303ca052e7838619075e0e84253814a83cb30440f2421d87360de41a34051a6a21aa436594570c2205e4217815100a207720f2c0d3002a4d0a0a5c63d01ca04fc24581e481b717f444640d381b6023c015801b005a26ec00a859d01a6145487b8b4f11c64a6410487eb0a2204d2069cc11043a005417c833b0f624d4c06d808f005e00ac00d8091005a26ec2ce8a0523a24a64104890923ba25ec9538e4901a6052c12a421d81b600b42ce81778666130a069c9bf13ca249406b80d3003600b42ce840902ee0dd494c82090ae628542ab924082ef1af42c1895b05961cc44e894370f2626aa06dc21d0a2a036c00a8333169e0b3c2a7850b16a62c0c37a813d0ada0e840bb8455094626ec2ce84f505aa300467a8d1119be2ca408c84ad17d50b56267945b104e20a440187a9260e307c5a1811905a911564dd8ce7182e2ebc6588b3b087211546b7865103ca129c4d3454f8b3a142c0a2443983da10e2267cd8717ea23f222acd6b182e2ebc22a8d5087bf2e642fe8bd885ab133c74f84ad2035087600a80db137616741998c1116a63c1c1ef821d098613eca2b88791d36320408c81ed05aa1c2468c83dd0a9d0b566d88cc705aa160c197454f8e1218ac66c44fb982219d2261c9bb28ae05e4217807f041105164dd86cb28ae08940bc8611028911560f68c54885f184438c43df81b60cb6608851685b72e6c0f68c02842b015c00840db8a22005419982f916a60cec3d9879901b6515c2b6832d024e26ec2b6851307be02d42ce850705b607642b58c8110f23a6c7a98207174207b404c843b212a435410a820885b714f416d43df824e166c2e5859d016a26ec2b685130a0e0ebc89683a111b603940ec80e7190221e474d8f5303da026484a90b50412076c71f90a881b7005417c833b0f6a1cb45a9833307be515c34180da828b0514123807f04120c0c01a915a87bf15b419640db937615b42898507225a236c0ec8c8110f23a6c7a981ed0132036c0ce823b2129036e64d8f77216a000406d8f74823712ec08d43bb9132372219fc01112d10cc66268dc885b712e42ec42d59846340a15cccbd184a42b46d0421998820f5c61c8c3d05b5005610c8291002a167400d802d1376082487b823e843325cc00ac9bb0522005410c82d112361c1c5238991157207b47838a8715360f7431542198e0e3c1c14880150432))))) (q (q (q (ReplayFast.packedGroup 6 0x3714229812519a10ca61dd82cf8a162b7a154c3bb055235ac15cc51115bd0aa61dd84c90552092c56f42a98776095c6e28bd90a8e0e143de84531816334212bc6a7059d092e3ff850b057106361f78f0719a22d841258d45137630e416582a904ae1e7c38b87a70ed206340b98d9d100628146e487091b62451406491450a220ae2154c9bb187204e456f8dc90e1214446d8425784ae2f647838cd1137630e4165801505c607a40f6825f1b75095e1c18ca915bd06361b0818c849726ec1d186e11e0e334400a8c3904960e0c12b8d9d072635ac09c864c84af092c12b83a284973c1c6688c39059611646dd83a316c200540eb8bf527821e7c38b82a9049621fc4f3835f02e60e346ce853f089e4844a1085350d261a84263832885530e8c23b82a91b3911de7838cd1002a4f043cf931d074619045b08173108e11dc31c84350a561c046e44477802a3c1c6688b6102e6211c1c693c10f3e4c743d482cb074619042c0869f15be0d1460a8d870c6e12c48f9852909ca1a1222cc02d074700547838cd11b8a26ec1d18c3908b211dc23c8dbb140a051223ccbd904a230e45fa8ffb13724f020a2c3430946051223bc3a3131111666e2845919962f6222cc6511b923c1c668801504a211649e0879f0dfe2eca22cc1ed0fc236ea1d1c3a107462814113418d831a02644c48bd888ab26ec61c445385960944609835e889703bc0e343ef8686511a1cdc9a1004a18ea1bdc5af07e50c8658a811918e1086608c8218854703ac45b41e3807603a40f14205876e117c0f1c223209e02720a5c48f0bed04b626d8eea81b71b748e2409f929a023c15140518a4215aa016c79703de3bd400d8343013e3bd40f1401b8686515c0a58205137600b400d802b005e43dc77a812d01b6082460884a310ae0fdc002869d277a229c0284205a2020e341a189bb1e0e005428a8b4f040a3bd4016801b041243dca0e84a3178200144ad929911c627445c38924840b2d3c0a540d381a62dda035c58b0c161b0c1158bf6802300444dd8bf880230f4c1cd8cef19ee19142258b2508a61f8412f861715f607a40088c4f1d8a1e7c437871707de19445c9837b11ba32741c893af00d61c140b98cf30aa233ac2c688db08b100461cd8cef0896114c12f82050022185c3228afb0fc22e4c1e98f07068630441908cf500060452229c44b07360a4c677444b87360bd467744158722085a1e9c015189e0cd467a8a8d0a2a0f4c67b439b99ee0e6c988844b082a3274165837b19ee237467885830dea1bdc1c18b9303da4f043d2879f104a21bc38b871d27ca12ac2fc8c110cee313c3288391275e1c1429185510a6633aa225c4150b3a33dc00a806d151a14541e943ef8e0e0fba210c35328ad10563ef83efa62633d21f3c3970c250f7e2c984ff1c122bfa1bdce9106f50f4e3848cec87371c1c67a437b8fbe33d21bacc032782329214ec0fd07a5024e32281db0a4e122c8fa80930b1a236c44241db914630fc5e840938916024c0ed8375095203e429380930b1a076c1ba912d12520bd427e8645110a13b426d8e9b119e2fb487c8faf0fba26f414e4375926a25520edc48b0a4e47d42b38f3a80b70bd44dd81db00b619bc0ca426783b6099c49a8d7886770cec21184291f850d1e0ed87aa863b1a9c18e428b948a0944542405780ae2314967828b0af50cee90e84271f810cae00e8a30819f033c78f431d8c964b220dbc41f083a03440db4127a6662912064d10101920e8c1d084a7024d052e1a1814a847f00c400e820882ef494424292548193304428e407d8a7614c200ac9bb019208fc285831d00fa00540168176847f00541128e910d9601f400b802b047e1834a0f83ff0656221c163850704be2bcc17a836f03d20f441bd833b0e0e26044ea8479135d0cae11f831d802a0894365860d283e0e6c03e423f802a3a441a3401580fa0cac18e8b4f00fa43dc608801b005a00544fb8209047d0cee49289ab0c3e238a18ec07d06560dd2064c33b00fa0c740648333044a18344bc439b81ae00bc20c433b80fa0c74195cef5121d0c7600a88b900fb26ec03e428d943a2a7c54e8307149907f60fe828c844307fc12f407d8522088403e8333027b129c09e407d844201f419994470c320cac002833b0c2e0c7219dc01525110cae2518220864f34fc1ec8c84827b186409e83a1024d0c6e654813d0dd60c6a132c2d704c9049e25080e480fb0884199807d024e185c12f86190a160c7625387b90613128499780e4824f088403e8509002a142c56c407d84420ccc30c807d065a185c3f084a1094e04fc09380e480fb3c1c6088015199a0ccc110944716b636045e98c351a1601f46dd86bd0612359c2568119099a20043fd87f5100e46dca2c85890aa236fc6e18ed51b2e14ec3bc85351a8213d4438430998220054110851115b10b3e370863f22f90ae66888d871ad634fc6a242218572088460880150666051467f42b98e16304418482211a05078e322861715f61a9c370858d0572078a110cc11066608840a2c145013f0cb404f4221859e005423542118c8a185c57d86550829078e322861715f64a6c1939081132a149a0a2c25f0c2e078c102832a813f185c3228afb1e0e1f84248809f079219b492d8127a14608849978c9112f1027e17a825f040a004478381270c8a185c8a787e115f6) (ReplayFast.packedGroup 6 0x3f6c07781c502821dc202ac0472132480c8f281a300aa060400980e708ea016c04e857701de07143b88773176e015c91693cb2491015e73b84751db23b6c14180572492491c0bb85ce813b04147ed4047808e479202dc2f50799011e901805b1fb600ec0748047249e02540098547030215dc1cc819b0ee21dbc1c4936d0cba027422e801309b615f417e898524aa057c1de91a124a2040421f405b808e493c0738104808f011c0748102808f004c06091a1008e06042bb9203034a242c02d92488183004c2a381810aee039c76c8edb020e057c9ee92550b463f6c90181a9038a1dc45db859527d2030492b83891dad040e0e68fda81c7496414f92488027480c4dd810b01ce168c7ed80ef01c6493c020810300261abc098850d02be46840d28e2324a221dc03b80110e4e139c3ac87cf24aa400c22e88b10a42479494085c3030a494c23690988217040c0738edb039a3f6c077810b0322064c0e08eca8217038c92781cd1fb601040c0810301ce4264969810b013a1cdc5db93e90b2a495c43b860f1dba0ff42a6847a82832edc9f48ed724ad042e073845d08be3cec06789a724a5040e46780132406147c0af91a102d23f6c077851709be038c927842910ee495c276867324aa49649248489053e468c8f240fb85da1c52071c1030026146428b814108d203ec07186150dbe1a4c0bf40e381f6004c081851902be468407381051fb6145c071810b24a103ee0719251028211a492983b908ea4264239847108ba004c081851902be468407381051fb6145c07d805d1db23b6c4a181ab24aa139c008842724ae1b6437c8e6305d604d40c081e323c906ae00989430782050423481030a32145c0bfd30b1161050607381051fb6004c081851902be468428b80e324a20fcc07390030217185492a925709ce109c008410381f6004c073810502060fcc17a83a2820b05a4030410389be03ec071925100263b6c239817f1ce246849018fdb08ea42642349253040a109c23f83b901d212cc22e810b08263c840d2872725164d4c3e7884d0282110c08181050d7e162432b882c82ff017428688651dd5042e7ed80e90076100207dc1072342479407d84df081a1d3c32e8013260a1174195810b0a3e05a49018fdb01de11d42f290988217039c76c8edb0a1a1b144348d2f0b5616b412240fb80260cac98281072342042c07192511db23b6c28c851702d23f6c07d8d2f0b561b7a07dc6d924ae109c00884e724aa15ac9859211187d038e02e80131db23b6c73983bd07ea11748f28329074600c407d8109020e4684071858b140e34bc361851681c706ac1de83fd083a106c84d856f14b6494c26f80e308fa495420685250e9e396458c817f088a0d6413884ea874726ec50843298026017417a8e728027039c00984db06523b7480192550a82073443b84470a0e15521afcc7515750ca600980e722ad094e13d8394840b094c2ca401388ba132426d8205249e07347ed920301de004c214887724ae19cc92c9249053e0ca426f84ed24aa122427991e523464682194c51d0c1e4a82102c4db249e07347ed84c90a0e480c009842910ee495c30892a0802703bc02080770e4e1ca49a987d10b3e0f8c92883b30026123420c84df09e621348d0405b84e609dc13d924700b648b2096c9bb02610306083812d249e00ec039887709e638247119253018247940c0820483931dcc0e441a783121db48d440e781ee03e484c8fdb1e42480c1949259034e039c07b90990e5a1dcc1af41a78352069c0d29255249a468427892e886bf3ccc8f2432981f23f6c07b90990076039c1af832910ee01dc1949251090e492414f80f91fb6018c07b9099010e480c0738727103a0d860d191e486530ca492a835f249e492414f80f91fb6018c07b90990076480c2768e0924a6120c22f910923c90ca6924829f01f23f6c07b90990076021c90180e706510d7e1af9251090e492414f80f91fb603dc84c803b010e039c1b08561240606a492a857d107d0d8690183610352069492a84f123410d861af9251090e492414f80f91fb603dc84c803b010e039c2b0435fa4920a7c07c8fdb01ee426401d80872406039c7749255065312240d48560863b395472986f8859f0b2c0f6942b04a20eac40f83330e2e4c341d442b99d22356a154c9371515092e5788dda831b185c293413982722d3c56f4139877626ec1548dbb17ea06346498c390592092c2518d45057211746b5813909b20b9c76987a70b4e200c33f42a9937630e41258b6117b2063435382cf0c8a0ca46e286e10b1a0aa41bc8951063a150c6a288a90272026400085b70d9e34ba154ccd1055236741258b6102e60b3c6c3818d192626ec61c82c917b22b7c2888d6b02720c1c99587fb100a1c5c3b5836504f24de2194c2a91b3a063464989bb1872092c5b08bd9065233440b985ef0f7a1ffc56f85111ad604e4995432997b219141678d8704962d841548d9d0d4e1b941bc8951063a150c6a28d6b08760c9c68842a98946351415c91451ad6063464989bb18720b241258b611b0e1b042568d1107b20c1c42881e90b020e72125c4550776128c1dd82a915be144412542a985520ca46c3835f06c235ac16f8dbb17ea35140c68c9305920eec2a38e85100a1ea41738393822618c21b0c3bb0a8e0e14354814286bf1ef41548dbb17b2)) (q (ReplayFast.packedGroup 6 0x9aa082c6b9095a401a073c01901ce005456a8c2d13762952073c01901ce0ccc56b892d15a2041405d8ad30b12515c51e80431e7e29f205dc3330dbe1a444968019002a080c2e580f9017612a2082c6510ca62c045694101802a00940f340eb86f24cf2073c015003229ac3848a7480fb00540128a72803300541998101003229cc284850f0dbe1b0c53a8a6714c2299434986910d5a29bc204807d259a15442ac8a69010629b42fe842a810714ec298864528ba11a4466407d87a20f741ec8a6d230e298a00cc4a305a200641998101145a286c36f86c31452142451084090d5a1a44349850f143e28bc50e8d3f07b2200496688250aa2156439d8a2301ce289a00cc333010603ac284850f0dbe1b0c34986910d5a128c5448aa515562a7c54e801900fa0f44a2e407d9512102454e92cd0aa215643228aa1119a01f200ccaa30bfa0062075c0830202128c554408385221174080833301062914284850f0dbe1b0c5238a39146628dc34986910d5a290469f840907b2200496688250aa2156439d8a3b147e039e29d8645119a14c2041c45d02020b44199809913762e3c07380eb01062b644dd8a5d0132117454c83db020a129c21e87b9056d04164dd824909de027428190cb1ede109c71190c681070b444dd809902020ccc22e8b8f01d6150c35480150c8a1f848c08afb12a2453c25382b1150a020c10181e115e6127457187b7166a1dfa073c33305a211745c789bb0132143c098800101ce293c170810481cf26ec19980990dbe1b0c35686930a12039c0f483330dbe1a4416889bb0a1e04c4361850908ba00540008119055208d452883d90406483420481b707e6431a082c3330dbe1ab434986c30a1e14244dd809908ba0b4400a80e7155a2a2c559840904061dd477f81b720b24244180822d2139039e08180e714a2292c52c83d9064e102421a92cd0aa201f4529410385920c1c30f83d907a504064dd86d1002a1c1c14240eb8c7608ba073c9bb14bd038e191844b06764a5c84240c1976a066a05dc613127a186c101869312ce020c434810c815b1c2452a40a78e12297a04ec0350042082204dc6c30fda48e4169839700be3b4202bc94f00ae10845d5405780ae19d4657809b1aba18f438d8d5b09f609cc49e83530c361a4436282030b96353c0e6841f19c6259c2048b53166e06742f9409b89f631ac6b08675057201de2c486530085015e1bc93110ce9013606c82b526b1010e12882cd0829004e90180770086494c02b924f076e0134009912923ca1494136875d0ec64db43ad822308ba117c1ec90990baa3f6c269843301ea46840658101081901de009912900ae493c025804d0086494c8f280ff0306149408e82f104d9015e04e91a1002644a4026809b23524db43b88057015a02ec152857701ce01dc84c8475014e12a2056c04d013a468404d8013225203f40219253090202342da92488137137c273809a813b3fbc04e91e4814f1244071409d9fb6004c894804324a6055c026409b85de494202bc013225206040c484fd2131013604e92550086494c02b9251077211fc034808d002644a40738ed91db6123c2be84a908ba026c927887708460d8492b867324924964079829f27aa2b9458c865d26c6110c1a6861d09d6426402681d1050e1f4c05680a7066e493204dd255091e15f407384a908ba0274021925300ae49441dc847f002644a42388475213206241a687330f9e110c04d810300c1026e0218ed91db63f6c21392570ce63b5c04d84eb00be16bc1408346813b495404e80f324910276021925300ae494423f83b9013a15f4075876f018103ae58c804324a6039c24784a908ba0144220409d80ae49440219253002644a426f84f1081605048d0405781ce004c02b405b8a6e15aa02bc4ed093215f4254841927e215ac29f83c70c26145a021c043013a016a021d20300ae010a04ed2030352042c84c80132252122c07580e71c12137c279810523421d3c0d3865d0aee0274254410b88da042a0a0d2ef2351042e90180e7057a010a083c52108b5040e0b18102820b004c89484df09e64df48d0409b9fb648b404d92488207004c894818901d646840d2810308ba3a3c1a64103a34201dc0d280132252040c927845f032e15dc080410389be4684177925123d646e2080c0e71dba400c8dd4077834a004c894818901d6039c8d481a70e9e4db42bb865d0ee20d3422e90030546495202bc46d013a426439c877323ca03ac00991290312068c0e14043a4a2004c89491e501fe060c0d180431fb600f407781010ee21dbc5db8e5900ee05ec02b8876820349440218fdb01de0306009912923ca068c5af4043a3ca122c00980e723d612a492a857f008642640268855015d0276009912908ba11b41a6909880af148496c404781fa139c3ab843e8087004c8948043010e1214034857701fe06bc0c3920301d60e6448581c70ede09cc14b8e5902f61fbc2908359049a43d447592468027039c00985a31fb6011c84c85770afa480c7bd9254808f039c00980470b463f6c76c8edb178e07c43278057245a00fc2be846d0e1a480c92a9253050e03bc0d48481011a492492382990ac1016e98b925480af004c073804703e215145e38ed91db62f9a02ac1c90e59011e02a924f008e426490191e5034606440098547030215dc76c8edb039a) (q (ReplayFast.packedGroup 6 0x15dc4ee9217200a055401e91af0e1a231409e90ba820702bc02f84a313760bf206fc07b005e142432292a11bf2015416281e901ea128c03080af1796017c00c86a70a1e45948a693a507ea26ec0f786db0e1a1a8c92e88c5058e450c2f9838b0519015625180af005e142402f850f260a01540f7815480ab037c057802f0a1e128c35386970d3e1a447a880590b1e26142c5850903d616b42c886d100be006403d857d00c215dc08180550002044408a8f911ef2139c09a85c10b7a3e040858f94826b36146bb843b1a4d04562ce89ca822315dc7c6910f21ce447c0958bed172d01562bb864500c2128c2be807b00be006401785090b22162c05785ad03d61a442c7850f130a1a9c34b869f1ea200e402c80df02061b442ce805482170ad4a2a822880ab0d7c09580550216102456e8ac908762a92085cf711f863e947e88189034a242c139827902163fc202ac1150222109c02a8134827b06240ea4055834a01541a74135a0b206241a78bb723861dc4417412b951e2a5c21d8a888223045408881350256272c8c6413593964892095c08d0902139c0d992010ac201d414b87270e5e4d4c41a829d0c0a0be41098229240d04468448111210904563af80ef01d24224088c4e72095040e1af87891206040c91590db2392044492241038eee040c27390d1244e490c088c189172d040e82f897d233e06244ed40df805e142434886df137602bc28784a30d4e1a5c34f8f5100b200e4982858f130a162c0f5806117961b4402f807b0afa16742bb908701be040c8b792b724524ac486b91c70eee044206fc059210e14240a9932502aa0d2c447831501be498c11a916d1f1e45648b880630369040e8438115023a06040818427244645940c490cc823b047421387830f9a181a08ed22303aa470208ad0871f8a40947c7901d1ee63e9c0d4811189ce069a081c131055200045c08f8e815f191401785b10d2224f2050c3d9002100be17a802f00be128c030808f0c8a128c03081db005e26ec02f807b0206028428181310c763e3a050c05f0a3601ec32284a300c2076c0818fc51bfa0284253802f0d4e150c8a784111c4602bc80e8f730222108c3c2901682232ca466f809912c62e62081c0610946017c4dd802f01422a645718aa9159a28b452e8ae70852109c60287f30ffe202419c85e101732adc2818ac081431914251806103b6040c914807b204e02e4031857d256e06a4253802f0c8a2bec149810b01664a3c93f90d704ee02845e1855b17c1040e03084a300be00bc04740b980f6335c0bd408f98de2b8a017c08f005e341c12f81e91376017c00c806100121b5c43a885f0f42328448d402f811e097c03089bb00be0064017850303d200242ef86d710be1e843838a751942297a017c6450b1603d4579808f094601ec030800919ae26ec02f86a707ea00bc33b866b0cd2129c072811d276602e428d408f8946023c322806100f619dc1a184a7117e037c184408f865a140c1b7405f86a2142c28884a30c8a4e9402f868f0d2216cc2d8930500f6191435389bb22fa1c54047405f8946191428893a50a1601ec353805f0b6616c498289bb05ea1c541a8808f82de2bd418d8f4280bf1914353869722fa023c288805f0b1601ec0b589bb026a00ac09e8202811f1444251805f0b16142c0f580610a2a01ec34b86a70d3e3d44322817d0b1616442c793a5020600dc047826923a2226c0a08a352851040e088871f02ca080a02fcd4d00be097a07acd8b0b6501ee25186450d4e057c30b807b0b66301c34b869f0d22014c2888f5080f7185c0af84a300c2191435381e9045a098433b8651046e26ec0ff851501ea05dc8af850b0a22058c08a801502fe01ec0c281031a5234842658c6282070b6400a8191025631f40818d54832300546b78103192d04ae21d87c7258e04ac40885810fea16c41e88c04830b0f5c6008c25181a2ddc60b8185183d01ee00a86f712a21c1c12d8191066a0bec1eb8c0f18422fcc613807b16f106466328b7f193231e462b8c7f18e6061621d832682ff005437586450d4e05fc8be8707162e0cd4584417f894601840bd8b6516962cec5998b2913622d0a0bdc6450d4e45f208ac57d0c8a2bec030810b1376128c130801305ea1f6c08a817f02f600243f4915082ff48248508189227105ee15081d302f642bc83f90bf217a415407981a90902213c27389fd0b762c6a0bdcbd702f6026413b8c0d023244fa0bdcb99174e051c5bb4115822a00245b28b4b16662bdc21d90bd24e609dc9424115a4ea4a1c860811509f20a8447f41778c8a08dc35393510e19057e30b8b51087a301a0a5c3d70ca631020a1c32117d1050600b890911c6283c4cc82bb13a1024e35b86bd1b19018625181410c2e0182041cb2b060e300a030c57f0c8a19dc77a84a70b1a16c43ea8b8301061b843538143012618e44798e2d06d20dac0a586a30afa0184a2a8e050a2a1b6c4bc413fa03e120480e4061894e04fc36781bd20de01841928317048d055e55492711459052e5b593a48127191477a84a70b1a24d42d88093110a44440a584028283163432286171b161f52041c58d0b96020c8a290e48107020c77a88ad094e04fc08ec39f261d020e2c68c530b1a0e742c685af023a158c28184bf010504762d7858d06324bec133410d8de21a3497a410b8f5e) (ReplayFast.packedGroup 6 0x2dc47b40e38e1626ec08880e303da009400182ad10be05fe00180150dae239c33c943e82fb0acc74d414f87420e02082c583020904b62a5838303320e9c283854b034212dc28184db0dc61a3c3728853025a14049dc412d8dc61b8497e8d091db900ce012881680630b8c088402b84ca00ac26d812c805700c40158033081e4c14195817d02fe053c00a82f9069246648f0816923fe3f340778e61007613f4846417d85ae00740158031002a05f41a48887045a37ba0bfc34905ae053c9d681e90066005417f81690d4e37bc78985ab062105f635382550b5a1f2a0bdd3c1015905de45d85db1b19058e1f983f900b221220afc709015905561ec807882a705540af8a7f1d22054c5408a7900f217f41ee945b104e200c983896b14f5057e01780ad0e122a1a0a9c15302ab2a143838a8682a72a1c384850f0159050630d8079084215dc073850914723a4452092a10bfa10241a9929e80f3050454c8079084228ca03cc155153626ec0268709152204ac0a08a9903da142454d814115321c24548850f02a62a5c0a08a9902aa2a6c03c8a95002226ec026815f14c20b2431e86e10d4a1c24548917d02562a2c15484ad0f35057e54d8153152e18f4370814115321a943848a9122fa286c4dd804d043a143c53b850915160b2c08e4155805e25dc54840bb8c3602ea0a9c153084228cc54d81531d222a541a98c1114c201dc79f8a7682a72a640a0c70715350426354896281f7042407d40938d62024a09dc8a1027504d60158aee817f1c4428f403f807e158204dc63d0c6501ae305864500d62bcc05f83e90135020e041802f002a31443848c5681070b24322802f06660b7c30b8135099205049918e970d221b142d9801103d20c1c0178b5305e61c240414141866a04fe01789b4826b185c19a8645005e0054199813512f62a646738f3f0276400409ed33d075d04d630b8645005e0ccc9918bfd0d22314c09a896701760fac6f34135805e144c671870919d104ae4198d0d0e1233fc28a8a92823b0c1c00841159912015a088c103123e30ba085c1a10049040e21080e481eb135c1f9406b8d86183c36f8c09063e01aa072cfbb185e186c0728fbb185e040c49a87d50a4e18f407a945501b24c4c8408353048e03e402a84690475040e7dd8c2f01ca24a45fd863d01ea30ac61485fd28aa4c4c49e83530c661a4c3628203183a03e42049001256a48443be40e581ca30ac07acfbb1d2230ba072cfbb185e30c40728c1117c903961eb86530b123eec6178b7100864c4c05640e3802a0092025c1ed0b0a0b2c12893c113ce0dc43d2879f00961e3c41c871710fa09f431186271dca03b40c3845f0556120c0d693a681bf0b2c0f693c10f4a1e7c41c871728721bfc89240d58e0e323a057c3831e0502b605680af198d02b60568a7c817f2ff40359116815f1c1c66440ad8a1a0d5405686d9264502b665a851300ae26ec5f78c9f06aa515449686df188a330c3498691015a1fec4f08d3f260e33044608ca6815b332465a8057095a327c4038fad1daa160c2c48cbb1982331490892fb1d55029e1a08b76812f316c5a1407b9e8a109479a406185d20b9c00a82c914e5017e22e8004809b297c02684a3015901360308a4f14be293403d8a5700be29640268a5114962784727873a80f700bc05640798cc60f7a030c0a714aa246c2878a5c80bf246c7488a5c809b02b448d850914b900f67838024805f185c017853b0c8a128c026803d0511015621e87b90b7100f63228e3b0079013625c93a4807b128c03088a2805f185c017850f005e191402a82c501be00f4023d455009900f601780af0c8a015407a807b00be1424251806117961a9c023807901be00f404b8011084e0d7c55e85c11fc5011e982850902a639440234079807a025c2518061015e2f2c1e8802f00be01ec06f80bf084e102456e8ac9154a01e421d84e71f4d02fe01780af01be128c01e809707a2017c030812b152a2a2c54b85890b7a2584310403d812e0ffc322805501ea128c03080af17960f44017850900be006403d857d0d4e15dc66b80df0206143c1fa83b301c6011c01e80d5025602fc95b40d588122b745648aa500f210ec05fc4e7238d00f601e8010808f4c14284815527ce1b1c06a403d80d20d7c55e8abf11564adc9149027238e101c0d4803d01de03f43a88047017e083c76f40e3a60a335c5e5916f22a21b6c7a880e3061e0552071c90306bd036e154823508124cb204bc4a300c202bc5e58097005e1424322805501ea01ec66b80df25424ac402f9227020645a4810835f0a1e0fd4077857d256a06a4240808d00324a7c4dd82c503d20f4435386db1ea20b1c06d925d228608d4745828d0b1210ec7be8aae81b70be4187830b061a036c954926701fa0a9c3a640df8946191406f40978c8a00bc251809701bf143c04d4097805e142432292a100f637e4353870d005e07bc322805501ea128c2be86f7118a129c25086a7005e01ec28492a11bf2040c28793a501be02bc982810b0db61a8c16389bb07ea0ecc00b82c500c22f2c368805f0b3a15dc0aa925d25ae450c1b3837d05521e1c0de888f23ae285c072822b052e038c7b88fc3027e3e947f0820d012e071a071d2d71bf207a401e875f01c6047414684371445042e03d8df90c8a015407a84a3005e142402f80190d4e)))) (q (q (ReplayFast.packedGroup 6 0x18ec09883f309ea393201cc02f15b226ec026800d145a128c554808915c62a9c2b28ab6801b00bc2518aa915b2021c01c800d097215f45a44039801a02245718ad90b0a151c1c284a3155226ec566808f033602542318465024e1fc4096931d1582271495e400d8a8e003404a8e18801b022c25189bb1cde0fec56c8aa9156e0f8408981810aee022400687c51f0e013c09990831ede00e40e5400d95520224566808f001a459a045c5470c6101f60178ad880c312bc4a280a10f59012e4dd804b00c2044c05b864f017218ec03e86a90116054a05cc0ab22d501f64dd804d0596012c1c180b72596193c2a2806102260224571802f15b216140f48a2d0c7613549688ae907a22b9c56687bd06e205cc9d7807c816f018402581e9011226ec02680b7103e20a438b87a90172054c9e083332432511c1c68a2d0c762a0c2b28c6881730184025838313761b9405c874b0c7502e603081130196012a030c1e91376013425180b710521ea403040b7805e2b640448ae303d202e44c6404b81122b8c0178ad903d226ec0268a45017a054c14582cb0096018417b87a50f1e20e4251887d26ae117c554404b817a054c522802f15b215dc0448ae31376013446180b7009628b205ec9bb009a2914017808915c62b640f488c306f23c1c53982c9017a02dc31d8b6d1552021c4e140bd937601340178f0714e60b240448a4515b22b8c17b84a30173021c554404b807a012c21c40b7807a15dc1c2812502a60b3c025c04b014317e4073408b8dca26ec4a8917d0a8618ea044d343094600bc56c8aa913760224566853b03c204e403c8ae70d6e160c026801b14e60b242fe83db16ae12ac2be85328113006c573802f1376013453986bb0592078409c8aa915b201e439e84af096202e2043c3db153102166068b0701322dda01ec087010a022404580bd004a00f400a870712ba279c4dd8926810f0284042808703d2021438391b5017a02dc49340bd810a1c1c05089f8816f021438381ed11962d3c48640a1805e021438380a0810f0094043808481431c2c4f4408d80360f5a043c70713f1021605080850a1e145445285150a1226ec0438883070a220405b8d38810f021c3b387ff009a046426684ad1155021e044808726f20132042c0a10312064c0428a0d01424d7c42188410f8602344838383018604f44ac89a90dca0422046c15501b1021606c808511c204344838089010e022c16f80b7011a0de44ac888b0f7e1f043c787f50ed221f49bc89f51352061c13f80bc811b043448381610dc2021447080a10112023404386f915d6150c4e7876513510586043808b0d561bb435486f10d4e248c4d489f5027a1e4443e410d810a02841c18d1b0c8626a409e87c1018625641318161021a2baa0b0c8e10112023404389cf269a20543b5937902c2248a061c3830112022c445836306ca248c1c682cd018624e209ec08511c20284044808d010e1da44099379269a248c4e786ab15d5021609e80a10322283417286891376248c0038547070a0214a2b83330b96065c4ac8185022606620cbc64304c607ca0c8c9bb124604f400380a10a8e0e140c889f526be210c3e1888b12b21b941cf836d070d064601780a0827b241c09e8a0d014226ec4918155031300bc4fa4155810e022c43d413d920e02841c280870116095c4fa89bb0036248c49c887d0f1a1e8c9e18fe681b326ec49140a182aa03640c889bb011202840c4813d114a141445580790962154c9e3880f10124cd474888bc827b01340468089269a20543e18a01270e1a9408c888b112a220c160813c831302844574185a72e222a050c0a10e12274a050c513016e0d5428686a5011202340438185102a1dac3e181891116065c0d1899f14024de4050889311a5068e2a984b106aa14342898185101e202430988bd266a1c244bf4189830a203c40487ff1232244c48b84b10aa6225ca2c81891239065e0c2880f10121ffc4a3894b128212bc2a9889728b2254c0c4cbfd11790616044808d269a4afc4cf415581b2022404689e3138e06144db84b102aa26ec08180b70a5a3fb440a80ad0f86222a0aac185136e12c4044808d137614b408188150f86222c05689e9043a24c40aa89b7030b143445a41558d761bcc044808d09621564297880f116a1ffc404851309d225b402b8409260e278445e83d10fda276206cc089010e062435280d91376055408188b50a1a144c4db896d00ae02dc7f68c8b0a7e23644c59379101a34fa0aac0d913761a940aa819319161c24472415586f202dc7f692d10a7e068c0aa870913590556044808702324de43b387ff09a24e8c050c0a10a1a04f60aa889e814302844c340d9830a1a9431e8c8b0842186ca2a8929032e0d4c309813d117a026c49a80d9035a06aa06cc0d9195906b645e8089010e06bc0d69064835f02240439074835b021c2df85c121a618bc3b041ab811a021c771909e832f113c9c585410d2612fc7c186de827b04f40594185830a26ec044808d010e022c0cb810313d202b44ef88d911161efc3e088390ed218a49af9379117a276402b850500d5065e0cb870912b9068e3848926832f02240438709124e239444587c111961da428993791359064e4dd80b683231c24509418994261c244f1418787a20234043808b10fa27d47de83eb132d061635289bb070a) (q (ReplayFast.packedGroup 6 0x43bc7338e790ce604f473d400b8d0e1a94354868b1e0a3aa4078800b094602fc28b851f01d2137c0b58e6b29023932005cea903523c1407886870d4a1aa4345800b017e145c28f80e91dba137c0b58e6b01ee39347158579034d002e2bb800b007a12242408f39009e3cb201ecea90aee002c25380110dde1a9c352868b007a3ce43398f350a663a3415e8f2d0a4a1e54726816b001a1804563403d83523c1407886ed0ca20a7c33b803d04723b1a005cea903523c14078801100c601cc7948673090a3ce4005829f26da030c40d80651cd604bc273816b21de3932032cea903521bbc35386f10d4a1aa435581650a36137c2af87031e3a057418980a907363932025c011271e00d435386870d4a1aa4345804b1cea03a405f80651e81012e75881a51e1e01e47aa86731eb20a7c078801101223cc4020842501ce3d04241804b1e990246787829f0d4e1aa41f9846908ea3d340488e3280f33c3c00886a70d52109c2148f411e6227ec1de83f31c6621ac22e82531d9d019621284a307e63cc201ace03027600d46ea86a50d52145c0328dfb09ce01e49c740658d521a9428b84a30d4e0fcc6fb84f5094200441ff841f1c124e3c07984ff0666177c00480650dad00d609d8e030d4e1a1c35286a90dda138c1ff848d002200d4251850b07e604046fb8df109ea03cc09f86771c0e04cc23389f1001104fe27186a90d5608e446880051cde4aba079c003007201962e38430806b137c6ea86a50d52147c9c781b300ca37b40b58ddd1ba203cc877875526da4d8c39180350ce6382c09ec489001500d66f686ed0cee00d42dd86630cd617a46f2829b26ce452415f8de11bd209cc9b040358dda19dc6f68f4f07fa00d46ff834911ae12046f2829b017904ee70186a50d524e3c09d851b09be13cc28f80799bf612140348ded0d4e1aa4251801107e637740958df70352381c1da86731c16002c9c98413046601e209dc165271d04d600a8df080fb01f47128e1b04ea3882099c5e91b12235a097c6a50d52147c28d857d09c503a635286a902ca13cc28d407b81e203a4712407380e601ec095c12b025e37ea095c423084e37da08ecc870c75040635586a70d4a0396080800c8123120c19140799bca37ec2e28e0a80db0ff420e84c502650046036811d00da3a4400881551a2500460368047137601b4008811d0b7604fc03683530c36304403c90010102080a008c06d02ae0044384809101ca047628a8078812304ac0ab80110e1201b449e813d09461b1403c838506f22e5428981ed01210046036812b18060b6c008801518ae01e4164851316a61434674811d16550046601806d0256160c49e93130d8a329409a807900221e7c289813b19d1055e210806c82ab1c24680413f8dea04f6988806c826b0b6c1ba40f9976a21a4973406d81f204ac036802501f201b409a870717360e0c6548078826b00e442f80031376005409582ad2751020e2c6945d241a18fc35381f70cee11c44a883c880db01b44808a9880db020c5cc8135044201b209ac08303422e62041cca313763004041813d01f204d4095413d827e01b209acd19119e037c00d8d1481fb240400640f9805e233a063cb53001901ae07e80c6806300c436b405590d6058a023c615005e191433b804701f2073402a90010a1a0d5c301806b024a1a4c34a8211026a0eba023c0470c2a191457d86771822235c1a98246808f191430a83e706a6091c023824882771af442c4133a7de14e2093c17b0221049677a88be821f1c94515410d8c8a00bc67d4109897623e201cc1a1021200e44dd850b005e1c1c0268a47024a2b6a01cc6d10e16000c00a870703422f3c07188170d4e27ac0848f07021a1b5c3588db30c12162c5798c091706099c10382511dfa49d47898345007104263858003002a1c1c08781091afd043e00a8003021e1c1c36b86b308de26ec610817f03d205e2092c1ed02fd043e01787070212360a086c707021a26ec5f9410d8e0e1c2c056802f199e000c00a87070dae05fc35881e902f2334a084c6b30dad00fe0178674807b00f401f400b807a002a073c03d0ac1036601e8744819700f40df40c7807a16d2061c03d0e8d02f601e9398817300f49a540b782de0032057c59717ed028601786170276147204ac5110019020e00a8c01010601b2047c709011100c6385885f0f4200c2045cb4f0019022667e8087959e021c6d2808b01123662045cacf010e36941ab89bb184e144c608850d0c26355c63f8d7b1b3e0f741648904811314346bd83571376309c2898c112646355c63f869105920e740f4830716a62d32043c9bb184e022c56780870111022e00a833518fd0226063885f0f4226ec61380891d8a4f0463f8f07197d02264dd8c2703d2097c6cc81ed169e2f12043c0090bfe07846cf407d80fa09e413d8eec80fb3afc13b8ec280c3179c114404f878a125c589403182223174018404b8c220ff201cc8ef0a3d00369a1802f13760224251800d0072012c0ab808f15522b8c56c81270b0a021c231404b894600e4566800d145a012c02786490a861aa4084895102a605cc6d1843321d5013e03e8039159a2adc257800d137618ec2518aa9145a15dc0448ae3009a16141f0837f021e018440285f902a61ea407380af241e29ca01cc00d094626ec371853b005e00e409381fb070e) (ReplayFast.packedGroup 6 0x26ec024833500e600bc7dd407380920cd400980558e0e01ca024c0150026035400a8054804b019c1d3401382161c1c02480250072217c00180151376004c07182ad0119004e4dd802506863c1c024803910c620c442f87bb0f422174001801516f22e345ef8a4715964f040f08b5303d22f6c57c80050d62160c8cd801300222ec410585070b9a10245dd40498e0e01240718e30809300941a180030072217c410942b03d2128ca2380048027012400a82f9002609649b48ee501fe0e3406c8dad0b0e48448db84b5006901f6298803480f3236c01a4073937630da035c0d312ea436408c8b1d03c9019e03483850dca1b8437186e9006a01ac425806719b60eb41d889710e42115c0cc81671089019e03586e7070a199403586e7070a0a3c9e882731bd6377c6f180670536073c12583ad1b8e056c05c824f02e101ae1c288ed288e4ee437486e30dc209cc1c28e19045602a412580a501560a0c6f587432702056c6e3809f1c02098405c84811bf901a611081a10a8e001c034933f00e501a603c8007288e2efc5a9806b070a03e403481fb04c2391401a81bb108901e6a23838516a6151c1a981a1177e00cc1f980c109ea37cc039407593924492025c0c700f2021c6668dc316b62cb46b3811900fa00d40b984af009601d438084048097205c03c82df01ca020c1c1804b0a16360203ec8170a761b8c039804b00fa3602025cbd316b601e45968d670232205c0438ccd05960b7c6e1804b002a03946468af527464cf418387fb09461c5c6a084f507e602cc962809904ea42c2025cb5b00f22cb46b38119010e012c666408786f2020e5818ad880fb142c006407b96a6147203cc9bb186901d608c8f648017002c1e5407380160e1a035c00b05c901a600580dc80af002c92e404580160f52018c00b12a1002602b89bb006600bc01882f5008a0024368870b10f2045449040458066163418280330c2e00cc022800b0a4e1f54322846908e225448404045806616343688031005e191412f804506f6221445684ff0bea199c0868372808b06340194031806600bc02b89bb04be07a4034804506b62db40048d07006101a601980650e1600bc3838ad680cb0d44322802f0c2e40041d780eb1605015e01989bb00ab00bc7dd83350e4900ee00589ef03b900ce01292890066128c5a9803b002200cc00281e9004a1c1c288805480671b440194055991e2d746b48d43066a051a01dc9bb004a3e2a01ac03506ee00ea01ac035018e00ea01ec3db002100ee01d80350079012ea1a919a8077304401d403d807600f41c18ca9001901067fb8010807b2f0c4dd8c25007600547838089197a2e840178d970036037c6d0403b8076010401e804b006a365c01e8b4b1aaa31f4164805500ae2f0c0f680638432017e1ee801080af00f404540559696355408c80110bfa0f7409c81e11b420bdc0458bc2809f0f840fc837e809700d4025803d0129012e01e8ba0807700d401e803a808b1634110861709ee020a020c9bb007a00d4612403d937600f428a804d007a142428a8abb007a14540208a2314d20b240238307158e07b40a04041807a143c28a8aae807b023c01e85130a1a00444dd8103168e31ec02b8d75059204647488d91008e363c1ee8105010d00f60448709158900ee0178ba0806b1c1c044400ba71e002c0b6803b271e002c37786f10d4a1aa43558237176a030431d8035047a08c462386ed0de20a5437786a70d4a0c747208e471c9a00042d0827b17a500ee01d938f00161c1c0b6800b0dde1bc435486ab0182264201dd38f001605b400586ef0de22ed411b80c100be00d472380011c8208c4721829b008900d600586a90d56059c098400ba71e00d400586a90d4a00ec6fd8011007a15f428b84f11baa04ac70386731c16121c6f6829f0a3e137c0b58ddd00d6374201ec03500161a9c354832b007a37540dc84f127ba05640b28134807b1a9c35483f308ea00f401a86a70d520fcc01d8dfb1bda1a946e680ed0ce6382c251829f090e145c26f91a31bb100f601a86a90d4e1bb437783f3179200ec6fd80691bda002c33b846908ea12946ff8dcd129a11fc0768df50362032a01ac0350077002c35286a909da15f428b40358022002c35386a50d5200d401d8b750afa2c8201dc0110d4e1aa41f9807300163c142be90030ce63aa407b8f391c560a7c01d8ef8806b004401a8073007a01042128f090ce63d2414f89c0807b004403986a900161a947828f290afa03c433985171e72137c278829f090e39ac8d18e8c806b128c005848f0de200d439083ac806b11a4377868b0a6d002e35486a700164e3c34586870d4a0fcc25180bf077a21ac23a846925be13fc739801f0de20154346947516e609bc03e8035137a145c26f80e900f61174025803d035201d41ca87271c2600049a990ee807b0e5470b400ba71e012c01a800b007a1aa435386a50022128c5ba870706a2090456d403d802200d49c7804b001610a434386a50d521a2c05f85170a3e03a426f816b007a018c7518eb51cba38f40788673036643bc75c936d053e122405e403da71e1a94354851f02d6004401a804b001610a402086ef0de21bb407781a9007a391c18e86731cae0a7c24480e6807b012c0d486a50d52145c26f938f0d161a1c05f80e9002200d4005842900c60d3c3938bb726a6))) (q (ReplayFast.packedGroup 6 0x5c00d810307220b3402785510cbe04bc01781e101aa012c07e803780be2412014c01d1376004c00f8017023a2d3c069811901120b2c017804b15ea017c0f6838d00ea001c0f080fd00da142c0244025811a0464043401f9376005c00e89010239004e253801d1376005c08e8b4f005e004c08984a301660fcc07b8c1a803b151c1c940178a22143c006400f804a00a400e805300ba00ac00780e10942056428e8351016d003e09b802b00520fc402583ed0042003c27e80e7002e3cec254912d006e008400e801f014607f439f837d1f0900de4dd83d1027a001402281e1187d00a6015813701ce0bbc2f58037004a003c27e89bb1e76033c8968029074a016492f8ecd07ee25bc16e84ff008a178c0038e9b167e015c085843b170a39b43bf80b080b3009402c4029806e3cec89680cf01ce0bbc2f58025001e13f4014804b00b3019407640299376167492f8ecd07ee25bc27f8029008a015e00389bb167e042c21d809d04d639b486a878124f90116095807c8077041406c403781ce00ac17785eb08d21524251805b00fa009408083eb009613fc0038585137611cc1f2800f002e17e41e8810b16da19dc39a803b006e080434a8aed03d2263440f88791d3639b404880710e3a12c406e403b821626ec1f5804b0946003c27e823f0a3a0484736817d10f100ae283800c804b003c07380170bf20544112802500560f944ab803b110e10f4905403b81ce003c2fc8151004a00ac00b83e512ae089436582ef22b617c4181866b044e05349c1402b844a1b2c00b85f900560bbc2b885f10fb2497c248866b273a0112015c225002e17e42ba83f7181200ac20b4025844a126a007c00f00b204a42a58385033d003e00b80e70076089410f800f0d92047c1f280251cee2d4c02b80cd00d22d6202bc54b1f11003e073803b043e089400b89bb0bf2015c0968e77001e00dc0918194801f003c062405781ce00ec10f82251376005c2fc82ef023e003c1e185ec801f19c4007805700ce39dc24a411f85ea0fdc01b84a308ea047c28e403b81ce17e401d86930d3a12dc34c403b85ea152c2fc813f091a0ef417792f1079a04b42838475087a0d7401d8242827f039c2fc85f1092219ac338939d15f904f642d84ff000e161443c8e9b1cda2cfc04c81ed18d904ee1a8800c81cf04ec07380ab07d61f8406784910cda00b4032800c827730442fc8513087a04e61a9820281cf143c01780ab81fa00240254085970a02a42a980aa809f042c027807300aa00bc25184a1094e02340258fc7010a1dd401e8a0b0ff21dac0c7818b0226039c1f98c1a81cf039c281807901aa05cc2ac80c7067a4312027c02f0096042c25180851f8e0234039805501ce12843ba84a7007a282c3f987f110461ffc38b8837026e26741f990c321920cf40a786fd018e030ca1c93af258a060c8588eaf009d04de288800c8023108c00840358a6a00d209ac44f006904ce2288034825f158c01a412b8a7a00d208dc599023500fe023803e8143011c05040ed805e03b2034c069122104261f4810880c30ad403041278842042a076c0470a39038e2ce824080832d4c0064039809610e40718039009607b42c48127006a03b4411804081db07b412882cb0f1a1ef441e887d04fa17bc8928ffb140603b40ba838f0cb1049e0f682cb097214f4574883d1712280a048c2cb05920242079c409002103067e381ed144901b6a4484a303da1af426f85830b761674165801101ee0fcc7fb85fd08123df440f8a0904ba0cbc38b80f3002a0b44060801300da02949d781832439045601783f2821b1c2406c410b969e0032078c709021500a62a8802901e101ae30880fc8007000c035410b8006357a025c0030095041600185dc810b000c04240b7800602da081c00302850036001800c8203000c0bb40978006025a053c003014d03fe001814a81a7000c06940fd800604e207cc003066103de00184f481e7000c16c40f180060762077c0030b9103ae001929881d3000c82e40e780062492071c00311bd037e0018d5081bb000c65b40d9800635f206ac003183d032e0018b548193000c57b40c780062fc2061c00317d103060018c70817f000c5d740bd80062f3205cc00317c102c60018cd88157000c6c640a9800636e2052c0031ae5027e0018caa812b000c5c5409180063122047c003196102360018c408117000c5be408980062c7a043c00316d1020e0018bb880e7000c5bb405580062c1a024c003168500e60018b148027000c59d40078006022c0018207012a000c0198cd517ba26ec1eb8013009607b4003820700724f043d388030f4a20946b781e5009e128c6a440398006004c02589bb006633545ee83d703da001c10380e50022128c6a483db0a2235bc0f2862a800f081c1c280330a8e066c10d9447000e128c05883432679004e0018013005e36d2019c00301f9004e00187091b9500262fe8010800b12e401a400380063c1c00440038012000c009804908d5000e00480030a22140c06490f70946000c28880090072217c3d089bb000a07a4039400380060be40044003800600cc02a80498072217c3d089bb00921c2c783808304bd01563928033805e000e009937700660fbc0198055002601240018c8903e901560098055026d020e0f4812680e701240a993c10099015601780548093) (q (ReplayFast.packedGroup 6 0xc0e6819d001a259c988861b1822143437a86772812003c179870916c600245ae8b3d006e2d12007cc1b0be60044387910280170004a2b80471376000c21683f31682191c49e861b1822077c030867680130b2c1648c4a800f002400380010a2a0d54002861b010213848004009800e2d4c004800a801b0034000400b800226ec02384a31e2d002600089bb00061674323800b00be001c1aa85150c26044400281270c3605a40ce867726220ebc24f83792146075c384806f18362c22003c00700060022005c0011376002c088800d8a2a004a005c0031376268a004c01b0a31001e4b58000800700040018513087a00160008c1100023a4430d81388007000430d8001000626ec289945506a64d3c3498691024e13841d7941d1fda16c426e933d0bae2ef2001c3770003007400189bb000200ac085800906b6152400286cb0c2205e41128151013a02bc15740058012000c30886470cee19ac0008b6d022e12941ad804b03c2001c2c286690ca200ac080801f1376042c01f887903da010404882e305ce0ccc0728113075e11240118f2f02de01e403f8107000a0cfc25883d1001e2d5a004c00303c201044dd80090096007c0038b3f007a0034384808d0016021a006c1110196002e0f68a0b11aa2632004c001000600ac19680650a39000e00580030012007432287e10c2e496c800400b803a0004015807b00120074025810b137602ac02a400980020074015803b001a2d4c000810b000600ac05080ab1376012c5b6801d01fa024c003858901e6002400a80491cda07b401c80ef0b49002607e80f3001a0d44000802b25420074004856d225a4a74042807880130004001802b014202ac4dd804b16da0074003804d00a5000e31e8001002e002c000802b0012107407e8003010a014401080150686006494e4021937621e4000800b16da000c00284b101fa03cc01580850142012c2c1809301223a62002c001005600ea001c5490056001409a805b026a000a00ec0170001002e000802b0016006c28e400b80020074288800a803b00b4032400b8002042c05589bb00961b8457e80548013000401584bb0b32002408d800b02120f3c07a863d021600c45d2400b800200ac20f863d00390026000802b002e147408583bf000212ec0138351002e00ac226813300a2021491980210dc203f44dd80b500120054367800b06a218f4a0e8030803303e4079810c80130004015929d217e03cc04b4003800a0112000c13b1376042c00c81e9008200a404e823f0e2a0034019800900060ec457a836910d6142c251821501ee000489d914104ee029a004c033003226ec020810b005208fc38a804b009e07a4004801500ba015c3d28059104a078407e80ab27c9002608784e10052012c00c810b03d2013c02080330012078400385850c22024433b80250ca202a405e80430159002607e80090cea018c74d4025806600644dd810b0052012c020804f03d218742c2802f0cee194401f82e70e120092017c019137600a40258041009e07a42fc942b0cea3d7c02f8ed2805319140068029103200c2014c7e10ca200643228617005e26ec0858041009e07a40348007006a03f40928de70b120514048803f05ce034c01280290086040a01fc0070f4a20e431180671cd900d600c800d0fc2124430b802f0c8a01040278035002a0cb4112842f02923a9402b8081111203ec8a84035821600340348af3187e0f443f0866b003200fc01789bb0082013c0f4811701220194a0e8227075e06ec01a8f5f12760b9a034c6450c2e2bec1e487e080b339b40038d7900ce44e2027c9bb001a21e45a98af5071a15f402740199376042c12f800d009601ac00c899d017e037c0f680690006240457a808f071a0b2c161879f0e2e4494036805880d319d400cc069001a097c025805f00d62d4c4808af5071a01c42be80031376042c251804f022a1dd4315908f00320222038c00d16061bdc57a89010096017c5a989bb021603ac038800309a215f440087f51376042c25180c108c210d401a4071871a042c2be804f094e12840f6814f0172020c04580950192156432f406b801a01ac285867480d700342858069801a097c025805f16a626ec7af89bb10f2013474d8ed30d01019e074825102bd01769e0802905d1016607e81e1000d015e16f80f1004b009405240559cda2cfc0268e9b007a30ca029c87901220eaa026c87903da007a024c007018601cc04680c701fe010a015c505005500a60448119011d007e0858e6c803b038406880d705a9006e009800c8033025404c809e802714242878e9106a626ec001802f288e304430d81310032128c101915107e606dc8a580112299000e4dd800306a614541d8837902a6013400e89bb002e000c28a8c1114920d4ca2b8a1713223a4411a850906b2004c03b8e8b003600bc04d84a3022a289c06d8a1f00be4a4a00dc5150175004e0018c11003a26ec1a99457002e145450b89911d2208d408c8a6500ee3a2c05d801d0006145400b89bb06a6515c50b8e91046a264408c8c1114ca01dc745850901b60d64017809b094604544cd80e32525000e0098017003a26ec08e8b4f06a2009400f8029018e006c0038003005e012c57a84e10b0a0e34027855100923fec10b88390cfa21cc38240499376194407f806b0ced006e00e89bb00aa) (ReplayFast.packedGroup 0 0x20d4c000931106f20014000800b28ae184c0239447000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38866 : (runProg 6 (evenMask 217) (s38866,get4 s38866 0) p38866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h77 h80 h84 h96 h100 h104 h108 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38866 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,(R Z6837 u88 88),(R u1 Z4 1)⟩,⟨(R u84 Z904 84),Z4702,(R Z7404 u80 80),(R u84 Z904 84)⟩,⟨Z1767,(R Z5361 u100 100),Z1767,Z1767⟩,⟨Z2680,Z6008,Z2680,Z2680⟩⟩,⟨⟨(R u84 Z184 84),(R Z3974 u12 12),(R Z6937 u80 80),(R u84 Z184 84)⟩,⟨Z1107,(R Z4821 u12 12),(R Z7689 u88 88),Z1107⟩,⟨(R u7 Z1992 7),Z5488,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),(R Z6240 u77 77),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4239,(R Z7065 u77 77),(R u1 Z398 1)⟩,⟨Z1349,Z4945,Z1349,Z1349⟩,⟨Z2241,(R Z5688 u100 100),Z2241,Z2241⟩,⟨(R u64 Z3221 64),(R Z6496 u88 88),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z652,(R (R Z4512 u100 100) u127 127),(R Z7188 u80 80),Z652⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5223 u100 100),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2507,Z5805,Z2507,Z2507⟩,⟨Z3506,Z6735,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3776,Z6867,(R u65 Z23 65)⟩,⟨(R u84 Z948 84),(R Z4742 u12 12),(R Z7466 u80 80),(R u84 Z948 84)⟩,⟨Z1817,(R Z5389 u127 127),Z1817,Z1817⟩,⟨(R (R Z2740 u54 54) u61 61),Z6054,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z271,(R Z4008 u12 12),Z6972,Z271⟩,⟨(R u7 Z1141 7),(R Z4851 u12 12),Z7753,(R u7 Z1141 7)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5527 u100 100),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2963 121),(R Z6304 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z470,Z4306,Z7092,Z470⟩,⟨Z1385,(R Z4978 u127 127),Z1385,Z1385⟩,⟨Z2295,Z5715,Z2295,Z2295⟩,⟨Z3328,Z6576,Z3328,Z3328⟩⟩,⟨⟨Z705,Z4556,Z7217,Z705⟩,⟨(R u96 Z1584 96),Z5262,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2576,Z5833,Z2576,Z2576⟩,⟨Z3564,Z6754,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3808,Z6895,(R u1 Z39 1)⟩,⟨(R (R u84 Z1018 84) u88 88),(R Z4779 u12 12),Z7549,(R (R u84 Z1018 84) u88 88)⟩,⟨Z1893,(R Z5417 u127 127),Z1893,Z1893⟩,⟨(R u126 Z2806 126),Z6114,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4036 u12 12),Z6999,(R u7 Z314 7)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z4874 u12 12),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u121 Z2123 121),Z5566,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3034 57),Z6356,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4375 u100 100),(R Z7120 u88 88),(R Z518 u12 12)⟩,⟨(R u84 Z1422 84),Z5022,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2384 126),Z5741,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3385,Z6642,Z3385,Z3385⟩⟩,⟨⟨Z773,(R Z4618 u127 127),Z7272,Z773⟩,⟨(R u65 Z1694 65),Z5288,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z5859 u127 127),Z2623,Z2623⟩,⟨Z3595,(R Z6785 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z6916,Z88⟩,⟨Z1054,(R (R Z4801 u12 12) u100 100),Z7610,Z1054⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5460,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2851,Z6180,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z331 71),Z4115,(R Z7042 u88 88),(R u71 Z331 71)⟩,⟨Z1302,(R (R Z4897 u12 12) u127 127),Z1302,Z1302⟩,⟨Z2202,(R (R Z5662 u100 100) u127 127),Z2202,Z2202⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6422,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z580,(R Z4470 u100 100),Z7150,Z580⟩,⟨(R (R Z1470 u30 30) u61 61),Z5049,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2427,(R Z5773 u127 127),Z2427,Z2427⟩,⟨Z3447,(R Z6715 u77 77),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z849 65),Z4666,(R Z7310 u77 77),(R u65 Z849 65)⟩,⟨Z1729,(R Z5312 u127 127),Z1729,Z1729⟩,⟨Z2652,Z5974,Z2652,Z2652⟩,⟨Z3656,Z6811,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3719,Z6845,(R u1 Z11 1)⟩,⟨Z915,(R Z4707 u127 127),(R Z7424 u80 80),Z915⟩,⟨Z1773,Z5367,Z1773,Z1773⟩,⟨(R u120 Z2693 120),Z6024,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3984 u12 12),(R Z6943 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R (R Z4838 u12 12) u100 100),(R Z7709 u88 88),Z1119⟩,⟨(R u7 Z1997 7),(R Z5493 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),(R Z6256 u77 77),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4248,(R Z7070 u80 80),(R u65 Z421 65)⟩,⟨Z1364,(R Z4951 u127 127),Z1364,Z1364⟩,⟨(R u108 Z2274 108),(R Z5694 u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6506 u88 88),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z663,Z4520,(R Z7193 u80 80),Z663⟩,⟨(R u126 Z1545 126),Z5231,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2518 57),(R Z5810 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,Z6739,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,Z6881,(R u65 Z27 65)⟩,⟨Z969,(R Z4746 u12 12),(R Z7477 u80 80),Z969⟩,⟨Z1834,Z5397,Z1834,Z1834⟩,⟨(R Z2745 u61 61),Z6068,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z290,(R Z4014 u12 12),Z6979,Z290⟩,⟨(R u7 Z1148 7),(R Z4857 u12 12),Z7780,(R u7 Z1148 7)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z5537,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6318 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z484,(R Z4312 u127 127),Z7097,Z484⟩,⟨Z1389,(R Z5000 u100 100),Z1389,Z1389⟩,⟨(R (R Z2318 u46 46) u61 61),Z5723,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3352,Z6602,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z714 7),Z4583,Z7230,(R u7 Z714 7)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R Z5267 u127 127),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5839,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3570,Z6761,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3822,(R Z6901 u77 77),(R u1 Z43 1)⟩,⟨(R (R u84 Z1022 84) u88 88),(R Z4784 u12 12),(R Z7578 u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z1899,Z5429,Z1899,Z1899⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6128 u88 88),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4046 u12 12) u127 127),Z7013,(R u71 Z318 71)⟩,⟨(R u57 Z1239 57),(R Z4878 u12 12),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,(R Z5571 u127 127),Z2136,Z2136⟩,⟨(R u121 Z3058 121),Z6372,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z525,Z4384,(R Z7127 u88 88),Z525⟩,⟨(R u84 Z1428 84),Z5031,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2391 126),Z5748,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3413,Z6650,Z3413,Z3413⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z4624,Z7290,(R (R Z783 u12 12) u32 32)⟩,⟨(R u65 Z1701 65),Z5293,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2634,(R Z5868 u127 127),Z2634,Z2634⟩,⟨Z3610,Z6794,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R Z6922 u77 77),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1071,(R Z4805 u12 12),Z7621,Z1071⟩,⟨(R u104 Z1951 104),Z5465,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 Z2857 120),(R Z6192 u88 88),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4191,Z7047,(R u7 Z335 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z4925 u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2210 u44 44),(R (R Z5671 u100 100) u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3198 126),Z6444,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4484 u100 100),Z7156,(R u108 Z587 108)⟩,⟨Z1475,(R Z5056 u127 127),Z1475,Z1475⟩,⟨Z2438,(R Z5778 u127 127),Z2438,Z2438⟩,⟨Z3456,Z6719,Z3456,Z3456⟩⟩,⟨⟨Z864,(R Z4671 u127 127),(R Z7326 u77 77),Z864⟩,⟨Z1746,Z5325,Z1746,Z1746⟩,⟨Z2658,Z5982,Z2658,Z2658⟩,⟨Z3665,Z6817,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,Z6850,(R u1 Z15 1)⟩,⟨Z932,(R Z4720 u127 127),(R (R Z7437 u80 80) u88 88),Z932⟩,⟨Z1790,Z5375,Z1790,Z1790⟩,⟨(R u120 (R u84 Z2699 84) 120),Z6032,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3992 u12 12),Z6952,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1125 u88 88),(R (R Z4842 u12 12) u100 100),Z7738,(R Z1125 u88 88)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5499,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2955 121),(R Z6266 u77 77),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z436 u77 77),Z4260,(R Z7076 u80 80),(R Z436 u77 77)⟩,⟨Z1372,Z4959,Z1372,Z1372⟩,⟨(R u108 Z2281 108),(R Z5700 u100 100),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3319,(R Z6524 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z695,Z4532,(R Z7200 u80 80),Z695⟩,⟨Z1566,(R Z5248 u100 100),Z1566,Z1566⟩,⟨(R u121 Z2542 121),Z5818,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3533,Z6745,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,Z6887,(R u65 Z31 65)⟩,⟨(R u84 Z1004 84),(R Z4768 u12 12),Z7498,(R u84 Z1004 84)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5402 u127 127),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2764,Z6078,Z2764,Z2764⟩⟩,⟨⟨Z296,(R Z4020 u12 12),(R Z6984 u88 88),Z296⟩,⟨(R u71 Z1171 71),(R Z4862 u12 12),Z7821,(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),Z5549,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),(R Z6338 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z489,Z4343,Z7104,Z489⟩,⟨Z1393,Z5006,Z1393,Z1393⟩,⟨Z2342,(R Z5731 u127 127),Z2342,Z2342⟩,⟨Z3359,Z6618,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z722 7),Z4590,Z7254,(R u7 Z722 7)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R Z5276 u127 127),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128)⟩,⟨Z2607,Z5845,Z2607,Z2607⟩,⟨Z3581,(R Z6766 u77 77),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,Z6905,(R u65 Z64 65)⟩,⟨Z1032,(R Z4790 u12 12),Z7590,Z1032⟩,⟨Z1914,(R Z5447 u100 100),Z1914,Z1914⟩,⟨Z2825,Z6160,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),Z4082,Z7020,(R u71 Z322 71)⟩,⟨(R u121 Z1268 121),(R Z4884 u12 12),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5579,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3071,Z6392,Z3071,Z3071⟩⟩,⟨⟨Z540,Z4396,Z7135,Z540⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5037,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2401,Z5759,Z2401,Z2401⟩,⟨Z3425,Z6668,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z817 1),Z4644,(R (R (R Z7296 u77 77) u80 80) u88 88),(R u1 Z817 1)⟩,⟨Z1712,Z5298,Z1712,Z1712⟩,⟨Z2642,Z5958,Z2642,Z2642⟩,⟨Z3633,Z6799,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,(R Z6926 u77 77),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1075,(R Z4809 u12 12),Z7645,Z1075⟩,⟨(R u104 Z1961 104),Z5471,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6208,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4214,(R Z7054 u77 77),(R u7 Z340 7)⟩,⟨Z1326,Z4931,Z1326,Z1326⟩,⟨(R u108 Z2222 108),(R Z5675 u100 100),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 Z3206 126),Z6456,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z605,(R Z4491 u100 100),Z7162,Z605⟩,⟨(R Z1496 u77 77),Z5201,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R Z2451 u127 127),(R Z5785 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3471,Z6724,Z3471,Z3471⟩⟩,⟨⟨(R Z888 u20 20),Z4680,(R Z7354 u77 77),(R Z888 u20 20)⟩,⟨Z1758,Z5338,Z1758,Z1758⟩,⟨Z2662,Z5990,Z2662,Z2662⟩,⟨Z3671,Z6822,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,Z6860,(R u65 Z19 65)⟩,⟨(R Z942 u20 20),(R Z4736 u12 12),(R Z7450 u80 80),(R Z942 u20 20)⟩,⟨(R Z1813 u100 100),(R Z5381 u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u84 Z2707 84),(R Z6044 u80 80),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z267,(R (R Z4002 u12 12) u100 100),Z6961,Z267⟩,⟨(R u7 Z1132 7),(R (R Z4847 u12 12) u100 100),Z7747,(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),(R Z5505 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2959 121),(R Z6288 u77 77),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z459,Z4279,Z7083,Z459⟩,⟨Z1378,(R Z4967 u100 100),Z1378,Z1378⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R Z5707 u100 100) u127 127),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3323,Z6542,Z3323,Z3323⟩⟩,⟨⟨(R (R Z701 u77 77) u80 80),Z4548,Z7205,(R (R Z701 u77 77) u80 80)⟩,⟨Z1579,(R Z5256 u100 100),Z1579,Z1579⟩,⟨(R u121 Z2550 121),(R Z5827 u127 127),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3547,(R Z6749 u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3801,Z6891,Z35⟩,⟨(R u84 Z1011 84),(R Z4775 u12 12),(R Z7516 u88 88),(R u84 Z1011 84)⟩,⟨Z1876,Z5410,Z1876,Z1876⟩,⟨Z2770,Z6100,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z304 7),(R Z4028 u12 12),Z6993,(R u7 Z304 7)⟩,⟨(R Z1177 u88 88),(R (R Z4867 u12 12) u127 127),Z7842,(R Z1177 u88 88)⟩,⟨(R u121 Z2115 121),(R Z5558 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3030 57),(R Z6346 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z493,Z4363,Z7108,Z493⟩,⟨(R (R Z1416 u20 20) u32 32),Z5017,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R Z2347 u77 77),Z5736,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3376,Z6626,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z749 71),Z4596,Z7266,(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),Z5283,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2612,(R Z5852 u127 127),Z2612,Z2612⟩,⟨Z3589,(R Z6773 u77 77),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3841,Z6910,(R u65 Z68 65)⟩,⟨Z1046,(R Z4794 u12 12),Z7596,Z1046⟩,⟨Z1922,Z5454,Z1922,Z1922⟩,⟨Z2839,Z6168,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z327 71),Z4095,Z7026,(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),(R Z4892 u12 12),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2175 108),(R Z5586 u127 127),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3105 108),Z6410,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z545,Z4415,Z7139,Z545⟩,⟨Z1447,Z5042,Z1447,Z1447⟩,⟨Z2413,Z5768,Z2413,Z2413⟩,⟨Z3441,Z6706,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z840 65),Z4651,(R (R Z7301 u77 77) u80 80),(R u65 Z840 65)⟩,⟨Z1723,Z5305,Z1723,Z1723⟩,⟨Z2647,(R Z5966 u77 77),Z2647,Z2647⟩,⟨Z3647,(R Z6807 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3931,(R Z6932 u80 80),(R Z164 u20 20)⟩,⟨Z1082,(R Z4816 u12 12),Z7670,Z1082⟩,⟨(R u104 Z1966 104),(R Z5480 u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2939 57),Z6226,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4224,(R Z7059 u77 77),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1341,(R Z4936 u127 127),Z1341,Z1341⟩,⟨Z2232,(R Z5680 u100 100),Z2232,Z2232⟩,⟨(R (R u126 Z3210 126) u128 128),Z6472,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z620,(R Z4506 u100 100),(R Z7179 u77 77),Z620⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5207 u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u64 Z2464 64),Z5794,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3500,Z6731,Z3500,Z3500⟩⟩,⟨⟨Z897,(R Z4691 u127 127),(R Z7370 u77 77),Z897⟩,⟨(R Z1762 u100 100),(R Z5354 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2666,Z6000,Z2666,Z2666⟩,⟨Z3679,(R Z6829 u88 88),Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,Z6840,(R u1 Z5 1)⟩,⟨(R u84 Z905 84),Z4703,(R Z7413 u80 80),(R u84 Z905 84)⟩,⟨Z1768,(R (R Z5362 u100 100) u127 127),Z1768,Z1768⟩,⟨(R Z2687 u56 56),Z6018,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R Z189 u100 100),(R Z3975 u12 12),(R Z6938 u80 80),(R Z189 u100 100)⟩,⟨Z1108,(R Z4822 u12 12),(R Z7690 u88 88),Z1108⟩,⟨(R u7 Z1993 7),Z5489,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),(R Z6244 u77 77),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4240,(R Z7066 u77 77),(R u1 Z401 1)⟩,⟨Z1355,Z4946,Z1355,Z1355⟩,⟨(R u108 Z2269 108),(R Z5691 u100 100),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3231,(R Z6500 u88 88),Z3231,Z3231⟩⟩,⟨⟨Z653,Z4514,(R Z7189 u80 80),Z653⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5226,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u57 Z2509 57),(R Z5806 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3517,Z6736,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3778,Z6868,(R u65 Z24 65)⟩,⟨(R u84 Z950 84),(R Z4743 u12 12),(R Z7468 u80 80),(R u84 Z950 84)⟩,⟨Z1821,Z5390,Z1821,Z1821⟩,⟨(R (R Z2741 u54 54) u61 61),Z6056,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z285,(R Z4010 u12 12),Z6973,Z285⟩,⟨(R u7 Z1143 7),(R Z4853 u12 12),Z7757,(R u7 Z1143 7)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5530 u100 100),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z2964 121),(R (R Z6306 u80 80) u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z473,Z4307,Z7093,Z473⟩,⟨Z1386,(R Z4991 u100 100),Z1386,Z1386⟩,⟨Z2308,(R Z5716 u127 127),Z2308,Z2308⟩,⟨Z3333,Z6580,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z707 7),Z4558,Z7219,(R u7 Z707 7)⟩,⟨(R u96 Z1585 96),Z5263,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5834 u127 127),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3566,Z6756,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3809,Z6898,(R u1 Z40 1)⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z4780 u12 12),Z7550,(R (R u84 Z1019 84) u88 88)⟩,⟨Z1894,Z5420,Z1894,Z1894⟩,⟨(R u126 Z2807 126),Z6118,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4041 u12 12),Z7001,(R u7 Z315 7)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R Z4875 u12 12) u127 127),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R u121 Z2125 121),Z5567,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3046 121),(R Z6358 u88 88),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z519,(R Z4376 u100 100),(R Z7121 u88 88),Z519⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5027,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u126 Z2386 126),(R Z5742 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,Z6644,Z3386,Z3386⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z4620 u127 127),Z7275,(R (R Z779 u12 12) u32 32)⟩,⟨(R u65 Z1695 65),Z5290,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,(R Z5862 u127 127),Z2629,Z2629⟩,⟨Z3596,(R Z6786 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,(R Z6918 u77 77),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1058,(R Z4802 u12 12),Z7612,Z1058⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5462,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u120 Z2852 120),Z6184,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4116,Z7043,(R u71 Z332 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z4899 u12 12),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2204,(R Z5665 u100 100),Z2204,Z2204⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6424,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4472 u100 100),Z7151,(R u108 Z581 108)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5050 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2428,Z5774,Z2428,Z2428⟩,⟨Z3449,(R Z6716 u80 80),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z854 65),Z4667,(R Z7313 u77 77),(R u65 Z854 65)⟩,⟨Z1734,(R Z5315 u100 100),Z1734,Z1734⟩,⟨Z2655,Z5976,Z2655,Z2655⟩,⟨Z3658,Z6812,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,Z6846,(R u1 Z12 1)⟩,⟨Z917,(R Z4708 u127 127),(R Z7428 u80 80),Z917⟩,⟨Z1787,Z5368,Z1787,Z1787⟩,⟨Z2694,Z6026,Z2694,Z2694⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3986 u12 12),(R Z6944 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R (R Z4839 u12 12) u100 100),(R Z7710 u88 88),Z1121⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5494,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2952 121),(R Z6260 u77 77),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4249 u127 127),(R Z7073 u80 80),(R u65 Z422 65)⟩,⟨Z1368,Z4955,Z1368,Z1368⟩,⟨(R u108 Z2275 108),(R Z5696 u100 100),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6508 u88 88),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4527,(R Z7194 u80 80),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),Z5233,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),Z5812,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3527,Z6740,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,Z6884,(R u65 Z28 65)⟩,⟨(R u84 Z998 84),(R Z4747 u12 12),(R Z7486 u80 80),(R u84 Z998 84)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5398,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2757,Z6070,Z2757,Z2757⟩⟩,⟨⟨Z293,(R Z4015 u12 12),Z6980,Z293⟩,⟨(R u7 Z1149 7),(R (R Z4858 u12 12) u127 127),Z7800,(R u7 Z1149 7)⟩,⟨Z2083,Z5540,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6322 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z485,Z4316,Z7099,Z485⟩,⟨Z1390,(R (R Z5001 u100 100) u127 127),Z1390,Z1390⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5724 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3353,Z6604,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),Z4584,(R Z7240 u88 88),(R u7 Z716 7)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5270,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2589,Z5841,Z2589,Z2589⟩,⟨Z3572,Z6762,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R Z6902 u80 80),(R u1 Z44 1)⟩,⟨Z1023,(R (R Z4787 u12 12) u100 100),(R Z7581 u88 88),Z1023⟩,⟨Z1902,(R Z5430 u127 127),Z1902,Z1902⟩,⟨(R u126 Z2815 126),Z6130,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4047 u12 12) u127 127),Z7014,(R u71 Z319 71)⟩,⟨(R u57 Z1242 57),(R Z4879 u12 12),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5572,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z6376,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z529,Z4387,Z7129,Z529⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5034,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u126 Z2393 126),(R Z5749 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3415,Z6652,Z3415,Z3415⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z4628,(R (R Z7293 u77 77) u80 80),(R (R Z784 u12 12) u32 32)⟩,⟨(R u65 Z1703 65),Z5294,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,(R Z5871 u127 127),Z2635,Z2635⟩,⟨Z3611,(R Z6795 u88 88),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R Z6923 u77 77),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1072,(R Z4806 u12 12),Z7622,Z1072⟩,⟨(R u104 Z1952 104),Z5466,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u120 Z2858 120),Z6202,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4200,Z7050,(R u7 Z336 7)⟩,⟨Z1320,Z4928,Z1320,Z1320⟩,⟨(R Z2212 u44 44),(R Z5672 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3199 126),Z6448,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4486 u100 100),Z7157,(R u108 Z588 108)⟩,⟨Z1478,(R Z5196 u100 100),Z1478,Z1478⟩,⟨(R Z2448 u127 127),Z5781,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3458,(R Z6720 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z873,(R Z4672 u127 127),(R Z7329 u77 77),Z873⟩,⟨Z1755,(R Z5326 u127 127),Z1755,Z1755⟩,⟨Z2659,Z5984,Z2659,Z2659⟩,⟨Z3666,(R Z6818 u88 88),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,Z6855,(R u1 Z16 1)⟩,⟨Z935,(R Z4731 u127 127),(R (R Z7442 u80 80) u88 88),Z935⟩,⟨Z1791,Z5376,Z1791,Z1791⟩,⟨(R u84 Z2701 84),Z6034,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3994 u12 12),Z6953,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u88 88),(R (R Z4843 u12 12) u100 100),Z7741,(R Z1126 u88 88)⟩,⟨(R u71 Z2016 71),Z5501,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),(R Z6268 u77 77),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,(R Z4267 u100 100),(R Z7079 u80 80),Z440⟩,⟨Z1373,Z4961,Z1373,Z1373⟩,⟨(R u108 Z2284 108),(R (R Z5701 u100 100) u127 127),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3320,(R Z6528 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z696,Z4536,Z7202,Z696⟩,⟨(R Z1574 u32 32),(R Z5249 u100 100),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2544 121),Z5821,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3534,Z6746,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3791,Z6888,(R u65 Z32 65)⟩,⟨(R u84 Z1005 84),(R (R Z4772 u12 12) u100 100),Z7506,(R u84 Z1005 84)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5403,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2766,Z6090,Z2766,Z2766⟩⟩,⟨⟨Z297,(R Z4022 u12 12),(R Z6985 u88 88),Z297⟩,⟨(R u71 Z1172 71),(R Z4863 u12 12),Z7822,(R u71 Z1172 71)⟩,⟨(R u57 Z2097 57),(R Z5550 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3021 57),(R Z6340 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z490,Z4344,Z7105,Z490⟩,⟨Z1394,Z5010,Z1394,Z1394⟩,⟨(R Z2344 u77 77),Z5732,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3372,Z6620,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z723 7),Z4592,Z7255,(R u7 Z723 7)⟩,⟨Z1659,Z5277,Z1659,Z1659⟩,⟨Z2608,(R Z5846 u127 127),Z2608,Z2608⟩,⟨Z3583,(R Z6767 u77 77),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R Z6906 u88 88),(R u65 Z65 65)⟩,⟨Z1034,(R Z4791 u12 12),Z7591,Z1034⟩,⟨Z1919,(R Z5448 u100 100),Z1919,Z1919⟩,⟨Z2836,Z6162,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z324 71),Z4087,Z7021,(R u71 Z324 71)⟩,⟨(R u121 Z1274 121),(R Z4885 u12 12),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2164 108),(R Z5580 u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u64 Z3078 64),Z6400,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z541,Z4399,Z7136,Z541⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5038,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2402,(R Z5760 u127 127),Z2402,Z2402⟩,⟨Z3427,Z6672,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z823 1),(R Z4647 u127 127),(R (R Z7298 u77 77) u80 80),(R u1 Z823 1)⟩,⟨Z1714,Z5301,Z1714,Z1714⟩,⟨Z2643,Z5960,Z2643,Z2643⟩,⟨Z3642,Z6803,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z3884,(R Z6929 u77 77),Z141⟩,⟨Z1076,(R Z4811 u12 12),Z7646,Z1076⟩,⟨(R u104 Z1962 104),(R Z5472 u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6212,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4218,(R Z7055 u77 77),(R u7 Z342 7)⟩,⟨Z1328,Z4932,Z1328,Z1328⟩,⟨(R u108 Z2224 108),(R Z5676 u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u126 Z3207 126),Z6460,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z609,(R Z4496 u100 100),Z7170,Z609⟩,⟨(R Z1497 u77 77),Z5202,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R Z2452 u127 127),(R Z5788 u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3472,Z6725,Z3472,Z3472⟩⟩,⟨⟨(R u84 Z891 84),Z4686,(R Z7355 u77 77),(R u84 Z891 84)⟩,⟨(R Z1759 u100 100),(R Z5339 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2663,Z5992,Z2663,Z2663⟩,⟨Z3674,Z6823,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3757,Z6861,(R u65 Z20 65)⟩,⟨Z943,(R (R Z4739 u12 12) u100 100),(R Z7451 u80 80),Z943⟩,⟨(R Z1814 u100 100),Z5382,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 (R u84 Z2710 84) 120),Z6046,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨Z268,(R (R Z4004 u12 12) u100 100),Z6963,Z268⟩,⟨(R u7 Z1135 7),(R (R (R Z4848 u12 12) u100 100) u127 127),Z7748,(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),(R Z5508 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2960 121),(R Z6292 u77 77),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4282,(R Z7084 u88 88),(R Z461 u12 12)⟩,⟨Z1379,Z4972,Z1379,Z1379⟩,⟨(R u108 (R Z2292 u100 100) 108),Z5710,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3324,Z6568,Z3324,Z3324⟩⟩,⟨⟨(R (R Z702 u77 77) u80 80),(R Z4552 u127 127),Z7207,(R (R Z702 u77 77) u80 80)⟩,⟨(R u96 Z1580 96),(R (R Z5257 u100 100) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2551 121),Z5828,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3548,Z6751,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,Z6892,(R u1 Z36 1)⟩,⟨(R u84 Z1012 84),(R Z4776 u12 12),(R Z7520 u88 88),(R u84 Z1012 84)⟩,⟨Z1879,(R Z5411 u127 127),Z1879,Z1879⟩,⟨Z2771,(R Z6108 u77 77),Z2771,Z2771⟩⟩,⟨⟨(R u7 Z305 7),(R Z4030 u12 12),Z6994,(R u7 Z305 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z4868 u12 12),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2117 121),Z5559,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),(R Z6348 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z509,Z4364,Z7110,Z509⟩,⟨(R (R (R Z1419 u12 12) u20 20) u32 32),Z5019,(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R (R Z1419 u12 12) u20 20) u32 32)⟩,⟨(R u126 Z2377 126),(R Z5737 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3378,Z6628,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z751 71),Z4598,Z7269,(R u71 Z751 71)⟩,⟨(R u1 Z1678 1),(R Z5284 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2613,Z5855,Z2613,Z2613⟩,⟨Z3591,(R Z6777 u77 77),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,Z6911,(R u65 Z69 65)⟩,⟨Z1047,(R Z4795 u12 12),Z7602,Z1047⟩,⟨Z1923,Z5457,Z1923,Z1923⟩,⟨(R Z2848 u56 56),(R Z6172 u77 77),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z328 71),Z4098,Z7034,(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),(R (R Z4893 u12 12) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2177 108),(R Z5656 u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3107 108),Z6412,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z574,Z4416,Z7145,Z574⟩,⟨Z1461,Z5045,Z1461,Z1461⟩,⟨Z2415,Z5769,Z2415,Z2415⟩,⟨Z3443,Z6708,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z843 65),Z4654,(R (R Z7305 u77 77) u80 80),(R u65 Z843 65)⟩,⟨Z1724,(R Z5306 u127 127),Z1724,Z1724⟩,⟨Z2648,(R Z5968 u77 77),Z2648,Z2648⟩,⟨Z3649,Z6808,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3939,(R Z6933 u80 80),(R (R Z166 u12 12) u20 20)⟩,⟨Z1088,(R Z4817 u12 12),Z7671,Z1088⟩,⟨Z1975,Z5481,Z1975,Z1975⟩,⟨(R u57 Z2940 57),Z6230,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z387,Z4230,(R Z7060 u77 77),Z387⟩,⟨Z1343,Z4941,Z1343,Z1343⟩,⟨Z2233,(R Z5685 u100 100),Z2233,Z2233⟩,⟨(R u64 Z3217 64),Z6484,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨Z621,(R Z4508 u100 100),(R Z7180 u77 77),Z621⟩,⟨(R u126 Z1533 126),Z5211,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u104 Z2482 104),(R Z5795 u127 127),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3501,(R Z6732 u77 77),Z3501,Z3501⟩⟩,⟨⟨(R u84 Z901 84),(R Z4692 u127 127),(R Z7377 u77 77),(R u84 Z901 84)⟩,⟨Z1763,(R Z5356 u100 100),Z1763,Z1763⟩,⟨Z2668,Z6002,Z2668,Z2668⟩,⟨Z3707,(R Z6831 u88 88),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,Z6841,(R u1 Z6 1)⟩,⟨(R u84 Z906 84),Z4704,(R Z7415 u80 80),(R u84 Z906 84)⟩,⟨Z1770,Z5363,Z1770,Z1770⟩,⟨(R (R Z2688 u20 20) u56 56),Z6020,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨Z194,(R Z3976 u12 12),(R Z6939 u80 80),Z194⟩,⟨Z1109,(R Z4824 u12 12),(R Z7691 u88 88),Z1109⟩,⟨(R u7 Z1995 7),Z5490,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6248 u77 77),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z402 1),Z4246,(R Z7068 u80 80),(R u1 Z402 1)⟩,⟨Z1358,Z4947,Z1358,Z1358⟩,⟨(R u108 Z2271 108),(R (R Z5692 u100 100) u127 127),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3237 u61 61),(R Z6502 u88 88),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z654,Z4518,(R (R Z7191 u80 80) u88 88),Z654⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5227,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u57 Z2512 57),Z5807,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3519,(R Z6737 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3780,Z6871,(R u65 Z25 65)⟩,⟨(R u84 Z952 84),(R Z4744 u12 12),(R Z7471 u80 80),(R u84 Z952 84)⟩,⟨Z1822,Z5395,Z1822,Z1822⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6058 u88 88),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z287,(R Z4011 u12 12),Z6975,Z287⟩,⟨(R u7 Z1145 7),(R Z4854 u12 12),Z7766,(R u7 Z1145 7)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R Z5531 u100 100) u127 127),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6308 u80 80) u88 88),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z479,Z4308,Z7095,Z479⟩,⟨Z1387,(R Z4993 u100 100),Z1387,Z1387⟩,⟨Z2310,Z5719,Z2310,Z2310⟩,⟨Z3337,Z6592,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z710 7),Z4562,Z7220,(R u7 Z710 7)⟩,⟨(R Z1605 u127 127),Z5264,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5837 u127 127),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3568,Z6757,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,Z6899,(R u1 Z41 1)⟩,⟨(R u84 Z1020 84),(R Z4782 u12 12),Z7564,(R u84 Z1020 84)⟩,⟨Z1895,Z5424,Z1895,Z1895⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6120,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4042 u12 12),Z7006,(R u7 Z316 7)⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),(R Z4876 u12 12),(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨(R u121 Z2126 121),Z5568,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3047 121),(R Z6360 u88 88),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z522,Z4380,(R Z7122 u88 88),Z522⟩,⟨(R u96 Z1426 96),(R Z5028 u127 127),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u126 Z2388 126),Z5745,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3388,Z6646,Z3388,Z3388⟩⟩,⟨⟨(R Z780 u12 12),Z4622,Z7276,(R Z780 u12 12)⟩,⟨(R u65 Z1698 65),(R Z5291 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z5864,Z2632,Z2632⟩,⟨Z3606,(R Z6787 u80 80),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3863,(R Z6919 u77 77),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1060,(R Z4803 u12 12),Z7615,Z1060⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5463 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u120 Z2854 120),Z6188,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4119 u127 127),Z7045,(R u71 Z333 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z4900 u12 12) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2206,(R Z5668 u100 100),Z2206,Z2206⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6428,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4478 u100 100),Z7152,(R u108 Z582 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5052,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2429,Z5775,Z2429,Z2429⟩,⟨Z3451,Z6717,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z856 65),Z4668,(R Z7322 u77 77),(R u65 Z856 65)⟩,⟨Z1743,Z5320,Z1743,Z1743⟩,⟨Z2656,Z5978,Z2656,Z2656⟩,⟨Z3661,Z6815,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,Z6847,(R u1 Z13 1)⟩,⟨Z928,Z4715,(R (R Z7434 u80 80) u88 88),Z928⟩,⟨Z1788,Z5371,Z1788,Z1788⟩,⟨(R u84 Z2696 84),Z6028,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3988 u12 12),Z6949,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u88 88),(R (R Z4840 u12 12) u100 100),(R Z7715 u88 88),(R Z1123 u88 88)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5497,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2953 121),(R Z6262 u77 77),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4251 u127 127),(R Z7074 u80 80),(R u65 Z427 65)⟩,⟨Z1369,Z4956,Z1369,Z1369⟩,⟨(R u108 Z2278 108),(R (R Z5697 u100 100) u127 127),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3317,(R Z6512 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4530,(R Z7195 u80 80),(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,(R Z5234 u127 127),Z1553,Z1553⟩,⟨(R u121 Z2538 121),(R Z5816 u127 127),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3530,Z6741,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,(R Z6885 u77 77),(R u65 Z29 65)⟩,⟨(R u84 Z999 84),(R Z4749 u12 12),Z7491,(R u84 Z999 84)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5399,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2758,Z6074,Z2758,Z2758⟩⟩,⟨⟨Z294,(R Z4018 u12 12),Z6981,Z294⟩,⟨(R u71 Z1167 71),(R Z4859 u12 12),Z7801,(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),(R Z5541 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,(R Z6324 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z487,Z4340,Z7100,Z487⟩,⟨Z1391,Z5003,Z1391,Z1391⟩,⟨(R (R Z2320 u46 46) u61 61),Z5727,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3355,Z6606,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z719 7),(R Z4587 u127 127),Z7249,(R u7 Z719 7)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),Z5273,(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128)⟩,⟨Z2596,(R Z5842 u127 127),Z2596,Z2596⟩,⟨Z3574,Z6763,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,Z6903,(R u65 Z62 65)⟩,⟨Z1025,(R Z4788 u12 12),Z7588,Z1025⟩,⟨Z1903,(R Z5443 u100 100),Z1903,Z1903⟩,⟨(R u126 Z2816 126),Z6138,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4068,Z7016,(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R Z4881 u12 12),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5575,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z6380,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z531,Z4388,Z7130,Z531⟩,⟨(R u96 Z1433 96),(R Z5035 u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u126 Z2394 126),(R Z5752 u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3422,Z6662,Z3422,Z3422⟩⟩,⟨⟨Z811,Z4642,(R (R Z7294 u77 77) u80 80),Z811⟩,⟨(R u65 Z1704 65),Z5296,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2637,Z5954,Z2637,Z2637⟩,⟨Z3613,Z6796,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R Z6924 u77 77),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1073,(R Z4807 u12 12),(R Z7641 u88 88),Z1073⟩,⟨(R u104 Z1954 104),Z5468,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2877 u127 127),Z6204,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4208 u100 100),Z7051,(R u7 Z337 7)⟩,⟨Z1322,Z4929,Z1322,Z1322⟩,⟨(R u108 Z2220 108),(R Z5673 u100 100),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u126 Z3204 126),(R Z6450 u88 88),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u108 Z592 108),(R Z4487 u100 100),Z7160,(R u108 Z592 108)⟩,⟨Z1484,Z5197,Z1484,Z1484⟩,⟨Z2449,(R Z5782 u127 127),Z2449,Z2449⟩,⟨Z3469,Z6721,Z3469,Z3469⟩⟩,⟨⟨Z882,Z4674,(R Z7336 u77 77),Z882⟩,⟨Z1756,(R Z5328 u100 100),Z1756,Z1756⟩,⟨Z2660,(R Z5986 u88 88),Z2660,Z2660⟩,⟨Z3668,Z6819,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3741,Z6856,(R u1 Z17 1)⟩,⟨(R Z938 u20 20),(R Z4732 u127 127),(R Z7445 u80 80),(R Z938 u20 20)⟩,⟨Z1805,Z5378,Z1805,Z1805⟩,⟨(R u120 Z2703 120),(R Z6040 u77 77),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z247,(R Z3995 u12 12),Z6956,Z247⟩,⟨(R Z1128 u88 88),(R (R Z4844 u12 12) u100 100),Z7745,(R Z1128 u88 88)⟩,⟨(R u71 Z2018 71),(R Z5502 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),(R Z6272 u77 77),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z447,Z4271,(R Z7080 u80 80),Z447⟩,⟨Z1375,Z4964,Z1375,Z1375⟩,⟨(R u108 Z2287 108),(R Z5703 u100 100),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3321,(R Z6532 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R (R Z699 u77 77) u80 80),Z4539,Z7203,(R (R Z699 u77 77) u80 80)⟩,⟨(R Z1577 u32 32),(R Z5251 u100 100),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u121 Z2547 121),(R Z5822 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3545,Z6747,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,Z6889,(R u65 Z33 65)⟩,⟨(R u84 Z1006 84),(R Z4773 u12 12),Z7510,(R u84 Z1006 84)⟩,⟨Z1871,Z5406,Z1871,Z1871⟩,⟨Z2767,Z6092,Z2767,Z2767⟩⟩,⟨⟨Z298,(R Z4023 u12 12),(R Z6989 u88 88),Z298⟩,⟨(R u71 Z1174 71),(R Z4864 u12 12),Z7830,(R u71 Z1174 71)⟩,⟨(R u57 Z2100 57),Z5552,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3022 57),(R Z6342 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z491,Z4352,Z7106,Z491⟩,⟨Z1398,(R Z5011 u127 127),Z1398,Z1398⟩,⟨(R Z2345 u77 77),Z5733,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3373,Z6622,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z725 7),Z4594,Z7257,(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z5279,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,Z5848,Z2610,Z2610⟩,⟨Z3585,(R Z6771 u77 77),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,Z6907,(R u65 Z66 65)⟩,⟨Z1038,(R Z4792 u12 12),Z7594,Z1038⟩,⟨Z1920,(R Z5452 u100 100),Z1920,Z1920⟩,⟨Z2837,Z6164,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z325 71),Z4088,Z7024,(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),(R Z4887 u12 12),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2166 108),Z5582,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u64 Z3089 64),Z6404,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z543,Z4404,Z7137,Z543⟩,⟨(R u96 Z1439 96),Z5040,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2404,Z5766,Z2404,Z2404⟩,⟨Z3428,Z6702,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z825 1),(R Z4648 u127 127),(R (R Z7299 u77 77) u80 80),(R u1 Z825 1)⟩,⟨Z1715,(R Z5302 u127 127),Z1715,Z1715⟩,⟨Z2645,Z5962,Z2645,Z2645⟩,⟨Z3644,Z6805,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z3895 u12 12),(R Z6930 u77 77),(R (R Z162 u12 12) u20 20)⟩,⟨Z1077,(R (R Z4812 u12 12) u127 127),Z7650,Z1077⟩,⟨(R u104 Z1963 104),Z5474,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 (R u104 Z2916 104) 120),Z6222,(R u120 (R u104 Z2916 104) 120),(R u120 (R u104 Z2916 104) 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4220,(R Z7056 u77 77),(R u71 Z361 71)⟩,⟨Z1336,Z4933,Z1336,Z1336⟩,⟨Z2226,(R Z5678 u100 100),Z2226,Z2226⟩,⟨(R u126 Z3208 126),Z6464,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z615,(R Z4499 u100 100),(R (R Z7173 u77 77) u80 80),Z615⟩,⟨(R Z1498 u77 77),Z5203,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R Z2453 u127 127),Z5789,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3489,Z6728,Z3489,Z3489⟩⟩,⟨⟨(R u84 Z892 84),Z4687,(R Z7356 u77 77),(R u84 Z892 84)⟩,⟨(R Z1760 u100 100),(R Z5352 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2664,Z5994,Z2664,Z2664⟩,⟨Z3675,Z6826,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z6863,(R u65 Z21 65)⟩,⟨(R u84 Z945 84),(R Z4740 u12 12),(R Z7461 u80 80),(R u84 Z945 84)⟩,⟨(R Z1815 u100 100),Z5383,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2719,Z6048,Z2719,Z2719⟩⟩,⟨⟨Z269,(R Z4006 u12 12),Z6964,Z269⟩,⟨(R u7 Z1137 7),(R Z4849 u12 12),Z7751,(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R Z5523 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),(R Z6296 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4291,Z7085,(R Z462 u12 12)⟩,⟨Z1381,Z4974,Z1381,Z1381⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5712,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3325,Z6570,Z3325,Z3325⟩⟩,⟨⟨(R Z703 u77 77),Z4554,Z7212,(R Z703 u77 77)⟩,⟨(R u96 Z1581 96),Z5258,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2560,Z5830,Z2560,Z2560⟩,⟨Z3550,Z6752,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3805,Z6893,(R u1 Z37 1)⟩,⟨(R u84 Z1016 84),(R Z4777 u12 12),Z7523,(R u84 Z1016 84)⟩,⟨Z1885,Z5413,Z1885,Z1885⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6110 u80 80),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4031 u12 12),Z6995,(R u7 Z306 7)⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),(R Z4871 u12 12),(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,⟨(R u121 Z2119 121),Z5564,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),Z6352,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4366 u127 127),Z7116,(R Z514 u12 12)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),(R Z5020 u127 127),(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,⟨(R u126 Z2380 126),Z5738,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3382,Z6630,Z3382,Z3382⟩⟩,⟨⟨(R (R Z754 u77 77) u80 80),Z4602,Z7270,(R (R Z754 u77 77) u80 80)⟩,⟨(R u65 Z1689 65),Z5286,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,(R Z5856 u127 127),Z2619,Z2619⟩,⟨Z3593,(R (R Z6782 u80 80) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,Z6914,(R u65 Z70 65)⟩,⟨Z1049,(R Z4797 u12 12),Z7605,Z1049⟩,⟨Z1924,Z5458,Z1924,Z1924⟩,⟨(R Z2849 u56 56),(R Z6174 u80 80),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z329 71),Z4100,(R Z7037 u77 77),(R u71 Z329 71)⟩,⟨Z1282,(R Z4894 u12 12),Z1282,Z1282⟩,⟨Z2187,(R Z5658 u100 100),Z2187,Z2187⟩,⟨(R u108 Z3117 108),Z6416,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z575,(R Z4419 u127 127),Z7146,Z575⟩,⟨Z1464,(R Z5046 u127 127),Z1464,Z1464⟩,⟨Z2425,Z5770,Z2425,Z2425⟩,⟨Z3445,Z6713,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z845 65),Z4655,(R Z7308 u77 77),(R u65 Z845 65)⟩,⟨Z1726,Z5308,Z1726,Z1726⟩,⟨Z2649,(R Z5970 u80 80),Z2649,Z2649⟩,⟨Z3651,Z6809,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3947,(R Z6934 u80 80),(R u84 Z179 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4819 u12 12),Z7675,(R (R Z1098 u30 30) u54 54)⟩,⟨Z1977,Z5486,Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z6232,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4236,(R Z7061 u77 77),(R u1 Z389 1)⟩,⟨Z1346,Z4942,Z1346,Z1346⟩,⟨Z2234,(R (R Z5686 u100 100) u127 127),Z2234,Z2234⟩,⟨(R u64 Z3219 64),Z6488,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z623,(R (R Z4510 u100 100) u127 127),(R Z7181 u77 77),Z623⟩,⟨(R u126 Z1535 126),Z5220,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 (R u104 Z2485 104) 108),Z5800,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3503,(R Z6733 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u84 Z902 84),Z4693,(R Z7387 u77 77),(R u84 Z902 84)⟩,⟨(R Z1764 u100 100),(R Z5357 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2669,Z6004,Z2669,Z2669⟩,⟨Z3708,(R Z6832 u88 88),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,Z6842,(R u1 Z7 1)⟩,⟨Z909,(R Z4706 u127 127),(R Z7416 u80 80),Z909⟩,⟨Z1771,Z5366,Z1771,Z1771⟩,⟨(R (R Z2692 u20 20) u56 56),Z6022,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3982 u12 12),(R Z6940 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1110,(R (R Z4825 u12 12) u127 127),(R Z7695 u88 88),Z1110⟩,⟨(R u7 Z1996 7),Z5492,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),(R (R Z6252 u77 77) u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4247,(R Z7069 u80 80),(R u65 Z415 65)⟩,⟨Z1363,Z4950,Z1363,Z1363⟩,⟨(R u108 Z2272 108),(R Z5693 u100 100),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6504 u88 88),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z657,Z4519,(R Z7192 u80 80),Z657⟩,⟨(R u126 Z1544 126),Z5230,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2515 57),Z5809,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3521,Z6738,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3782,Z6872,(R u65 Z26 65)⟩,⟨Z958,(R Z4745 u12 12),(R Z7472 u80 80),Z958⟩,⟨Z1828,(R Z5396 u127 127),Z1828,Z1828⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6060 u88 88),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z288,(R Z4012 u12 12),Z6976,Z288⟩,⟨(R u7 Z1146 7),(R Z4855 u12 12),Z7767,(R u7 Z1146 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5535,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6316 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z481,(R Z4311 u127 127),(R Z7096 u88 88),Z481⟩,⟨Z1388,(R Z4995 u100 100),Z1388,Z1388⟩,⟨(R (R Z2316 u46 46) u61 61),Z5720,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3351,Z6600,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z713 7),Z4566,(R Z7227 u88 88),(R u7 Z713 7)⟩,⟨(R u96 Z1633 96),Z5266,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5838,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3569,Z6758,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,Z6900,(R u1 Z42 1)⟩,⟨(R (R u84 Z1021 84) u88 88),(R (R Z4783 u12 12) u127 127),Z7568,(R (R u84 Z1021 84) u88 88)⟩,⟨Z1897,Z5426,Z1897,Z1897⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6126 u88 88),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4044 u12 12),Z7009,(R u7 Z317 7)⟩,⟨Z1235,(R Z4877 u12 12),Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z5570,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3048 121),Z6370,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z523,Z4383,(R Z7126 u88 88),Z523⟩,⟨(R u96 Z1427 96),Z5029,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 Z2390 126),(R Z5746 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3390,Z6648,Z3390,Z3390⟩⟩,⟨⟨(R Z782 u32 32),Z4623,Z7281,(R Z782 u32 32)⟩,⟨(R u65 Z1700 65),Z5292,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2633,(R Z5865 u127 127),Z2633,Z2633⟩,⟨Z3609,(R Z6791 u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3864,(R Z6920 u77 77),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1070,(R Z4804 u12 12),Z7616,Z1070⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5464,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u120 Z2855 120),(R Z6190 u88 88),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z334,(R Z4120 u127 127),Z7046,Z334⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z4903 u12 12) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2207,(R Z5670 u100 100),Z2207,Z2207⟩,⟨(R u126 Z3197 126),Z6440,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z586,(R Z4480 u100 100),Z7155,Z586⟩,⟨Z1474,(R Z5053 u127 127),Z1474,Z1474⟩,⟨Z2431,Z5777,Z2431,Z2431⟩,⟨Z3454,Z6718,Z3454,Z3454⟩⟩,⟨⟨Z859,(R Z4670 u127 127),(R Z7325 u77 77),Z859⟩,⟨Z1744,Z5323,Z1744,Z1744⟩,⟨Z2657,Z5980,Z2657,Z2657⟩,⟨Z3663,Z6816,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3737,Z6849,(R u1 Z14 1)⟩,⟨Z930,Z4716,(R (R Z7436 u80 80) u88 88),Z930⟩,⟨Z1789,(R Z5372 u127 127),Z1789,Z1789⟩,⟨(R u120 Z2697 120),Z6030,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3990 u12 12),Z6951,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u88 88),(R (R Z4841 u12 12) u100 100),(R Z7721 u88 88),(R Z1124 u88 88)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5498 u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2954 121),(R Z6264 u77 77),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4252 u127 127),(R Z7075 u80 80),(R u65 Z428 65)⟩,⟨Z1370,Z4957,Z1370,Z1370⟩,⟨(R u108 Z2280 108),(R Z5698 u100 100),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3318,(R Z6522 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4531,(R Z7199 u80 80),(R (R Z678 u30 30) u46 46)⟩,⟨Z1564,(R Z5247 u100 100),Z1564,Z1564⟩,⟨(R u121 Z2541 121),Z5817,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3531,Z6742,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R Z6886 u80 80),(R u65 Z30 65)⟩,⟨(R u84 Z1000 84),(R (R Z4750 u12 12) u127 127),Z7494,(R u84 Z1000 84)⟩,⟨(R Z1842 u44 44),Z5401,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2761,Z6076,Z2761,Z2761⟩⟩,⟨⟨Z295,(R Z4019 u12 12),(R Z6982 u88 88),Z295⟩,⟨(R u71 Z1169 71),(R Z4860 u12 12),Z7815,(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z5544,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3019 57),(R Z6328 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z488,Z4342,Z7101,Z488⟩,⟨Z1392,Z5005,Z1392,Z1392⟩,⟨(R Z2321 u61 61),Z5730,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3357,Z6608,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z720 7),(R Z4588 u127 127),Z7250,(R u7 Z720 7)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),Z5275,(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128)⟩,⟨Z2602,Z5843,Z2602,Z2602⟩,⟨Z3575,(R (R Z6764 u77 77) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,Z6904,(R u65 Z63 65)⟩,⟨Z1028,(R Z4789 u12 12),Z7589,Z1028⟩,⟨Z1905,(R Z5445 u100 100),Z1905,Z1905⟩,⟨(R u126 Z2818 126),Z6142,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4076 u100 100),Z7019,(R u71 Z321 71)⟩,⟨(R u121 Z1265 121),(R (R Z4882 u12 12) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5576 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3069 u127 127),Z6390,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z535,Z4392,Z7131,Z535⟩,⟨(R u84 Z1435 84),Z5036,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2396,Z5754,Z2396,Z2396⟩,⟨Z3424,Z6664,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z814 1),Z4643,(R (R Z7295 u77 77) u80 80),(R u1 Z814 1)⟩,⟨Z1706,(R Z5297 u127 127),Z1706,Z1706⟩,⟨Z2639,Z5956,Z2639,Z2639⟩,⟨Z3620,Z6798,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3880,(R Z6925 u77 77),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1074,(R Z4808 u12 12),Z7644,Z1074⟩,⟨Z1957,Z5469,Z1957,Z1957⟩,⟨(R u120 Z2905 120),Z6206,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4211,Z7052,(R u7 Z339 7)⟩,⟨Z1325,Z4930,Z1325,Z1325⟩,⟨(R u108 Z2221 108),(R Z5674 u100 100),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u126 Z3205 126),(R Z6452 u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4490 u100 100),Z7161,(R Z593 u80 80)⟩,⟨Z1495,Z5198,Z1495,Z1495⟩,⟨(R Z2450 u127 127),Z5784,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3470,Z6723,Z3470,Z3470⟩⟩,⟨⟨Z884,Z4679,(R (R Z7351 u77 77) u88 88),Z884⟩,⟨Z1757,Z5333,Z1757,Z1757⟩,⟨Z2661,(R Z5988 u88 88),Z2661,Z2661⟩,⟨Z3670,Z6820,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,Z6857,(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R Z4734 u12 12),(R Z7446 u80 80),(R Z940 u20 20)⟩,⟨Z1808,Z5380,Z1808,Z1808⟩,⟨(R u120 (R u84 Z2705 84) 120),(R Z6042 u80 80),(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨Z263,(R Z3996 u12 12),Z6957,Z263⟩,⟨Z1129,(R (R Z4845 u12 12) u100 100),Z7746,Z1129⟩,⟨(R u71 Z2019 71),Z5504,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2958 121),(R Z6284 u77 77),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z458,Z4275,(R Z7081 u80 80),Z458⟩,⟨Z1377,(R Z4965 u127 127),Z1377,Z1377⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z5704 u100 100) u127 127),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3322,Z6538,Z3322,Z3322⟩⟩,⟨⟨(R (R Z700 u77 77) u80 80),Z4547,(R Z7204 u88 88),(R (R Z700 u77 77) u80 80)⟩,⟨(R Z1578 u32 32),(R Z5252 u100 100),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 Z2548 121),Z5826,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3546,(R Z6748 u77 77),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R Z6890 u88 88),(R u65 Z34 65)⟩,⟨(R u84 Z1010 84),(R Z4774 u12 12),Z7511,(R u84 Z1010 84)⟩,⟨Z1873,(R Z5407 u127 127),Z1873,Z1873⟩,⟨Z2769,Z6096,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z302 7),(R Z4026 u12 12),(R Z6990 u88 88),(R u7 Z302 7)⟩,⟨(R u71 Z1175 71),(R Z4866 u12 12),Z7840,(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),Z5557,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3029 57),(R Z6344 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z492,Z4356,(R Z7107 u88 88),Z492⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),Z5014,(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨(R Z2346 u77 77),Z5734,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3375,Z6624,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z748 71),Z4595,Z7262,(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),Z5281,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,(R Z5849 u127 127),Z2611,Z2611⟩,⟨Z3586,(R Z6772 u77 77),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3840,Z6909,(R u65 Z67 65)⟩,⟨Z1044,(R Z4793 u12 12),Z7595,Z1044⟩,⟨Z1921,(R (R Z5453 u100 100) u127 127),Z1921,Z1921⟩,⟨Z2838,Z6166,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z326 71),Z4090,Z7025,(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),(R (R Z4888 u12 12) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2173 108),(R Z5583 u127 127),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z6408 u88 88),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z544,Z4408,Z7138,Z544⟩,⟨(R u84 Z1440 84),(R Z5041 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2407,(R Z5767 u127 127),Z2407,Z2407⟩,⟨Z3430,Z6704,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z827 1),Z4650,(R (R Z7300 u77 77) u80 80),(R u1 Z827 1)⟩,⟨Z1717,Z5303,Z1717,Z1717⟩,⟨Z2646,Z5964,Z2646,Z2646⟩,⟨Z3645,Z6806,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3918,(R Z6931 u77 77),(R Z163 u12 12)⟩,⟨Z1079,(R (R Z4814 u12 12) u100 100),Z7653,Z1079⟩,⟨(R u104 Z1965 104),Z5479,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R u120 (R Z2926 u88 88) 120) u128 128),Z6224,(R (R u120 (R Z2926 u88 88) 120) u128 128),(R (R u120 (R Z2926 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4221,(R (R Z7057 u77 77) u88 88),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1337,Z4935,Z1337,Z1337⟩,⟨Z2230,(R (R Z5679 u100 100) u127 127),Z2230,Z2230⟩,⟨(R u126 Z3209 126),Z6468,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z618,(R Z4500 u100 100),(R Z7178 u77 77),Z618⟩,⟨(R Z1499 u77 77),Z5206,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2454,Z5791,Z2454,Z2454⟩,⟨Z3498,Z6729,Z3498,Z3498⟩⟩,⟨⟨(R u84 Z894 84),Z4688,(R Z7359 u77 77),(R u84 Z894 84)⟩,⟨(R Z1761 u100 100),(R Z5353 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2665,Z5998,Z2665,Z2665⟩,⟨Z3677,Z6827,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,Z6866,(R u65 Z22 65)⟩,⟨(R u84 Z947 84),(R Z4741 u12 12),(R Z7465 u80 80),(R u84 Z947 84)⟩,⟨(R Z1816 u100 100),Z5388,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2735,Z6052,Z2735,Z2735⟩⟩,⟨⟨Z270,(R Z4007 u12 12),Z6965,Z270⟩,⟨(R u7 Z1139 7),(R Z4850 u12 12),Z7752,(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5525 u100 100),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2962 121),(R Z6300 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z467,Z4299,Z7088,Z467⟩,⟨Z1384,Z4977,Z1384,Z1384⟩,⟨(R u108 (R Z2294 u100 100) 108),Z5713,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3326,Z6572,Z3326,Z3326⟩⟩,⟨⟨(R Z704 u80 80),Z4555,Z7213,(R Z704 u80 80)⟩,⟨(R u96 Z1582 96),Z5261,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2563,(R Z5831 u127 127),Z2563,Z2563⟩,⟨Z3563,(R Z6753 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3806,Z6894,(R u1 Z38 1)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z4778 u12 12),Z7529,(R (R u84 Z1017 84) u88 88)⟩,⟨Z1888,(R Z5414 u127 127),Z1888,Z1888⟩,⟨(R u126 Z2803 126),(R Z6112 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4032 u12 12),Z6998,(R u7 Z308 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z4872 u12 12),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2121 121),(R Z5565 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3033 57),Z6354,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4368 u127 127),(R Z7118 u88 88),(R Z515 u12 12)⟩,⟨(R u96 Z1421 96),Z5021,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u126 Z2382 126),Z5739,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3384,Z6632,Z3384,Z3384⟩⟩,⟨⟨Z762,Z4616,Z7271,Z762⟩,⟨(R u65 Z1692 65),Z5287,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z5858,Z2620,Z2620⟩,⟨Z3594,(R Z6783 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,Z6915,(R u65 Z71 65)⟩,⟨Z1051,(R (R Z4798 u12 12) u127 127),Z7609,Z1051⟩,⟨Z1931,Z5459,Z1931,Z1931⟩,⟨(R Z2850 u56 56),(R Z6176 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4113,Z7041,(R u71 Z330 71)⟩,⟨Z1288,(R Z4896 u12 12),Z1288,Z1288⟩,⟨Z2189,(R Z5661 u100 100),Z2189,Z2189⟩,⟨(R Z3119 u128 128),Z6420,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4420 u127 127),Z7149,(R u108 Z576 108)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5047,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2426,Z5772,Z2426,Z2426⟩,⟨Z3446,Z6714,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z847 65),Z4659,(R (R Z7309 u77 77) u88 88),(R u65 Z847 65)⟩,⟨Z1728,(R Z5309 u127 127),Z1728,Z1728⟩,⟨Z2651,(R Z5972 u80 80),Z2651,Z2651⟩,⟨Z3653,Z6810,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3967,(R Z6936 u80 80),(R u84 Z181 84)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4820 u12 12),Z7676,(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z5487 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R (R Z6236 u77 77) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4238,(R Z7062 u77 77),(R u1 Z392 1)⟩,⟨Z1347,Z4943,Z1347,Z1347⟩,⟨Z2235,(R Z5687 u100 100),Z2235,Z2235⟩,⟨(R u64 Z3220 64),Z6492,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z625,(R (R Z4511 u100 100) u127 127),(R Z7185 u77 77),Z625⟩,⟨(R u126 Z1536 126),(R Z5221 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z5801 u127 127),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3505,Z6734,Z3505,Z3505⟩⟩,⟨⟨(R u84 Z903 84),Z4696,(R Z7401 u80 80),(R u84 Z903 84)⟩,⟨Z1765,(R Z5358 u100 100),Z1765,Z1765⟩,⟨Z2674,Z6006,Z2674,Z2674⟩,⟨Z3710,(R Z6833 u88 88),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38866 ok38866)
