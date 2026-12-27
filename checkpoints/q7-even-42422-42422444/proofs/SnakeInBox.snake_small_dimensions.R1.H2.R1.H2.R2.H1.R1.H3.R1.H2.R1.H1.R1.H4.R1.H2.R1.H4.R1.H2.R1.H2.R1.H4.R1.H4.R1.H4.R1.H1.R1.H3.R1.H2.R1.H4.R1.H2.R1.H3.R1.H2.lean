import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s36219 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457381) (lf 90117) (lf 90117)) (node (lf 3825606697) (lf 1117002666804314152) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082829) (lf 9372062994310682837068) (lf 114912724082829) (lf 114912724082829)) (node (lf 127008828350631) (lf 6789167515727921758234) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112709673787525) (lf 136348770959400) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416491669) (lf 1117010363385823276) (lf 12416491669) (lf 12416491669)) (node (lf 8043744303020015894674) (lf 5903651734897633214476) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811059) (lf 7305703376888051138596) (lf 811059) (lf 811059))) (node (node (lf 3691241495) (lf 1008923973335646294) (lf 3691241495) (lf 3691241495)) (node (lf 96114251522628260181950494) (lf 918844280247222330) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 8120901705) (lf 7674521155976508391444) (lf 8120901705) (lf 8120901705)) (node (lf 3383707) (lf 7674674293757002055728) (lf 3383707) (lf 3383707))) (node (node (lf 12819095707) (lf 1117004865827602460) (lf 12819095707) (lf 12819095707)) (node (lf 12027736550504854519879) (lf 1144034160575987776) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 9371954918370892693662) (lf 7969930269934786052116) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3391803))) (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 1351106279510458380) (lf 1117012562409111592) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989319) (lf 8412724221582542372950) (lf 6375989319) (lf 6375989319)) (node (lf 1925227) (lf 6494001599448057430048) (lf 1925227) (lf 1925227))) (node (node (lf 1695883) (lf 1008906381149601846) (lf 1695883) (lf 1695883)) (node (lf 105015777091751) (lf 900819985864589366) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775720983) (lf 7231844329804901122060) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 7969930278730879074340) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825475607) (lf 1144040757645852683) (lf 3825475607) (lf 3825475607)) (node (lf 1597507) (lf 1144031961552699450) (lf 1597507) (lf 1597507)) (node (lf 1794139) (lf 6789122476433113088020) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 7969849224932702535736) (lf 3293455) (lf 3293455))) (node (node (lf 123156108132496) (lf 3892674600) (lf 123156108132496) (lf 123156108132496)) (node (lf 5436416071) (lf 8265060189303468556360) (lf 5436416071) (lf 5436416071)) (node (lf 123709957996704) (lf 8191075027137100775446) (lf 123709957996704) (lf 123709957996704)) (lf 3211591))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 12819243183) (lf 136347495383084) (lf 12819243183) (lf 12819243183)) (node (lf 12396576851988690042896) (lf 9372063005305799114848) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1957999) (lf 7969822190140798730272) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 123151745286155) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 9150485880549023481910) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 7305676342096147333132) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130777) (lf 7969822193439333613606) (lf 16712130777) (lf 16712130777))) (node (node (lf 85231410240267290920763402) (lf 112155286667292) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412161093) (lf 1053952271081603136) (lf 46734412161093) (lf 46734412161093)) (node (lf 120410617757850) (lf 6789149498030877360148) (lf 120410617757850) (lf 120410617757850)) (node (lf 3473693) (lf 8781587028970692018232) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 954863182198259752) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 8634040106774604464200) (lf 14564335817) (lf 14564335817)) (node (lf 15504007331) (lf 7674674279463350894614) (lf 15504007331) (lf 15504007331)) (lf 3490125))) (node (node (node (lf 598057) (lf 9328492584) (lf 598057) (lf 598057)) (node (lf 11879694480) (lf 1008916274136809516) (lf 11879694480) (lf 11879694480)) (node (lf 15101206673) (lf 7231790286609372577804) (lf 15101206673) (lf 15101206673)) (node (lf 17114718383) (lf 6272640672762163413028) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013707411) (lf 963880280480464968) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115755) (lf 8634103147273783115830) (lf 34638576115755) (lf 34638576115755)) (node (lf 48934106603593) (lf 7453367388276404027404) (lf 48934106603593) (lf 48934106603593)) (node (lf 140203706269886) (lf 7305703380186586021930) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1302559) (lf 116553870213148) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 1035944469373550656) (lf 117111747289221) (lf 117111747289221)) (node (lf 140202833862875) (lf 7010591491709087449108) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309867) (lf 8781560015069509140550) (lf 3309867) (lf 3309867))) (node (node (lf 10847144912193109418018) (lf 117653516058664) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 129207314768067) (lf 9150611991234194735176) (lf 129207314768067) (lf 129207314768067)) (node (lf 65428391780423) (lf 8191327228716233981974) (lf 65428391780423) (lf 65428391780423)) (lf 3490135)))) (node (node (node (node (lf 155659) (lf 3408231) (lf 155659) (lf 155659)) (node (lf 90067113590792198824411146) (lf 1144026463994478632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 9150566961834990714964) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 135805189808295) (lf 7305739400187512029210) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112159649513604) (lf 4295327755) (lf 112159649513604) (lf 112159649513604)) (node (lf 34638441930791) (lf 1053967664244621356) (lf 34638441930791) (lf 34638441930791)) (node (lf 1531270608053633044) (lf 6789095450437302304780) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023635) (lf 7231952429390097743908) (lf 2023635) (lf 2023635))) (node (node (lf 100615985488019) (lf 1117010364661170262) (lf 100615985488019) (lf 100615985488019)) (node (lf 139650796011694) (lf 1008916274136809530) (lf 139650796011694) (lf 139650796011694)) (node (lf 123709622509769) (lf 6051225691885624573972) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293449) (lf 7305793455477668479024) (lf 3293449) (lf 3293449))) (node (node (lf 14966841503) (lf 1008926169741606940) (lf 14966841503) (lf 14966841503)) (node (lf 127008023060679) (lf 1117015860944044096) (lf 127008023060679) (lf 127008023060679)) (node (lf 6510338129) (lf 5903651740395191353366) (lf 6510338129) (lf 6510338129)) (lf 3522875))) (node (node (node (lf 1597579) (lf 3359091) (lf 1597579) (lf 1597579)) (node (lf 3288719403) (lf 1144037459110920232) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 9150621006130030886998) (lf 14027448519) (lf 14027448519)) (node (lf 1630363545429098538) (lf 7969741125347505913888) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433759) (lf 1116992772475125814) (lf 1433759) (lf 1433759)) (node (lf 135802102669479) (lf 1008906378532094006) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641372183) (lf 6789140486433576091660) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 6789194543922755797030) (lf 16712130791) (lf 16712130791))) (node (node (lf 270357) (lf 1144050654123114616) (lf 270357) (lf 270357)) (node (lf 13356277955) (lf 1144039658134208570) (lf 13356277955) (lf 13356277955)) (node (lf 1558297154224275530) (lf 7453205263087864905748) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211543) (lf 7674728341350577111096) (lf 3211543) (lf 3211543))) (node (node (lf 2885984291) (lf 116553870049320) (lf 2885984291) (lf 2885984291)) (node (lf 5973286981) (lf 9150503904843137646664) (lf 5973286981) (lf 5973286981)) (node (lf 6913040483) (lf 6789140491931134230550) (lf 6913040483) (lf 6913040483)) (lf 3342663))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 16040452267) (lf 117653516058668) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 9150639029324633423974) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503516619794991923246) (lf 8191210140623480274976) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11879456909) (lf 125353654517824) (lf 11879456909) (lf 11879456909)) (node (lf 35737953558569) (lf 8633995060882726027318) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804653068487) (lf 6789194529629104635916) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089087) (lf 8191210143922015158310) (lf 2089087) (lf 2089087))) (node (node (lf 981871590588432522) (lf 100059853537308) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926090784102505085681668) (lf 963882476215304256) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69825498701915) (lf 7674593213570546450452) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 7674728344649111994430) (lf 3162407) (lf 3162407))) (node (node (lf 15369281699) (lf 1035927976698888232) (lf 15369281699) (lf 15369281699)) (node (lf 99739700883462732043010058) (lf 8412697192288196706376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1876069) (lf 7969849206241004863510) (lf 1876069) (lf 1876069)) (lf 3244369))) (node (node (node (lf 221195) (lf 4295294987) (lf 221195) (lf 221195)) (node (lf 1466531) (lf 1144024264971190316) (lf 1466531) (lf 1466531)) (node (lf 6107603027) (lf 7969660049559096819724) (lf 6107603027) (lf 6107603027)) (node (lf 140203773452495) (lf 7305658340891777351716) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14161207443) (lf 1035937874518523976) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629402) (lf 9150639002936354357302) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426882121) (lf 8781623033578455236620) (lf 66526426882121) (lf 66526426882121)) (node (lf 1040449) (lf 7674674290458467172394) (lf 1040449) (lf 1040449))) (node (node (lf 6375612447) (lf 125351036977180) (lf 6375612447) (lf 6375612447)) (node (lf 7822338331541218279556) (lf 981902372551442496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025162911) (lf 7969822183543728963604) (lf 123710025162911) (lf 123710025162911)) (node (lf 3506477) (lf 7969930299621600002122) (lf 3506477) (lf 3506477))) (node (node (lf 127005875364007) (lf 126450682822696) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058123378647646346) (lf 9371981927318366765128) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13208400238163494748198) (lf 6272613645666841002010) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3473755)))) (node (node (node (node (lf 548899) (lf 3359083) (lf 548899) (lf 548899)) (node (lf 1053937981793255562) (lf 1144030862041055272) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1695823) (lf 9150593983432754987092) (lf 1695823) (lf 1695823)) (node (lf 15504023753) (lf 6125057710773940551712) (lf 15504023753) (lf 15504023753))) (node (node (lf 9961593105864873607178) (lf 126450682658827) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 34638307680279) (lf 1117021358502264876) (lf 34638307680279) (lf 34638307680279)) (node (lf 117112149942421) (lf 7674539165976971395084) (lf 117112149942421) (lf 117112149942421)) (node (lf 1728691) (lf 8781478931584518651940) (lf 1728691) (lf 1728691))) (node (node (lf 963857191810515078) (lf 1117012563684425818) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1144019320927797406) (lf 1117002666804314170) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 136903762026697) (lf 7010456383720266088468) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244301) (lf 7969885249331675054128) (lf 3244301) (lf 3244301))) (node (node (lf 6509830173) (lf 1053965465221333020) (lf 6509830173) (lf 6509830173)) (node (lf 8486430125394151096454) (lf 1117018059967332416) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6510288929) (lf 6125039690877872898070) (lf 6510288929) (lf 6510288929)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3506547) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468903) (lf 1144040757645852712) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 9150612001129799385178) (lf 14966972619) (lf 14966972619)) (node (lf 131407411962027) (lf 7231916398394055458848) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1187857) (lf 128652189450298) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 1116992771199598646) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110882003) (lf 8191093036038052151308) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783959) (lf 7969786164642314584102) (lf 17114783959) (lf 17114783959))) (node (node (lf 729109) (lf 109955994943516) (lf 729109) (lf 729109)) (node (lf 13624729795) (lf 1144050653250650170) (lf 13624729795) (lf 13624729795)) (node (lf 12765570287405265141786) (lf 8781370836397368541204) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326231) (lf 7674737348549831868472) (lf 3326231) (lf 3326231))) (node (node (lf 12013838499) (lf 125351036813352) (lf 12013838499) (lf 12013838499)) (node (lf 119310502125765) (lf 8412670170690432434248) (lf 119310502125765) (lf 119310502125765)) (node (lf 6913024035) (lf 7969741119849947774998) (lf 6913024035) (lf 6913024035)) (lf 3195211))) (node (node (node (lf 882795696851353733) (lf 9060220956) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 8781505959783715651750) (lf 126450682822700) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556937) (lf 5682263784414951669772) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040943847) (lf 8191237162221244547104) (lf 16040943847) (lf 16040943847))) (node (node (lf 14027202705) (lf 136348502523968) (lf 14027202705) (lf 14027202705)) (node (lf 66524279136297) (lf 9150539923744552026166) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002144061571270) (lf 7010591487311040937996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093884494345342271550) (lf 7969885243834116915238) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 18143888236565) (lf 1116992771199516700) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840311491) (lf 1035940071326974016) (lf 125907840311491) (lf 125907840311491)) (node (lf 69825364451415) (lf 6494019607249497178132) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309863) (lf 7969930293024530235454) (lf 3309863) (lf 3309863))) (node (node (lf 56627600613411) (lf 109955995090984) (lf 56627600613411) (lf 56627600613411)) (node (lf 113813212455107) (lf 9371927884122838220872) (lf 113813212455107) (lf 113813212455107)) (node (lf 195719848296484) (lf 7969876227838769135638) (lf 195719848296484) (lf 195719848296484)) (lf 3391829))) (node (node (node (lf 1269899) (lf 117656804573224) (lf 1269899) (lf 1269899)) (node (lf 1515699) (lf 1026932871938015276) (lf 1515699) (lf 1515699)) (node (lf 14698586323) (lf 5903633720499123699724) (lf 14698586323) (lf 14698586323)) (node (lf 1958065) (lf 6789167521225479897124) (lf 1958065) (lf 1958065))) (node (node (lf 1220629) (lf 1117002668079775816) (lf 1220629) (lf 1220629)) (node (lf 35738356244535) (lf 116553870213178) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526963769429) (lf 6124994653782087483412) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162371) (lf 7674728333653995716650) (lf 3162371) (lf 3162371))) (node (node (lf 4228112407) (lf 139646432968732) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167501956) (lf 1053959967663112256) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 140202699612367) (lf 7453367392674450538516) (lf 140202699612367) (lf 140202699612367)) (lf 3260721)) (node (node (lf 1035927981531652230) (lf 918844280247222312) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921869) (lf 9150539935839179931724) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577847527) (lf 7305631313796454940698) (lf 16577847527) (lf 16577847527)) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 3506539) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 1144031961552699432) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 9150639019429028773972) (lf 7449747535) (lf 7449747535)) (node (lf 1876169) (lf 7305649331493499338784) (lf 1876169) (lf 1876169))) (node (node (lf 1433745) (lf 100064618348598) (lf 1433745) (lf 1433745)) (node (lf 93696104730989123407855638) (lf 963870381587251254) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 972894631594852500) (lf 6125039685380314759180) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147479) (lf 7674728330355460833316) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214780949) (lf 1117015862219309152) (lf 2214780949) (lf 2214780949)) (node (lf 4362592289) (lf 1117009263874179130) (lf 4362592289) (lf 4362592289)) (node (lf 1117015867454570708) (lf 7969687075554907602964) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3162383) (lf 8781623053369664536624) (lf 3162383) (lf 3162383))) (node (node (lf 10805821584) (lf 1117019159478976540) (lf 10805821584) (lf 10805821584)) (node (lf 1646665) (lf 1144040757645852736) (lf 1646665) (lf 1646665)) (node (lf 123710025113761) (lf 7231844335302459260950) (lf 123710025113761) (lf 123710025113761)) (lf 3178821))) (node (node (node (lf 303109) (lf 3408249) (lf 303109) (lf 303109)) (node (lf 7449468967) (lf 900819985864507436) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 9150612004428334268512) (lf 16040845519) (lf 16040845519)) (node (lf 130857656139946) (lf 7231952427191074488352) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5435957261) (lf 116557292929088) (lf 5435957261) (lf 5435957261)) (node (lf 135801968320663) (lf 8265042165009354391606) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653084887) (lf 7969741114352389636108) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577650871) (lf 7231952430489609371686) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 136347495235612) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 981894675969933376) (lf 15235375299) (lf 15235375299)) (node (lf 120410684874907) (lf 7674584206371291693076) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293467) (lf 7674755362948341383224) (lf 3293467) (lf 3293467))) (node (node (lf 15235080355) (lf 139646432804904) (lf 15235080355) (lf 15235080355)) (node (lf 14564270279) (lf 9371900862525073948744) (lf 14564270279) (lf 14564270279)) (node (lf 15369789635) (lf 8781442895090918227990) (lf 15369789635) (lf 15369789635)) (lf 3342667))) (node (node (node (lf 335877) (lf 126450682527755) (lf 335877) (lf 335877)) (node (lf 91880723694654925561987088) (lf 918844280247222316) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085556881) (lf 6272559594774731063308) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718439) (lf 7969903254934091546656) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812111379) (lf 139646432968715) (lf 1812111379) (lf 1812111379)) (node (lf 8120705081) (lf 9371909859828724056118) (lf 8120705081) (lf 8120705081)) (node (lf 9076798002144061472918) (lf 7674674273965792755724) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140203773386943) (lf 7969930279830390702118) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1279039888305635348) (lf 136347495383068) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 112713432342661) (lf 963886874261880896) (lf 112713432342661) (lf 112713432342661)) (node (lf 105785658228184424395685918) (lf 7231916391796985692180) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162411) (lf 8781541999571487998020) (lf 3162411) (lf 3162411))) (node (node (lf 10846928735012546469922) (lf 139646432919592) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 129206375243971) (lf 9150593976835685220424) (lf 129206375243971) (lf 129206375243971)) (node (lf 15369543845) (lf 8191246163922941165590) (lf 15369543845) (lf 15369543845)) (lf 3539285))) (node (node (node (lf 42334217805837) (lf 126452897726504) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466517) (lf 981902372551442476) (lf 1466517) (lf 1466517)) (node (lf 14430134467) (lf 7231799293808627335180) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 7969759141945038684196) (lf 974947) (lf 974947))) (node (node (lf 14295408773) (lf 1008922873824018516) (lf 14295408773) (lf 14295408773)) (node (lf 69823216705591) (lf 126450682822714) (lf 69823216705591) (lf 69823216705591)) (node (lf 8120901717) (lf 7010438369321756573716) (lf 8120901717) (lf 8120901717)) (node (lf 3260675) (lf 7010591507102250238000) (lf 3260675) (lf 3260675))) (node (node (lf 10805829783) (lf 1026930672914726940) (lf 10805829783) (lf 10805829783)) (node (lf 56630687883331) (lf 1026940568519524416) (lf 56630687883331) (lf 56630687883331)) (node (lf 9371954918371161194702) (lf 7969885233938512265236) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3408183)) (node (node (lf 3288670247) (lf 1008916274136809512) (lf 3288670247) (lf 3288670247)) (node (lf 12248998395249496195084) (lf 9150593979034708475980) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16577781927) (lf 6125057707475405668378) (lf 16577781927) (lf 16577781927)) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3506533) (lf 155653) (lf 155653)) (node (lf 10920724719606218145828) (lf 1144024264971190312) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 112713566560397) (lf 8265105231896812109908) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805726941383) (lf 7453250302382673575962) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 79174300680324) (lf 139647037456424) (lf 79174300680324) (lf 79174300680324)) (node (lf 1351829) (lf 1026940568519524396) (lf 1351829) (lf 1351829)) (node (lf 1744981) (lf 6051225687487578062860) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 7674638258362913259556) (lf 679987) (lf 679987))) (node (node (lf 5838725143) (lf 1035945571099918422) (lf 5838725143) (lf 5838725143)) (node (lf 140200551833775) (lf 954873077803057210) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709622509781) (lf 7969669061156398088212) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178761) (lf 7969822198936891752496) (lf 3178761) (lf 3178761))) (node (node (lf 14966579355) (lf 1117009263874179100) (lf 14966579355) (lf 14966579355)) (node (lf 12027736550504854511682) (lf 1026943867054456896) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9371950412022486253726) (lf 8191291198819703324692) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3440955))) (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (node (lf 1351104630041640972) (lf 1144034160575987752) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 8634085150467459645526) (lf 7449731143) (lf 7449731143)) (node (lf 61030076604459) (lf 6789149504627947126816) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302663) (lf 1053942377423388726) (lf 1302663) (lf 1302663)) (node (lf 105015777091735) (lf 954863182198341686) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 7305631306099873546252) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 6494019617145101828134) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959255) (lf 1117021359777448042) (lf 5972959255) (lf 5972959255)) (node (lf 4765294659) (lf 1117012562409111610) (lf 4765294659) (lf 4765294659)) (node (lf 52232909905947) (lf 7010483405318030360596) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326223) (lf 8781505964177399201848) (lf 3326223) (lf 3326223))) (node (node (lf 15033704592) (lf 4295327784) (lf 15033704592) (lf 15033704592)) (node (lf 5973286983) (lf 8412634141893413404744) (lf 5973286983) (lf 5973286983)) (node (lf 1013431976446263456) (lf 6125057705276382412822) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227975))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 16040468655) (lf 109955995140140) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502292496) (lf 9150621013826612281444) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 69826438324327) (lf 8191183119025716002848) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436088337) (lf 123154631229504) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651826838) (lf 9371846809433940754486) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631495) (lf 7453250294686092181516) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130745) (lf 8191183122324250886182) (lf 16712130745) (lf 16712130745))) (node (node (lf 85232590831888008332066826) (lf 123151745122332) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 1117002666804314176) (lf 55530505183301) (lf 55530505183301)) (node (lf 999919527894007962) (lf 7231871355800711905300) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490077) (lf 8191327247407931654200) (lf 3490077) (lf 3490077))) (node (node (lf 55528357437477) (lf 963870381587218472) (lf 55528357437477) (lf 55528357437477)) (node (lf 972891882211819716) (lf 9150548940839411433544) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15772442819) (lf 7969822184643240591382) (lf 15772442819) (lf 15772442819)) (lf 3539277))) (node (node (node (lf 1188989886728896516) (lf 100064618266664) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 1466419) (lf 1026930672914726956) (lf 1466419) (lf 1466419)) (node (lf 8265082710607389065360) (lf 7305577262904345001996) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140203773485287) (lf 6494001601647080685604) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14161191059) (lf 963880280748900424) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 9150611981338590085174) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426882133) (lf 7969876222341210996748) (lf 66526426882133) (lf 66526426882133)) (node (lf 1148553160883421374) (lf 7969786166841337839658) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2214846491) (lf 117653516058652) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311429) (lf 1053958868151468096) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025195679) (lf 7231952420594004721684) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326251) (lf 7969930297422576746566) (lf 3326251) (lf 3326251))) (node (node (lf 100617059360931) (lf 119852807749672) (lf 100617059360931) (lf 100617059360931)) (node (lf 8043708269824413548682) (lf 9371972920119112007752) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61029808136231) (lf 8781623039076013375510) (lf 61029808136231) (lf 61029808136231)) (lf 3359067)))) (node (node (node (node (lf 286731) (lf 3424615) (lf 286731) (lf 286731)) (node (lf 90068884478223274941366282) (lf 1008922871206674472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362968260748) (lf 8412724220483030745172) (lf 114362968260748) (lf 114362968260748)) (node (lf 9076870067985174806694) (lf 7674674281662374150170) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253969) (lf 9328656428) (lf 253969) (lf 253969)) (node (lf 34638441930775) (lf 1117018059967332396) (lf 34638441930775) (lf 34638441930775)) (node (lf 1531272257522401300) (lf 7010456379322219577356) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023603) (lf 7305739405685070168100) (lf 2023603) (lf 2023603))) (node (node (lf 118209782145171) (lf 1144031961552699403) (lf 118209782145171) (lf 118209782145171)) (node (lf 139650796011678) (lf 1026930672914726970) (lf 139650796011678) (lf 139650796011678)) (node (lf 136904298930391) (lf 6125012668180596998164) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326217) (lf 7674728336952530599984) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 1117012562409111580) (lf 1318945) (lf 1318945)) (node (lf 127008023044291) (lf 1144037459110920256) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332689952801) (lf 6789095455934860443670) (lf 53332689952801) (lf 53332689952801)) (lf 3162431))) (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 1117018059967332392) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 9150639020528540401750) (lf 14966989007) (lf 14966989007)) (node (lf 1630363545428901930) (lf 6789167519026456641568) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695903) (lf 9328656442) (lf 1695903) (lf 1695903)) (node (lf 135802102669463) (lf 1026920777310011446) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 7010501415318493364236) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130775) (lf 7231916401692590342182) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825475605) (lf 2953117724) (lf 3825475605) (lf 3825475605)) (node (lf 13624713411) (lf 1117019159478976570) (lf 13624713411) (lf 13624713411)) (node (lf 1558297154224275482) (lf 7674566191972782178324) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227927) (lf 7969876246530466807864) (lf 3227927) (lf 3227927))) (node (node (lf 2886000675) (lf 117653515894824) (lf 2886000675) (lf 2886000675)) (node (lf 5973352521) (lf 7896161336625625464904) (lf 5973352521) (lf 5973352521)) (node (lf 7181475939) (lf 7010501420816051503126) (lf 7181475939) (lf 7181475939)) (lf 3408201))) (node (node (node (lf 11074183301) (lf 9060024331) (lf 11074183301) (lf 11074183301)) (node (lf 12819226791) (lf 119852807749676) (lf 12819226791) (lf 12819226791)) (node (lf 14027448525) (lf 9372063008604333998182) (lf 14027448525) (lf 14027448525)) (node (lf 13503584176538449985582) (lf 7305793446681575456800) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14026940557) (lf 126452897726528) (lf 14026940557) (lf 14026940557)) (node (lf 4362543159) (lf 9150503894947532996662) (lf 4362543159) (lf 4362543159)) (node (lf 122609976533143) (lf 7010555458514021908492) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800639) (lf 7305793449980110340134) (lf 8523800639) (lf 8523800639))) (node (node (lf 119857371897994) (lf 900819985864507420) (lf 119857371897994) (lf 119857371897994)) (node (lf 97926681079912863791333380) (lf 981896874993221696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69825498701911) (lf 7969741118750436147220) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211559) (lf 7969876249829001691198) (lf 3211559) (lf 3211559))) (node (node (lf 15369281669) (lf 1116992771199516712) (lf 15369281669) (lf 15369281669)) (node (lf 99740291179273090748661770) (lf 8486484168583169130568) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 195719848542276) (lf 7305793441184017317910) (lf 195719848542276) (lf 195719848542276)) (lf 3293521))) (node (node (node (lf 352267) (lf 9328656424) (lf 352267) (lf 352267)) (node (lf 1466515) (lf 954875276826345516) (lf 1466515) (lf 1466515)) (node (lf 5704933443) (lf 8191020978444014092300) (lf 5704933443) (lf 5704933443)) (node (lf 140203773452463) (lf 7453232293481722200100) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013756563) (lf 1035937872303685643) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814563866) (lf 9372062982216054931510) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 5973401673) (lf 5682272796012252938260) (lf 5973401673) (lf 5973401673)) (node (lf 991329) (lf 8191183124523274141738) (lf 991329) (lf 991329))) (node (node (lf 2080595991) (lf 126450682822684) (lf 2080595991) (lf 2080595991)) (node (lf 8412634141899923931268) (lf 1008923970718318656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140202833862863) (lf 7969849205141493235732) (lf 140202833862863) (lf 140202833862863)) (lf 3522861)) (node (node (lf 819750800901554310) (lf 128649974513704) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 9150639012831959007304) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911075) (lf 6789122479731647971354) (lf 16040911075) (lf 16040911075)) (lf 3490139)))) (node (node (node (node (lf 9518817198302440800260) (lf 3391851) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 128654538793098) (lf 981902372551442472) (lf 128654538793098) (lf 128654538793098)) (node (lf 5436465227) (lf 9371954912317672259668) (lf 5436465227) (lf 5436465227)) (node (lf 2040039) (lf 6493992592248802672672) (lf 2040039) (lf 2040039))) (node (node (lf 1187979) (lf 128651921014828) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 1144050653250650156) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 7969687071156861091852) (lf 119311307415701) (lf 119311307415701)) (node (lf 135255098540210) (lf 7969849213937586257956) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 963870385950048390) (lf 1035951066443415563) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738356228145) (lf 1144024264971190330) (lf 35738356228145) (lf 35738356228145)) (node (lf 136904298930377) (lf 7231817312605183361044) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260685) (lf 8781541988576371720240) (lf 3260685) (lf 3260685))) (node (node (lf 53328528777233) (lf 1117015860944044060) (lf 53328528777233) (lf 53328528777233)) (node (lf 8486466154191170060422) (lf 1144039658134208576) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 12986944728738332016672) (lf 6493974572352735019030) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3408193))) (node (node (node (lf 1089541) (lf 3539315) (lf 1089541) (lf 1089541)) (node (lf 4228243499) (lf 1117021358502264872) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 9150621008329054142554) (lf 16040714443) (lf 16040714443)) (node (lf 131407411765419) (lf 7305703374689027883040) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 139277) (lf 136348770959418) (lf 139277) (lf 139277)) (node (lf 105015642742935) (lf 1144014369366474806) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748167) (lf 6789149493632830849036) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783927) (lf 8191147093527231856678) (lf 17114783927) (lf 17114783927))) (node (node (lf 466977) (lf 123151745089564) (lf 466977) (lf 466977)) (node (lf 14161600707) (lf 918844280247222336) (lf 14161600707) (lf 14161600707)) (node (lf 122610245066955) (lf 6272631656766815633428) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 7969885253729721565240) (lf 3195163) (lf 3195163))) (node (node (lf 15235063971) (lf 126450682658856) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 8486457146985404858440) (lf 13490512069) (lf 13490512069)) (node (lf 7181459523) (lf 6494019608349008805910) (lf 7181459523) (lf 7181459523)) (lf 3244363))) (node (node (node (lf 1237127) (lf 4295196683) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 128649974513708) (lf 1450033) (lf 1450033)) (node (lf 14027432137) (lf 5903624713299868942348) (lf 14027432137) (lf 14027432137)) (node (lf 17114718443) (lf 7674737335355692335136) (lf 17114718443) (lf 17114718443))) (node (node (lf 936845490254913676) (lf 136347495432203) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 8120639543) (lf 9371900852629469298742) (lf 8120639543) (lf 8120639543)) (node (lf 8191327264458147414166) (lf 7231952416195958210572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310388959) (lf 8191246172719034187814) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 18143888236557) (lf 1144014369366392860) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182403) (lf 1053954470104891456) (lf 125908377182403) (lf 125908377182403)) (node (lf 69825364451359) (lf 7231889370199221420052) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326247) (lf 7674737355146901635140) (lf 3326247) (lf 3326247))) (node (node (lf 56628003282983) (lf 125351036928040) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410416455883) (lf 8412724213885960978504) (lf 120410416455883) (lf 120410416455883)) (node (lf 15369789637) (lf 8191237156723686408214) (lf 15369789637) (lf 15369789637)) (lf 3424597))) (node (node (node (lf 1400971) (lf 119855827861544) (lf 1400971) (lf 1400971)) (node (lf 12416606373) (lf 1117004865827602476) (lf 12416606373) (lf 12416606373)) (node (lf 14295916739) (lf 6051207673089068548108) (lf 14295916739) (lf 14295916739)) (node (lf 16040730801) (lf 7010528450110397169700) (lf 16040730801) (lf 16040730801))) (node (node (lf 5704491029) (lf 1144024265575612488) (lf 5704491029) (lf 5704491029)) (node (lf 69823350956091) (lf 117653516058682) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288981) (lf 6272568606372032331796) (lf 6510288981) (lf 6510288981)) (node (lf 3187075) (lf 7674737340853250474026) (lf 3187075) (lf 3187075))) (node (node (lf 6375596055) (lf 954873077803057180) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 1117010363385823296) (lf 1630279) (lf 1630279)) (node (lf 140202699612319) (lf 7674728321559367811092) (lf 140202699612319) (lf 140202699612319)) (lf 3309873)) (node (node (lf 8486322024707295297670) (lf 954873077803057192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 8265105227498765598796) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911047) (lf 7674566195271317061658) (lf 16040911047) (lf 16040911047)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 1008926169741606952) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 9372062998708729348180) (lf 5302214727) (lf 5302214727)) (node (lf 16711983305) (lf 7969732118148251156512) (lf 16711983305) (lf 16711983305))) (node (node (lf 1695889) (lf 100064886784054) (lf 1695889) (lf 1695889)) (node (lf 93696104703966975552176150) (lf 1035927976698921014) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 117112082825364) (lf 6272613637970259607564) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147447) (lf 7674737337554715590692) (lf 8121147447) (lf 8121147447))) (node (node (lf 188437) (lf 1053968763756265483) (lf 188437) (lf 188437)) (node (lf 35737953509409) (lf 1144030862041055290) (lf 35737953509409) (lf 35737953509409)) (node (lf 1117012018962530504) (lf 6051252713483388846100) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3211535) (lf 7231979461982978293816) (lf 3211535) (lf 3211535))) (node (node (lf 123156108132496) (lf 1117021358502264860) (lf 123156108132496) (lf 123156108132496)) (node (lf 44535120453701) (lf 1117021358502264896) (lf 44535120453701) (lf 44535120453701)) (node (lf 123709622460577) (lf 7305631311597431685142) (lf 123709622460577) (lf 123709622460577)) (lf 3195205))) (node (node (node (lf 565253) (lf 3424633) (lf 565253) (lf 565253)) (node (lf 7449600047) (lf 1116992771199516716) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 8634112177562782056544) (lf 1712209) (lf 1712209)) (node (lf 130857655943338) (lf 7305739403486046912544) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 270353) (lf 117656804573248) (lf 270353) (lf 270353)) (node (lf 7010591510958326464662) (lf 8412616117599299239990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881943) (lf 8191102043237306908684) (lf 122610110881943) (lf 122610110881943)) (node (lf 9372063017957162926262) (lf 7305739406784581795878) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 50031738724379) (lf 139646432772124) (lf 50031738724379) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 1008916274136809536) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122060489244874) (lf 8191093040436098662420) (lf 122060489244874) (lf 122060489244874)) (node (lf 3375389) (lf 8781560007372927746104) (lf 3375389) (lf 3375389))) (node (node (lf 12013887651) (lf 100059450884136) (lf 12013887651) (lf 12013887651)) (node (lf 119311039013061) (lf 8043744296414825070664) (lf 119311039013061) (lf 119311039013061)) (node (lf 15369789603) (lf 7010591492808599076886) (lf 15369789603) (lf 15369789603)) (lf 3375437))) (node (node (node (lf 598021) (lf 136347495137291) (lf 598021) (lf 598021)) (node (lf 11215841098488869093392) (lf 954873077803057196) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027432081) (lf 6493920523659648335884) (lf 14027432081) (lf 14027432081)) (node (lf 16040911055) (lf 7969930276531855818784) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 139647305891904) (lf 1812127763) (lf 1812127763)) (node (lf 8120639529) (lf 8634058111277509328950) (lf 8120639529) (lf 8120639529)) (node (lf 9076798001593970114710) (lf 7969822179145682452492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204243271902) (lf 8191291208715307974694) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1279039888305635340) (lf 139646432919580) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125908377215173) (lf 981901273039798336) (lf 125908377215173) (lf 125908377215173)) (node (lf 105785658223678075989245982) (lf 7305703368091958116372) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195179) (lf 7969903274725300846660) (lf 3195179) (lf 3195179))) (node (node (lf 10847144907794660253730) (lf 109955995140136) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 129207314784459) (lf 9371954905720602493000) (lf 129207314784459) (lf 129207314784459)) (node (lf 125909249589412) (lf 7674755344256643710998) (lf 125909249589412) (lf 125909249589412)) (lf 3359063))) (node (node (node (lf 80999653353768227677749252) (lf 126453166161960) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12013838485) (lf 1008923970718318636) (lf 12013838485) (lf 12013838485)) (node (lf 14430134419) (lf 7453160222693544607756) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 6789194542823244169252) (lf 974931) (lf 974931))) (node (node (lf 116558232961156) (lf 1035944469373550603) (lf 116558232961156) (lf 116558232961156)) (node (lf 96111964126363120197550110) (lf 128649974513722) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526963769417) (lf 7231799298206673846292) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 7231952435987167510576) (lf 3318163) (lf 3318163))) (node (node (lf 12819112095) (lf 1035937872303685660) (lf 12819112095) (lf 12819112095)) (node (lf 12027664488512367419458) (lf 1035947767908483136) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 8265145767599913156766) (lf 8191246162823429537812) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3424567)) (node (node (lf 3825541159) (lf 1026930672914726952) (lf 3825541159) (lf 3825541159)) (node (lf 1495239061920104460) (lf 9150611993433217990732) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15503777959) (lf 6493992588950267789338) (lf 15503777959) (lf 15503777959)) (lf 3375461))))) (node (node (node (node (node (lf 286725) (lf 3539301) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 1053954470104891432) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 9150548947436481200212) (lf 114912724033677) (lf 114912724033677)) (node (lf 135805726941351) (lf 6789194537325686030362) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 918813498284261508) (lf 139646432772107) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101167016476820) (lf 1117012562409111596) (lf 101167016476820) (lf 101167016476820)) (node (lf 1531272257522516036) (lf 6125012663782550487052) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1666396739890462770) (lf 7969786163542802956324) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5838921751) (lf 1035945568885194763) (lf 5838921751) (lf 5838921751)) (node (lf 140200551833759) (lf 963880277192015930) (lf 140200551833759) (lf 140200551833759)) (node (lf 119311441764553) (lf 8191029990041315360788) (lf 119311441764553) (lf 119311441764553)) (node (lf 3211529) (lf 8781478938181588418608) (lf 3211529) (lf 3211529))) (node (node (lf 12819095703) (lf 1008923970718318620) (lf 12819095703) (lf 12819095703)) (node (lf 118211393167559) (lf 1035951066443415616) (lf 118211393167559) (lf 118211393167559)) (node (lf 1843297) (lf 8191327227616722354196) (lf 1843297) (lf 1843297)) (lf 3473723))) (node (node (node (lf 1204363) (lf 3342703) (lf 1204363) (lf 1204363)) (node (lf 1351106279510409228) (lf 1035951066443415592) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449862223) (lf 9150593984532266614870) (lf 7449862223) (lf 7449862223)) (node (lf 58830516477995) (lf 7231871362397781671968) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1433735) (lf 1053942377691824182) (lf 1433735) (lf 1433735)) (node (lf 135802505339063) (lf 963870381587300406) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232641470535) (lf 7674566187574735667212) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986667575) (lf 6789167522324991524902) (lf 7986667575) (lf 7986667575))) (node (node (lf 466967) (lf 1144050653854679160) (lf 466967) (lf 466967)) (node (lf 5033730115) (lf 1117015860944044090) (lf 5033730115) (lf 5033730115)) (node (lf 52232909840411) (lf 7231844334202947633172) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 7305793459875714990136) (lf 3227925) (lf 3227925))) (node (node (lf 1335331) (lf 109955994976296) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 8486421118188385828936) (lf 48933703852101) (lf 48933703852101)) (node (lf 123709555343520) (lf 6272631657866327261206) (lf 123709555343520) (lf 123709555343520)) (lf 3260743))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 11745452199) (lf 112155286831148) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502259728) (lf 9150639028225121796196) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 61030076833839) (lf 8781478929385495396384) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5436219409) (lf 125353386082368) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 7822338321638029361206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631447) (lf 7674611223571009454092) (lf 122609976631447) (lf 122609976631447)) (node (lf 16711884985) (lf 8781478932684030279718) (lf 16711884985) (lf 16711884985))) (node (node (lf 85232590957989897410068490) (lf 136347495268380) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042054213) (lf 1144024264971190336) (lf 55531042054213) (lf 55531042054213)) (node (lf 1826911) (lf 7305658332095684329492) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 8781623057767711047736) (lf 3522845) (lf 3522845))) (node (node (lf 10773096719422698307588) (lf 981884780365135912) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1663051) (lf 9371909869724328706120) (lf 1663051) (lf 1663051)) (node (lf 15772442787) (lf 8191183113528157863958) (lf 15772442787) (lf 15772442787)) (lf 3178833))) (node (node (node (lf 1138699) (lf 100059182333963) (lf 1138699) (lf 1138699)) (node (lf 3959873587) (lf 1035937872303685676) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 7453151215494289850380) (lf 1728595) (lf 1728595)) (node (lf 140203773485263) (lf 6789149506826970382372) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10403111059) (lf 1008916276754251848) (lf 10403111059) (lf 10403111059)) (node (lf 32439015923739) (lf 8634112154473037873206) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973401685) (lf 7969885229540465754124) (lf 5973401685) (lf 5973401685)) (node (lf 1040505) (lf 7305739408983605051434) (lf 1040505) (lf 1040505))) (node (node (lf 2214846487) (lf 119852807749660) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182341) (lf 1117009263874179136) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025162959) (lf 7305739396888977145876) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440941) (lf 8191291226307494019142) (lf 3440941) (lf 3440941))) (node (node (lf 127005338427555) (lf 123151745286184) (lf 127005338427555) (lf 127005338427555)) (node (lf 8634004080183119200394) (lf 8634112164368642523208) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13208400242012121219142) (lf 6051252716781923729434) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391835)))) (node (node (node (node (lf 548875) (lf 3457383) (lf 548875) (lf 548875)) (node (lf 90068884532267569981440010) (lf 1026937269984591912) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713499443340) (lf 8486511196778003169364) (lf 112713499443340) (lf 112713499443340)) (node (lf 1892581) (lf 7969822186842263846938) (lf 1892581) (lf 1892581))) (node (node (lf 647185) (lf 109960223064108) (lf 647185) (lf 647185)) (node (lf 31339772698647) (lf 1053968763756265516) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530437) (lf 7231817308207136849932) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859795) (lf 7453313358275015016484) (lf 1859795) (lf 1859795))) (node (node (lf 118209782210711) (lf 1035947767908483083) (lf 118209782210711) (lf 118209782210711)) (node (lf 139650795946142) (lf 1035937872303685690) (lf 139650795946142) (lf 139650795946142)) (node (lf 123709622493385) (lf 6272586620770541846548) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178765) (lf 7969876242132420296752) (lf 3178765) (lf 3178765))) (node (node (lf 35736342749213) (lf 1026943867054456860) (lf 35736342749213) (lf 35736342749213)) (node (lf 127008023109831) (lf 1035953265466703936) (lf 127008023109831) (lf 127008023109831)) (node (lf 6510338081) (lf 7010456384819777716246) (lf 6510338081) (lf 6510338081)) (lf 3277119))) (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 1144039658134208552) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 9372062999808240975958) (lf 16040730831) (lf 16040730831)) (node (lf 1630361895557480490) (lf 7969759139746015428640) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695919) (lf 109960491499578) (lf 1695919) (lf 1695919)) (node (lf 105015642841255) (lf 1035927976698970166) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151126) (lf 7674584201973245181964) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 7305703377987562766374) (lf 16712130743) (lf 16712130743))) (node (node (lf 5972959253) (lf 100059182333980) (lf 5972959253) (lf 5972959253)) (node (lf 14161584323) (lf 1144040757645852730) (lf 14161584323) (lf 14161584323)) (node (lf 1558297154224209946) (lf 7969714097152671875092) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277079) (lf 8781532985775163473976) (lf 3277079) (lf 3277079))) (node (node (lf 11208532131) (lf 119852807585832) (lf 11208532131) (lf 11208532131)) (node (lf 12101460473106039095364) (lf 8043735289215570313288) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7181492323) (lf 7969732112650693017622) (lf 7181492323) (lf 7181492323)) (lf 3490121))) (node (node (node (lf 13221666949) (lf 126452897726475) (lf 13221666949) (lf 13221666949)) (node (lf 16040452263) (lf 123151745286188) (lf 16040452263) (lf 16040452263)) (node (lf 14027448521) (lf 9372063010803357253738) (lf 14027448521) (lf 14027448521)) (node (lf 13503584176538181550126) (lf 7674728328156437577760) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879587985) (lf 126450682822667) (lf 11879587985) (lf 11879587985)) (node (lf 66524816023607) (lf 8265096208204882935862) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804653068439) (lf 7305703363693911605260) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523735103) (lf 7674728331454972461094) (lf 8523735103) (lf 8523735103))) (node (node (lf 119857170497674) (lf 1008906378532012060) (lf 119857170497674) (lf 119857170497674)) (node (lf 117111478853827) (lf 1008918473160097856) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690001951) (lf 8191102047635353419796) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227943) (lf 7674737351848366751806) (lf 3227943) (lf 3227943))) (node (node (lf 125355399856260) (lf 1144014369366392872) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385855918090) (lf 8634058121173113978952) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 195719848542244) (lf 7453367393773962166294) (lf 195719848542244) (lf 195719848542244)) (lf 3342673))) (node (node (node (lf 614411) (lf 109960223064104) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 963882476215304236) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 8781316788803793485836) (lf 6107619411) (lf 6107619411)) (node (lf 9372022478413690945710) (lf 7969741127546529169444) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161240211) (lf 1053952273296474184) (lf 14161240211) (lf 14161240211)) (node (lf 1414162721943142426) (lf 109955995140154) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8120901719) (lf 5903633724897170210836) (lf 8120901719) (lf 8120901719)) (node (lf 991297) (lf 7969849217236121141290) (lf 991297) (lf 991297))) (node (node (lf 4228112411) (lf 128649974513692) (lf 4228112411) (lf 4228112411)) (node (lf 8412670170696942895236) (lf 1026938369496236096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140202833862815) (lf 8191210134026410508308) (lf 140202833862815) (lf 140202833862815)) (lf 3178801)) (node (node (lf 1035923583015338118) (lf 136347495432232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 9371999941716876279880) (lf 1679437) (lf 1679437)) (node (lf 15504007367) (lf 7010483408616565243930) (lf 15504007367) (lf 15504007367)) (lf 3539291)))) (node (node (node (node (lf 1106053) (lf 3441003) (lf 1106053) (lf 1106053)) (node (lf 128654337392778) (lf 1008923970718318632) (lf 128654337392778) (lf 128654337392778)) (node (lf 5436465223) (lf 9150611997831264501844) (lf 5436465223) (lf 5436465223)) (node (lf 1892553) (lf 6789140497428692369440) (lf 1892553) (lf 1892553))) (node (node (lf 1187975) (lf 136348770959404) (lf 1187975) (lf 1187975)) (node (lf 65425170161703) (lf 900819985864540214) (lf 65425170161703) (lf 65425170161703)) (node (lf 118761551708356) (lf 8191048000041778364428) (lf 118761551708356) (lf 118761551708356)) (node (lf 2023543) (lf 8191210142822503530532) (lf 2023543) (lf 2023543))) (node (node (lf 963870386419851398) (lf 1117015861950873696) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35738356228129) (lf 1117004865827602490) (lf 35738356228129) (lf 35738356228129)) (node (lf 9150593986187843240136) (lf 7305604288900155785236) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3293453) (lf 7969903263730184568880) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293661) (lf 1144037459110920220) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486466157489772093574) (lf 1053968763756265536) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123710025179345) (lf 6789122477532624715798) (lf 123710025179345) (lf 123710025179345)) (lf 3522881))) (node (node (node (lf 106501) (lf 3252619) (lf 106501) (lf 106501)) (node (lf 7449468971) (lf 1144050653250650152) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 9150639022727563657306) (lf 14966972615) (lf 14966972615)) (node (lf 129207851638955) (lf 7969786161343779700768) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 2214731789) (lf 109960223064128) (lf 2214731789) (lf 2214731789)) (node (lf 135802505322663) (lf 7527172402059630149686) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748119) (lf 7305658327697637818380) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 8781442903887011250214) (lf 16577781975) (lf 16577781975))) (node (node (lf 729121) (lf 125351036780572) (lf 729121) (lf 729121)) (node (lf 15235342531) (lf 954873077803057216) (lf 15235342531) (lf 15235342531)) (node (lf 122610245066907) (lf 6493992585651732906004) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 8191246182614638837816) (lf 3244315) (lf 3244315))) (node (node (lf 11476983971) (lf 128649974349864) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013063) (lf 8634031099575349706824) (lf 119311039013063) (lf 119311039013063)) (node (lf 15504023779) (lf 7969759134248457289750) (lf 15504023779) (lf 15504023779)) (lf 3260747))) (node (node (node (lf 1368199) (lf 9328656412) (lf 1368199) (lf 1368199)) (node (lf 26941189365801) (lf 136347495432236) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912724066449) (lf 6051198665889813790732) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040943823) (lf 7969885240535582031904) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 136348770959424) (lf 1204243) (lf 1204243)) (node (lf 4362543145) (lf 8634040096878999814198) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002144061571222) (lf 7305739392490930634764) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310388927) (lf 8781541983078813581350) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 15944730714125) (lf 4295442460) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747322053) (lf 1117004865827602496) (lf 117111747322053) (lf 117111747322053)) (node (lf 105784551419033653416149022) (lf 7969759133148945661972) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408169) (lf 7969885260326791331908) (lf 3408169) (lf 3408169))) (node (node (lf 56628540153895) (lf 128649974464552) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509478091) (lf 8486511190180933402696) (lf 129206509478091) (lf 129206509478091)) (node (lf 15369789605) (lf 7674737329858134196246) (lf 15369789605) (lf 15369789605)) (lf 3473749))) (node (node (node (lf 1663115) (lf 123154362794024) (lf 1663115) (lf 1663115)) (node (lf 12416606357) (lf 1008922871206674476) (lf 12416606357) (lf 12416606357)) (node (lf 14295916691) (lf 6272568601973985820684) (lf 14295916691) (lf 14295916691)) (node (lf 1712305) (lf 7453250307880231714852) (lf 1712305) (lf 1712305))) (node (node (lf 10182981046450943836164) (lf 1035940071326973963) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 69823350956087) (lf 123151745286202) (lf 69823350956087) (lf 69823350956087)) (node (lf 66526426865737) (lf 6493929535256949604372) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 8781541985277836836906) (lf 3195139) (lf 3195139))) (node (node (lf 6375858207) (lf 981894675969933340) (lf 6375858207) (lf 6375858207)) (node (lf 56630151028807) (lf 1144031961552699456) (lf 56630151028807) (lf 56630151028807)) (node (lf 140202699579599) (lf 8781532965983954173972) (lf 140202699579599) (lf 140202699579599)) (lf 3326257)) (node (node (lf 26940786663461) (lf 963880277192015912) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 9150548943038434689100) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 7969714100451206758426) (lf 16040911015) (lf 16040911015)) (lf 3342687)))) (node (node (node (node (lf 1597573) (lf 3244399) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 1026940568519524392) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 8265123247394833252438) (lf 6375989323) (lf 6375989323)) (node (lf 2040009) (lf 8781388857392947822624) (lf 2040009) (lf 2040009))) (node (node (lf 1302667) (lf 900819990092513334) (lf 1302667) (lf 1302667)) (node (lf 101717107957927) (lf 1053942375476838454) (lf 101717107957927) (lf 101717107957927)) (node (lf 118761551593620) (lf 6789122472035066576908) (lf 118761551593620) (lf 118761551593620)) (node (lf 8523800679) (lf 7969885242734605287460) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825393685) (lf 1117019159478976523) (lf 3825393685) (lf 3825393685)) (node (lf 4362477601) (lf 1008923970718318650) (lf 4362477601) (lf 4362477601)) (node (lf 1117015867454570696) (lf 6125039689778361270292) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3244303) (lf 7305766438277950718008) (lf 3244303) (lf 3244303))) (node (node (lf 15033704606) (lf 1144050653250650140) (lf 15033704606) (lf 15033704606)) (node (lf 48933166964805) (lf 1144042956669141056) (lf 48933166964805) (lf 48933166964805)) (node (lf 123709958062288) (lf 7674566193072293806102) (lf 123709958062288) (lf 123709958062288)) (lf 3227973))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 11879702699) (lf 109955995090988) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 9150621011627589025888) (lf 53331750395977) (lf 53331750395977)) (node (lf 129207784521898) (lf 7453313356075991760928) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 401425) (lf 119856096297024) (lf 401425) (lf 401425)) (node (lf 9076653869361651925158) (lf 8486403093894271664182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 6789167508031340363788) (lf 135804250415303) (lf 135804250415303)) (node (lf 2039929) (lf 7453313359374526644262) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 4295327772) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 1026930672914726976) (lf 1613893) (lf 1613893)) (node (lf 122060489244826) (lf 6272640663966070390804) (lf 122060489244826) (lf 122060489244826)) (node (lf 3391773) (lf 7969930289725995352120) (lf 3391773) (lf 3391773))) (node (node (lf 15235113123) (lf 100059853537320) (lf 15235113123) (lf 15235113123)) (node (lf 14027399365) (lf 8265105225299742343240) (lf 14027399365) (lf 14027399365)) (node (lf 15772475619) (lf 7231952421693516349462) (lf 15772475619) (lf 15772475619)) (lf 3440973))) (node (node (node (lf 335889) (lf 136348770959388) (lf 335889) (lf 335889)) (node (lf 11215908654132681342992) (lf 963880277192015916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206729) (lf 6789068428839538032652) (lf 15101206729) (lf 15101206729)) (node (lf 16040911023) (lf 8191327234213792120864) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 918844284475113544) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 9150566945342316298294) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 8781478918390379118604) (lf 1777753) (lf 1777753)) (node (lf 140204243271870) (lf 6789194546121779052586) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1279038238836817932) (lf 109955995140124) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111478853765) (lf 1008922871206674496) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025195735) (lf 7674638249566820237332) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244331) (lf 7969930296323065118788) (lf 3244331) (lf 3244331))) (node (node (lf 10847144912192706764834) (lf 112155286831144) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 129206509461699) (lf 8486529204579442917448) (lf 129206509461699) (lf 129206509461699)) (node (lf 1892455) (lf 7969903249436533407766) (lf 1892455) (lf 1892455)) (lf 3408215))) (node (node (node (lf 81000833945388945089052676) (lf 128652189450280) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515685) (lf 1026938369496236076) (lf 1515685) (lf 1515685)) (node (lf 14698569923) (lf 7674521151578461880332) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 7010555471708161441828) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 1117009263874179083) (lf 1237015) (lf 1237015)) (node (lf 96114251527134608856825886) (lf 136347495432250) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6510288969) (lf 7305586274501646270484) (lf 6510288969) (lf 6510288969)) (node (lf 3350935) (lf 7305739412282139934768) (lf 3350935) (lf 3350935))) (node (node (lf 14966595743) (lf 1117002666804314140) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106405347394) (lf 1053962166686400576) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 9371954918371161194654) (lf 7674755343157132083220) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3522871)) (node (node (lf 3288670245) (lf 1035937872303685672) (lf 3288670245) (lf 3288670245)) (node (lf 1495237412451287052) (lf 9150621000632472748108) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407143526599) (lf 6789140494130157486106) (lf 131407143526599) (lf 131407143526599)) (lf 3391845))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 548869) (lf 548869)) (node (lf 58827831877675) (lf 1117004865827602472) (lf 58827831877675) (lf 58827831877675)) (node (lf 114362968260804) (lf 9371909876321398472788) (lf 114362968260804) (lf 114362968260804)) (node (lf 131407143297191) (lf 8191147086930162090010) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112159850864778) (lf 9060220972) (lf 112159850864778) (lf 112159850864778)) (node (lf 1499191) (lf 1117015860944044076) (lf 1499191) (lf 1499191)) (node (lf 1531272257522515988) (lf 6272586616372495335436) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023651) (lf 7010591500505180471332) (lf 2023651) (lf 2023651))) (node (node (lf 10256777044239291965458) (lf 1117010363385823243) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 105015575691422) (lf 981894675969933370) (lf 105015575691422) (lf 105015575691422)) (node (lf 136903762043093) (lf 8781325800401094754324) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227913) (lf 7969849220534656024624) (lf 3227913) (lf 3227913))) (node (node (lf 14966579351) (lf 1117010363385823260) (lf 14966579351) (lf 14966579351)) (node (lf 127007486189767) (lf 1053965465221333056) (lf 127007486189767) (lf 127007486189767)) (node (lf 53332690018385) (lf 8781623037976501747732) (lf 53332690018385) (lf 53332690018385)) (lf 3506491))) (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 1117015860944044072) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 9150611998930776129622) (lf 14027448523) (lf 14027448523)) (node (lf 1630363545429098570) (lf 7305658338692754096160) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695879) (lf 1116992772206690358) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 981884780365217846) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427317907527) (lf 7969714092754625363980) (lf 65427317907527) (lf 65427317907527)) (node (lf 17114800375) (lf 7453250308979743342630) (lf 17114800375) (lf 17114800375))) (node (node (lf 729111) (lf 1144050653250650123) (lf 729111) (lf 729111)) (node (lf 5033746499) (lf 1117018059967332410) (lf 5033746499) (lf 5033746499)) (node (lf 50033349713947) (lf 7305631310497920057364) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 7453367412465659838520) (lf 3162391) (lf 3162391))) (node (node (lf 2617548835) (lf 112155286667304) (lf 2617548835) (lf 2617548835)) (node (lf 5436416069) (lf 8633995070778330677320) (lf 5436416069) (lf 5436416069)) (node (lf 1859683) (lf 6493992586751244533782) (lf 1859683) (lf 1859683)) (lf 3293511))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 12819226795) (lf 116553870213164) (lf 12819226795) (lf 12819226795)) (node (lf 114912858317001) (lf 9372063007504822370404) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826438291503) (lf 7969849211738563002400) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805715085) (lf 125351036977163) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 8412634131997808754742) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 7969759128750899150860) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905708208312) (lf 7231979452087373643814) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 86871821664394) (lf 100059450884124) (lf 86871821664394) (lf 86871821664394)) (node (lf 55531042086981) (lf 954875276826345536) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690034775) (lf 7453232284685629177876) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195173) (lf 7305793463174249873470) (lf 3195173) (lf 3195173))) (node (node (lf 10773348921001831055364) (lf 1026920777309929512) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 58829979623499) (lf 8265123239698251857992) (lf 58829979623499) (lf 58829979623499)) (node (lf 8634112179769926238370) (lf 8781478923887937257494) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211601))) (node (node (node (lf 106507) (lf 9060220968) (lf 106507) (lf 106507)) (node (lf 1499315) (lf 1117002666804314156) (lf 1499315) (lf 1499315)) (node (lf 5839167571) (lf 7674512144379207122956) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 7010510435711887654948) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013723795) (lf 1026930675532202056) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629418) (lf 9371981917422762115126) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510288983) (lf 7969930265536739541004) (lf 6510288983) (lf 6510288983)) (node (lf 1040481) (lf 7453313361573549899818) (lf 1040481) (lf 1040481))) (node (node (lf 4228128799) (lf 123151745286172) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172896167502018) (lf 1144030862041055296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 140202833862871) (lf 7674674278363839266836) (lf 140202833862871) (lf 140202833862871)) (node (lf 3457325) (lf 8781587036667273412678) (lf 3457325) (lf 3457325))) (node (node (lf 127005875298467) (lf 125351036977192) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478226456714) (lf 9150620998433449492552) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13208400242012121219110) (lf 6125039693076896153626) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440987)))) (node (node (node (node (lf 286739) (lf 3506535) (lf 286739) (lf 286739)) (node (lf 95668988559498) (lf 1117009263874179112) (lf 95668988559498) (lf 95668988559498)) (node (lf 114362968211596) (lf 8634085149367948017748) (lf 114362968211596) (lf 114362968211596)) (node (lf 16711999717) (lf 7969849208440028119066) (lf 16711999717) (lf 16711999717))) (node (node (lf 647199) (lf 109960491499564) (lf 647199) (lf 647199)) (node (lf 34638307680295) (lf 1117019159478976556) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307530389) (lf 7305604284502109274124) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859763) (lf 7969822192339821985828) (lf 1859763) (lf 1859763))) (node (node (lf 819742003734659206) (lf 1117012562409111563) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1144019320927797406) (lf 1053952271081603130) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 136904298930389) (lf 6789095454835348815892) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195149) (lf 7674737344151785357360) (lf 3195149) (lf 3195149))) (node (node (lf 4362346525) (lf 1035951066443415580) (lf 4362346525) (lf 4362346525)) (node (lf 7896134315035445444742) (lf 1053967664244621376) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 53332287299617) (lf 6051252714582900473878) (lf 53332287299617) (lf 53332287299617)) (lf 3309887))) (node (node (node (lf 1597603) (lf 3473779) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 1117019159478976552) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 9150593986731289870426) (lf 13893198023) (lf 13893198023)) (node (lf 131407411962059) (lf 6789194540624220913696) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7600842271574581133446) (lf 126450682773515) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642841239) (lf 1053942375476887606) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215052822) (lf 7969732107153134878732) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783975) (lf 7453277330577507614758) (lf 17114783975) (lf 17114783975))) (node (node (lf 466965) (lf 4295295004) (lf 466965) (lf 466965)) (node (lf 15235326147) (lf 1117021358502264890) (lf 15235326147) (lf 15235326147)) (node (lf 1558295504352788506) (lf 8191075026037589147668) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293463) (lf 7453376419664914595896) (lf 3293463) (lf 3293463))) (node (node (lf 11476967587) (lf 123151745122344) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614661) (lf 8265096218100487585864) (lf 114912455614661) (lf 114912455614661)) (node (lf 6913024067) (lf 6789149499130388987926) (lf 6913024067) (lf 6913024067)) (lf 3162443))) (node (node (node (lf 13221798021) (lf 9060057116) (lf 13221798021) (lf 13221798021)) (node (lf 16040583343) (lf 125351036977196) (lf 16040583343) (lf 16040583343)) (node (lf 15101206735) (lf 5534689831825006821388) (lf 15101206735) (lf 15101206735)) (node (lf 110621361574202983892762670) (lf 7969876233336327274528) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14027071633) (lf 128652189450304) (lf 14027071633) (lf 14027071633)) (node (lf 3825655849) (lf 8634031089679745056822) (lf 3825655849) (lf 3825655849)) (node (lf 135804116066455) (lf 7969786150348663422988) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826438225983) (lf 7674737338654227218470) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 981871590588432522) (lf 1053942375476805660) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289283) (lf 1026932871938015296) (lf 117111747289283) (lf 117111747289283)) (node (lf 69825498701855) (lf 8781397857995132813332) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260711) (lf 7969885257028256448574) (lf 3260711) (lf 3260711))) (node (node (lf 1368103) (lf 4295442472) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 9150566955237920948296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1603336999258325028) (lf 7674728322658879438870) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375445))) (node (node (node (lf 1155211) (lf 116557292929064) (lf 1155211) (lf 1155211)) (node (lf 12282388627) (lf 981896874993221676) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 5682272791614206427148) (lf 14430150867) (lf 14430150867)) (node (lf 1958097) (lf 8781397866791225835556) (lf 1958097) (lf 1958097))) (node (node (lf 7748434236364146507923) (lf 1117002667811340360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 112155286831162) (lf 1564735) (lf 1564735)) (node (lf 53332287332425) (lf 6051207677487115059220) (lf 53332287332425) (lf 53332287332425)) (node (lf 794689) (lf 7305793452179133595690) (lf 794689) (lf 794689))) (node (node (lf 6375596059) (lf 136347495432220) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172895966150788) (lf 1035945568885194816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140202699612375) (lf 7305793440084505690132) (lf 140202699612375) (lf 140202699612375)) (lf 3211569)) (node (node (lf 1035927981061849222) (lf 139646432968744) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921925) (lf 9372062992111659581512) (lf 44535388921925) (lf 44535388921925)) (node (lf 15504007335) (lf 7231844337501482516506) (lf 15504007335) (lf 15504007335)) (lf 3162463)))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 1117010363385823272) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 9150621005030519259220) (lf 6376005711) (lf 6376005711)) (node (lf 2040037) (lf 7231862355198526914592) (lf 2040037) (lf 2040037))) (node (node (lf 1302673) (lf 139646432804875) (lf 1302673) (lf 1302673)) (node (lf 93696104730989123407855654) (lf 954863182198292534) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118761551708308) (lf 6051252709085342334988) (lf 118761551708308) (lf 118761551708308)) (node (lf 8121147495) (lf 7305793448880598712356) (lf 8121147495) (lf 8121147495))) (node (node (lf 7896026205551422750854) (lf 1117015860944044043) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35738356162593) (lf 1008922871206674490) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008925627905638600) (lf 7674539170375017906196) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3326221) (lf 7969930285327948841008) (lf 3326221) (lf 3326221))) (node (node (lf 6510092321) (lf 1117018059967332380) (lf 6510092321) (lf 6510092321)) (node (lf 8486466157489704943750) (lf 1117019159478976576) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025179297) (lf 7010483406417541988374) (lf 123710025179297) (lf 123710025179297)) (lf 3547567))) (node (node (node (lf 172037) (lf 3375481) (lf 172037) (lf 172037)) (node (lf 4228243495) (lf 100059853537324) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 9372063002007264231514) (lf 16040714439) (lf 16040714439)) (node (lf 130857656139978) (lf 7010591498306157215776) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 3288473613) (lf 112159514787904) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322647) (lf 8043681236124437119030) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610110881991) (lf 7453232280287582666764) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781943) (lf 7010591501604692099110) (lf 16577781943) (lf 16577781943))) (node (node (lf 729145) (lf 128649974317084) (lf 729145) (lf 729145)) (node (lf 14161633475) (lf 963880277192015936) (lf 14161633475) (lf 14161633475)) (node (lf 122610245001371) (lf 6789140490831622602772) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 8781541992974418231352) (lf 3277083) (lf 3277083))) (node (node (lf 12013854883) (lf 136347495268392) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 9150539933640156676168) (lf 14027399367) (lf 14027399367)) (node (lf 15772459235) (lf 7969786155846221561878) (lf 15772459235) (lf 15772459235)) (lf 3293515))) (node (node (node (lf 1630343) (lf 123154631229468) (lf 1630343) (lf 1630343)) (node (lf 35737416605737) (lf 139646432968748) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206733) (lf 6124985642184786214924) (lf 15101206733) (lf 15101206733)) (node (lf 16040943791) (lf 8191246169420499304480) (lf 16040943791) (lf 16040943791))) (node (node (lf 1543675923) (lf 139647037456448) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023593) (lf 9150548930943806783542) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076770979996205891734) (lf 7453313345080875483148) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310257855) (lf 7969903258232626429990) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 18143888187405) (lf 109955995090972) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840344261) (lf 1144026463994478656) (lf 125907840344261) (lf 125907840344261)) (node (lf 105785658228184424664121374) (lf 6789194534027151147028) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522857) (lf 8191246189211708604484) (lf 3522857) (lf 3522857))) (node (node (lf 56628540137507) (lf 136347495383080) (lf 56628540137507) (lf 56628540137507)) (node (lf 120410282221763) (lf 8634085142770878251080) (lf 120410282221763) (lf 120410282221763)) (node (lf 125909316706469) (lf 7969885235038023893014) (lf 125909316706469) (lf 125909316706469)) (lf 3490133))) (node (node (node (lf 1155085) (lf 125353654517800) (lf 1155085) (lf 1155085)) (node (lf 1466533) (lf 1117009263874179116) (lf 1466533) (lf 1466533)) (node (lf 14698602707) (lf 6493929530858903093260) (lf 14698602707) (lf 14698602707)) (node (lf 15973613744) (lf 7674611236765148987428) (lf 15973613744) (lf 15973613744))) (node (node (lf 14295408787) (lf 1117004867103031372) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956063) (lf 125351036977210) (lf 69823350956063) (lf 69823350956063)) (node (lf 5973385289) (lf 6789077440436839301140) (lf 5973385289) (lf 5973385289)) (node (lf 3252619) (lf 7969903260431649685546) (lf 3252619) (lf 3252619))) (node (node (lf 10805829787) (lf 1008916274136809500) (lf 10805829787) (lf 10805829787)) (node (lf 56630687899719) (lf 1008926169741606976) (lf 56630687899719) (lf 56630687899719)) (node (lf 140202699579551) (lf 7674737328758622568468) (lf 140202699579551) (lf 140202699579551)) (lf 3359031)) (node (node (lf 2751782949) (lf 981894675969933352) (lf 2751782949) (lf 2751782949)) (node (lf 1495239061920104516) (lf 9150566957436944203852) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16577781959) (lf 8781370839695903424538) (lf 16577781959) (lf 16577781959)) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3260783) (lf 1204359) (lf 1204359)) (node (lf 1351106279510458404) (lf 1053962166686400552) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 9150566962934502342742) (lf 7449731147) (lf 7449731147)) (node (lf 136354878750920) (lf 6272640670563140157472) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1433739) (lf 963870384875814966) (lf 1433739) (lf 1433739)) (node (lf 101717107957911) (lf 1116992771199549494) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 7010483400919983849484) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 8781541981979301953572) (lf 8523800663) (lf 8523800663))) (node (node (lf 270359) (lf 1117019160754192486) (lf 270359) (lf 270359)) (node (lf 11806208975238511067168) (lf 1117010363385823290) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1117015867454554312) (lf 6272613642368306118676) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260687) (lf 7674701319752812838968) (lf 3260687) (lf 3260687))) (node (node (lf 123156108132496) (lf 100059182366760) (lf 123156108132496) (lf 123156108132496)) (node (lf 4899528773) (lf 1144050653250650176) (lf 4899528773) (lf 4899528773)) (node (lf 123709958062240) (lf 7969714098252183502870) (lf 123709958062240) (lf 123709958062240)) (lf 3162439))) (node (node (node (lf 2483134469) (lf 3473785) (lf 2483134469) (lf 2483134469)) (node (lf 11879702695) (lf 112155286781996) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 9150639026026098540640) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1071985919098699946) (lf 7674674284960909033504) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 663569) (lf 123154362794048) (lf 663569) (lf 663569)) (node (lf 9076653869361651925142) (lf 8633977046484216512566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 7010528436916257636364) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693419988264353848) (lf 7674674288259443916838) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 50031738707987) (lf 109955994976284) (lf 50031738707987) (lf 50031738707987)) (node (lf 46734412128323) (lf 1035937872303685696) (lf 46734412128323) (lf 46734412128323)) (node (lf 122060489179290) (lf 6494001592850987663380) (lf 122060489179290) (lf 122060489179290)) (node (lf 3440925) (lf 8191291218610912624696) (lf 3440925) (lf 3440925))) (node (node (lf 8338730055520019054755) (lf 900819985864507432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 8412679177889687191624) (lf 14564270277) (lf 14564270277)) (node (lf 15504007363) (lf 7305739397988488773654) (lf 15504007363) (lf 15504007363)) (lf 3457357))) (node (node (node (lf 598033) (lf 139646432673803) (lf 598033) (lf 598033)) (node (lf 11215908654132681310224) (lf 981894675969933356) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14027399313) (lf 7010429357724455305228) (lf 14027399313) (lf 14027399313)) (node (lf 17114718415) (lf 8781623044573571514400) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403094675) (lf 954873081225707592) (lf 10403094675) (lf 10403094675)) (node (lf 16644513974) (lf 9150593966940080570422) (lf 16644513974) (lf 16644513974)) (node (lf 53332287348821) (lf 7969849200743446724620) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204243140798) (lf 7010555475006696325162) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1279039888305586188) (lf 112155286831132) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125908377247941) (lf 1026937269984591936) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025195727) (lf 7969786154746709934100) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260715) (lf 8191291225207982391364) (lf 3260715) (lf 3260715))) (node (node (lf 10847144912193109426215) (lf 116553870213160) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 129207314800843) (lf 8634103157169387765832) (lf 129207314800843) (lf 129207314800843)) (node (lf 61029808365639) (lf 7969930271034297679894) (lf 61029808365639) (lf 61029808365639)) (lf 3424599))) (node (node (node (lf 81000834017446539126980612) (lf 136348502523944) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515669) (lf 1053959967663112236) (lf 1515669) (lf 1515669)) (node (lf 14698569875) (lf 7969669056758351577100) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 7231916400593078714404) (lf 811091) (lf 811091))) (node (node (lf 3691175955) (lf 1117009265149542484) (lf 3691175955) (lf 3691175955)) (node (lf 96114251527134608588390430) (lf 139646432968762) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 8120967257) (lf 7453160227091591118868) (lf 8120967257) (lf 8120967257)) (node (lf 3547567) (lf 7453313364872084783152) (lf 3547567) (lf 3547567))) (node (node (lf 10671579287) (lf 1144024264971190300) (lf 10671579287) (lf 10671579287)) (node (lf 12027736550504451858498) (lf 1117012562409111616) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9371954918371161129118) (lf 7969903248337021779988) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3359035)) (node (node (lf 3825541157) (lf 1053952271081603112) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082885) (lf 9150639015030982262860) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407143526567) (lf 6789149501329412243482) (lf 131407143526567) (lf 131407143526567)) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p36219 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc7bb421580e608521c8c0570721043e029810e822b014c08a411780a6045a042c06f0109021e03780868227014c089411180a604420a4c0710291051e0388146829b01c40a6439380ae0e4a1cac05707290e3e02b838e9f2b0cc47ca50c9849e40ea863c1790e9f014c3a750c58b8600c23b3c8270ecd430e0fc9064a183031c041c06f010542fe0298179021d110e3e28442a17b166c0ce50bb82fa42e62cb819aa16f165c0ce439780ae0e5a85ac17d0b0542ce23b8540a09f194c3704737a09e1cda3c7c7f30f1d42c634486de8f731e443dc50af88a6101a856c067016e087401f807aa15700b41b750a980e2060c85050a7835a093484ac055212942960bc80aea14706b40e6475b8eb608327bcc0731ef11c7e215867681231c7c04850a181a2427e21580ae8e931d2403f509d928e0bd44aa509b8cea169284cc3a10881425e2cb84d6a12b17d40f6509380d6406a806c79f0e051c66048900d0e311bf603686fd20e941b602a83b720d942463a88808a11f0c9c8345017a02e02427fac2311fe942363d087b190861ec2845c073047a02ba1f3c07507cd4226048871910821c0c03180051055421e2c48556a10b1b3c2ad43eb80ea0faa841c055047e02ba840c3a7087d41f60b6806920f941fe2158582a0fb036c83dc293203541c683883eaa0f300d403f472181221c843f988230c9941de383875ca0eb104c193907387420df238ec71d012141c601180ae9fff3ffc048471d8e3a41be3838062a0db17ec1ca47238e460242835c4930a3d41a631183cea0cf1c64048482b9ff2076a3a8c84510561a1238ac7150ea126ee17989baa0cb0c5c12f50638b16111280bd01703bd1e36410878ca00f004c04890070de91d863f987609f0b162c7c2506180a6061c25d81108f3b20d43ce505f81ba3fea82ec3bf06d11ea63c887a88e931d24048471b8e360242804c2e3012240240a04f85882e02442228f850e31416e0648260a02706b480950598e0e1c42104c2e30411415e23685470a553fb602a8feca0ab0904186505380d60822828c18105891e064228780a09f20843af504d8f9a1e4438b504b8ec21c563f98714a05701bc064902a8df71bec3e65049847e07aa7f6c23f1fd91f9642287e4a08f1ba4626483b907a20ea822c72101211f4642287d0a087115c33b50418dda313281fc0c7202940f65428551150140ee21680aea07310e42bf4fef812e02747f74ffb80a606147fd475b8122401c3ad475990821d6281bc59509ad40d60d585e303c11d3641a874c8e0f20d4383501b8122406c083477f90921dfa819c0cf0b36068280fcb9b0dca2e72387d01f0e1d40c63ad901fa03e096a817c8430e1d40b67f8825aa0031a1480087faa057011c041501990861d6a80bd0190e991d2638c88410e191bf63d486fb81221bf439146f38e921d4437986fb0e061e9c80b47a38e3a024237bc0910e321c7437986f70e061e8c80bd01700c540a641a87a2a04f1d443f987a6a04b10c42c150238356076a810c32709520e0a80fc8430edd407603a8427015d1cae41a872aa0371cac80cc8350e391dce37d8772a02f001c1be501580de3fba393c8410e4d404e1258055054207aa808c8210e6d400e8018748a01f21043a4473390861cca806c6f30f8a11023cfc8410f3d402e04890098e66401e421871a9fff3ffc390414b80e2052a802c09704c11d3e06e810e8e5b1cb4410874ea00721043815001909220a27fbc0731fed3e4e03a8f929fff07647fec6fb0ea1204e42288129ff70a8c0874ff98ea2024437d87209fef091c109414f80e2053a7fac1ab03b1053e072814e9fe709647f8c0910eda210438c4fef808a020a7f6c1ad03d53fae02a824b035a07b27f4c071029d3f9e21a8582861710d42ce4309861602a41844fe581560c327f1c6590db91df61aa84948dff1bfc3be4fe18a0e1b1a7efc1b703721a4a7eec13b02b13f6e350837709553f667cb80308eef21243bb4fd788d2121a7eac105053120b641686849fa71cfc3e9c83d0fa51f8e3f188490e753f4635386dc8e031c043f185289f9f14ac1748fcd8fd61fe43c34fcb890a14a47e4c7cf1f8f21243f14fc5819a09827e1c52b0d0a1f9c41e882c9f8312ac3e787db90921f6a7dfc6931f7b00ac01685c69f77091c1074fb9848a08427dbc35f080d3ed61a480130f3221043784fb387b6101a7d8c4e11f5f119c2424fad803200b41b44fab835e083a7d4c4cb098603ba7c1c3311f053e9e03a842f06620faa7d2c5ed0d253e8e21a8187099615ea3c5c8410f153e8604d80ab03353e7e02b83910d6a0e3a3d2c7a510421cb27cec3911f3717b42fb86929f33028405380309f2f06c40d9869289a71ad42698057085e0e427cac057085e0e3a7c9c43107d53e460bc81989f1f10e40574f8d81c612027c5c6870d1a13527c4c17d0af51fbe42087ee8347037407d419d8346025c0ce4f878d4e1b1a7c2c8410f893e0e03a842f07c5136626c868909a53e0626a84d30d6a15f27bec07506563df22bec42900ae0ebc19483908af315f405585789eff05f42cc842b0afd3df61ff842707c53dee0e581c900613de612482129eef06d41074f75878e18aa3fec8450ff93dce1e3852e908f2124423414981da05227b8c47308ea00c27b7c26505e20b9a7b6c1d50592080a7b5c3770759) (ReplayFast.packedGroup 6 0x23ee133828491eb0d7c2ed48eb8fa61e0a466c5b70c6d22be3f387d3090d2166123830c909b1e6c3e345318b7616e401843fb88e214ea032c06507f61fa2032c06900da019423285310a5e2432298c91b122614c403286890db6194c32f86610dbe2134034806708fa11dc23f8397120a216429f83e508ae16840bd9183192a323c254811118dd216623f86890dbe1ef60c0814680cb019442c43f988c21682032c8cd11f6246c4898531109a019403680672326243429e88af0876113c230845d08ae23ac47a834107f21ef43e98fb1120a1ac436f86db0302247633080ae915f246c48985310b42062c457891d0dbd22be177806900ce01ac0ad873b115e1dfc17548cd9236244c29891970b3a143c46651979236244c298891d0db6197c33086df109a019423080af030214f48c9890ca32b03340cc491d8d4e233648e86ed119914c6034806d0a8a15842b3890d120a11b429847c38f861dac11151939236244c034806d231214b429788fb0a8a119423689050d62140c268859d0afa12528c8c77f0e75463e3df87e8a31b06bc108483b907620528c5c19502b522462158461015d0fee1fd88908c5716ac31643fb80d6019c3b3822104a6205c3df806d0c5610ec1fd88f508ae244c48dc6ef119918ae036806b0cee1904315891b0ca6248649086e911994626234852ea30f1ac437151858f4e40a47fe87a30016076a8c1c06f018e02ba8c0c32907620e3a848d0910bcd45fe024808486030b8c180517d87ce0fac195840e833f033c0cf517b86fa40368068062a13f05f4067909e8f4b12a441287a5020d45e62de863685f708b418b90450f1e0bea8bbc0b707e601043a4517581ca42fa8b9c17f22e303940a345358a6a05228b7c6b10db945b60758146a2d705fc08751698bb20dac1b783bf092d459e23b855d0a75459606f916382ee051a8b0c0b900820fd403f515f828e052c076853aa063085c8184fff80d208dc0b68ffea18b171486246038bfa180c349515d8d92160a6eec5c70d2535fe6bf811b026237726bfccff024e35fa8adc6b30db545662b3859ca2af0cd41998692a2ab01ac119875b0e4600448a9c7a906f54026035823320111d6e035823305c61d6a801d00303b5454683c8368a29f10a41c8514d88de12528a5c81b0fce14a28a4c65f0db5451e1208260a28b09047e2514388d214a28a0c0cd1f2144fe80181d8a27b10d41cb513b87660e4289cc4170ff144de012810ea26b014c0c280aea2671ac42b386dea263061c087512f8cca1b6a896c18504820a8c183512b8ca618ea86fc231035601ac3d1874d21bd44a61218260a14b014c852512781520662892c261015a118a0cfc599033d448e0c48306a2430b8c0b68140a23f05ec0cc511d848206248504f8f83123e3a88dc5bd0c794466282846f0ef9445e191837aa22b19540575113893e0442888d023221f1d4c3c88648a193061402990c8a21b0444016838ea217124c884d07906d9441e15b82af0d253e3e1278f8ea20b10d42658394a20716dc31e51018baa1a4a87fc3f500f943f636282dea1f710a41c750f98be60e5a87bc0c7033143d62148462a1e7194c2e350f1805e0daa876c7f90e461c0c3d490eca1df3e5c0e650ed80c643ae003837aa1d312a408350e78f121a12872c7f30c95435686a8306a1c712ec08a50e186520e5a86fd08503b1437626388448e6f050439b820ca1b710dc86cc3290721435e18483070d62435612786da88871fe422150d386460df2868c6b10db5433e19483b306d943363e2843ea1331b64127830ea11f17641b65085850e0c1a840c6ff0d0941f6065840501093e767ce8708a0ef41dc0315031845206a4818820aa0f30cbc1968692a0e705bc3fc5069860e0c2412790678d6241962b386da85870b0c0885063897e40861dc83949f3b1dcc12d4849808e4302161c6b905790aee15d868b05851d260338748908b015c7ce4843818a426237ec41b0df9134e26984d4841301ac1044841817e420241ec41720c520d61169064906701b4834483180da423a416c4252109209e11b907c904b10748104823882a41ca410c06720f10506034814080ff019c03f420b80d6082a0a1c06902850516034814480f7019c03d43cb80da0f2a1e4c06d07910f3603683cc80fb019c03e420d80d608321e7c06d079d206e41e882c901720f440547df907a1f7a3bdc83d0ef51ffe41e87fe8e7b211439e4725906a1c923fcc84120cd1bc642086f08f5f210440d479790821eba3cac7970f291e263cb87888ed71e5c3b547578f2e1d5a3a2c7970e891fae3fc87ea8fc31fe43f047d78ff21f5a3e0c7f90f811eb63fc87ac8e871fe43a14817904e205a406c82710191efe41387be9003209c40046f990921be2408c8491021201e42488068f231e4441247f58f221fd23e6c7910f991fce3f988228fe320843f846f590861bd23cdc8430f351d1e42187468d0b20cc342482f90621a12414c82f0d091be6414868480271be400946f58dea004a378c6f10025432e171816d04660bea836c42920d9412602a90489fc31aac7f04fb980e63ee27ddc0731f753eae0398faa87c701d41f1408980de02220f5c05503d50f9603a83e487d301d41f441f380aa07ca0f7c05503dd07b602a81ec83e301540f8420f80e6083a108c0730421084e03982129eef)) (q (ReplayFast.packedGroup 6 0x29c05186ab2565371694d8dc500a6378405180950342047c72e4eb386ee21e26e2c12700a6028c04a81a1026a3682481c6ad0d8d227e94d86c725364aec44f805300ae136435486ad0c3a240c438886d10c621e41bb8ed2920701540fd82011db619d4759489f80a6015c26c80551e863cd46e28ec309461b1c35486ad1206227c0ea8870a577029c05186c7241a4ace3538580a537029c051805325364acc2c08507255a1b1495b92b9803e005407d52b7a56e04cc08f812919ed4ade95b8d21024a33b295bc11b025e365295ac1e10e5a041a959c6c500a64ab49598dc5023e390a959c12502663682697c11b023e34ba958c875032e219a769c05700aa014c79a8dd9051a3b4a957c11f0252340294dc6c525354ab6051809503414aae02b8053255336fc08f8e3aa54f21c40828862a54b1a8c7e152a383f207dc73d52a1913a0754474529b8d4e4a6c3378fd1014a028c183929f80aa014c13382c0a537028c04a81a100a64a6c94ecdc1023e38fa94dc053026604946ce529980ae07e477e5297802a00840e6529591ca1bbc45a5293845620aa379c6f303b54a463468691037d4a3e0bf928d897e0442945c323073a0dea944c1a7250f08e40ed5285887e41be83787c8a50710dc1c852818bf6480293fc32b07c549f635986dca4f708bc05b87a2a4f3038c23880faa0973f7c0f547b7879619243f987b680070b8c10c92790282000c007904aa4f31ce480887610e260824002807aa4ef14940a2504b8452412a93ac16b01b6041a939c173208949c623c926f86721a4a936c23103c149ae0b88106a21f443c0ed5231a462192291cc4330c5e0ce41f242af8ace419c89985032466484c91c859d218e0abc23784d1092a15f42fe8692a4d3205c3f45267a2fa102a932c05503da009c0574fc384ca04ec7e152638a561f8e3f1815aa48f01e492352618cb2497e35786daa4bb11bc92dc6b90d254966288877ca4af0d1492ac5ab0b95494e23b853b233e136a928c3430b95493e23885990b3614f48b2919aa49b05ec8e5524b8f82200a924c6b909a146762d5919d0c4d491e0af8fd3091142ae00c90aaa48b070c12b8224a4870124044511b80ea01cc88d52419d720e7c75d50039d4a3af43118ec49d6b400c0314e678c463ad2145c28b1ccd488e07992229fc71abc7f1523f8386174263ec07500e214fa63cd23f18fa0fbc63c523f87e20fcc6e7523d864e401a91dc50b241948e623785670d62135291bcc89043637f2417c82f1a1f1f5c2424c9b8fae20ba645cd211a1e054c62e4c6f9936322c1718c6ea46b143424a52338a062412918c7f3208939f668d815318a931be037807118de322a665c21b042e332a655ccab043239f2917c07500de115c205522d8386485a686c07500e2158429f4c9b80e6343464d815302aa347a64dcd0d00de01cc62c8151193548ae2d582070c5148a61e38528a44f141c4824ceb80ea01c46755225876e0e427eac6a51fa9488e23384e5090d39d61e38e74a43f16ac10383c70c5933ae238854098df487c1498ceb1b12055c6375137813a44da910c5eb0d25487e03780711bce342c0ab8c84a43b081c17686290f0b205c3c2521b9002172a6f4c1c323693436037807300e2321c6f481571a19486640b8628a42f16ac2e6520b80ea01c423b856f0a85327e03a80732255322e0378071193e322a66fcd6b02aa337a64fd20b1a46055464f52158f021de2645cc8b1bd9484e2b3859e90af1bac42b48c38dd6230a908c07500e242ca907c8d50dde2462906c6ab0d8d32460ab8151192134463298676991734440ab8c8aa41705440a98c5e994f05546534e0d9ad238340aa8cdaa41309140da81eca40f08fc9005205837606f4349520380d608a48225201835a07b28ffc41b064e0e0c84683cea3fb165c2c0513b865244ea8fdc41f064e178c1c151f98bc60e028fbd1ad07d547d6036841d0ff147ce11b81750f4547c62c38558a3df03348f6c17b015d47ae066817d015d47a621b8394a3cf08f47d551cf82f6473a8f2c02d238a3dc407d51e388f2132419a8692a3bb014c8ee51e18b56173a832c04f221136d61f883ef18c135fe6bf82de9b0f1f4c40a4ae18b5216b45704d7f8d5641926aacd7f1aaa046c0988de30c4636d26aacd55024e33cc3118d069aab35543118d86a3bf31a40938c4ea3bb015c26c51db886e1b6a8ecc0cf018e319a8ebc4b7066a1b6c2fe8390a3a31aac8e851d5850e1a2c832504b8432412a8bbc21922ed412e03d904b20a5474e30381f2a3a3142c2b384d4a0cb05ec1839065013206828e7c241060d4736311864aa39701cc12380aea39318e47d340d781ae036c62851c7809e00c2832c3070612093c83251c58b7e470e35b8692a38308a40d48217041546fe25b91bd886a0e528cfc42f233d46ee0c08247060d46e635682dd0d8d46de0ea82c91d6d46d62d485cca367119c26f8486a363201c3fd51af8ffa17328d6c4770a7946ae06f814682bb3f4c0ae51a986aa12728d3c33d09094696238877ca34711c424a51a18a1e466a8cfc331072146762e583718ffe20521b3c367003a0dc2490c0cb010901960328920a33711c424b519987b6459a8cbc7d10ffa172c33f8484a32711c424d4c9586be126a48dc6b909b5244e35c82be893311bc24c490d88ba1692482c46f092d) (q (ReplayFast.packedGroup 6 0x21e46a18d4f03ae33bc2548173084201546c08cf11c1210142018d491aba35f4036832701fd3826633859b1a73047c6294cf187da33bc0b98d8108ae34e46ae4cef87da014c68084050b36313c676816919de19d467a4cef80a602cc01a805519e2005401081f91ca237c467741d79a9e350c1cc833d10f2014c0eb84a90f6e34020ebcd4f10f2350c2108399067a015402987b71a0235240b98e0918ce100c6be83271b02357403680ff845607e405e87a300b640a407f8383001e075c80d4e0987320cf43db83ed1a7236046ae4d39816600d402a8d49002a00840fc8e511a7237c62ec81cc9a9f0e846a1cd4f00ae014c67e8d431abf028c04a81989ab7069c0ec4d4f9aa6351269bc2071edd21ce1cc887900ae008c00a8d4f1abe0da41ff8d371aca37c402b92a71e5e1514704853f0a4a21ca69bcd371abe4ae269bcd4f0732008c00a8d5f06d210141f6887900aa014c67b8d4118ba05cc01a80b3211e34dc0fb8e511ab5357e6a78d450926357c6908dd98b364ab26afc053023e33da6adc6751aad353e6a28d4f1aa6359a6a7c3a11a8a015c6a98d649a971a4434584da9a8f0e8c1d48f249a8b014c6a78d450746351c13f8d029a8f21e46a284a91b02353c1d18d470a8a477413f8dd91abd351e02a827f1a9535166a7805700aa351c13f8d449a8f353c02b80531a8e09fc67e4d479b02353c02b8d4704fe356a6a3c1f910f2353c2a291dd1a8e015c13f8d789a9f015c6c088790a8a477402a80531a9e3ccc6e18ec11e0612a46ecc1f910e1353e02b88790a8a477402a8053074636fc75d92991a8f12844384d2987423cf2682c3ab1e6121e66828d4f1a8e0e841d188790cea34a243ccd4707460e846828d4f10f234a613f8f3c90f334146948d4f1a8e0e8c1cf80531bb221e4727811f1ba13d0e0d5882a90f334146a78d470746014c43c827f1b8521e66828d291a9e351c1d18dd910f2047c71a48799a0a34a46a78d470746376443c89009bb3166413f8f4290f3353c6a381f91bb20e8c1cc8023002a0dac337860d10f2178c08f8e5e9a8f34146a7805700a6351c7af83ab024e37527afc05704fe3cca7abc2312045351e6948d051eae16646a392aa9eaf015c13f8f349da71d1c3b74e57843a40b2728c22b034e08743a4807f06ea1c443a681da9c9707d49494dd988ae34a26e9c0a3012a360e0cc859e9b03029404a82609af7140c95c4d758c6608426a7cd2900ae014c6a783a7073e35d47b28dd50b2e047c7294d7580ae014c2ca859b1bb2047c72b4d4f9a0a353c6944d599c960e847264d5389264ae26a7c01f002a353c24980fa9a9f015c0298d4f07423d5c6e585972541353e6a78f5f1b9e165c08f8e4c9a9f16542cd8dd3023e39426a3c27f1a0934fe37689149a5f0eac7674d059a0a34a66948d3e9a0b341402b8d2f1aee0eac6bc8d7b00a633f42cb8d43823e349a697c0571a0a35ec0298cfd1a5e16540938d789a5f34a4682805700aa351433a8d431ab534161cf8d29073234143db8d2e9a8707e443a4d2f873e0e846978d729a7f018443a4d2f9a5e34e469ec5d9252d34be02a8d4903ee21d2682c3a30742014c69e8d851b0634142cd8d2e9a7b014c69e8d810b2e4abc6954d3d80a616542cc8d319a06047c6964d298b0a3b4a68fc68d0d0e135a07fc22b208a3ff407f81d89a0f1ec43a54cf3823e36da449c89303ee07f476c86751d61224e7368ea103f219d474247b7814e0254231866f112601546a18d750bc608e421183ed014a00846798d71064e1edc31086230422354a679c0551a8619d46ac81f9017a35d411c83ed014a00842008c61041e354c10c90230e2a2082449c3ed0cea0ffc2028893255a33ca67fcc5302ca313a449c0551a7e315c02a8d4f1a8e0294010820f0c7634f410c8623112533ce0298cf31a0e047c6984cf380a633cc694811f19fd33ce2f18239084602940298021064e1edc3108623042233cc08f8d1ea577047c71c52b39e624ac61cf8f28a11f008c00a908ea54f015c02a8ebb0cea4a626f8c0a32355323e6478df102aa328a647c15702a2323a255c6830cfa12aa950c11f1c954a6e02b80531b36046c6934c9588de325294ac3db0c6d401e24685149db70c9c1e44ed38b261fde37586ef11a1164e05180950b261fdc7698edb03420e8436292aa9db73b6c46f889910c70b544314edb85960b3c4334ed38c3a4a52756c011000a45ea734c6d90589375e2d485ca9b8b0e841d38f2491c3014c95b40ff820203fc803489f87423cd23fbcdc511c2237c05180950342371444f87f71201371644f8593014602540d0805700a60e846eb811f1ca9238630e886c913f04d4093889e91bf1ab416e929e913f028c04a81a100a6237c6d0486f9cd207f475647f78c26187495045939b8a3b4c44f929b05ba028c04a81a111c224040298593023e4ac409481f71a060a0476d45939202015c0298d9f023634b41408edb03ee21d4953859309ae23e43fb846510de1f4424348e180aa014c4708127026204d46768d91050207dc6c74edb80a636b408f8e1a91c321d476d84e711f221c246fc8e10c3a237a470ced311f21874470490180aa014c6d8811f1c512386959890109fa2382959c4e709d6239247cc05700a611bc26b48df91be13dc27988e491bf23e427e88de9db721d4279886e9da7) (ReplayFast.packedGroup 6 0xda2994c04701094c9e98d93258dd61bb44b35323a62e4b5637692d4a643109c2ce531f8fae122a98ed24b07f94bae97592bf8dd64afa98dc9930dde25ba98ccb550dde2fe298bc99d0dd225ba98acb550dd23002967c427259d4c4e21383e4a6231acc36f530f868e3eba986c331085e0f92985c1990b414c261278676a60f1bbc37388d8a60b19bc36d5303862e1b3c46c53018d621a4a97fc6b50c154bf62a88528a5f70fac213840ea5f306444b452f7a2ca167a97ad2f50dd21b945bf52f597021bb461b52f39f9a0bb2978c9f90dde276a95dd2c10dd24aea960cb670dda306a95ed2bd25814106055810ea03f407c3749040a5db4bb4977c6eb0dda1b945c552eda5da1ba43778c40a5db2e7c3738b88a5d72e6c3778c3ea5d3060418652e7902e18aa22ac455015d4b9623c8030a5c70ce41f552e18a164b7e35584d0a5bb1f5c40152db8d5e182a0a7c17f029d49c693883eaa5b311ec34952d78d4e45227e4c46923123f2424252d58dca25c2969c47b0216246a968c0c50e314b3e2198676a59b02a40d052cb8dd21bb45984c13a5961ba43778c12a5972d743738b66a59316b487352c79036205431652c5868a3ec2961c6170a350d6622a8359081d4b0660886ed16b94afe3768b868f131e2417652bd8dde1bac5b252bb8dca2d92959c6e517254abe27784df166d4ab635386dea50b13bc27884df1785066e0bb819aa3af02fc9424003845a000a8b4c4bd23ad40260279168999705b4804475b82da1d6a655cccb195549ee033927aa557031412f51f1882e47c23d2c1730f490c0611983009087106442146fd817e1bf20ebc03f03ad4a8e0fd92a2a4ef05bc93b51f9884647e287fc0b921fd47be12091eea3fb05f48fe42098466082241ec0c3107920d606088349067107c4194831883620c2416c175105940d611a90349edf06dc7b752a7809e37626d0c4131b4115fe0c1857e9aa7060c6a940b5807a02d2950c17902210abe35882aea51f039494751d3849a474a84cc189213145ae072916a833f05f40cf48218166208243cc5ef10f13dde1238faa8a6b060c29a4ef3848a3dda778cef3073e3bc294dc3e707ca11c4195849aa533178c379528b8132026c108802f07c94a1e21a84b7230149b6286859ca3bb06b40f5515b8d4e423e28786c6a0a7141424a5023847e07c27f3c7fd0ea93ee611f905a9edf0a740f74f65835a07ba7afd157229d3ace3fc800d06f53ab634882c09d03032c04346f39d5a1bca728c1ab24d9392e35884770ade1342707c56f2359337e1a391e0994f337c7074c939926329c6fa4e098d721adc1c94de38d72132c1604de1982e0d1c5fe4ddf89863f9a6ecc5d91ba706bc0e64dd180c228d26dfc4710a7936f60c191aa9b6f17040184dad865243ea6d0c32507de0f226c8c5f3250533be0da8fb890df21bc0fc8cee9a7b0c348ad83068aff10c429b857e9a0703947fd4cf18b860f6431b4c7f80ea014c15c82b11fbe1a4c19c803090f31a1c3468fdf0e8f08fc0f641c7834e07640e387470e95213602480828e2b049468143a5874a0fd402080b9082a0c8c38a928b0f4240a43cd87c9069213cc21f4715874a0fd402080b909ca139c1a4884d087d1c3e27284e709da3042053c323082a0fd402091610e921c44081902906f500de2f192868047029c04a805500a60e6401188791b7a1c3c1d18037073e0e846d88dd11bbe33c433a8c7f1b6e02cc0fc8d9108c619bc1f68de30bc634f46d681d70e2a4a226c8c0530e1e36f443c802307460e846ef8d911bc216646cec1291b3d36462a28dd28e1f21e41cf8da11b7a21e401192ad00a603c41d08d9d006e014c1cc80a7012a01542318dd907da36fc67881291b2231c433a8d3d0166364c6c781fd043a08ac3874dbf80a637640948d989b4336f443c80231b7e16542cd8e090252014c051801f1b4205bc0a38d889c130e7c01b85950b36014c02a81291b3236446d08cf10cea10846388d9300ce02cc0fc822b0e361d1c69e8d8f034e08740e24dbf90f236f4029802301e20e846af8d9da55e36726dec11b004535ee2b392609aef11a42424d6f834e392a387c70f03ad35762ca85210af5354e29b8fe89a9f414c3b092029a930a1c8dd4d4589021a4a649c15702a2324a6a1c6890d220b1269fc077081933c600a907c90f3357c011887901e24a6a45fcd3f117d33be0fb8e8090f304a401140b582ae02d403e48738146007c0a348718d1a126a3dbc51f0a3a03fe237849a804703fc6a2805700a6008c438859b10e61edc08f8dbe90e7015c693827f1c7521c607f887110e6015c956827f1a4d21ce07f8057255a38ea438c0ff03164aac3dbc05700a609fc08f8cfc8047008c1d380ff00ae3cc413f8d76880b1ad426d41d7843a01fa011c057004603fc792827f1add03fe202806107420e7c43c802300a6075c6e78d73095203fc43841d7880a115c0eb440587420e7c01183990f6e09fc20247b780a636f495692ba880b1edc6b941d787420e7c0118d450732075c13f83a1073e008c6a28399014e025402b8053256636f4231811f0b3638e20ebc0531ae633ec3db859b023e349207fcd7b1a89008e1cc8023002a03fc1b58d4303ae18340308eb310e1075e43c854500ae014c6a283990046005407f8369091a136c35c90fd10e503fe6a28d531a8a)))) (q (q (ReplayFast.packedGroup 6 0x7b29d8d3b10a8152f6127866ca97710d41c84c4d989a2a4a598cb3105e22baaa5cc5b7119a18f40d794a4a96f099c92d54b587c22332161c2c3057552ce16b82cd13993c3e785839f1e1d4da6a1b9369181152c696783e6a917522c6b5547b8d6e52643495469a8f651a2a57c2f31529525657f8207173927664e689d905e227ba4ddd495137626f2a42c215294a2332951d485254639929d6c4ff275913ee27d8b029ddb3c1c74982171dd952b616094ab81d21a4aa54c099012e0c32626cc4d040e2cc2a53c6b925b1529631e8657041d528e134826b006152661369498a8df0154052946ea943526c33b507d809241f2a4fc29f0d25527626084b50d25526e04c809b0cd952160fe9484a93309bc01854978856118aa4ac2f505f2273aa49c02310d9524612681eca91f13e427f8baea8d32bf417c8ab0983f152c60f53df9d8207dc74753bba7764f7c6085467a8d2519aa46c6b908f609bc34953b78d220af254cc2f305ea2a62277d3b716862d942778b88a76f4edc27a84f11675522e08d8dc8a9130c4c18a8e34a90f35840948e36a7c713cc9f14a138a9615245095485a5463aa2a41c6bb0d2551fea3f948185960b544e5547f95620b3c4f6547d95e20be4551547b85ea0bcc54f5479821a246aa3bc0e101c61a4aa3ac17d0b0151ce0bd830c8eb706ac3ad5471944e075461e546f80a6028c18682ba980f301c27b946e980f301c2758bb896b32d6427b947096b32d642758b34a8cf519c5b2546989f251a2a38c4e5166d51be2728bc4a8db11f41f2546b88ae1692a34c4ed16b1373e6e784f709ca2f0aa33c4e516e50f46205917d07a23e4aa32c4ed0a022972274cb3509d22d626e7cc0509d62eda6e5cdcf0742372aa31c4d722621342a30cb37020a2a82a2fcaaf020a2dc2a2ec6ed13b549462d59250911b008c4464e8d9ce23a443118e8ca8b70ca41c954598b56189aa2bc02311dd515641c86bea8a70bbc89954518dd22d52a27ca55289b1ba4549544b97de51263748b42a81f503c6bb544788ce4cf2a22c76b043d510e9ff8224a8830efc203543f8f621f1aa1ec09b0b0550ee233935ca8730d1491f543788d211b460248b5804622d2a1ac459089202ba610c4ed184149a69348f72a0834f4482054338d6a1a4c6dbc5bf1b6d42be1aa90aea8630d3c24d542f88de241424d8505285b013c1b5942b805e0732a14c3c7134d1e662a28798a84f013c24d5425820a3652a11c505120950862a2941f878a14a29a9d3530ff550761a3931f19bd506e23c91c4a8331bbc52a54178fca204c29594030a8a19043714d4f8452353aa0ad2dd19bd4fe623693f8a8270d1ca0953f9a7f214aaa09c3451741504640287571ed9503e96e91e0a81b463c1fb540b8e021fea9f2c6a527c9502619e933ca80f02443f88554a0e301d483854058096428aa01c5ab0c51500611193ff8ed620129fec1d50bcd4fee08286a508da151c82b93f9a73a12b29fbc4310af51156219926f07d5111e2238454a7eb49a431353f3805e12029f8c48925ba49529f7c3c707ed4fa60e193e8951b172c2d48a8ca7db3f1c3fd53eba2ae0e5a9f4c3471aee4f9e96e85d09eb70d047ae8f5b07e2338a9f2c467105d4f8e27e84e717554f8627b84e517794f7e27e8bb6a7bb02ac23153db8c824f662a29340a7af11e47bd53d581d2044a9e9c47926014f4621883e6a79f11e434953cd878a46229e5c43107c94f261a08fb08f33190436d46f18de21e641a553c788d20f1c2778341087a12141fb87bf8f7e1f529e2c4690a554f0e1e38fc8a78311a47b953bf803600bc1b453bd898a1a4a8e1c5b523854eee27984f717b13e068638f80a76f4edc5ae53b9985e11a460853b789f62cd29dac42b07a6101a9d8c4310b014a169d8928509fe1c3c60253b1a76e4ed49d853b7980630442748baea76b138c27a8bbca767116c20553b197b2138461253af89ce2a029d6c4ed0a022ef29d5c09b0af54ea62dd81bea74f1a6c34c8aa4a0833e9c1f3904109b54bee97d840ca74b02b42bd53a386560f929d0c46f0a0e125297ec46d25f94e7e19583e8a5bf11bc96f539d8fbe1f9a9cdc10518e14e6603c8ca3831e328a96fc50725bd4e5e4f693958dde289a9c9cc2f0dce30da9c8cc2f271f1bbc5bf538d8d6e4e2e2e08692a71301140648082a70f15442a48c24a70b185428e53838d1a1a240f3860aa7031bbc4c9537f96ae01e452b537d8d6a1a4a9bdc045081d4de640a880b0bcd4dde238804f0096126a9bac6ed16c53f9e7f38202a6e7302c53a8de914154dc6376936f8dde30429b6c2530ced343e1a292571a1e200a9b5c46926d3119c60f536798721bbc5c853658dd61bb45c15363868e3f229b0cc470dd22e429acc42726b14d7e027836ca32f0d1c8cb535d868e4cf699e87d509094d6e3768b56a6b3115c1f3535781364d560568260a6a7119c37c531fa63e200a9a8c3470b954cb603c932ca69f0dcc2f2534da3de19da9a5c6b70581492623b9248a69303348938260a68f4b742e6534588ae16829a1c4570b394d0635386daa67f0ff492585cea67b200492a533b87fa492c92a53398876190433b5337808e022298ed31d23c149be19b926ea66b184c30e8bdca65f0f94056809b265d4cce2d686430c4d4cc603c83fca65f0984967532d8f820ff2995c5db0c32) (ReplayFast.packedGroup 6 0x614a56925d022136f62a08dbd0a75561e9028210ab0b0e8c74d50f1803643c2ac1c04501113c361d38f0cab030d7c24a54a7a94e00c2a86c4392a193b4e35885770dbd0a5e0ea8265052d29465288b95040e2be20e2c0bd045206a401c821703fa096476981c4aaff1ad4abec4b52095502e23485ab068e172c1e3940aaaf748cc2819579809a12527e0cfaf08ce3f02ab8c2f904ca0b9a914c46d24513b8e2de8ee2991355c464481551bd555de06f80e30a79414e2379052aaeb115c20355738ca245e2ab8c157191132160ab815119094ede34493b6aadf2e6457c82f915594a662119298aadb02cc031556b82ce030c3915155849208426f7c6a303aa455268ec429072932862ce80cf0b3d3236646815502a23282646cc8d02ae37ba68acd1518c5342e6858c569a3331a468c81531a59345669381531a29342e68581531a39322664e8151191123b631188ec9b8704d4099811f1b8533ce09a8cf2aad307c40f682a91fbd01ee01a807aaacf48141075565886214dc93f5563886249faab0c1b52129557e197836aaabb48147dd4dad8bde1a4a6c6c1671b190ebe1d78daca747109c9d1555b828e555600c9554aab3099417455578306051a7f8c187022922fe1178ff1117d5556016836a9fe701ac11482171fe5097e114825eaaa736a41448da2931f263c0cb896a92ff25fc4bb854912e955464a6893303aa263aaa7c1b5048a07aaaa6d51d03e203a4054810ea9b30394a6c554b885e0cc41cb5549a30a0df4aa3c00d002220aa4cac995171606444b84995832e063c4ca554590f2481c2ed554386564f2aaa0c4250c9d54fe1ed8540aa7b158429e553b81ba044aa9cc24d03e154de0c28114a643157c990853a9f3b02f47ce8062aa6b104c220553388ba49b2a98c0f3091554be346853d0a820ce49e5552d88620f8aa95c6910d161352a94ca7709e62a1aa93c4ff09f229d2a92cf7109294b3e96786550c6d548e32a8638a2170134885518b87c214ea39dc26523160bc439d877f05d154860278cc69f9b3f34295551f818a1102a8ecfdf03dd546e2fd913aaa33031412d84410f9a1dd2a8bc073048a02baa8ac41b064e0dea0dec213041e06f431b4d5381ca354a874c17321d133d6094811f19e9544e2db8638aa23194c31c47ab8fa21eaa9a6c0bd00c54aae7fe81e09e473c8c2f18f1ca3cb18cc1f250578276415a48ac68f0d0e0b02472d1b10bd122861df849a90eb21d48be89151142008c30e88e4914322848be88df122945f635e87f6a2ab0994178829691430b3c450502790e2176a572d35922f9181e3039490917f08bc955430182da0c023fbc7f7117d075e05b81d695b703749504ad5805e4792567c16d22a90bee0b382fa929f178c8fd902703bd22962b385a08957544c572850f159e253c25585a10a262afc2858ad508ce137445287dd0a8a2b6a81dc04d1f5a03ea572c94f0956169256dcfdb0c262b92564c18f1fa52abe35386db049e4ab24a7c45d0cde253a54ec50d0b3d253e55f84ab20ce2b54275951320ce1a9c9a0856d0b2a0454363827f1a6119ae357866b0db9229625587d10fca16842a2856115b635dc294833d06820f142038ac8914715b42d0480f819e40ea255c18b09562b3c40785610ace2b6c56a894f09ca3f4c54e480faa2a1f8636d86df049e05ec18344abaa2a229445184ab0db61b7c8a4824f02f602bc55780cf0b3a143ca8844ab855e2b54a8a85450ac22b6c236950915d2184c30e861715ca2afc3508ae106ee4d3436e86410bca202440787510fc213ac255534d8b3215ac45288a30db24d32a8ac6a72a275424574491d8cbe2472a88c6ed15d14c261209308aa1f15ac8a44fd388d203cc2438fd31fb9543612191eaaa1715842d055098dda2abaa83c7151ad2046c6e155058c723bcc305550380de01d4206550180e201d42a054ff82160b02a53d499294d0a961528692a9df1a2434580eea91353bc5b2431ba9123c1c18d8e46800702dc00154fd8dda515a46dc6e511b553ee3478687057d236e37688da91c713b428088e2a9f3181434954f788d212229c3c18906194b3604c92cc983f4e1c60f8c2e96632cc45cf54f583ee3adaa79c5bb1b394f3e35c93cea9e30b6c16989bca9df2d0c2708b72a9db0aac34954eb8cae537433b421f840e087a274c4e909c613d459b54e98aba46b29d7d3af150d52c61f393572961539e1bb8c2ca9cb115c20754d186a64b66239849a9dc7194431c4e798d6a4b62739c17b2952068265fcedd1ce2087465e4cab99563b7c65f821d1ce5331e03a94d0995f32bc7718ccf04363a12657ccaf042e08746634caf995e086473c54e3a932496aa70c093013e0982a6fc23d0425496e23b925aa9bb08f41218638a9b708f410753dd812e4f72a6cc17f0221334677c8cd1043a3a1a802c0a92009535ea549146a24b03448925129a93644a287fc04121fd1c560978714a9ab16dc3388638a9a706047f44ed79dae07e478a54d1865600c227dc32b259e0f8a278c4f1161213d458b44f189e213eaa67c3e90b720cac2ed4d9d803600bc9954d319b3a34c2a66ca0b03aa30326cec11b1b39528606494a0a9970cdc1f154c985820af40c28110a7af4f5ca5b54c784ae28829ebd4a727ad531678181f91d8150f604b943ca9871ba42a88b72a983146c2d254bf8496)) (q (ReplayFast.packedGroup 6 0x7b2b08c66f18cd583e3388c5aac1b1774b028c67048a316411f8c5b049a31b411392030fe61934091c0ad01521b243678c6b0b0216642ca812318a558161228c5900d608fc62d824d18da089c05680a9018a1064391871b0f221ccc324864d0c461b243678c6518d6160c290853718a2035c1c5c2e302890e266368419018a177411380ad093e0e241c58c4f02e2582c62b82450c02316490187f30c92193431186cf18ca31ac8e484b72c09582e0b88293256a1e8c80d874d001e078295ac00900164ad2a34c24b2ba2315a1c5c38b28d1582603581ab2c0f07e494956058aba466c63486132775580e113823f0482315c62f81ab052649d60f0872d24e9580610b81fd134957fe62795fd8566317aafdc0e7295557e60d4823103ee076aafbc0cd1a7157d684c8c6cabe7047caf8c10f189d57be24f84a9022d45d60b9816f02d2313c628917518a557b6627812518b957ae2658c6aabd30edc63355e78a82160aaf2c6210421048e0918c68abc70e841d18c670b2a31a2af0c167045a1fe2aefc24d036a35d2aeec06b04661e8aaedc42d0db216542c055d9882a104c20c8c6318ca31b4aebc5f32a9555860ff81f718ba0a9c62b51cd840221e462d51c7a0f2471a3d7c1370f5d2076189817118ba0a9c62747afa0c231a23bac18702211dbe1138229045608bc62c8c572ac231b23b1cc5b03fa0314117920904b6085c62c42f785ee11122c4d1d9074207f401c854c822f045c627457f864631822a6c0bf00c5097eae88c57035a03143d787c50f221dd440e90290fe6108c1d0844505ee1774904920118b2092c9018c5f02e2313c12f81ef054e317212fc2010626097a17bc3a10846208c83a83810b1231942a6857f18d50976311822900d6470410b876320321e443b7871b239a0bdc12e55d588620cda7a1c06b1e85574e2f1842320521d341be8011006d5746062823903f2573e1d09298a7470ffc9d1556f87fe31826b7c22b105635bc0d58c552a533ddc62c510f82ea05b4635853718a13ad6000800b1d69354e8878c5f02da05c46288d53189d443e0b086d9061915fe20a857f103a1ebc81487c506fa547c190801106460fb48878c608aff058411780c5082a192432686210d9254a41be90290f92547c22283ed0b0a4f2c2bf802d18a205b40b58c5f189e0acc087552982c20c847c9853718a205b40b58c5f189e092c159830ea21f08bc20a9563279614dc299862118a240240b6816b18aa317c627952918ae178c0fa910eaa53031415990bf18ba0804818954f18b116261938c6506463184003800d064208bc06284150e46411438c87cd0f221d841f684450b12192432585dd0bc6315ca948c6b2ac614cc8048c552382482462c5529818a08bc3678c5f0496480438e81fd18a916261f6832718ca0c8431093cb0b1231aaa47c185022a12ec1d18c68a17f0584a478c53217e039408a8c5102da35fc62f548f82c645ac6285469847610641c78391093e132c25f85dd18d631a436781750c9a47c43f8881ea443178c19184230705425e84b84da8be317c491054198766364238fc0af123a1c7c8a44f5d873e0e847ae53bba7761404a474c8ba6ca4d9a644d419150d2cb66448c8a95cf55bc59682f115cd2a6eab782f505e62a6a6cfc4bd09661a4a264c4c309923f7a676cced1c8204946cf4ced824e04dc6ca4b31a8d22cc263bc127026204d46764c7398e6086c10b8c7698e731cc10c8da6aa4f549ca9455cd899e1a4aae5d4991225572608686b909a9571e2368de49ae736d46b94d7dab8e35f41f98c66ab8f0fd41f78c64aa6b30fc2798c18a0df02fc83795349b3b00bc0dc8d9d06dd37866f08c42ab8b013c1b755c1864a5702ae1d5bf088157061f795350c4656fe3e387b1079554d61f79534a95f05e48194be1967a1bb45f0537da09a11028e6c235239922be23488af0a51346668c8197032224ba68cc9e5031e24ca661c6ef0dce27ba643c9e5180f1ba45144b5983da0b12590cc070dd22d6258dc2f5295d2b4e5698b1b05e22d9a56ccb2115b20bc45ba48cf919e2d143778bda919f1ba43738b3a911711bc9be485590aa222a461c46709c6121a45ec469116f03cc24348ab8dda230a42ac855119e22f445b88ab1163081c03a806f00e601c403c8cc3190e0f1c09d88b09927324c68c55bd8a1a2432addc35f2a05414e1ad9052a7eb143424b4e7d923233ac47f84f3013a024c012801711aa06840cb80fb1a5a03cc42e4de5878e4fd42944d358436086469a4d1b9c6e047c6dd4d099cfa342264bcc971bca055468d523d883648f268ac1551931323e6478d14ab73027c04e8306ab6f23543748928ab6b01d4039863cab67124c1b645118a2246a2ad8d19f229e102a438c35f10e223d29c5c6af271556be016847d2aaf1504aab853aab5b01cc03a9102a1a315bc86855aba41221e431c55a98dde2b7a112c22527fe173aad3c5090aba1672ad2c50922b1568eacf8c24ab4314dc7c441dd834e07dc0ee559f8dde2dcaacec6ed16d9492e92585d0a00340042e5559b8022076a952c5a9254956660d79520ab2f1bb427455958aea4522ac9c6e9185922fe06288beab231adc16253fd8d464ff2ac7c6630c71412e0c4857a855b182c82582ad0d25563625b8f94a097092c825558b860a044219bc3370a660faaac4c2bd0582) (q (ReplayFast.packedGroup 6 0xc560728c5100d203a407394f901ae58cc14382b905660a9c3498c5f18ba05b4b208c632c7217fc2de8c6d19de108c62c82e313aa41143c790cb06260c5462d919518a527566778c59003e009406b80b1017e02bc633842718ca473431189d4ac8358cc07380e905721a4c015860103d9182630086090d2558feaf283ceac7b035c08a960f8d6a36b2a7cd60f29f231b2b1cc02b03d9583eb078227005607ac11d8c5f2c1e0acc15095ecac6700ac0f554f9ac1e089c01590948bff17fca7c5631826a31a2b07cc570456316c06b8025044e58c411b8c5f003e47bc629823118b208e4636802b04220c1c42c826f2c1e03a4831563198ae08dc62f822701ae0c3411c8c6d04623164113802b0cca0842b07c6d50c621a4aadfc6db0d0e18daabed34105bd4b66219862f23ed47260ba90bf0546317a681c17302de05d46278c5118be04dc6818c5c97db035c08846fb80ae161c26e8417017e035c3fc87c510824b648ef83ed00ea0cc42178f830a42501c24f83970df604542f6801908fe51ea37dc587017e035ca0384a1099304446274385aafa132463581b70372367c634858718da06d462c802f070a0e44a8d839918c2154c8e484771fbe133c8ef4553883210ec6328d7d25b2188c19295be870b31b462c823500d602fc217838518ca18fc311858708320eac5eb906722ce2fb45e684450aa61beaabec02f072e552cb0e8393082210d46328c6d18d655f462b81b518b2188c1dc83b318d231846da8587064a56fc420557d886a31ac208957c9f0b05a47c2557d87320ee41d98c6918c236d42c38325007621048eb87c703ee1ec462a83cb035e188c62c538d876e43ea9c1c26d27064e3293ac2390952178c93a51f3883208ec3d14fff835601ac05f81fb05123ffc7fa8c510e9a47ccaee8c6b02e2313c07287aeaad7317c0b88c4f02ce450462955618846178c1be534d83f24d32302c5dd0c0931fe03a84310ce231b4abe8c5318c631841cc843b01ae0f0cab085dd0bc6315c903823f210621e40289209204607b401595f7066e31fc6275561864610541be8133023e1ea462e8c4f097655847f894d918ae0a8c628823918be01a4ab5557d8876035c06690b9078553b613780e929d94b6605f843b18ca35f4209843e873b0e7462b86750e3307e462d439d8646108c1ce85dd06fa40a426e871918b602f40fe8c5523be404c1538c5f2a9e42fcaee8c588e3304d462980d7232918162f1920918ad15fe7fe8e5081af035cb188c672c66318c05583a718c244ec2f992d881af58c463380d7082e31ac0c3817d0c09035eabe8c5301ae01a4628817f20c5035e06b8c570afe31b438c822b2c1d1c662bf8c6d2c62319c05f871901ae315c0b0908903f2583aabed63118ce02fc38c80d718ae05840bb817b18a2317c0348237211207e42bf8c5b204319c463647198bba58cc631963118ce0584055957d20420e448cf832918ca01b46da8718aafb035c62b82372af94086b1c9020ac7744ec6305639ac660ee46315633ac62319c06b8c5702c258cc627818502fe061c0bc8c5f18a231ac629823700d2030c1d08f84ac6f00ec63056358736445ab19cd392c62319c20a80d718ae05dc0be817b18a231ac62f80bf0952209aabed57d18bd58c62bf96298cde31b2b0bc67518b555f60bd81850c0b418c62940d781ae05e462980a90afe40840998c6d18ba0a9c0f896170c0a55f2acdc5fb03d9035e06b92d98afe31b206bd2d901ae418e08f8c4e81af06b40da8c5901ae314c0bb817b18a2317c17186710c0f316462a8c5b042e268206bc0d7189e05e462980a90afe04cc6368c5d20c60a9c8ee40d78152566c143857f023e01846368c5320c605dc0be81ad2402035c63586070bba318c87484a908421cc43d48380ab3702a40f581ad0afe418c636557f83061b7a96cc0a92129418e62a81fd2c1d15fe2bf902198d2477c09a817918a515fe2bf902118a515fe054811f0266313c62e857f18ae0a9c0f8957f2c2d15fe0559631023e313c0998c5d0d8a58a463180bb02c2061462f823b02fe314403480910fe241143f987a30e9a40a40c38c6b0d9e418caa086212b36127c96c8399077e15fc1be559ba3f20e0c030959aa5b331ac62881610156147428d85851b7e155c2928c6507d60cac96c5629877212fc8c0838f0a360ccc24d50638bba178c8318c62a04358c40bc817702fa05ec6278c5118d6317cb148c572c5a08ec367806902c202ac39188270f22127c254864d18c617748105631884a58bc635818723bd58be21184250832107c6318c6b18ce31941da958cac53047c62996292c5b02f405f961918b558ae2548380ac5305ec62f823b02fa31ac367842502ee3144034816101520244391878d0f2219342ee81f124120a1c1808c58ac4f003462c83830bba4822b12d54f00d63162b11c28703d5588605f871cac3f476469c43378c720cdab0ec437072d586633a8c66aac321e420a823f017e0e84b0c95612c3700cc01c803b18aa31840d68df0ac331c0c383879f06fa177490481ed03e231640db82b305721a4c62f95dd02ea05b4635853518a155861d080bf082a08fc2a694d918a201a4ab085dd0bea0df463690292c2e0acc62f823b02da1e8ab0bc1eb0056044aab0c23f240e07c4ab08c54a14b0334852561588260c941e556138036) (ReplayFast.packedGroup 6 0x314403494f90056107c1c586c9099e318c2f1854318a6058c8228f430fe6156e62c95e50c9d150e05895cf23b1133e1c582fd01d2039c01684cf072e1abc7d244cf87161b2415b8c6d083e009400f80d705fa02bc05880e518a201a407394f9093e3ea4635816f0a4a02443f8855a8717035c0468c5f0716042c188438b8716318c15b8c6d083e0f1418c8025003e035c17e80af0162023462f831518ae039462880e929f200b41cb85dd0a86579c635438b856e31b418a8c570bc61d6a15bc319004a007c06b82fd015e02c40468c5f062a315c0728c5100d203a407394f9005a0e2c3da86211046319430182b70ebe1a4c318830f18b20a1c08581ab1fea1d2c3a690190f621e8c106813d099d0ade06b808d056e317a301c0d701ce03a40468c5f0f6a208c632838b0bba180c3ad8c62904718bc15b86928f6b0e2c17e808d18be03a407385f129791d6e18c8025003e035c17e80af0162023462f831518ae039462894f90836150c63586d502c6314c8ec83a10de51b5603490172a920a1ca47454380d205bc293d017050e0c421c5c319004a007c06b82fd015e02c40468c5f062a315c0728c5100d203a407394f9005a00ac36486d50db21a4c635816f0716319420e85250122411439187f11ffa1ee42ad849f099e084462c90851fe9133e31085bd079e58741938c62888f04d4629438b8c5e207a15bc6d5056e0c3a17ec2fd06330c5462b808d18be07ec0fc8c5d225a316a17ec31518ae58b418c8c5901ca3144074838b18c610d4217843718d6150c6328c6d02de149431182fd143d0e2e1c58c67062a315cb16831918b210440468c5f01ca314403494f901ae111c6368439086631ac632816f0a4a024482287f11ffa3fd414383110d92421a223c1ab0822039462894f9006e178c3a98f430f5205bc4118c6b064e10c4632438bac5a0c6462c84110136023462f831518ae039462894f9004a10a4864842b18c631b463585e302de3d0a18cc411011a317c18a8c5701ca3144a7c831902de31ac21c8435085631b46318c670bc60e8437981fb18ba0a8c85f431988220c5462b80e518a201a4a7c90450e461fcc3dc814318da0c642178c630bc60e2c1e6c6210c910e2e015821086330394628806929f2104418a8c570e461ee40a1802b04220bf66328c6d082201a4a7c87230f7241143f98621119a0bf42928c6b086a318c2f1864885fb10440168019079e0f34193832507da318c63083b306d5050e208802b086e10e42198c6318d6319429283272c7d02360728c5100d253e406a802b02da02340c9844720220bf42088437087210cc3918c6318d631943dc852524ee0c9c1718143079d0bf604680e901ce17c4012801f01ae02bc2239011011a064c0728c5102da0c5462b80e901ce0354016802b0ebe133c17e8c650f6a08447c98c590a420e2a17ec02d011a133c2ab8c6303260394628806929f205b418a8c5701ce03a4012801f01ae02bc3af87230f72111c3c6901101aa00ac193875b042219b462c86c90da60b8c66583010d26051417e8295051e169c293881b0e7e0c640af475b81ae18841e78521105a1a4c318875a905b1b4c2668582899f02340c980e518a201a4a7c816d062a315c01680e701d2009400f80d7015e1d7c39187b9088e404406a802b18d620b4632852524ee0b8c62c82110c62188434983cf064e318c267961c905b31443da881f8a7a0faa3dac6210c661d6e3ad8c588ebf1d7c6358421083a318c6328771ac3a4b64ae6475f81ae155c631841518ce1d7c20d8c648ebf116c23093cb2472194c34984cd0b01155e265961c888f02340c980e518a205b403480e901ce53e40168091088e31ac2ab84150826318c63284cb0c06552a2abc02d01ce03a404680e518a205b403494f9062a315c0c98091004a007c06b8411015e111c635877118ce47648508c532186316a223c4170842318c30195e92505064e00f802501ae02c405f80af085a319a046c0e518a205b418a8c5729f2035400f80250056035c6368447016202fc0578c67085210ac2138c6318d631942f186cf0a4a023440f87b52a8220c40a1c62104223162046c0bf18ce10ac635842718ca149404690110fe2050c2ab858503263e84629444798da0394628816d062a315c03494f90ebe275404887a30fe240a4594849f088e318c2f191f907060044030882a888f127c0728c5102da00b400f802501ae132c25f8c6b18d21b3c41691f10a4214946338c65229e111c7c14b2981ca314403494f902da0c5462b89d50e461ee482287f31ffa00b45948c6b1f4e178c631954b07264e3463283b318ce14946d08c609f4f1b3c18a8c5729f200ac06b95410c42084462c8e51050e0452594c9d5005a44f46318ff1062a315c2f180e518a201a4a7c816d208a3ff41438e5103c2405c62c81a703f231548f38c5a93ab039c07284250846107c6358c6318ca3ea4aa5475f81ae1d7c35a86b702291d7e2ee8c6d01ca31440b682ef062a315c03480e901ce53e406a802d003200ac34985bd0b6a084462c81ab05c61d7c104820d0c4631944ea80911e8640440a281cd0a4231547c981c318d61b8c3678b2893ab039c072802d003e009406b8411084a106421183e518d6319c63184471f5243ea3afc06929f203543af901920221c6c0a28423083e14846318fa718c9))))) (q (q (q (ReplayFast.packedGroup 6 0x92c0f582a118ba00dc0928c4e824758b42ee8c5f0bde17d41c381dd18c631b42118037027253bc627816b00d253e406a802d0032007c012802b01ae4114391901b0f1e1ea424f84a9094631ac63481230602316c850904918ce09bca3d82bf1ee21b1483a851b18ca0efc63f4301806e313c2ee8c5f0bea31b42f7838703ba318c211816b29f201a4822878f01aa406c24f812300560bec1078c5885f707746318037189e01a40b580d529f2406c2518c69095231ac17182fb216e314a091c16b048a581462c8c6702460c021c3c1dd18c631b42118037189e05ac03494f901aa00b401580d7050e0adc62d80bd03d6553c38d90450e4602b462c87330fe61ea417181450a4218e41f58c65064e188c93b83830c9e31ac24f915c83bb077401b8c4f020200dc62781dd0c0e315c1498c5f0ab60e1c2ee828729f2035c18386d58482091c62d8c59017a07e47a146078bf60e1a2adc1dd050e00dc627802b01ae477cb178c6d23a6315c1498c5f049e0c1a293c4190be631b21cbcc5f239631621c5c037189e007c01280d7223a034462f90830526315a1c3c02d070e0e5c1c8438783ba0a1c01b8c4f005a00ac05681f318ae0a4c1468c5f18ba0e2c1c98d7f1a71077601b8c4f29f203540168527082210d4217842918d63194633817300da02fc80d849f094231a40ee83b907250776293843518d600dc627841102e610a463380bf01aa53e42178c6500da406c2508c69093e41147fe85dd070e049462e85fb0d8a315c28d8e5103ba11d462c8c55254e126a293c52718ce00dc62780d70ab6180e08f903318a5156e01b91de8a4f00b41cb838f0ab6149c635455b817e00b41cb83910bba0e3c23d849f006e313ca7c80d502e6105c80d8069256a314462b80eb0c11150e2a180628aaf07e49a68543800a0762293c037099f12dc8ef4397806e0e2e1dc91de86331cb472842fdabee02ba15bc23f0056588a104d01b011b0a1c0f7405d8e721e3c3b087350e9a06ac149820903b2095c8654037a9f2035401680e501ce03a46288069011a0adc01b8c6d0486093c1248c5b18be316405e82e300ba0bf4631855718d61dc46329277083a402a17ec08d006e31b41268c5705fa092462c824318b607e47fa828701ae0c6408a43758342314a18cc08d006e31b41268c5704923164a7c80190486316c0fc80e518a2093c62f82e3017a039c15b806901d203540158607063205148088091084231ac0e684cd22010c66046803718da093462b824318b607e41248c5905fa06aca7c81db017a0adc0728c5100d2148418c87050e36106c20a837518ca319c9a68f7d2c6d0c66290808d006e31b4121824f01ca09246288c5f18b20b8c00c8c5b049a315c0fc8607035653e4056802d005640643cd820d0c4207341f585c90bb231946308327078e0e7c01d834a85fb023401b8c6d049a315c0728c51049e317c1248c5905c606ac1218c5b017a0adc056806929f20354016874b0e9a406439987a3041a051420d86210631017601b8c6d01d2039c2f84037856e0394628806901d2039ca7c82fd18b60e2c01b805d1f36318a02ec4230e3602fcb0c403787161d2c04682fd18b608fc62b80e518a208f462c81ab056e01a4a7c89d50e360e5c631805d006d0e5e04682b701ca314403494f90716275438d80bf18ce02b4016922487170394628808d05fa316c1208c5f047a3164171823f18ae06ac15b80ad29f2035401690190e6608340a286210c460c6629083eb18c90bf60728c51011a0bf462b824b18be091462c82e30056039c07483190716317418989ce8717039c074802b054e58f40f743198402317415381ef0bf236b217ec1f9017a0bf46358425056e0394628806929f21e8c81490451ffa035c18c8c630bc600dc80b8011050e0e0c24f811486330adc0728c5100d253e404680ad01d2039c01683150732211218ad0890e3a177401d963a85fb00b417e84190846319c2a18c6285fb02f415b80e518a201a4a7c87a3011a02b401680d705fa318c2f195d3202e0e8c14390e318d10bf62658397071e17741cc9088856f0234056809901ca314407480e729f200b400f802501ae022c0b7816302da31ac6298c5f1f1e47bc1258c6d18b6315c0fc82b718c64a64ae883a318ce40cc634408d81ca314407480e7005a0bf42678c63011a05bc63582b789963e6c1cb408d804a007c06b82fd015e149c62991d9056e31b48528c5b08320c64058808d18be0c5462b80e518a201a41c58d6e8a4f133c63182b718da00b42938425083231ac633854389964e32293c0e518a2058c1c582b718da0c64012801f01ae0bf405780b1062a315c03494f9005641143f985271e86156a1c5c4cf18c60e2c63282fd01ca314403480e729f200b42ee954b072212fc7d4839922760edc6348c6b18c21bec633452781ca31440b1806929f2009400f80d705fa02bc05887230f9a133c631838b18ca039c01686c90a4e1774aa583911f520e641db8c6b107a319a293c31518ae0394628806929f2009400f80d705fa02bc0588319011a149c62f44cf8716319415b8c6d0632009400f80d705fa02bc058808d18be0c5462b80e518a201a407494f9005a178c211854318a6058c82286d5202e1fcc40f82870c42193c364831087170adc6368319004a007c06b82fd015e02c418a8c5701ca) (ReplayFast.packedGroup 6 0x2640cd40598412315c0ee8c6300b2317c0e88241048e093c62d8c5918da01ac0d585e32c0d074624f81d10ab60c5c63641d18412315c0e8828700b2317c0ee8c63024631aca7c80d70e461e440f090990c9e31b20f0c2870bc657d20e8c05918be07746318037189e128c634849f024631ac00f802501ae078463695db056a3e3c33880d280b307746318037189e127c1048c5729f20a4c15b81e118da156c3d1871b0e0e1d34180837706f2150c1048c5701aa074402c86f4860353e43d1874d2052082462b81dd0602318a0f0c2b70412315c0918c6b00ba31440ee8c6329f2007c2f183170f46405c814874d03f2078462d801121520df41d08c66862f0774631820918ae178c320812318d60174628802d003e009406b806b00da019462c8c65086214dc1f580af287a18d496d42b78412315c0918c6b00ba31440ee8c63005a035c05682b700d601b462c8c65049214dc1f58c6d0b0618d42f192db00c90ade15b8c5b0412315ca7c87a30e9a0c5c636824918b20c660fc8ff4862f077463194f90bc607e40ef42b78412315c0ee8c6329f2090c11e8c6d18b2178c0358ff91ca108261048037189e0adc11f8c5b017a092c62f817100ba314407680eb2c1e5832104c12318d60adc1228c59049a31b403594f9047e316c05e8037189e092c62f81710e461ee420290450f1e02b406a802b01ae0c646298317041205c424f85830d92041417f440580ba31440ee8c630a4214dc4188c6486330adc1228c5900d653e411f8c5b017a00dc627824b18be05c439187b9049a31b4056812318d6017462881dd18c60c6424f84a318d2165c0c98f8918ca14844184319856e08fc62d80bd006e313c1258c5f02e2091462c806b29f203540158208856f017462880ed005a006400f8025005607ac0f685ef28f50ad621c86d923f9064e21895a0828b007c01280d7016202fc057842b18cd048e015814518ae064c1259623028a315c0c9824b006e313c0b981dd18c612a402e8c5101da03aca7c80d5005643a439887a90246406c035806d001a316463283830bba33bc0f98635056a1a4a091c02b0245064e0a28c570056317c0c982b7017a316c11f8123824617740f642b798be0adc0ee8c6301aa00dc627819321d21cc43d4872b028a315c0b984a900ba314407594f90056406caee800d18b20e0c12285dd0ab607cc63682bf12261acc367890a856f077463180d5006e313c0c990e90e621ea4395814518ae05cc25494f9056e406caee9626856f017462880ed017a316c11f95690bba048a0c9c14518ae0adc62d80bd050e00dc627817303ba151402e8c5101da00ac0f781eb080a58320a2c037189e0514149860718bd05160a28c5b03ba318c0c98c6d0bc60c6401b8c4f02e612a4a7c80d502464ad480d4607828a316c0ee8c63032631b42f183190a8a00dc62780d7050e0a3462e957d061d0c660ee8c63006e313c06a823d0482316462f8293063243a20c9c14518b600dc627817303ba318c25494f901aa035c12181930ab6406c14387388ab700ac035806d18b235d463242fd8bc607e40464145817a00dc627817303ba318c25494f9005607e404685e318da0514035806d18b2319417dc2491ae9051601b8c4f29f205cc0928c5d03ba318c25480d52036477c0a1c28721f902368c295470705017602e855b18da00dc627801f004a035c121819305fa156c6368037189e05ac03481dd18c653e42088433087210b43918c6518d6319c3d4832709520e841bd405d98b600dc627808d18ae050c1498c5f050e017406b83068287316c02e81dd18c600dc627801f004a035c0a28c5b0286317c05e855b18da00dc627816b00d2077463194f901aa007c01280d72036127c25484a318d631a421c8f8f0db2576c8fe80d28287017405e855b18da023462b8037189e05ac03481dd18c653e400f80250056035c303871b208a209c17d87b10f1e127c25484a318b231ac6348143042202bc310863318ca0c9c1e78521287a15ec364859705fe0c5c629460783ba318c01b8c4f003e009406b814588221054b0f80ae80bb02f42ad8c6d011a315c01b813929de313c0b581dd18c653e406a802d01ae02b4127824918be316414982e300ba0bec0a28421083610542908c6b18ca319c1f586670b0640e423d90368ab7023462b8037189e05ac0ee8c6329f2178c211855b0e5a316c05e860705261b5462f472d8ab602b40ee8c63011a315c2f18037189e05ac06a80d7047a090462c8c5f0356580c171829324ea127c25190350c0e31ac634874b017e1ccc6338d5d0289156e0ee8c63011a315c2f18037189e035c2ad872d02461ce6149830718bd1cb601b8c4f011a315c303829318be0774631842302d653e403490450fe6156c2f180d70c9f0c3c364864c8c0f07746318423006e313c0b594f900d21c8c3d490451ffa023462b85e306030c0480b455b83ba318c211808d18ae178c01b8c4f02d601a4a7c82870246411439190171ffa1ea4180c1e1002201841be412383ba318c01b8c4f01aa007c01280d7016202fc0578c670856109c63587a518c902360158123011a02f43a38c5a811b048c180802b0ab60914125823f18b2317c62d808d05f5156e0919638870f16542bd430183ba318c01b8c4f003e009406b8423082a31b4633824d101e34e2091c02b0246)) (q (ReplayFast.packedGroup 6 0x35c20880bf0832104c6368c65048601d405740bf98b6408462d83750aa63164118961718ce02fc220806b0f461d3472882870822048c02b803701ae163c6328075015e090437acc5f0dab0a4caf8458f98b60dd42a98c590462585c63380bf0b1e110637a8c5a8823154c62c8231088207ec62e961718ce02fc62d812306ea104421a842f086e31ac6328c6d0b1e47240b98c4e8b1f188c03592308aa708f462d4441ac2e319c05f8c5b0246015c1ba80d7088231742c7908b0aa6104421a842f086e31546358c6518da069c036928904723ff438c882a8b1f110462e961718ce02fc62d812300ae0dd406b8c5900d608c47ab874d1ffa163c36a80af082210d48228c6b0e3347249398c4e8dab316403a887b0daa31922c7cc5900d602fc121824118da317cab591f28883585c6338c5b0246015c06b844118aa154c62c858f0e32319403a80af048609046368c5f08323ffa38cc44118aa154c62c8c5b06ea163cb0b8c670246015c06b83c508263ffc62f8241015e21ec36ac5ed0be618fc636862310f9163e9aa8c5a8aa7585c6338c5b0246015c06b908b254e10bc6308c6500760e9c8374441ac2e319c62d812300ae0dd406b84410e06403cafc928918b231b421b908a888300e401b80d70a9a0eac092855318d1048e33a935718c60dd406b8c67017e0e8420a86d518ca41d481487c902463164039908318ae19c42208c6d1b6a08e42c792a703ee315237dd0bf18b9048e10286d518ca318c63383a126ae035c37d8c5710f208fc9328123210618fc30a88ed18d91bee1ba82310dfa1bd68a3956a822f0a1c14981168dab4d5c06b80752106315c631867118da319c11c858f0da707ec62e81f704fa31522c7c0bf2b9d15fe1d0854c8aa74a346274375ac320dd411ec23d04c1107eaf98c5286eb02fc3388c6d0da6315c2f18c630bba0dd48cf8c6518b2107c63093572275107e20f83a72b810dd61cc86d318ae19c4636823901ae015c1db83b90766319c63086f521160dd462c8c6b00d61b521bac0d700ae422c62c8c690bba0dd42bf954a86eb319c06b85530b0a163c1ba46f5886a10bc6358c6500da1b561d98c61077231a41cc8d030df51b4e2ee80d7047e4d5c93246259fbe07b212dc21704b5150e01b8bec894f10541cd90d28117318c62b822b017e104401b80d72ba231b4219843918ca31ac03683270742022c82287f90f463ff4381902906f657bc1438542811700dc06b8173189e022ca8a87a70f523ff438583010a8512960b48c5285c331b42198c65087231ac1d0832700da069405f8411006e035c0e781ad036a315462c8229042e193c82287a31a9e1d8481491c106f60df431295ef094e12942549091189e0b84afe464fa2ea181e0b981752bfd18163028437070b0e14acd46058ab6035c932457f8996477a2adc03701ae0334293cc532be610160998c5d054e418a1c5d20118a90de601c80b1026a018c62981fd019a316a18bc22b006e035c383874d0aae477c180c287021d0ade05e8444841307e411580bd0bba3ad429387f883c331a411780bd0746078462b81f9253107867b282a723bd07761d183a918c615f463041d18b6e176a0cdc111021e12d4260949e828b0ca4a0c4123849a17d4932408b806e035c889405d864e107c3cf837d0bc6315c2ee9515093e1e5c3ac806d006e035c02e8c591062188c290808b18b608fc0f681a5041a0b8c083cfe918a1022e01b80d7017a1fe40b884c880bb0c9c20f879f0c0a0df202cc16923e900de0168037189e0774631805d18a203ac07680590822108c210841b082a31b46358c6518ce14dc1f5862f0d261b4c7bf8d3880b300dc627801f004a035c0918c6b0116041c6368439015e587c02c819b18a501660e8808b020e31b42ad812318d6051402c820918ae07746318037189e53e400f80252a1a0e8462d90ed03c21e9c3d48ffd0e1604042ab41e183ba318c1d0810718da048c63581d129f2016404581450ab643b4a8a8d5318c907460838c6d0412315c0918c6b003e00940cd8c532a1a1c620cdc03720c5041e01b8c4f1a72022c0918c6b003e041c62d802526ae47aa083c1dd18c6082462b85e3024631ac045814500b200dc62794f9003e00940fc808d02ca314c84f95d118cd022e02c820918ae07746318037189e53e40cd808b03a231b42f1960b18be09041238c5b18b207e4a348f5718ce1d4c3d491fb244231947be8c60811702b402c820918ae048c63581dd18c600dc62780d5011602fc05e8c6718b60e2c121823d020e31b462c872f0bc615fa0e8c0590412315c01b8c4f29f20354127824918be31640b882932125066e02c820918ae048c635805d18a200dc62794f901aa14dc632806d03360744636824f18be05c483d41d183360174628812318d614dc632852100b2082462b81dd18c600dc62794f90bc6582c8ff8c5f0c46091c62c419b815a01640918c6b006e313c06a808b017e02f46338c5b0716090c11e810718da316439487b1080901661048c57024631ac0ee8c63006e313c06b849f094631a402c80bf017a05146338c5b015a16541c58243047a15ec6368c590bc63944683840480b307746318037189e128c634849f0412315c0918c6b00ba314400f802500b205940b88c5318be165c15a8c6d0336427c63395d118b63e848f5419b8b2e) (q (ReplayFast.packedGroup 6 0x96e08b8c6518da022c631842901ae015c0ef81dd0412472c62c862300ba315c04780bf045607e488841dd822e3194036808b18c610a40478057017e017462b822b03f202f406b81dd1e86090c1cb41dd817e017462b822b017a045c632806d011e022c631842903f20c540ef80d70bba34740ee8c69097e180c6274243811e02fc02e8c57045607e405e803701ae405c14386d48413317c21480d702e205d40b38c4f18d6314c88284cb0b323f8c2c041df8116090a08bc08b18c6045c0458c630bba0edc0ef8c5f0116318c7ca808f017e02f402e8c570456127cb058c4f097e31a42638331085221140f2c03701ae04dc087829f18b9077e0458c63066210a40478057017e017462b81f9017a035c8e58c59076e4e348cf85dd05c23d5cb048c61201e00ec381934d075231a425f958d189e05cc6354117876e467a047c11723be022c631805701ae58bc636808f18d6105c20e8c6718ca0ed480e865d233d023eb178c6d0116318c94384b718c2023c63383b5024717cc8f4408f8076023c0458c63017e017462b81f908260e9c2a68c650e060824aa541178116318c01b80d70222132c6358417084a58a4633408b806e035c045808f022d022e01b80d703be0a1caf88123017e017462b81f90456022c633819b017a1bcc06b817302ca31ac62995e303410406143803701ae0404af841df8246022c63380bf017a017462b822b03f2066c3378c6d0de60e7c63081df0ea61e440f0894f18ca0f349d141e1806e035c24f81030991048e01b80d7022f045c88981228337178cb1441238336106c2108c65024631aa0cdc08b18ce02fc02e8c57045602f417e96288247022c633842b02460e641cf95e32ade118a091c08b18ce02fc02e8c57045607e405e92992c51045e0458c672c52045c2ee80bf00ba315c62781250116319c11581f9017a035c94c842305fa0e8c0118f43093e12a46348c5918d61654215858123963f8a08bcc4f017e017462b822b03f202f408b8c6d0bc6108c17e8065020a405a08bd61101170dcc05f805d18ae08ac0fc80bd01ae574404583a1082a31b408b8c5900e609240578053189e048c425813d8f461c74876874d000a04140ec412382e2066c62f411780ba315c05f81f90456105405e83a10de61774ae88c6d06e6022c01b81ab022e317c12781230336313c89a807100ea3144632816f064e31ac36c9061297a0c5c310875d0f66083409e83ce8337093c06b816b18a201c443980ae8247017462b81ab00d610541d080bf045607e405e803701ae1e8c876874d093e076408284c8822f017462b81ab00d610541d080bf045607e405e803701ae048c3d190ed0e9a127c08b81d8824710541d080bf00ba315c11581f9006e035c0b88c4f024607643a9900f0e064d340038111093e454a091c171189e017462b828705121bea02ec0bf024609349b68123048a31641268c6d017e02f40cd839903ca315402e820118ba0edc1e083bd18c631a4630839d03c101761cc824518b201ac1258c5f049a31b411380bd076e0ef46318c6108460c8c01d80630e3a1c0c0ba816d02ce1e7c02e8c6b18a2314c1bd8c650b32127c0c94243876e318a0f2c03903fa018c38487730485066e091824518b2093463680bf0336318c2fd906d229e467c19a8c650c7e188c0f28f65279e3dbc15895ec83cb316462a81fd04bd066e091824518b201ac1258c5f049a31b411380bf017a108c0f2819b18ca4e8c19583ff1efa1884a89836b221e013c8228c550ec247020cdc123048a31641268c6d03ca066c211824b18be027c05f80bd006e096c12e8c5484b701540d6804f0bb23d94018861f065e0cb435682670d250796630839f0336048c1228c59017e07947b2960118a90796630839f0076066c091824d18da108c1228c5900d6092c62f8227017e101462981e503fa080462a8c5d03c21b142cd87b683cb02f438e881d13b5066e091824d18da108c1228c5900d6092c62f8227013e015405f80bd0bba17e42f781e504b631941708c6100760c8c1cf819b22f50b8677193a284b731b462c806b078a188c193863f033627fc1cf8c6104b6315412fc2171369096e0278df08337177421180bd006e035c0fe820118aa317412d8c61073e0e741be8c692052066c3d18171189d096e13991c68247015405f80bd01ae048c633901d18ca01b412f8c6304b6106c19381fd040219bc62a8c5d18da480480991dd054e0a74154822f0bba17bc62f8c4f0d2605c43d1902906fa0e0c412839907460e7c24f8c6b18d23184af186c5200d097e0918c6700aa035c21480af005217ec1db914e84b7048c633805501ae0f1412d8c6b0856545c0578c590cde31b4311866f0c7621f212dc12318ce096c1d18c69006e035c819852684b7106c036812318ce02fc05e866f18da08bc32786f70e3a177401c838a824702fc06b812318c6105412d85dd0bea17e42f78c6d045e0b8417b81fd0402315462e825f20264774153864d0c92317c14e8c4f0c421b3c349817118d61bf463284310a6641c217bd61b0afd0b8620a83a1017a1c0c385879f0f9a0bda12dc12318c602fc12980d72402315401c81fd0afe1c243b9876303da0b8493242438452096a091c5fb070a17ec06b843724c902fe62d81232c2e319c05f8c57047e17ec30240bfac2e319c62d812300ae) (ReplayFast.packedGroup 6 0x45c630805d012a024c01b81a5000a00c42bf832918c5003e00086d300ba02c4807800b0ff204047fa9528801701ac034800b18b231446a481d8801301740038c4f02ca314c8ec817318d60e9c1d58c61250e31a2000c007189e01740ed8001001207f40fc813d18aa06b462b400980ba02c40038c4f18be05c400487a30e9a1cac3fc87030002026c0468c61020e315c14990170aae064c0cd85dd00b6003c2bf926b18c6127c87041078002001c6278c5f02e2017405880090ff21c0c0468c61013200dc06b95f318a647740838c548013000462f8007189e017404c8095006e01ac036800b18b231940048c55035e5484630813d011a1c0c807819323ba315a0c9c29303b104f602e809903f207ac62b408d80ba00dc06b811723b2107a004c001000e313c62f81fd0012315c149886480135894000c007189e317c02e800118ae023409e8c612c3e00dc0358c59036a01b4632805d012a548462a806918a200241438007189e026c21d81dd18b6034c8ef81070e061c9c935849f2302318c8748c6b0b2e064a083c05d0136041a0eec007189e57dc02e413d800e313c02e813d03b757dc62d413d811a01a4628806d18ca01ac62c8007189e0174b0f813d0f3e06d402e80992412566c0ed413d874e017404d87030f8a045c100920918ba17bc35b829d0d26547c29c83ed299502360038c4f02e2017405880990ff21e8c38190290336023409e8c5b18c2045c0fe8c55250248040edcc630bba129a0cdc007189e587c02e413d800e313c0b8805d01621fe4381809b012a024c01b843b011a316c069812518ba0a7415480bf18aa041e2c4951b18c502fe0d691c6811b156c02e4001850e001c6278c5f02e20174058809b23be047c62991d9019a316c0fc808d017e31848c08c63074204f4000800b227e4d3205fc03b022e0e9c38e87030016403c0ec408d800e073c35c82670589001e02e80b1006e035c2a1849f000e03440668c6718a602343cf80bf2be604cc09a840518ba31a462b82a3097e317c6318167046e0e8475940bf80ba001c0688c670a86105420b95eb18c5023e2c58558811b1f1402e8007019a314cb18805d000e033462980d118ce150c25f84bb18c631ac1d0883c800f150c0038c63097e31a404783ab011a319a047c543000e318c2658c6b097e31a462d80bf18ae017405883170f92023463384170b0e1112046c543000e318c25f8c6900ba033c223400798b602fc62b822b03f2150c24f80070e061e7c807808d011e066c0ed801106fd023e2a1849f000e1c0c3cf808d18b602fc62b822b03f2403c01b80d718ce10541bd801106020762046c0070e06316c05f8c570456150c24f83a10746319c634819b0976023c6354007806e035c0878c5b017e315c0fc8543093e01740588095012600dc14386b9000e31ac26284bb18d20e8c1bc806318aa00ec0f28f97238e3182003c22b03f20174210808d02d2314c8ec83a10afe155c00391530ea5023602e80b1011a066c0ee8c66817f316c2a1849f00ba02c401b80d7021e0acc1538c5f18ba08b410080bf18c6041c38187af080a31ac62984210c0e47640eec3a121da00042bf4107817e318c62d80d7006e043c1598c5f045a0ac42a186b9093e041c2ee85ef011e1a4c2628c6a820f1e2c06b8037021e0a9c62e82010566317c189822d050e017405880992402315409b8c6920c231ac21086071fe647d417f8c5918ca1b3caef8c6c817f035c01b810f054e31742a184bf026e31a2047c4210f3e0174058838107060e8400691d9094a1fe202ec1dd01ae0174627817302ca31ac62990b923bd017602e854281170ca41c7405d83ba022c631805d189e05cc2678c6a80bb041c633808f0116318c02e8c57017e12fc2658c6918d60eac2c383170f920ada0eec10718ce023c0458c6300ae02fc02e8c57045607e405e803701ae077c62c81dd18c200ec1d381170e3a1c0c036800b201e31940ec842f050e472c37a41dd83be3164039810718ce023c0458c6300ae02fc02e8c57045607e405e80d7065207743d1806d18ca10bc8e580af18be092410485dd07123ad41cc8f948413022c631806d18ca10bc89d41dd83be3164039810718ce022c6318057017e035c0ee82090722472c057838f18be09241c4420983ba023c0458c63017e017462b81f9017a10bc632806d04120e4c2ee82431ade317a104c1df18b2035c24f820918be08343648858841b127c05f805d18ae08ac05e808f0116318c2178c6500da1c8c3c887f5020e319c21b8c6d086a31ac05681df18b247c43258c690c4212cc25e9586841302fc02e8c57045602f4047808b18c610bc632806d0e461fd40fc843518d647d43b6843718da1b3c41a855918a616147d041df820e319c047808b18c602fc02e8c57045607e405e80d700d606ac7a192030f4617743b087f30e0e045c630832903ba467c941839118ca31b40568623117e083432582f321be317a0eec0bf00ba315c0fc810718ce1c1c08b8c610116318c1cc83b1062d045e01d83a70a99041e337808b18c610a402b80bf00ba315c0fc80d703be077410491cb18b2041c3d9874d02023fd2083c1df0116318c214825b0bba0e441908d1d022e319463680d700ae077410491cb18b2188c047803710660f2c29083ed21ea0974635816f020d0976265859919fd)))) (q (q (ReplayFast.packedGroup 6 0x182416243398d7211dc2b790d11c1e1b7c4ea8305189e14ec2199173067218bc0a3891b005645a42fe86190b8d313e23b856f1c1e1ac45f6d17309a92ca630482c095ab15bc70786b10dbe287e0c0842a8233358471b81191b7526462f782c08f1f1e3c5c3818f132127fe91c853a93ab11dc2b78e0f0d621b7c980894f830245b2485d253120712ec8b991ac91db53a42ae92f6917f194c868487d8d161a44ac345758aea476a43dc0eb029921ce8238b9a90cb307c61b475b819e1d6a393c69d0e4d212e210962a87af0f5cad7483b859237ba419c4192a3d000e0b680029063106c76d482d87de5852415c4152c69109e1598426904f00d4ab648258d625652411c46f2af50e6e0148ad4814f0e6c053481f84de52b240ed5971b9d0d6616c9480810302041ac454b97762f442a58bc6901f031c8bf4537885e3e54259884483cb14dc0f247f180963f623dcc41d07de162c6d0943f108101ee10c807a8f6f0124195840306d51ed605b8e568f5f06048e547a5849218cc8c647218d123ab20bac1750d9e1c82399c73307463d72399c73307520eac7a947338e663d523cfcdc51e611e6e287859c8f23092c0f8474b8b52138c3a5478f8322065c4b6478b8ade392c98683fa8f0b0bc43b746f181e634b22d8c5a90b621bc214bc6a3052d1dce1dc8d908ae315c48a4474b8e963eba3b8c1e7037d1dbe1328fd48ec7143c24b475f8b524ff23adc42d00111d66337859c8dfb1bf424a4755809243023a9c13929d11d461a3930f0e97486c3ea47478b52179239cc34708ce03cc9234733874e3d8a398c47126ee43ba397c56126811cb61b3836d0092102a395ce45023e371a394c2c3021d1c9e2d686430bcd1c668af853e8e2b1acc15e958b05811c3e28c845d0a351c269f193e1175e13ac60146ff809a56ca2abc55718e631d2269c4710a061574a749167065645cc26946fd8b3a3e042cf46fb819a068237ac4d701ba518a2c7c6e9148507660ec8a5b0b1e1ab416e82670c2e46e453186131486137451e893f14ca129c37a868d0dee03748b99061031e14f47e98a5e8def0afc160824b0c491bd62d484dd0d5a296c07894770d26119424387d510024d4452c893f09ba296c0c780fb1fa6011452f840f08ee115c28b458f84fe076451c89a50b1e297491d861314ca0b3c0ea893f0a4e0674521818f03de388a2c7c1d914721a9452d8467147a09944d28a4305e20b2430b861314c629942c786ff052d1bce71186d5823e36ba369c24b03e507660ec864e8cbb04ec0c782f11fba4644aac41d98a1e46e451c865d04fe290c35386ab147a0764178830914ba54ec0828dba8cd31a24247865d84fe1b1a327ca430dde2982326c19d256d189e1e392690c4d192e2d493508c7f099c9eb460784ca1d42046c08d0d1a54fa302c4df261d0a4e7328e87052636a2301c4bb29b117e625d8ff08b1f16a435086848b1317d4a9c455b8d5e15ac33486da8ab331e46e6455780ee31cc6d2821d1b65154e03b8219197d150e16a82cf154114e68ab838e8a4f006c01580fa899f092c89144c98132449a253c04d221112960638086888f012488444418d5e1b7a215d0d50dbd08de11982371c3d109e0c2824b060d107e7088c990436387a208c2f105f22d12202c42707c510068069514879f01b491e43cd868e4fc2071c0e325c90ef6314878505cd0e7606f8fe8872f0114490438b81be05dc7f44389818e01140424385a2ae0e4a1c1c46d24524e747ed437f90761afa1bcc47f08fa3dea1bad4a30d250dce329916e862f2a645524315983e3102189c6af0d4e187a180c3db22550bf632983db2b7d0bde17b81fd03ee388217bce1303f23842170c02b0032073215bd4430b990ac619c83e884871bac12186be853f194c36e429d8cae4452144d1af0ea9097e34681cb06ca176a12ec3610935090e12186ed16ed090e12d82430d32419c3768b688487090c12dc6bd25e9090e32c86970dda2dea104c70f041213e427f8c0284131c3c1048c24841b114420742098e1e13cc60241eb83d634040978dc083d7046c0928d6683cb060c9fb41e1aa0e003c093813119ed077e3448691057d077699985ad26f1076e05481ec83b30b1c16c82cb14ce240c51c41a780ce08a410c902c83370f1ca06922883272334aaf8636817f015405f41439b8633b209ec46f2b01041e10395708203147424b40d789da1afa046c3db0c7901760658082806f1a3c34382bc801f04dc38a400b882e05d43fc4009849e47b2003c0c32271001620080868003001c6278d3900020174066876f18b50006000819b082e31ac0028c63000e133caec4005800e313c02e84152c3d00060028c570002001c627805d0132035c0928c5d05420c1a002c00518aa069c36980090e06403c0ec800100ba02c4080800b0ff100260028c55034e00e43698001000e313c02e80b10136018c8ef811f0732314c8ec80cd022e15fc62d8c6118c600248c083292276127c25985dd108a4a4c8ea92b4800b1b4c0038c4f00ba025401b811f18a647640078703022e318400287530e9a3ff43d4808d00d601b462c959918c9023602e8007189e047c62991d9022e31848ef80b10f4649cc0f08c6b250e318c1d090eb0afd0016369805d000e313c08f8c5323b2003c381811718c2013c002812518ba477c0a181d8800b) (q (ReplayFast.packedGroup 6 0x21fa436c0a3012a0664436488d826a0bda436c86d121a2232436c86300ae028c04a805510ea06840cb88bb10da22646c082f69177015c43a8197014602540d0886300a634c4480889903ee386a45cc675232a1692446c8630b260b1c02b80a5012a014c130888d04ae33cc6af8d93024e38d2453ccaf113b049c2ab48998502164a443c2c50d22135a381d00f0e064d32441c41506f521fe37688ee90cf1574929486390c6219c43f486d80a631da433c61d0b260b1ca4947f78b521eaa2c9c5931abe4ae44704593814602540cc88670b26014c0a1850d0fed219e02b859329fa164c02b8867253e1acc492486780ae1bb42c98057114e0b2443f48638dda015a2c9c8df00ae0294051861d0b260c3c431861310da0bd4433486d90da0b2c011486d80aa23a48db886c90cf23cc44182c90045218e30e889d0046218c02b459390ce164a431c2cb10c5219e7c380a3012a143c95c819911c1164e35380a30b26151421544a39b723c4c2518f1890a31aa436345b1873e366a02bc5b110ce22e44288057110e4a7c359946e910f015c05280a300aa014c44c830705a20a4a428c8510c32231443381c3110d22e64288619252d22d61a3874a90a316c445a88511172015c94f48b98b6222e435986e511ad22e62d888b510a3226416888668b63383c45a88d110ce0b3c46f889880af0b1c45a8e0f22fa0b1c45a8def11ae185446585b108ba186446285a91be2234434b805707860cf416f86b30b96200441f86bf09da13e445d88f9117116c616388b50c2a232c26e85b111761a8470f88751be2143446888b90d7e20e43e888c310a1387e16388b50dd6383e30e88d08b630b1c45a861d0a1245f446845af8b5e16c26f7c2c71bde37c630e88b49bdf1b944684ddb8d4a2f0a6e7c6370c7a0924ab3487d848e21f26e6c68d0929230e07988c29a570c147694d0987e22082652c6eb13f1320e6418d0882a305440aa81531a55054600081511949325e3118efe9907325c0ab81511905087e3b5821e86231b6c1884dc789d22dcc2708b64846b371c78982351dc1371e114822f1de914ce2998431299501662c580589b8726744c58551130d370604e830c9b6b108c1c04db38d72135c68f86911acd36b61e393629b53104c1f8843f209a01fa6c6c50d093936267b8849a9acf4f3ca534d35a97e32b6a48927c98f311fc23e8030859b0b3457189c705ae2aaa166c2cd14560b245c842cd85a20b344f3492d925a31e44a482d112dd31e616482d712a124b64968939059a24ba2accc790ab231ec1fa8dda98cb1b742c14c6380d601b477b4c59882a10642098f60935f106422246f5a41a1aac30993a1120a11bc16e913b0de9265663184d492b716940be859c92a7142c2ce494789223e323adc45d07851d3636f859f0eb6167239bc0ab07c51cd623086768e4b0aa43494713854249f22d9c5b302d605940b88dec8b6716cc0b1816d1b2d16ce6c68d8888d7046c0928d60867f33e40978dba86333bcc7fb82bc854b10cc8f2429588fe03ba147c06920e5016620980c300b24332145cc5912a6256a119ce77195a086474141418a92151c5e2412d851a0a2a07acc651f1501f64d786eb136d01ee20c92d0807b34d40004013a9320a92001cd6703d6004c14388fb1b5a33648b98e0b02aa000c0948e3e800745cc7058179099206647d580b1019a3ba4780800300f63c7c38884270e9a0c6475f401383d6359c4ca80e7050a36b466c8013030a54dc18390d7099217e471f812d1e79004e8b98e0b02aa00f406c80691e3e05b40a0873520221c9438980f51b523ba400182e304663c044a38fed1d7e06ac1478295016604c439b801300fa16cc235833f105d36a68b98e0b00d2479c7d582491e02089c2648f41016e38fc048812d084a3cf42fc8f3e828345cc7058f1f02da44840a08ee912a63eac12486e10dba13347f8499583d645cc7058d67132a05446d4499583d6043c0899131030a05e476985a11e3e38fc62c89949b5b011c04180c71c7e04a46b34da9821e05e471f4da580d608a43d14d83893e4eb42738bd8906320c484695149aff095c0e182b69aeb0d1c98f93509adf4eb45e184fd18493576205884d080d1eae236813b0c4d0eb62708fb10f560eb26a9c50d246a117434486910786185418593ea9a9f16846a4c09b01560662335c3030cd534e629c860a8f5b0ddc35087fb1006201c3d6874726723daa683c5fd18cd163609d8fdd0b1a4f12681c19109e63f4a680cc51029f485441d40ed829a052c0a780ed005a02ac1c884da99ff060c0a54cf78dde2c92676c6ef178d332e35883290aea0e4264cc61916752c4e58d8b1290f705ec76945fd829a03b401686b910f6052c0a780ab030651e40c085fd07211d2605c874898ff05ec2154c7585e2317a492c6e90dda2492639c5692b9131b60938cf898d74c24186430b88520c2a634c56718ad319e347868d021603ba632d4bb1a3d318e2cf817918ad31862808b3498bf04ec2348fcd2ab131760ef824b0e41316e02785d9219d316684e895392a625c417c89488e930fc4209874898af32846c14c558bda44ea629c6db0dbe45643ad921298a30bc4aac495385e60bc44a94a1f8ade383c35886df0672287a5f6c6ab08ee53a42ae850b17d9275634786f6923745b47df81468c13176c0e8952e8bfb) (ReplayFast.packedGroup 6 0x3f0c9ed90908c0f1bbc5ea42b784ca1a8c8738c5084c700545dd826302ba48bc30986a72a1e115c33e82b71672297c4ba8bcb13ee16a43c381c31afe2f3403b865319e22c1c14f840f268219dc0c4836d094e47bc0a5804f19050ade30986072372137415b8a43167e276c4ae8de925ba22f215bc469103620ec15b8ac912f520ee5648930856f16a422b82b690372b2449f460788d2184c22b87790a8a181c59f8aa1254a2572303cbd90c0e2af463a897a8ef31a9c9568c7f2689181e23485a917ca0994351860710361de43c1883b18a204ec4984be58b52252c4df813b1bd235fc3fd80771f8e4f342054bd9927e29944d28a3917a704ec680467d97922cf44bc8bdd13f604ec680867d15752eee131815d16162bb43098b0d0b52115c51e89d10386095c6f48d7f100a01dc3ab840f1eda0cf45e98a94975b33b459c4bab95da2e9e3778b08856f070c12b8de9056e200c03b87d7234e103a5d1c1af2a212c1e345868f04d20a7c7dd9510957f16b464d415d9b0205742744ab78422455412386dc89d313a45a186ef17b113a637686eb1675057647582630ad62f844f884dd02ba13a24f8c457268616941e880c7218235743f4c01d1f250576234845711e604ec3f48b411486189c55086b32a1e499c03b88bd01e605723f4c13b08d2115c3768a6717d6081c4f8854507a214ac03b87e924c61d9c18e822093e349845f38787140115ae22b865319e2419c33b89f10ad60e3c30f831314b316f4a8249f18ca6168482786db0d66473a492c3c52ae923ce479897c91d7357c588480b827622f434ac8eb2ab1087e10f92168c4f09942d58207243a0bb4320878320ce206c3528b3689c71fac59e43bd84ca0b9c1de87830c82206c8338dda84c7138c1318b0117462ccc3138ba70d2a27c452c87879bd2070c12b821f843e201234ac613174919f60c789251fa5189e3538653053e4d04294c87f048e06f4480955c84c7138c3c38bad1762098c5da862716062cd4294846d175619ec23283c70cfa16ac9a0864128b21bbc40a8baf10164d3c970467d8ace298a294c5290c4f184c5d94529878e27cc31385450a521f9c3ff8de914b5189e2d593410c822afc313426396062cd45d686a70ca60ab414f93411766062443f824724120c1c131846d156d098e2d4865326821514353829f05de1a54131867d23720b7426e82c101fa12ec5d593f9157f04ec4b946958ca61a543508ab79756419c531c6ef175d1e1e271878719ea2c1c5318ab70c262f2a55bccf5160e298c59c8bcd156e11942338bbb157e1bbc5e3850b23712afe59c8abf0ace33b255fcb390d4e4ab4215818523a233b255bc34709de2adc492935c94c70d1c6798a630c262f92531c46909de298c55f4b07960e33cc5874cf5868e1a9c32982ad053e4d04177818910fe0814123830717a633d43fd88030efe1f5c17391b90d0613742424cf5a6a2169c67a863697a72c1c5868a639bae200c3eb8d77124b13748dc47878c262c2c5e4846917ba1e1c5ef83c70b5a24949a085450a521fa440b862d040e298a492c6411ade189a3c3cbdd167a2f24329934110fe081490487870d422efc83387eb8dde2f4a3c3c65326821514353829f03120bbc5858469124a364c34a82e70b4e1e1c31b87eb283d364e2a2826323720b7426e82c101fa12ec5df93f91adf04ec4bc487fa25621fca88492585de2c2c55d830704ca091c34a85a72a21138e2718b330dda2ea2156cfe30cb21abc2de82ad2ae51a5640d914b0f060f141738205225513be2d482650d464002271c4e309d32f3c3768b3889c7138c5f08d6f1b0211a41a3869516862d0499e84ef09d224946c148298b560f1c23483471b5a4c3c41787d505ca4b9a34ac469068e364c1e385ab281649546c185450ff6200432086db1f8e204434a93c10c5a0b944144d938dda2faa6c1c3c7233935be6b78d81976e1bb459a4d6f8ca635bc35785bd2ae63f8c156cf8312020ab26b7cbe1068e194c6b78b43167e1d2c59b86eb20ce2cea6b7c3470ca61bbc3768bd917ce419c6eb88030fae20746bb44e396162c0c5838b11068e11a46b78b0f078e3604586865924c2138c2a28fca9b030d1c3a58b050f331ac43cc4d6f960611a432984e31aee1f3c7e386eb1612419c582874b161a4984a1095729abf1bb45764cf584ce24043494cf3868e0f1ca0593db23391e661e3834728161e648ce49258c82419a278c02b27e5138e58184f109c6419c58249018d12532c299912e91f31a842d490e691e71bb44ae48ef808a126a474c0892486011c0e848e1802a31e48c5803091bf158434686870a7618bc44c48d78ba61a4a468c8c50d25232e353850f1175231600a90c4917700542b08d0d0e9a22662b086da90ff170ca9648759b0635ba436c51b0d6246b48b5925290c715842cf484f8cc6497a2c9cb3b0ac22d12149c2d905962b02096c0d12105029606e8110814757ec0884095873e3b3202bc293025a554c6d5405586460d22029c4f901e635d2011c2811a6100861cf8e52803f13947d7401580ae164c163886d0d8a0054376861528ad0056010802310c6015400a81cd012a0294130801f05ee028c0cc401f812a029443182610b2621b436280230c3e015c029801f002a063c0cb88750a1a213c07d825719e9008e2c9886d0d8a0b1c01180570c32))) (q (ReplayFast.packedGroup 6 0x49846768fe28f0715cc95681811b7d1dee3778cf48c0f04ec303867d056d1dbe2bd842a8c0f181c59f467d8276340433e846d166d0ade4ed89bf13ea27f423682b68df31a9c329829f26820624183824710fd1a1640d895c8c5b4d04337879a8c4f081c7014593840e4b1a2b5c13b08da1dea1bfc3c708da04ec979852e85d710d429c4293852613a2156c7e30a5d0a4e4798be102ba0abc1758b4314ce2c445e1818f19360ab414986b31b020dfc238953d0ac21be21bfcbeb0d66543c5e7846d0ef62ea422b837e855b05744798b1119360abc5e18a67055a237c238953d0ac2189c9308ac10d661a12156c15d11e62c4464d8b43031e0abc5e18a67179e11b41568beb0c4e1dec5608ba90d66115ca87837fa4ce01dc316854524c50ab60ae82af17862f3c2368b11168615ac6c082ad0d662f9c15b8ac085d72f84479815d055e161436488eb06fe0b4c6b782d90d662cdc5768d8109da1a6417584710b2654f437cd2610d0b1be436f42eb9682081c359950f167204ec236877b05d62ccc3ee845724ce01dc3168545095a0484931462d8d661b7c9a2830521ed0dfe0ae82af17c223ac2c286c90dda2cdc57684ed0d321a1446f859316820fec2d58207078a0dfc316468582ba0abc4798be10dda2cdc34c84ed15da23ac59c813b08da1a143b78b411616081c359945505d71e04a0b82ef05d51dee934921e8d0b05741578b37167211b457686530ad6360415686870d662cfc31c8aa10b52081413287890d091dbe475862798a209942c286c9168216ac3138207243a11b4176864116721e0c2c9877b0dc20bbc3b74d818ca6237c2b58529853e14a436d4d6f85262a82585cb0b1541357e09d93fa993704e409d8cf3179d2f263fd881128052c2e3768ac0957711bc5da48e782ba357c1578b0b11ce2efc55d8bc919360994178846d027615147e74d6789be125a3a6c74d0db5357e238919b2a7a158497b4d3f82763dca69cc2db13b533d65de8ab9031e5092679c4712a7933c6103862a81df03bc12e803099db06249d28306916b15bc45a4cc78d261154246840694cb17d42f5958894bb05e408a48318a4a20c21f9c3f314ba0fc41f78cd294bb3c9c1fa8cd687e7336479c83f31e5128e62b686de8a57299451c8a5d0b520bc42954c9b8d4e1d349a04c5185e2314490a876e98ff028c1624c798d1a1a4469c4c538192021a5f6c5a917cb01e46bf4bdf838637a412b941097bb15ec04d93570e3d005600a8d8897b300546d94bcd802a31e23a6c0150e992f2e00a8d668fe300543f84013802a004a3d7c0150f5d0de600a837881c700540714bbb802a36da5dac01528650dd600a8374853b005414e4bb1802a471a5d6c0152a41002600a800897430054ae5471f802a1c7a59ac01528f514c600a8530961f0054a92491d802a2472581c0152a192c0600a8cc6955f0054a71463f802a18fa531c0152945297e00a943493e70054a4c4975802a49321cdc0150735224600a91ea902f00548c14779802a2242397c0151f1d193e00a90a089df00547bd40af802a02ba018c0150061137e00a8f70877b204c40442fd802a1a9c2b3850b18a50b962e193d282bb0ef40ae82e5166a0bf45f68a6285fb0b9459a83bd02ba0bf43978a6285fb2cd446f8a6285cb05744ba82e505fa05741de84ef0e5e1de440b86130c9e137c23386ef1682276c59f85ab267a0cf45218207038637a43fd880510221dac3168223078a34fa40bc15d05fa0ef417284ef0e5e27cc3bccb3b17ae184c5ea89f90f0e2982397c0150d4e15c42b088bb0dbe2abc93086f92a7a181423e847f08ae4d143bc92a102f6460c362840f0e42584c1b646f98302051c23f891a8c0b1584a9e946d0a7d13be17282fd02ba0ef446f83010c2613bc302864f8dde2cda302c64f0dde2ccc4ed8b3f0c0a4b746f444ef977a2e84a098bd508ce375c277880315721f5c8dc84dd261d0b9617e83bd02ba2cf43f58979167a1a9c2b0872f11be2fb445d92610c822f7c5df84dd17ba119c2d686a1031e03cc24387d50f9e1f6440b86f90e8a0564172862894b7119c26f935c93e71bbc5998b3716824abca1d43bd82ba0ef4274856124c24d0c45a851a8603194c1ed8301252a06f43438977848e0a7a1dec3bd1b0125d62b79261116925ce7408087019219da4a9cf950c150ef61de84e89217194c82786db0d121a1c359853d237654421dec2fd02ba158493088b5077a2f8245ac6b11216313a1dec56124c2237c1de86b30a3622ea1dec8eb077a2ccc5a18b37116a2cfa1dec6ed17862b045f5846705e20ef2475ca430dda299a46fc6530ac2226446f904f0d121acca8891bb2a7914ae132852b0d4a42023cac2a32a6d14ae13282cb1fa90ef62d582070779138e8cb945485fb2c2c475815d09c62c045768b03174e005435385710ac2115c45d8aaf255a0bf49a2895309ba2c3c0bd8b052306119ca04840e89c72bb45818ba70d4e1cbc45d865309ba142c587943b1609098e82b93ed1bd105760ae826316062ec459a89f312e6184c5d986a714b6063c16a82571bd21e1c4028bb50f2a0a7c177831e856f16a415b426384c605745d58bad09c614ac59d8d0312b914ae309860708d2206c09d883b0dde29846f487870ff62f5c7e3865327b214aa41dc6ef13f1206e37789768cfb16a413286a303aa) (q (ReplayFast.packedGroup 6 0x3ab4a7284572aea0f14a2c862b0c8219dc80280c90dca46540418d93268a542c3f44a458d360b4c35f88390ffa485c35e82df0dd63acc92a833d0dfa354c33e8a4508ae55d47ca839f0f3d354e37e8d52948b19f4741925103862912759ca4d03862792756cead0386291c2718a449d5b277c27189dc9d07277492889da957b2af407d4e77968e0f1c5ad4d8f8d16363a577caef16ad395e3768b70974f23d4add8ba710e125361028222929325344a4498d931a063c97c8b829b7315d48b44dad8d2236e24d7c6b11b5903d62da80f491d71a1c47547e38d621f8a062c0c5135d332e665945a811f105c0474d9d835a367219bc431066d253e345894e99eb2ccc67a49478302052a196c32d128d15d6358857497c705745f14e5188e650c229bc3310a6d069e05b81a683bb190c0ee407b845e01ea053c0b9014d154e12985529c970304af0400782d2001a047c169011d367600d8d9c9c8b08e494c498d92d2065c4c6494d832e253271fc6e516d9318627c8c609c431a2463c4dbb8d2209d46dd49f7937e0f9405591ab13ed253e348894f2a79274605589d09c3f0d3491a4ac5868a2b12707c46f2466208c07b8bb495df2bbc5224df18a1a1174ade8da70b3a352485a47b580ce1ed26f7c3550a3916fe2df93d29b83027c6e04de7a42211dc5da47538ea60bb26edc6911b7750c46dcc2690f3609745314db78ac21f84a85434d86ba0d343cd84df27e936ce24a849d08e61e6a610c4ff184135be24d81cb1add36b628487e29b57044ca9d8475092d369e28691a3234a11c49908d01069a0f9268ac02d07c92d4e5a98b669a1704e40ad4ae7824e36ea54dc355081d281654d8ae6926f24dc4da8079140932166858c851a2a379a6d1c35d069a298a6c9d49514ad363e348826b28c50b46a5989ef05a22aca6c4c13b27852d4e5a98a4682eb10940ba4b5395e2041c5b14aef95de041c5a94d818dda1b94559459384ca164a639c07918e51efe3df83fc8df7157437d4c3b8dd630ea4ffc68713fd35be0e484de9a0326fc8cd494f8ac2253c36f4cf58ad21bea676c0cb2651293e5278b8f020e2bda64dca4f171e081c57b4c7381e60002628c04d01f52f861b38f1a97bf03743ba45d78bae2c224ffc68d0ac227fc44c4bdd8dda1bac5264bd78db216825ead51322062f3e33283e2978f51dc07d4bc181d20afa5dec92f139e04ec4f14bab99264c92181c3030cc249f222fc35308bd2e9e2dc85bb0f352c36343868f0d1a1bdc06e811101520614586410985560424051445f8b6a0d9422f4b6d8dda4dfc96a4b41815610e49854b398ac61682599c46f0a0631ca58dc461089e44d2589d209292218e2588c65524fd2c362dd81ed006d2c2e0c7898e961312343494b0589de16e431f4581a76a160207ac5b901e92be622d844b015d2b865c68b5f12d22db45278b8f15ee230c2d6820724321f5256ac111057d23ce5b78b9516a22d8457c88f316f52af67de947694731acc1828a3895731bb459f4ab58dda4aca54ac6ef13d1298616d82d913cd28f6017801d039927f623784da93ef36fc21889be93eb06f431d49d1a326556c6df49bf88e236f24bcc305060611324a9c4710d25117e26f8b34889b113422f80ae92970b84240453f88fa11fc1f291630a7d0e6e00e839a92371b9437689ee91e71a64414479b81f21e6a1fcc3f9015d111e2038447081523ae346860109b5239eabc849690ff3f142d2483b9046140c1b5914c903710a429c47eb81be05323f1c5670e991f762ae92488f3703dc018478981ba0b023c2c81f29911e0e4f9869288f311e45da477b81be03ea3b1c15d0cfa512a37dc46f0df51bf6281914c8df748cc28186fc8df31b9430346f58386087a342c3e10c6d15262a585490aa22ef233ec6e502ba181e3768b448823181c550860708222bb2303cb1305e22c6c561452b92a645e21bfc265056f081c1bf4293a40a0852131d157108905760ae82930d4e0adc13184710f061cc48dc82dd04ce141c47d861301ee044437b42638526057415b852b0f3646e428386130c0e19f45768b3716722cfc4ed8b3b1486098c4ae467d8d0a2e9a303c6a70ca6327c14f9341060a0c0c5ee42b78f360a4c353815d056e11c43c18ad50e620454309951d0c0e2cfc4ed8aa128c2290c0ea81c31b45181e0ae82930d4e0adc56a86130f3614ac3c187310c0e19f4180868590761bbc5308bd50f0e2f5a33ec2930d4e14ac0ae82b70f0619f456a81150ae211c40ce8685123620ec2a0952f0a864a6c34982750ef519f62158653053e0c1c04c8241292e19da303c11515da2c2454a89d1147a2c140e18257032e04146c786fb1b4d0ade149852b0f362eac33e8789056e1a1459c8607154119f6149815d104a18b628386f4856f2eac3c48685056e1bbc5ea8bc70cfa2ae2295c15d0526143c8dc879b0526057430987dd11960abc316852b056e257459c8b3f0cfa2a82316c62d0ada232c287845713e2169432991950ced14ae149879b02ba143c30987dd1f0e232c15786f9056e09fc149815d0a1e3e1c1638613055e1d8c24e8465067a14ac3f181c304ae48fc10f87fb17821ddc3c242b7926227dc09d82b68fc7252c55e89bf156a2b845f247dd95da2a544e88a3d17be2c323cdcb3d0fd60a4c0ae850f1f0e0b74149815d0a1e2cf447389788f13) (ReplayFast.packedGroup 6 0xe9c7a54d138bda367a5cec04f173933ee67d839f074e3d3267dcf4907423d1a5b7ccfb16dd33f62de8478991b323c1cf8c8d000233f40a98d1288f339e423c803099f7046c67d8cfc9a4f0e9c1d08f089a4b35f46b98d7099fb34941cf8d2699f704a408f8cfb073e33f2119c5bd1115071611983a707423c2477781c51d2d08ce7878ef1038a08ca767c939145628844db8a0714663b3603c83c726753b2e016836c9d6b140427e8a269d673c5c1d08f10961b16d45864eb18b061682756c4350b410b9e0e485d905cd3a8e3288a58820b04144e54ea18b76176a74ecc8303ee3212694cb4d1a513a0e1d583a119c939dea9183e28b13553c2c49512851b0a345b74e6f8bb250b2736d03d15252d4e027836a90eb2d4c43a4b698a022da25a9d3ad16a536c66d88ec1024e36ba6d8c137024a36c2059d6210e3a02cc66c4e6b83a22c048814e6787560ea47664e639dc6544c30f4dd39ba618ea694cd291e65398675d83a11d7d2b165628ac68c7718e431d80751189395e72b81f703f23a1272bceb103fa39b26f7c04d178d377e75083a11d393756026836c936b26c44da892b15f626a26e5cf0d1e2d29ae68e8a6b2719371605980bb193935be5018d2f8dca2802682c5d91739086e7328cb304363a9264bc1f903f63b7464b8f0499e70e8c6974cd7a98a326e0fd82011d61326676883a11db131ee77e839f1df52f6e4cd8c19165e317c61a4b9da8560db25c7c02d003a03ea537c38f0e6529ae2fb9156947f28fc53789411fa629aa2a5c20103fe07ec731454983fe07ec7378e610c4639aa0a0c5490a9605045ed4b8783f6025604a83a707423b2a04ac0951d9d2e067518e671d5d2df60928b6f9b960e9c1cf8dd496db13ac5404b6989d6285a5abca17146a1544510479f8f3e37149584b5389fa13ac6124b4d874634125a5d1bd23d24d02082c105142d2d26a9b8b479fe21b7a57fca07078e288255ccab91e552bee0798af5868a4c7c92b4aef840e29da55fc997164e2b8c62f8c308d4b46cc23386a504ca2afa44fc89f1e7d2ae61cf8f3294a7013437f802d01f50eb61a083ac949317bca5f490d88ba24344ad9194946f1acc45d49afaaea0fac7c98d49268925c6438835f29a24bec02380830136032c1f58fb692d7125422e95330eb6256c6ef44d389a61bf2461c4ed169122de2768b68886728e4359856111321c6421983e50c0a00b40a3489b8d66226243dc45707a24d0a436d1c517762cd241bc6970d322dba3c5d19b1bde464a3c0cb4d068e2d723a9c4ff09f22d7222cd03f010611642d24727849a1b7237dd54b080d1a6e09d8fc88c572d1c6bb8b4a88830d7c6b742e783960052169c3c726610a6eaa583c2827b0d7c8c94107827a041c27c93750536041c27f86ed027a1af45c382af203d0a6e08384ed1cae04f6083813d09da140427f86ed11362a945508aa9135e360209ec6ed0536041c27c84ff16ba1af4a3382d309ba4aec83386b10ace35ec412953911764d0c09e429b8dda0a6c08384ff0a0213b464c82e7055e414c37c42e78c322cda14dc6ed020e140427682d30d7a1b9433e829b2b7a54cc0be84c91a92205c17386fd055e446437d939f25ea2db45ab83c705be335a173c4dd12c629246d58b750ac227c45b483e716920f1c03c812718f50a6e08385010cfa13b427f82d309ba1af49768b6b0d6220942379119169a1e2c5bb83e7078e293457a8293040e0b7c7734299868e360a09ec2df07ce0b9a083c1072a121bb408382d30d361afc41c87d10f0225b457d813d16c6230c45e8b7116fa4afca7481390dca5564a298b9c827b11040838afb04ca294c4b689eb05a61a6c35f88370eee20e43c086bd05be18ac09e945f05360a6437281d505de2e747f18b948c57041c95f4441820e294c4b689eb05a61a6c35f88390fa21ff45c7923f03861bac2e6833d170e19fc22086fd116e2d8a220c10714a627ac5c781c305a61a6c35f88390ffa173433f8de9172a2bec13288370fb61ddca2f8b71053212b437282ef0a8a11045ce41078dda041c4de82db146e1bac554862b155618640308aa08c57070c90b8d81100220fc35f8697274e35ec55642ed83222932166c5b51115041e37682cd0c1a0bb4169869b0d7e20e43e882cd0c56326c41f880d0e4e041c3c0886d16a603cc45e86e5090e2e046c98aff0d061d4a176c2cd0c56326c306886d0ace1ac4833842b10f619bc45241078d7a0b7c16982cd0c56326c083869b0d7e20fc406872710721e04176813d0c1a21b209ec5030dfa0abc09e924315de01e466d486d859a18ac083869b05a61afc41b877710da018455c486d8d3607540308aed28c2099414d42ed80c2290a083c6bd0d360b4c35f883f101a326c39388390fa21e0443589a3020e277c45e88c313c6278448d85610fc618344364107939e0994083820705da27bc09c8cf317791c9e4ae892f0e4e18344b547278b5a07549fe87270bd219044b8837720ce258a64dcb930dd6018459d4b938dd62792527c35314c51fa681195390ced18ae30c82cc85cf277c5b08e7703aa3af2166c69b0d7a18ac16686bf10721e043f486ed12d22bdc64d8a4f04ca0b9c1768b9305de04e409d8b792a7a15848584d5383aa388a522c1f91df11fa69b2862b8dda1a6c16986bf10721ff4409921724aa0cf43758eb3148a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e3c4bb8ce69f93419c89985670cc20c1c0bd93448de3082428c936f1e9a1bc49c0486391761584431868918ae05dc29e4fc392de03cc5b2472784121c9a7dfc37715dd250e4a1859c9cef39dc7774f818a0e3e1a304c6090bb601c429842b7856e2caa673c65319ce0a7a784cb2705e22b8a393c7270da6200c95e87d71f5e568a619cf09188930a67c08ae2984f2fec6228b27132e2b8c6188a8b06fe309a15bc999185230cc5fe82b7151d3e066228b271a6e2a2a3d5cc170b5a1eaa19dc33b00613bc67d08f808e772fec593899715c630e46188a8b00f21cea4dfc9f724de26fa640c6b3057e1dd436f48b192462174459889511ee22c44884c6f9b4e32047684bcf8c762f3c31e44e5984e365c2728c14915344dcadc885d116631bc4544c058bf210aa47ccad11812301460b8c1516323bc4a1b826511f13bc65688c1914ee34dc58c4727a6320d1c95e46d38b9e47842d48c4883e707cc36987269a2b067452a896f15622d545b98d5900f24e6a640cf01033a4e047a6807919024e44377813b16491ce646f853f10c61c3ca85453f8ac2352429f86050a7634548b142ad98e6063c7788739181229dc5f88b19286e0f1c09d8079055920a67788951133226044cb898712b2262c35184e510513bc607980011da201e47784fb780f231c6000811b18e1369e52a896f15622d545b98afd16fe0dfc5cd47e18b2e1f82639ca5512de2d546398b6493a3464c2b08da713a13ea6344953c9f4f30542798c3887130e241cb85a493a327441fd4fa5a60a16827c7cf791fee1b723d6c7ad1bad3e2e61c8c3f18224ee49ae4f898a3e4eec6984f819f121f827bfc17b0dbd3dee8c9919b077e1472632c19b15091b8e1078fbb015202b43338c650dc53b4652a8a411476251432e8a848ccb007400d86670cca083c1f1863c99d311ec2628ffb0dbd2d1e3ca8b468e6f052c0c0957e89ab3eec1238307005e1cda071c03101c6037426a43dd87ba199431b4ce7a2461b6a667ce3501763b4265ccce9199e339c67295d1197115fe01c857e9ee70d4c3cd4d33807a34ca6a2d0791a89373e348868b1b9e0cac4a783e32ac602ac2154ee187c6558c7704f7195f2101a7b6ca3713e13dae51c891c9ea7020c0648f4696d71b943768f528ea71bb43a9478188ba56923a5c6bd0dd61bb495e8c8b16d61e043a58b8492bf25544b1896d12be25844b4882912c92bd607892eb257a2bd46454f638cea1cca7b0c29d0c710cee5e6833a9ebb1a347ab94fb22e61dd429e4f57a5d24e1c29e46858c7601cc46286850061101632984051e9e19dc34394db2a213d56329845708963c54a888687053e412c36d4f159f563eec054857b209d10167a784051e292c3e07b80f9006241e45874f5389f22d9a7a8c4c518ad31a651c8c689a0f341ca464943a87a3c2a0cbc197128501761a7926f00ba1032683d4231a0d397e6758e5e989f16a42f3405d80ba101a14dc29b080d22d66278505116914a632986b1117e14a27a7c6530a51213e2b0884e9287063c4a14f4d832e063c4c94f498dfa4aea786cf0d1ab2065c4c94f47a9361cd27a1c45d0a1a3c2a72fc8c512a5391671a8e5f1c52395472780bd073e39126accf0d12dd00866ac83a700413d062298a9a9cd716dc0df8e6a9e7b0134022820c9a4b349408d85589e57124c0904f29a33e436c31b44398872160a793c11b0aad10d6346868918f2182c21a8d490852168278cc5bd0a55365e60a8c31164e265c5648b909adb393c1d38e5a9a4732349914141828235b24fad19f13ea170e01785c2825f04bc0998d2282572ec41424121971e375208cc1191b2e04ac0908cf89b2f348c08e8d969e17256c0cc85a49c9303e47854d6d9ada04a47244b0f81f22c3a529c50f14a53c5e18583949dd33c5c1d48ee89e2f3d1c1d18f4a949f0d945274f1395ce166c68d4f09964e081c5454ef59e12126a4e8d39f2a86274494d4d999dea38e22d8c5b11b3111ae06980ae867f11ac19f4aef8b52179456cd1b10b992a6660c8aef1631170e2e18eee862f2b6418b82f915322bca788cb970dd2312a569c6f92891181e30386e528910a363cf828d01290cee1f0833a8e7704ec39d4a979e223c4c60a44f5966213d417acad328fa0bcc17a8a969e2b1a1c7774be397c61ba459e4f1386820d145fd4f1186860d145f84dc9912a081c4594ae79b9204dc5734f0d8322063c5c44f0b89be387a784c68d2b6a137a780cef1130137266e481251e413bde7a883a11e9d3bd61cf8e3a9de32c545658bf70cba2d5268dcd1b026604946cb49f587224a0c8cf80ad13e9181e3038bee9ddf529431b4193960252940c94ee9873e3d3a770c6650dc1317e9f583c298572b7c4c98c5f185d2afe55f8c148f57260c6048b1917e21eac60247399522266c6228c2b18321ce45ff4c1fa76214f2432cc1709e630f218acc1f062a21942a38c2c97e713b427f8bf29db71b9c3758c0099fb2df43cf4c97a23633f25c0cc97170208048014ed98bb2187a642cc8516593b4e13d9156990b07ec6424e9b970e1e7a733c39f1d352eee35a8bbb0c15372e6e581f91ccd3a0e7418ce69b97372c1d483ab1e153b467428f151e223acc200c039080139e625c86929bcf379ca694d7da08200b41f44d73892640ea5dbc97d17522edc6398a6695ff2bfc5194d719ea2) (ReplayFast.packedGroup 6 0x1cea1eec2ad08820404078845907ba041c30c928527224af47eb87cf0fb23f1c3a28949171225bc2c68afc87ff041c5748b9b0f16266a1eec5b7176e0f740e8951107fe53ac293820e88b3110422c8100855b110461d810108b20a0c5d38a87020e51fc30f835508a63d0485793892a9619dc1e1953909ba4a8c15644598fd603c4ac18a3b020e31ba220c4d5020211042b084590ac255dc39c80fb1e7a187a22cd5330c3d110626a810108822e3c30f84591fa611743298f3d0cee3e9c1df890c88b330ec22081010a4e2e3c0789583080a1972220c4d5020203e422084590c3d110661d84d5020203c4ac1865d1e9e327c3298bb70d121a1c30f8e490c7248d401784408ae715cc4c1453f8d0a295226ac10109aa0a0c5d385270a7e23e42b088632aee146c07d845106ae4dea29fcba70b6e0744777835707fe146c2d2895b1e16194c8ca873489ab30ec08080f12b06135432e85610a7e1ce4abb8863153a03e41418d730c111976083947f1e02369c1bf8ed12962197412b8c492046537c46f82070e4e256246fccbd11be3b9a624ceff1992237e1e38a8289ab04042db88df176e544426a904f2ac60a0c0e84c3b84fe0402610c6bf10721ff40e18de9242e30ea5fbcc21038629ee27f84ed14f52fb627f84ed14290ab61568a26951b2a1c6244a899656256458a8bed15f91b4e0e18c750da52a0e4c5807917ed29f62768a7c94e31ff43f28a7124aa2a32538ca8914e22a0c9148a7c996f0dc490f4c759bd23782560c10715823222624c107257a2b74645894904cb099452a4c23833e17642074c1d859256a21bfc37f136d305e49689ec97e74af46448c8b15ba2b04132cab1172e2dcc57e82650d4616a49a98de895831bbc5928ac1187d2f4e0f7954f037254425dbc653225618dc343897688c71ccc27443df8ca616dca8988cd15a20f7c2314b1d9d3a4c9256ec107272d118e04c94eb0c32118a568cfab29e6083a4a4c10712912b2e10f8cf6958330f43c38c38950f194c30f84530cee4d5c802857b209e090469e473b9476041c6d3873b0dde15aa51dc6531e9e1a1ca88863709aa413c218952d0af600bc054820e933316ac0e18257043e2f9458a494992924e0467b86ef185e254656f8bd3187925265108a27142e151c496437f944228cc49c8a171396275c1bf8a068f171e2c597492d9442283c49c89cb18ea275a34dca21141e24e434d89d6829f53cca6781ef029d0ade4c58981130e25644cc8951133650dc1e386a1150d053e37882570ae61c9c49682650f1634dc0a782b6925b2b045658ad715ba2ba41a084e11b111e2e61a8bd318911c9e5958a9f16462c5459781d5078e01e47578c53196d1bc64db868594762a3c520894517a62a122b9cc0915a2305c5078bd31631110626a8ee083c3262c4cd9229130d040658e81e105be0a140e08441033a04042b9810728fe4d9c342878b0a3208243784685820e3dec393457385c206747b286530602242c99b8573028e0a549bb851904122524649892c852b0b846e94101850a11040ce81c90396040428c8209176e52e4329890b0d0a3fc40f282948883158422082e113a2115c9a28db722c63ea24e8c8df13a21ce2220c8630ac20de429d8bf308822fe630c851a97e7237c29f87392536113ca854949833a336c7608d691c8234640ab894903aa263a58ec093013a44dc0cc82df256d1eae3d58c18950f16b42c9456b8ad62a1a414cc210dd620a490b87fb10222fcc2768a7b163a487c60e482989da308a2b5cc25164a30bc61f89930ad62fe2156ca21142e272c49c8d5f13ad078616f828503c206741568519041220a45dbc10728fe1bc66b486f11f8520a632983dd05c228f4414865f1747114c30f465f8cee40ac8f3840f009e18ea1eec653039216dca898f5507ba3c52156c2df055a2edc083947f02020b840a68fb10c3e42bc5d1865f07d53ec6083819d266e369c5969380820307240e5801509be0d6c0804bb7855a194c41484410c3e2e8e7a08453205619da414cf4f080a1a1c5d142ada9a228f20f0c2df050a078451e94d1055a041ca3f882911f3186428d89f090534cdc2ec86190a3620745db8f1715710ab60f082df050a28f4a68802d022616e4a8886191f56146c264814283c30b7c1428fcf03c23ec430f8fd3020e23e499b82ad1052266a7e9c9f1077e26ba7d8c10728fe0b7c14281cb0c32146c40e839313e24cdc1b48ab9176d078616f82851f620b84089861f0a1a07827e7c2df050a3f3c2db85c5039a013c02394e508093f3e16f828517463d562028f552a2253ac7d54fb185be0b9e17382849e1f30441a38bf8957703e455d4e3d878e38f232ecb2f0956266c32e8c349a4f2c7c9f28a9e970711c43c58ceb27161e6a4b3cb7712ce2d745c1934711792bde4c68b7912d22bdc7e98b5e98872ddc4578b5c9853349c7874a5f94be102a569cad30dd20ddc5b94c15a9ce2fba0f9c26903e6376a47cc8f916c92b8e22a844691532e445938c43182a2b8c6148c4526d61a8c13292c883e707cc4544fa7935e539432993890e6a020a784cd450bb52afe5c88f09157d1a5651d8a41128a29545338a7715022a141788fb102761a526cbcfa71b2d353e1f58f931a9d116628691a906aa143422c820c9f9b1a3c53183630bb53f2e5cd899b165e30d45648c1892ef)) (q (ReplayFast.packedGroup 6 0x3d6a021c2310086071a2b9c8ab116114ce37689a28a57015c13386b30d26174c2ea902717f106f60de83dd80ae1acc7c741bd9de6015c35982670ae61a340de81af1f563eec0548c7e837b164c02b857307ba14ac18183011216194c29981bc8a57015c2b9868d1de61acc371802b005e120424e80570d6619743318a59076614aa32ec0570d66187c8d48f4e87bb015c2c985730d66197445d847107b9197634680570d66099c371802b1e1223d47a7459380ae15cc2c984710a3228e444d85610c661c622c9c0570ae6164c3468ef30d661b8c015802f0902015c35986270cc629641dc852a8c4f015c359861f0a1a2a1c7a7459380e6015c359858d035e0de4371458d8d1a176c2468577877e146a2b9c6b32aba559c333927c8ae30b64a78453f8962130c1e1451597da285c2738a2689ab24e45038079136d12ae4a281c3132d113633780d3123911063298677089a187a1ffcbfb18620f1c62243e79792485a1e6cb55079a2d921efca0f136e24e45038aff145601e41a38ce086ff2d545cd83c716fd0dce7cb8ddc86b3304461c8c3f184a3c3ca2342b7996e1b4a13acbff1832311461a953527d109961ac8b1516322c8c5938799165d065603c83c7267d015e02b8a1f00ae06546bd84ab1fc649842bb8307048e3b8c08382ef0a8a1ac40f992bd04ea30aa0cac4ab00ae1ac41b98107056e0dfc7e4819d04ca065413ac10728fe0b7c39b8274832b51fc16f8afd12b213540ca80f303de149c690437f86e6041ca3f82df00ae1ac439b882507ce0dfc0ce844086ff0dcc02b882507ce041ca3f82df09561ac483391330ace41a4a9c809707be041c39b8977010e0dfc1ff853f040e3b9c7008cbd1dd6149454143df962a2cac4eb8a9f16462cbc0ea83c71d790dce02b86b119ce0dcc32983df0482091ca898ba30ced12ae02b84ab0ade498445a44ab80ae1ac439b82af095649847f1860d0aee0b7c18382471dc6041ca3f8c8b191207cc13a84ff944e2e2461f81c304ae2b2a274c6a303aa23946f444cf95fe288451989b70276189a255c05708de1ac4a8e8737055e0b7c0ce84ab223225dc267810728fe099413a84d595fa2cac4eb8a9f12b206546a944cf8ca6398a255c057055e067416f846f0d621cdc1ef81071afa51fc220c26504ea110222cd205156d110657e8b1512b22c8c59781951c7909d698d819d04ea37ac09d938e87bf1ac47a7437f945e272c4eb8a33141e288457f89b70d4616b4234859284e72c6458a935d164d041666b82731cad015e08280570d5e25dc771860d06fe4af430a810719164a143b1834525d649542d58d0f0ff61a0c233877f1a4e2b5c5408d3716e50dfe7f192610d5e25dc77181070c1a0bbc2a28561157e305c1bf861526d21d8c1ef84410386095c90b821f10062c7c58c87d72589110653b83450d290f7e5b28dc71a1d0dfe5ed84aa820b0dfc02b8fe30c1a49840c486af099e0c1c0568241020a15ec39882df28fe3fc495184d4820b015c35792610ac21cdc7f18189060e09040568099099e56e4306865906fe0b7ca3f8b491e8631e408292a3147a0b847cb87f1284e00c2082c9d712722884082813b1b150dfe08380570d5e25dc7714299940e28845158a330532283a1accb1f165e2c9c5928b1914b62c520a7c4ff029d0ade2b98b6484cb09945924275832a3562132cb89185e289c4a8899283e733dc57e414f89da2612080c6eb0dda279202bc10100ae1a4413a814f020e09940f983d72a0236b45f941f380ae1a2c0808275029e09940838a8d1de209e40f94265829e041c13a810100ae1a2c4a7950f08ae48bc4f8827924ce13743f08ddb00ee4d1445482650a8a1bc47e5892d0b5635fa13ac10100ae1a2c15b814f020e0d642b88bf3020e09ac3489557253609d4a3f845886b30adc080873a856f040402b894f029e041c6138da706fe1bc41ff8257055b070c10f8a888203015c0808277055904f609e8970855b09ac134868f0d161a442ed836306a22c045318f9900e2027491785410edd040602b82770202015c135868f0d222c1c15685db056e555c195932e856f041c4a48da6855b041c34785db149e33ac458410180ae09ac4a7814d020209cc13d9337029e041c458837f1b4e13bc29f94d106b2186415b881d0a3638320a7cb0700ad040602b894f0d1e040408388b106fe369c30c853f0bb6293c0a782b682031a3c6e781d080af1104156805707be13a4132810106022b0456e410180ae0f7c0808c3b08820ab4274851504cb2e444f6826516c914569ca8c1d08b113a608383010e950f7e02b82ad088230ec08080f107ba041c56e858d07be0f5c30c8393183a1454942858d020e3ccc37784e9187a0ddc612460995020ddc533458d820e2e245588b9716e62bf45b286a517350f7e0838add183a041cac18add27020f7c12b93190dde01e456f8c3d199207548118cb287bf041c64443dd86020f7a02bc2ad088230ec080953b033a0f7402b936728fe322422c83010506135456081c31ab2385226ad47f033a34640828d9488b332240ce953b2b064c6468a93811e9a01e464e4057820230ec22082ad07ba54ec07c80f7020e194c5e9890b1cbe0a5436b86ed0dd64d944f28a4d1552070c02b43dd833a54ec67580f901ee14c41418619174e176c6b98142855b110415683dd151a) (q (ReplayFast.packedGroup 6 0xe0e65783e914ce2a445478a73150a0e0c54043e98a66101472b926508c20fa2202c6ed14850fa675981fd1bbd0e1e51e894a841b28dc34689010c7905661069385041a015c0ac807d07d228f41708387080a120432c889a880b28f434681bd08e21234ac789ae870f05641f482e1147a083403e8057070e12044278432870f015c51c83e90d6601f434680a3041a156c1338471091a143429c815d24c2165c1c38b6e87d31834106c07d041a146423a848d08e211cc28e8159037a015c13386190b1a14ac1f486b30606101490082c7299116360de807d0d1a5442106c15900fa1a340de8057041a146c1df858d147a0b8424095110da610ca2c6c07d02b208345fc436f8d1a099c3c28c5d03d9083602b86b304ce11d4286861f03920c0c0f6836e82b3083428e861502b108360ac805700fa23ec35780570a1a3f8c32c82a10869056603e858d037a056428c851d041a14ae24684710d1a015c35982670c4e0f046638407066e1b6a106c07d02b2146423a848d08e211cc02b858d11f60b1c34681bd041a0fa4202c4dd0a3a1acc1e08301191615ac272852b0db61904202452ba0c21a140438d2489cb29cc5fe8bff140e2d543c38b14880b07cc3778b7312de2e5c5aa8b9b0fee2dfa180cbdd0dd61bb49b28837184227920acc07d0b1a0564118851b077e1b4a139d0ab1a89056602b81bd00fa23ec359868d1472028c18182672a1e16344e8814906021c3c28d94cb2a220b1c26e8465077e09cc240802f005200740ac427380ae28e403e89d102921acca8794cb0d1a06f4a888303014623ec163846504ce00ac012801902b307b40578089058a056412991450d4905662bb80d30c82062c0ac83df18e61eac2728fcb26ba09cc51f878717f905660ac86ed15c216a447943018b1a08c6286861e841b18e43328bce80fb015c295823100fa09f4351407d80ae08c4106849711f610141068057146e099c3598693046216f44f8807c846301f4295805704ce1acc34982311f2e28f40e685c7008e013ca7283008463015c13386b30d2614ac03e820d092e08c433581bd04120c047de819d0dc640140888d308dc708240ce8e571a321a5470d8e2d042e38d2180c301150d19ae02b8a371472315c18189f1245e193c220423180ae1acc7ef94910d0501f603e92610a56083411884970cd608240ce82e10eea34c2351c26705c21c543518427190119ae03e855b00ae19ac51c8267238a14ac118820d092e57149c581cd002e02bc23086150daf29bc0ae46a384ce1acc349827d132108c602b807d041a23ec24b8231080b067410486a31fc50ac6342857b04c2028438f4231841a015c24b88fb04ce1acc349807d0b7a14ac0de8a37147219ac2c982b118ae193c7f182a10c2a0d9c40e823080fb14ac03e80570d66099c170830324020dbe13e94c880fb015c13386b30d2614ac36b836f0b8e007403e436f803601f62958405041a015c24b82670d661a4c36b836f0c3e022447d83032ad208240de80570d66099c03e867526ae317a03eccaf1cae01f21b7d07906de006c2e346d780ae083420288fb092e08240ce86b3053e1a8e3ca8d30880b0834295805704ce1acc3498a370d463e5c20246a3841a015c51c8a370a56099c359869311f6315c1818f4f0c9e3ef408885772ad239a22bbc6770957117430f420d80ae099c3598693041a1a8c7ef85ff14921b72106c57700ae12ac28c8a390a3614ac13386b30d261b4c2de866b238a156c2288407041a353c40b950a8da7114402b8a390d66099c2039503041a0c0ca8780af102e0324a85844108aa19da351c4ab0d461abe30a851a8d47015c35986a31f2e12ac28c82670d2627fc2958405947a10142e346a38956146c30a80570956146413386b30d2627fc295870f1e9e3ef433386a3094b12945eb89728d47015c13384ab0a321acc349852b13fe13747a78fbd0cce28e408894b10e1e1cdc2bb86a30db619dc2cb82530d4b1a942728fcb07be0ab46928e9d12811a96376883712be3a7469289dc8d4712ac02b86b304ce146429584dd0d2627fc47d82c70e1e28e47a78fbd0222169c0de86410ce21b642d0818b02b213949b482991f9631cc3d5935d147e26644c041598dda2b8441b88f30d7e257c41c883f0ffa1cf440685cd0bce07dc34a8bbd1e4e05622bbc4ab0aed1a564d186ed136d1a1604b93aa8d07015c38988fa8ccf1acc16290610dbd12ae25588a10a39197632e9396895714ac02b86b304ce143424d866711f612ac1508fdf24fa17fe2ff94908ccf3e5c02781cc895714ac02b86b304ce41e419e8a390c3e17c478c866b0ab6497c44d85971f260e1c39b867704a6538413080c914be199c74e86830dda265c4a284ab12b2087c4cd4683927a25544b686f512d1199e767865d8dda279c4d1892f13ba278c76689ea8a57015c13386b30d26470c2dd8d3500ae099c35986930baa197402b82670d6614ac24b8209238617240de82870cce010c30c83850412395c33a84628087067468c8d2d1c3638a40218e2c8ccf015c13386b311ad1976295805704ce1acc34985bb2386125c32e94910cc752fc36e465d8baa015c51c8a370b7216dc0de8c571f260c0c4f885930cb9193ea7091950c9e169232ec5d30c32207445c82319cae08c22c9c4a51d021692118ccaf10c2269c4d489a50ef2) (ReplayFast.packedGroup 6 0x318c1438043033a0b1c3648093016200c401980d90f1e06a434b86bf107e20342f38167012219cc14d41679d2619c40fa8f068123059c04841a996a22d8459f8b7b278e2e12048c6970d7e20fc40685e70bca074c17f878d0122105420d8f6881b334b47168e591bea391c70d82371caa06a406c816d079d090e02e8057143e20941818d2b00fa090c30c851f20ce159c22b8653268a205c933424380fa090c16bc6190a3d090e02b805d143e14a4a67807d06062b4426e8d2b029623ec16386b320ce44cc2b3864105de0a8c1588461094a16840c58305296e176c232833d048631cc7e582d70f260c7c1ac820d04ae0d764eb84cf12710836520820d14ed0d66a638a8485af1f44409848517e2302454c8f748563159c0cc8fa48487159c29494cf06062b4426e86b308c216843768305056220e412186bf05ae1a5c5ca8b5114a239d2182c5090d1a36e484b42b1a96e176c232833d05610b5e12186bf0d2e2e545a88a5113d20f1c0fb8ea685631f443f284850c562d6c57889611a7e2d8a0a7c267160a053c31f429b9cae010a139c5050c3d053e3598c670216052c18282c480fb017402b846f04ce4974a11849b0ba6187a02ec07d0506015c181807d0d66099c02e8b8f0a4e053c0f6820f1dc617bc30a86930a3620747c688bb04bf183430a8af502b9053e139807d00ba149c02b86b304ce053c02b851900fa1acc13386e3200a097a139c07d00ae1acc1338a3904bf029413f82c08463277c4f389dd00a624ba106cac9128906f658a83c71645017602b830300fa1acc13380f701f206f45d3827f00ba1c546408ef3060a109c106823124c22e0c158423180ae099c35980f900ba09fc18186f703da123c2388491004e0ac457c914905361b5a106c05704ce1acc02e922f0062079c0dc823112a654444f841bd80fa03e407b805706061acc13381bd137e097c9308fe30cb20e6c3068305041a079c67782a10f363e6403780930af609847a18855116219dc1b5815d0a72238c2ca8ab9195e0b5c299425f80fa015c13386b3037a26fc07b8303041a07b4013802f1fbe123c2488ea12b06097c0ce8273060a0ac417586da860326dc16a8a5485d719c4226427384ce09fc640425f86061acc1338a392a1e315c9f587790eb61b5a106c05704ce1acc03e80f704fe53220f0c3830d2507462b98530837b03e407b8e5f1e9d053e1078fbb029e0b120acc5b71bde07420a7c0a9014904f642a86ed116101f60a7815900fa1a340de80570d66099c18195111eda04f49308fe30cb209ccaea83050c2a079c34182b112a60f5c30681cd26be011c206413d80ae01f40f0813c8413067469841e186061a34359826706dd04f60a7807d0d1a06f4a88805702b23db409e8209033a23ec0f08d30827b04f40a781592352187a09ec05700fa1a3418186b304ce0dbc09e41e18d66028c0c382a3262104f603e868d037a54440a7805702b23db409e8619033a0c0c359826711f6176c1b181e1054e3e220f0c68d037e1b8ca7082610ce22f3434286da829f01f40a781590d1a015c35981e11fc60c14051825f041a06741048d3084e7196493092db0c2a0baa106c15900fa015c51b83870419097e02b814f1fc60c14930830300fa1acc23882b1029e07840ac849d041a1854a16420d8cb201f4341861508690786306814f83c208340a7807d0d1a06f4a88846504121d2c1ac86ef17222e6c7e183cc829f08340f0805702b201f434681bd0d66099c2388475060654440a781c1266e48043c282c704be20a4645856b09ce567a12fc14d033a324c180931a829f01f434681bd2a2211c423a814d041a07840ce8159093a490c139851504be053c645856b0386139c6418986829f2fdc641814e84e70564106807d037a0784238805704ce12740ce868d2a22187c139857306ba0e0e0df84de84bf29ec9d7420d83c2056403e820d04be0de44558e7c84bf015c18181e100fa1a3413386b3041a254c104819d02b206f4a7981ed0dc640140518d30841b01f434680570d66099c12f8303041a0dbe900827d0f09097e0f0815900fa06f4239847517aa186443a825f0ae613ba12fc25f0d1a172402b819d04ce0a1c13981bf0086395ca7084de84e7015c47d82a71a6107860ac807d0d1a015c3598267146e543c9f581e106de09cc3ad861e841b3c242ed86191f5907860ac8057146e01f4359950f2996099c9f58303037a1a3451c80a3041a119423a859318ae12742a2833d06de0fa40e09201285a5324162890d08ba0b1c36c8383090213b427285d10ff6200c4028fc70f821dac0f0852b266201e457f924506fd13b66aa8c44890312042e887fb1f8e13b437688b711862bcc5b88d3f12c51206276959c870732e41c1848109ca17443fd8fc703c201e4295ca91150a48a4540448194560ffc76b438387061bb441b86bf10721ff42e88b4f00f225a21f4c36f02b2127419e80571472315c2a285930d660c0c0de807d0d1a028c1068a3711f60b1c32785770c82120444e83e914fa13b453c8a6d1b0629fa240ccaf07060fa65458a9114e6360c54243838dda29c441b945486df015c359807d0d1a28e40518383039209f41b7438380fa1a3430c815900ae28e462b85450b261acc133950f27d60c0c0de80a3041a28dc327838307d22274202cb6d14cd0fa62c9889d28c9)))) (q (q (ReplayFast.packedGroup 6 0x498432c80910d1a35ec7f1826702ba4eec28f81210202417c7cd8d1e8203378c55c40ef811a015c019805d11f635ec9308fe30cb20a8c30a851f012217b468f4091a96e130c97f408d80ae0174157803304ce49742e0846f046601f42df86b3052602343cd806f00ea482ca7085f10c2a05742b9840d04fe124c04880ef124615249cb40ef80de140416d8caf10c102460ce92a31a323ad4720408d80ae0174157803304ce49742e0846f00fa16fc35988fb143e341c39b89052846199c6dc815d054627f436c808d01de22ac907408d92e602340309396811b067458e810080fb1834019c057006601f40d68feb195901f602b807d0066482402e86b304ce023418181ed0372149c7ef925b2a2223ec23282a7054244cc98884b10412549c3a98d97272e070c0f9408d80ae01f4019920900ba099c6958303104a49940f680930372149ca79925b0c32544447d8af9054e0a849339133102e3e2203ec03300ba015c359826724ba11bc0dc85ff0cc500ce0198283006602342938b8f00fa015c02e86b304ce024455e85c7002e013402294b724b6053c0ac89af027905660ce8d2b0d66187c17589790a7e1b6a09ec05d20ce015c6958303104a00cc359808d00fa024455e8017015e11841338527171e171ca5b925b24e2011402682110c3e19c428483c3098e04f41ef8e5702b21394093855882b32274545413d8dda04f472b889d09f2291a09ec23113ce16ac4f540918066023403e805700ba20941818d2b0d66099c0488a1f24e2099c13f82c1021603ec00b804d1ee10246046803300fa024402b819d2b062e3c02e8825060634ac359826704fe0b0408580fb002e0134057861905d64eec28f839101b2034423140d9833a335c68c8e448123017402b8d2b235653a48338825171e0f94ac183030a4e0844359826704fe31a43c082b1058212fc6b984610ce2024406c854b06b90366951879f1401024604882db0dda276c0e289a281234a8c3cf945c811b023402b86b300fa01742378459116a2094133925d25c60abc1818d2b006609fc048825329c2098482d93b304e6125419e819d05d6036409e939719160b5452a82ad173504f616d810081b3067432e80d91e1a38540fb8e2281b31bac3768a4d26ca4bac0e18e8c8123017404891190c3d024602b86b304ce09fc15e805d055e0674237925d104a34acac18273092a024483c80270b8d024607c83030d66099c0578b0f005e0dac4bc80d2811b015c02e82af00fa22d401980f901ee099c92e8ba703a101f602b805d060634ac01980f10d66099c1728c9f0ca622fc83386db0a8a01f429381590882536c8959511078a169c04695270ea6365c4329397037a37a2046c08d1b2e074c02181c3272d023637686eb188501f6133925d0b8a1e6a021c1a914a900ce03e805700ba1acc13380330382023419c8043147a024406c837308ca04f46cb81f383e6549c27f84f3257907ce7e5921710064af43eb84871f861bbc27f81a8827b1d4c09e414f8d664edc67482c481b3015c02e82e11a560c0c2948c9f0ca62be432f409180ae31a402e404380ba015c695808d0672052c019807d029e024c0cc9213008622cc47f885d1222340c48c404380de215c0218c92811b015c18180331f56070402e8d2b00fa1acc13384dd01220b8451e814701b202341b9847709621b6c320813d1b2e3f2c0f983e72722081c1068a54827b1bb457b86eb25d616ac4b3408d89ba017402b86b30a52194c046912b2a221b6c1e285a70a8a04f46cb81d38b9a06f695e93910ff611a438041a9841a2a1209ec6ed0dd6259a048c07d05ae017402b833900660174833865300ae053c917813c806701744128057060601f424f86b304ce287c01981a918d202440de83dd24e206740e98d97046e4eeca93845309fe499c82d93970b220bda11bc61f08a6499c82d8e57272d074e3a983ed033a187c1cc845324ce101c82d83b31cae34646678e2d1c36396c72a821704521054a8c41bd80fa015c47d805d143e00cc0d48c6901220674695882506061acc64f829f15f2110405782a304a6032430f840f01020cf41d98bd909ae4a4410281bd1b2e34c4a9388651bae4e5c40281c3288906f60ce87531a61024602e852907ba52c404895270ea6365c27f81bd0c8225cc3778c72837b0a6413282750386059e10383e68123059c04841a98066017402b8a1f104a0c0c695807d0d66099c0d481bd0a3e114c0e992712881074e2298c9f088202bc06483bf081d06f6833850908ae194c57141a989ba01f4019805d143e14a406c81671b2e3f2c0f9939709ca3e2c3778a55056e2dfa0b3c6eb26ca4bac3768a4d172616ac0e1896681b3142430f403380ba015c47d807d0d6617241218c69033a00cc30c93bb01b20a7c1518d3081b3015c02e8c69143e2094181828707ba0364933845b04c20a6a06cd05b053500ce02b805d143e14a4a67807d06062b441218c69008600cc048cfcb033a3c346968e2d1cb22a640de80f3040e2512021c619277500ce02e8057143e090c6348d2b029623ec01982a30c32067407a85db24862eaa019c61900ae017447d86b304ce0b1467494b70b721b7450f8529299e01f41818ad129e6090c2e48d2b02961bb40198855123900ce02b805d11f61acc13382c519d252dc2d386dd0c821b7c6348fa30216) (ReplayFast.packedGroup 6 0x23140d984ab0ad506ce0ac8303050603dc18085c9241218e430f86711e861434ade80c705fe11220b3c54904ce0c0c01981590b920b1c14281c106020b8451e829502ce06cc295868909ca115c2b583e9835a0fa22b5c56f0ae602a463544e58602156491688030f82156c997955725764bd4991834705a5059e51a8a2f1466275c3218166852b0c0c1638267050a17241708549006615ac295868709ca006c0d682950cae19bc2b9c56f28e64e1c2d0456f85860aec0bc81870b41139651e82e1039a2c4c023804f29ca12aca758fab0c7239dc32a84e505860aec0bc8b388ad7099c16382850b920c0c01981b38ad606cc0d695890d124fd430f456b839a013c19c861e820304044f6455b85aa2d522acc2d51735155e07b8aba84bb11bc12e942e8a930c0c07744818d6e120222dc61508b514fe356908f19d63f8401382670142027c04e80250d5a1164a64857b212a4d02181c6ad0b920b1c181923b0d8e143c309852a8a6f05745a245338dde277a181c61d060514ae133851509d30a14170848ba9923fac90082bf01520442181c30309161724030815d119d12be3508377095d122e16386ad0d8e137430985c909d227e451285a9236a1fec40188070fae14ac5058345091603cc499452b8c26289413386ad1fc2285435083770bd2073ca6480f70a530b8414244e9858e1ab436384dd0c2613a437789df13b627a41a291b510061f5c24580f3125d13a630986ef058e1ab436386e713de0b1c7f085c902ba13744f089e90d4246d47df83770ff619043ed93410a8a13a2181c6ad0b920b1c0e086c70c26187413388fb0a32141c5c785270a520c0c0f682bd058212ec27a90f3268114a62948c8703860b5452645299986070c37786e714ad146613386ad0d8e145c0edc1db01ee19a47ef94c88a2b149c0edc1db297e1e24a6441db857e0af40ed80a4807b000401e821d1aa114061008e1289ff080473f44f983f6384227ac4b5220d09be13794fe889304942ab43d581360f542248d5c89db1a34348878489d3049425744e7a82a0fe2272d4a9226a1c847ab4463868a118a271d59316e5118e1bb86a11f5e3f043ea8545101a118c36d44cf98020d1c60d44c39d2e0e8474c43b3889e0ecc33b40af8b06328405744a5982a312a24ccbf506ee2ff2244c471183d097612e90ee890f03ec47d4481a6960374a644473a04a3572231c6410e8d116eab98f951d4511661338025013a370456a43e9a922481c33b42d19fd60b0201bcdc10bde00da144c46107d22c6a134c0a9015619b20efc30d03bd008e011814280af1b9413486bd00ae0b42134c6bd00ae041c02986e50dda246c6c092ed051219442de8ee30c2a4a54aa782688513295c0e186bd0b922e6422085a903aa1fec1448203100e094c3af86410aed11065cc89ef1bd2295a134cee32ae616f4328911b08ae53ac33b820f1f8a0984118801b005609a42d08537177650f20c1d1a50a1a060a1fdc45106aa49b428692351b1a1694aea903f0811060e1ed847122320d541fd953f0306160219cc50d0671014e02981d30d7a1102226c2050c7911060198ab4886b194c83343fd8aa2571a0acc6e502b1014e372815900a50fe61a3848880a71af401980530dca4d6a029c1d30d7a00cc02983f907fa407c92a88050ed61af4019891b0dca1bb471f8d9314ae109e0e1822287fb1af401992ed1236074c1fc88db0dca1bb471f8a57038648fc40188050f821dac1fe8223078a0814ab9863d0d1a171470f861e883701e492240538d7a00cc96a805325750fe635e92ed067a0d0c33e850d07f110362de8b3487f3468c4b592ec87d302a41238f6085af459c8cf82d687bf16a427443dd84ce363a136c5c104d90cde346833687af254c66343cf80e20fe21e6c6b714c90ece04d8b40870f1adc5944175847605d21c1c0c31f090dbe63e88e083bb1a740ee435d9de63b8a1acc39f1d150ce68d1896a863f1174ad3430582161bda17fcadb0eea167a177c0b91b510bae08d8d9a85cb0ddc67242d98b6e18f4588951285af1ae443389030fb90ade0568fe485630ddc43742ad83ce0b1214fc68d13a90a6e680919b23460cac4fb42998b4212c42d2426d84da1dc213ac6b71fee33bc10a82131ef20a4c0dd80ad270656442638c7884e7497428e42659b9a176a12fc6112775090e35c93bd122508de74781fd1e0508ce1bb8a04846319d4a6e887e841b12342819482841345cc82891aa83e713d420841d38c3206f20e8d3570ced0716043949b12e506f60de86bd0066018437c41bd8d7a00cc48d41a9a9ba416a0acc6bd00660b6416d89ee829f19bc7be88cc80a7014c27c867909c5052ea6d94d4827b53d47434121aa26233410780ad24fd04063748a3481df00cc97640d99be2187a048c2571dbd023616f828480fb19bc399405d8bde2f1a019c03300ae017403e8ef31dc602346bd82670bde185492e93bb04bd023602b805d006601f47f182a1084e35ec326407d80fa017402b80330d6634ac6bd92610cb215bc048861502961a342da90ef008e012c027808d2776147c35992610cb202442da868d21de013c30a815d1af6099c13e80d8811b05740ce84991b723234993407d811a01f402b803300ba099c0778d7b24c2196430a815d2776147c0908101058e03666f187330cea0362080c05700ba)) (q (ReplayFast.packedGroup 6 0x116416685b52386077ca4e81b90512068412f831a8373235416d886a83670434307805a821b099c007805b0142027c04e8093004a0b1c93282c31b82017630b803280b7003c02e88c905aa21da007c00f0c1a003c02e8372801f06cc30c82c70366003c13781d30c2e0c0401981b90d72099c02e8287060a0b0415e810d20aa31aca54830d10b2152c3378199202a089c4f68a35127228bc5008e63031e28cc02d841f0c86071c70e4305858e003c0d9826f0c2e00cc0dc81d301f2149c0f6823f099204040ff81330a0103e60dc86b904ce11bc92e80f91fbe0c12137c1b900960724182863e8373099c14281c903960c145e541b3801e1ae402e82c703660ef47f086c707aa003c16386b904ce0b0425a826f037228f43f841b9858e003c35c82670582137402e8357077a48ec4c6819d120606e412e43d5801e1ae4163805d03660ef47f086c7280a137402e8357058e003c1de923b04ce26340ce852703da52fc11f8913120609740ff850084bb279c49a89d3159228720d9c00f0d72099c02e82c7050a0ef412e8a3d24761874363819d26be0f541609173096a12fc877804703650f5602e8267058e0a1400783bd2476067435c86c721463fac023891322e612fc0d9c1b305aa0ff2007c00f0c1a017400783738c260ef21abca0d05aa2d7a181ca2f146616b4181400f801e0a0c1ea8619001e0b1c1ea835706e61124586903b0bb51126163958303a62c342ed849328b60b9416a806108910b965008a2f142e13545b482e4826f0d6c09b435787aa003c1b98ba7058e00cc1338515161a1a242ed835706c6146c243877b01ba116c22b934328d63c2c4ad82d3232a54fc7a3445b858e0b9e0ce814282cf00cc95d41599a3a0e548f481d0801f116c13382c707aa0a140e581c906e60b9c6b384730c32056413382c7050a207499b8033060204040b3855b05aa003c224896f08ca0d0403c915119c511960198267058e0404142881d266e536415c846519ae13246a490a488e74d0ca3590c118450b9e1ea837305ce2fe2232c2c708ca0b5408042e784ce0b1c17383d488cb27b4642896e88b70dcc0774451933a2564179896e889334e45a1437387aa0dcc16386ad0412099c28a43738d5a0f5413382c7050a175424587851fd60dca104c2090c3614643568267050a07240e580150bae1b1a1ffc03326c10ff64b48c8d16790f5602e82c703b60ef65308a2b05aa2e420edc2670d5a14ac0ed826709d10e6e4cb8b2718620ffc619813b1c0505460a88df302a2324468b4387a97e52447e843058d1a16e435c89f3060a00c20efcc5d03bd09be35c826e81b31acc2e980d886e72f04349435d88a2143493683fb12b60f542c14319a00a4d5c2c14303942e28d45038a2107fa28ca17dd5451b3a07b20c9c5b729e64cac2ed802d03250b4ea1e8472852b46f4aa58393066614ea104c6ad211d07a61de862883833de431882fb290906b60d68b12837307fc27c41b393f6323449a4137961a176a06cc365091a0d4c3c1405d80ba056418180332b6d017609b80d90d6e15241338303006605642e482c70372506c180805d038206cc08081e9008e013c10484770aba53a48b9838709b508260b3855925f6156c1a38cdf10064c8c97a87c105a507a635b8267214643bc144934a83670b1c2de94b705120d74390405d82b20c0c16382670a92036409b81b90602506c01988fb01e207a402e8045009a082408092fb0ab2070c0b381b308d24bd2104c2670d6e23b42ae925b29d2240c475820880bb0b1c06c82670a9204dc0dc88fb0a4e11e407d805d021624520f4c2c70a92036409b81b911f6149c0ac830304ce0c0435b80330b7a325ca5b8def008a040414481c302ce244ca7294d70ab60d1c27f41b984ce383a0d9c1b902cd04de1818159006604dc06c86b70a92099c2e482c7060206cc08085590386059c0f482e1299202fc851804729ca156c66f880309c64c8c136c7d7244507a60ac8303006604040b383010386156416386b704ce23ec0788481171e07a402e8019008a01341368f5d0d261194a7281b884db059c2ac936925f606e6273855a80bb0b1c47d86b700b906ce1818159060204dc06c86b704ce00cc2e482c7063206cc0e082e1147a1cc4a6480bf2146011c97d81010ab2156c90b932325ea1fec4cc8811243e2bf20d9c26711f609b41cd879a826f036435b845a81b30b1c2a480d90d72099c2e481b3026e06e451e837305121c847f5891285131a34133810d293a3d420dcc159060600cc35c8295020104de0ac8303058e152406c83010a0648cc0d986b904ce00cc141925d161e0c640dc82bd2952535c80a8137195d06ce133854901b21ae422482c70b920c0c01981b3052a0b84144801b09560b0415e810d2952535c14e85768513428c46282c1057a0a242b542958606099c01985c9058e23ec29384ab052a0af2224d23301ee11bc41188d083670c0c01981590201059e16a8b6481b315240b381b30b9205641818033058e0a0c08080d90a562e3c29386890956112400c804d008a539427244aba92207b411f857681b300cc2e480d88367056418181670a92099c01985c9058e0a0c08081b30a56149c3438b13089200642b586750a9511261818033058e121c06e82bb052b535c2a541b38b920c0c019854902ce099c16380f701f2) (q (ReplayFast.packedGroup 6 0x105c0ba809907e20bbc8eb821907fa3eac75241a780ce034475f8ec3082e069c24f800702ea034475f80b101361f1421f83f51d7246042df41a79d8605a403380d11d7e105c0ba80b10ff2501c3e28521087e0fb41f881a682eb034475f817507563b020d3cf831d7905d61e080d1013605d42f9859082eb0f0404d8423084a3ae489d8329230231542ee8d130bee12fc2598daf02ea3aa406686f282eb3b0c76280b1012e026404981a71966012406389f31c460c4475b9187260605d20d3c0d11d7e3b1411782531d8605cc20c80b10136019c93981750fe63adc324862110fa3a9480181a723ee11941fe442581a20e9c75f442381a23afc1e09287074e3ae21e0c0d11cc10eee0a28eba876f1e9475240d181a219bc76240d1819e388c1db8ec101a23b0c0b1c6f3025212ec5ef8d4081a30edc760816301a23aa432080cb1966033c7118097084a05a493d902907820e0492080cf0136025c37984bf22190e0671186f302523504052849f097e0e0475d43b7819e0ebe09a8e2282cb0edc4224163819e388c2df83af1d76108c0688ea9045e032c6598067019e388c05883bb02c61c6c817816501810dae0528d4082cb013c2ec8a3d06d5030603387f90eda1c6c8178ea907fa03047324163819e388c0b4816302ca3b0c6ff86031b5d0dae1b586ff07da02d46a043af819e0ebc2e284bf0de517160678e230b7f04d476045919d7e39841d3913b1d71163671186f302521d3c6a045818d4e4d0489186dc8af73f9c6f44577801e0c122b9c0331e2115c611483828adf185c0ae407d8732176c03e85b91b2115ae1348f470331156e35e80330df11566793803d807a34ca2a4c54907420e8c72d45499ca60eac72a452b99e632621e5c64507950e0688b83811e5a178c75c45199d223c1410e8cdc8a2b395c17245018c32147227fc2dd007d0be627f8b36852f0be414b44ff8a0213fc30b8bbe8a031bb45e144ff8b9205745e286e9166d13e66ef83ab2b090ab63488689055913b6ab18f7d0b3913a62db8b132ad211c4a7944e799820e8466244e583a6512a26dc6190c0d12ae30c887489170444557810e88f34f5429e447386f20dd2232c6931f2e03ac5d6445b93da275c1798a3488b31a9c019444997ce2fbc3218bea823f047c67c422b845607d46ad42598d72221a060c0c1043a42b40c782588843003c2b8947e883f263c58581911709104e25f811287fb152c95143178d4e17e418b92ac87ab0b7447d43c3830a0292090c1c102410dce78d81fb1d8d0d8628691a8862f061460240b7816e3692189c6b90d66160a178c41307de2102169c17b02fa4ab2145c88d1cad09764dd89d8842b165c8b1853c83c31bbc4f7419f84ba28320a0c53910363ab201fc2df0c2600fc04e80250226024c16f819904fe1b140e3403f84fa0b7c362803e815f49bc989403f807e06740cf827f015e125c23a81131a6102be0cf827f093a02bc8cd8f7d007e050416f82f5042a0d846dd84970d121a3423a866f022618dc178831b1f1e078210ad55527ba0a2c08982f10d4e10aa057c03f033a067c0a082df05ea09fc24e86c3015e0d8424b847509be044c3f4929112ee0bc469840af893a516c8cd819d2aaa43c4089814d1a6207bc24e819d19e602bc9218150815f13f4aa8403f833e050416f82f50a1e36ac01f844f08ae3a04057833d21e207bc13f8497234219d434694cb1dde08541698e57195e26ac4d987ad13610b4e74082d285e30c241b984eb062d02be13f849c807f0b7c0cf850f1b563c5c0a0873312b63c2c2d2833d0132026c06380cd0d8607c413f91a1060e02bc33b89771a2219044f882d31d06395c01f8caf126e4674a1489ac85a713ac030889d13550a2e3429496833f09fc0a082f5033e067428b815905160cb408981c68517145c0ce82df05161b0c5a381c6833f0b7c362827f02820b7c17a8271033e51ac22b93431a9213249a4817d05e219dc40b82d30d86194c45d83d0833f3c5c1b3828b0e660c4c5a3819f038d0ef61b9948a86b33a540fb8ec8828309fc1ac82f502ba0b7c0a08367065a044c36282d3033a071a169d46b08ae4d0c6a484c90eaa4d24205895b0cee0b4c1ed866c82830bd413f835902ba0c2420882df0d8a466c24b8475022605340a08943077a41f44988373194d0ef68cd815d061210444a184570cea43c40f78e5706e704c46364141833a15e40a0435985be1b1417a827f093a0dcc16f86c306b10dce0ae83090822067438492f11d26391c4c681c3032e290a1acc49d02ba0d5c1ac81f12a9a13240e3435982ba0d642cf8ff1038d0d662648fc51642395a1abc9db0dd2280a196c0191d950bd630b82de807f395c01f428b86120a2a178c7330d860e12145cee90516281417a831706ee03cc27b8d78838f31dc698403f99323acc6ef8e831dee08ac10e803f038e268c17889a0833f067c3a6431b8f2254e47e8430d8322063c59d415182a20e8464743059a8e2ae2180ccd5073e334a16dccd507423362166cd65073e358a144d1bd23d21b6a137c8750a3a06747868e4084bf0d6474441df99a232fc171923683731a2427641b3891e0cb41e1410d9d7610847614091a9c201cc44088d5125222cc44a810d05e60242086cdc91245016e33a8b86801f003c049809d00b6538408681b30066370413382c70d6e) (ReplayFast.packedGroup 6 0x2c34580970d1e028c6d78035014e1d2475d95d71d7902de04b80990136205c65980d11d7e0fd404988911d5202d407088210e1a058c3cb85970d0a079429080b682c7058c76040e180161a2c34880990432038205bcda11d7902d605a8eb901a23afc08b8ebb02da12ec76083a5016e32ca0b6c11700161a2c34884d7216e1bca08bc4b7099636c205ac0d11d7e02d420c841507763b12070d5671d4902d605a800b012e02641338306816b026c04c80931d6e02dc65980b51c462244754822d01c23b0408b816d1bfe058e09891651a81045e01a8067001605d4058871d07fa04c413d8d4081c33adc049809b013202d471188911d5208b405b8cb3006a019c24f800b02ea02c425b84bb1d7636bc0b887230e3a046c3d483fd1a8254540d880e1175a3af205bc0c71c4602d605a85be801702dc760800b1966031c1d7400b816e3b0400580d11d7e025c08b8eb91b6204c41d28d411d76132c0524117834e024c04d800b0132058c7118891016e3b040688ebf012e36c40988d41014a037426684cb098a41e43f881171d75069e00580d11d7e0fb41f883f51d7a3ae419595432ac602dc76080931b6204c46a0804d034e037446241a7812e024c02680dd0915058e2df80b7801602dc85b8e22822f3aa4732811720b2075a05bc18b00c502d625d86d4811f17641fe406382c6388a005c0d11d7e026c761800b0b0e3b040068ebb0772004409183951c423e6a008c3b9097a12cc131400d812e026404d80d11d7e3b0c2c58e23102e32cc01a80cd1d52161c7608175001a3af403183ed07ea004475c8ec5065608bc0478f9d07fa17641df8b52811f3afc1fa8eb91d52087410c8e65254e3a92031c00d1d7a025c04c809b01a23afc2c58e23102e32cc03380cd1d52105c0ba8063043a08647328ea50f4a46347628621045e01ec421854f21ca1f2a031c0970132026c0688ebf0b16388c40b8cb3082e05d4058937d104100360688ebf0b16388c0668ea9012e026404d88171966105c0ba832707e2003468487110e1a40a43cb95150a8e0f22006c0d11d7e0fc40ba80b10132087410c8e651d4a463431095c280173b0c0318ebb001a32cc0058e23019a001c1888ebc800f00d40668ea9000e034475f841702ea02c4008843f23ae1f1c1fe902f104208641db4011819a3aa403380d11d7e105c0ba80b10136025c04983ed07ea016491c8eb91d4a0cac93f822907ca1884008875d20321d84383871b24e6045c0b78daf009e37fc072848a80230864114832b041647040d280111cca2eb423f808f016e05bc0b98dff01ca36ba047d02906f6127c254900915b636ba02cc3ed07ea0a941958eb88017034475f841702ea02c400587c90889002e0c5817501a23afc04b8093205204d437981290b1a3b046a080dd014a127c35c84b51056220c75c8321009a124c3f88486800f034475f841702ea02c4762800b1d52033471180071d7a0c9c1f8843f00b21f243e380b50f620f2a003cec500163aa40668e2302ea034475f8097000e20f43e487c5016a1fbc323808f0de604a424f836a818b148493f40b582ea025c8148db51096127c6d7812906d5001e711816900ce034475f841702ea02c404b80070f461f148148135087e04a476083ed1a820e04026849306564172005c06701a23afc20b8175016208bc06287c50ff2002c14781731d6e37fc6d780e50f7900360318ebb1d8605d40688ebf0192031c7548e23001a3af403680b51d8a08bc1c140b59d7a0c9c0638e2301923aa40688ebf1d8605d432081a7016a3ae20d3c41700760bc41f791d70f921f1c02c81fd0f3a1ec4114834b07ce20b205acebd00da031c71180c91d52034475f8175016a15c475240b5809203240688ebf016a376408bc3fd0afe3992006c00d016b1c2c3e680b4801b034475f841702ea02c40068444816b05d40688ebf082e069a006c0c71c46034475f841702ea02c43e487c5205202d4003828f001a1bcc6ff837b093e536205ac0c91d5208bc1148ec51d4a18cc94580c91d5208a4752822f1d8a034408b8ebe80c7034475f8ec3082e018c05a8ebd0662095465980c91d5208bc11484231d8a3a943e482a50e0e045e20187a51d720ff408b42559d86034475f841704aa1c5c3e6842284ab3b0c03180b51d7a034475f841704aa3aa40668e23078204a46a04255866205d4117822908463b1475287c9054a1c1c1f6882704aa20821e0ce23012e119205ac0d11d7e105c04b84250f8e1ec481783c11d5203240668cb31c460fc405a8d4108cb04d43798ec1097e02921e0c0d11d7e08b41178eb71d8a0f046d085210a4a251c6ff442582ea034475f80b1087e0fc41f78cb31d720324754822f08c9018e0688ebf1d86105c0318cb3018e108c71180d11d7e105c05887c5051e04d43798dff251e3b02211c17501a23afc0d3c0b10889018e0688ebf1d86105c0ba80b10136019c0318daf02e61fe439187c50fea10fc1f683f507e23ae475e8f830a42155424f84a123023b02031c0d11d7e3b0c20b81750162026c04c8093034e388c8528ea9006a0c4475e833108460a3c6ff842500c6475c38583f50f9a3ae40628465828a3b12212c09307fa03948b594d90d7212fc2638ec10fe204c46a0442382ea034475f80b10f8a10fc06283f51d8a0f060a28eb8862300d475480d11d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x135474e8450816f490c8cd8497016e250c0ce83150af239740948d84816f0cf421d8675029e02dc6578a7315022a447368c64817b02d400788fb2b062c3409b85db1ae63dcc66d84d527be08dc13781e31f8a426a05cc0b50506176405c40bb80660246ad68090817300cc0e481cb002a3bd4048cdc1012100f6098803c816b0b74307853f041100f626e86170c3200cc43a80b5092e466c24e859308ea250c2ec8675029e02dc01e8404816f33bc1098ff7015204446a140b58506185c26e861910ea0e2407b82ff0066003c30682651e2e09fc172944b0c1a2d345b6800b0cea482444e40b3817a470401c9076814f55842f192ab0f4d028e05382c7014602cc12e80b5218e2b9a05ac2c7014602cc12e80a70266391a059c08f193604cc9a481fb1c51029e16380a30611023e16380a3014e092c047830e814f0b1c21080b3016a553c05180a704ba3bb44cf82cb1345029e21082c7014d02d621082c7016608040ff80a71d0902ce4289022814f21447b240a39f0e00ca047c18502f6050a042ca7516ba4af45058257010a2b3404786170c26302c60694cd03863f9c9b9408f8592282a042d3711416095c3568085181e003c30b861305ba099c8dc8c0b181a187426e81c31bd22ebc3fd880518261f6c3ab865304064d040e78545058203f425d84af1805021695e8b171416185c3098c0b0f0e303203fd16b1fe211e203dc5611132093c36f40639bf207e46fd4059a9520b12020cb311c6d00d641a8e4b0ed9009621481648017187c33a808e800f001c0058e230082002c7118025217a3afa012c0070016388c0cc800b1c4605e46d78025023640fc6a04025804a3ae403d8daf00c602740558db1023635040268493006a0ca41d891811baa3e7c1c884b30b6a0dd201ac0251d7201ec6d88daf0236350424981270016388c03181771bfe036c0bd8eb702fa3b0c01a809d00b205840558cb30172019c21d8ebb1cc212a403f8ebd06560efc6ea82f90ba646b48fb8621159e3a943198ec5230e4bfc11d86cf17d2406c5e88bb90bc2177c1488523105d01fe1f8883080c7002c0318e2280f700d400591411c45018e0038198806b001c0128eb90016388c01a83bf008100d6003800b1c4600d4020cf911b6100d600380251d72002c711803507fa17647958d4102363e446d740358016388c00390bb1d86105c0128eb91d5232cc05c8067087600d473081451d8a08bc0ce858500821ed42218e6507da39ba020c16f02e637fc9478dae806b00d405c854d0e161f342228585033900961d3802500164d24711402599663aa403f879d1d5232cc03f8707104e0ff481483f500820cf421d807b00e6005c01280751d4a3af4204806304320c9446e808505de0d2475d84f307723b0203fc3f50e221ecc3e4882103ae20cc10c8e651d8a3a940d787a50492084475e86212c2901ee75483f50082019c0058e2320521c1c41383fd03fa018c6a0804b00fe021475d807b218e2b6c35c8117098e12fc7cb8ed301c501ee6d78db10772028c03d8ec50ee6048c19a827b1b3d028e0b981031d8612dc17c40859a82015424180fa80ff350401680d501ba037c6d78db11bfe05ac03d8ec50ee63aec191841506fa20ac1a586a10b5e2b6462740638016388c098811b1d8236bc0318ebb0772029c25f92a1005a03a47cd839280c70c8c415834b093e172417092a080b3106420b8ec516063b0a005c18b025204d43798d411d8203740318ec30016016425f84130222536424080ab1bfe4384aa583951d723af41da85250f723afa02cc18b026a3b040318ec302523504379810d00b2061475b80a902d202ec0038283202a09846598ea9045a030202cc1291a82062c37981351d82018c00580590b1a0214659804501ba044425a853d01f6124c37e850500fe4904186408581ba04443948dff02a601dc25a86b901ba001c29e807f01f6012caae914704360ff4495407f9d86124c37e850525be4904019897e80b3062c0948d410de605fc06e81468017099c0058cb3031604d476080630252350437980dd22d654ec2098dff093e04340a98ebb04f639940068eb924820c8c1bd87a1205e42b487f8ea90cea3afa006c68f0d16124c6f7400b8d1e1a2c0c581351d82018c0948d410de60374003804504ce54ec209808504f62f1c47a84930a0a4b7c9208762800f002c003809704ce1632003c00b0136025c04c8817019a32cc754800704323a940dd820e800f001c38880970132026c40b8cb3006a02d40688ebf01624584684807f1d723af41f6927e800f01646a080970132026c40b8cb301463b0c00581752052046c0988daf1d82039c95080a7093e3aec0069515000d016605a80a31d86002c1c58dff02de09ec04b80990136205c6598067006a033475480d11d7e028c761841702ea02c41fe8e65104e02cc10e8705045e08a48178ec51d4a342403f80591d7902d6051800b0d2214f4005809722d9029e07384bf2541001e0038ebc8147029c05a800b0d1e1a2c04b80a30de5029e05a800b0d1e1a2c04b80a71d72028c6d78db10236165c6a08493077e145a053c0b71bfe025c04c809b102e32cc0688ebf07ea019c04988911d5202d4005868f0d1605d40518daf1b62046c0b58d4100f63b1415a8eb7045a029c10e827b1cc9029e0688ebf07ea05d4033807b1d8a) (ReplayFast.packedGroup 6 0x4d2433b860d008502f630b80bc8243453c2be812082673c841d18f1c826316b40f485e482430cd42ed41178d3a1a84616410d97362dfc5cf8b550b5a190c6f24109a6264e8c075c5b90bb502f69a480bc81cb3c140fe8e90817b02f433b85990b361cd4264819902f605e437080d388ae074c30c860d01a60b7c13380e529e607b40808e57058a1ae440e40e5966600f2069c1d301a6099ca7d82bb1226176c0f6803d277d034e5988f12817b183401980438ad60026ad685b70012115c30c94eb017a034c967860d0cee344430b842101ca0d7c1b183511e521d542ec840b07b618cc0219343216a074c1ee9473011a09fc0d18d2917421044573408d811a52dc26288a702120ef2021c00908ae034c33b80bd01ca1d54205863307b60f142ec861906a20d8c1af86170a36137419e85b72b5a298c0e9949d0d3603ac35c8def0ab2010a075c58905be0ff2072c0bd001216dc2ed884929c9034e05e80090b6e115ca758fc4817b034c2db800908ae53ac82d800908ae1694a72835f0c324b0c00483510b6e115cad680bc81a700249a284570b6e53acad692cf01ca034c2b4846a81a7002422b80d30b6e23d430b86192981039600485b701a623d430c861708ae176c201934529d6169431e851b053212e4ab340d38012115c68893450b6e56b42ec8fb329ca55d4023808307b250f405ec0bd022d002600481cb01a5036e4c18987130203541d640d38012185c00d81210c32183408685b7259e0e540e985db162601241b2881d0a36145205bce9d0206323a004c6170c320024009c0330c0d002600480b70b2a004c09086190c1a04342db92cf072a185c07240138c2e048400480b70b2a344433b85970c1a16dcad681d30bb6004c47480d3053a158c16c920907fa0402009c617024216dc2ed8009016e1654688859709ba186408695ad0a3635cc16f8353091a27cc00940639272035443740138b6e176c30b81210c320b7c30681d30ae6043496783952b5a004c03188e9019902de00484dd0c2e048430c860d021a16dc96783952b5a02dc32986570cde168428d842101ca074c2ed8573101e35cc1a9848d01d614ec319813109d20b7c4f98e6b2752036a098c2db024f018426a40eb8b6e176c0e984210ca6183416c920901d6227c1fe8b56820b154451a40eb8b6e176c1a981d30ca61834ad682df13e6004c0e040e58842176413e879e816f002430b81210c3204342db92cf119a19dc05b814f07c6176c01782831dea146a05bc5b7024218649679513119a1cd4082904f0c1a482430b810d072a56b4a5a80b70bb206bc19d8bcd04fa11cc29e86bb01ca0aea05bc009021a16dca5a932b1b7e5364a8985db092611c430b81210c1a074c2b98619259e233439a8105209e19dc2cd892124120e54093836f01d6083415d80b70199049e2db85db0926074c2b9951324121374ad681bb041a004c15d41058f5e3ddc2ed84fb065636fc1b440098b6e048496795ad024e04cc0828ca112ea0024a89410582421834099859d0cde544c90488cd209e049c30b8619021a16dc96783950262053c1f194cb0bb61254774827d0aee0412098c395296a493c1b481308267049c30b81210c32183408685b7259e0e542cc817d1a221ccc2c184210bb234a413f919b0325049e090860d0b4a19bca899209119a24842cf86170c3204342db92cf072a017409383e1026217640e9828b05c904c62db95ad0bb609f42398305001e1aea093c66f2a2616dc0a785830bb602a47d541058d7607cc12e810524dd048e0e985db0ae6261c4c1833d01aa3f02090c1210036052a090c6712a26186430b80330c1a56ac090810d0b6e56b48f381d30bb615cc1958a6306d208c480294db29ae1374249820d0056004c16141218ce2233208fc55d0b41045e2d082991cf21692086c619021a18342db81ad2b5a18fc0e48617086a27d42ec814b02360c2421082df000e0c1408b84111489046e184842121fa001c08b8a4500c2104208bc30904ba3c6c78e839f1add043608685b70bb6099c92d925d05b253cc090410d8c2e074c21a858916620c2421082df027a0402084ca4115260bcc52a41038ae6285c1bb8a0081fb115c2ec860d081e011c7a940e3952a2892070c40b2942357206fc6b50d56187a05ec26b09de3f3205cc00f15460b544e040b5801e2acc16a89cc812314348d2835c807b02d401980910c1a02e405a8573007a02f4019826704fe5344813835b06ca004c26f803101b7040405bd45b2486018c2649349041e55a443785d302121564304406380c601844be406380c6516c92180db01be02dc43794db0cea052c439818f14aa2d5457e8079040e139a06fce190ba607dc34982a91c4d036e5338ba927322d0a031d24300c602de15488d680c7035406884a51d3a45cca24837709323edc540401386b6516c921836529a200ac2dd80b7091a1404349801305520aac0df80630b3619d406682f710de034406ac98706ee25f2068c0d106ee063c5a140d1831e2dca066ca17140227b426a893906ee328a031d24300c60854aab85a12aca4c5c74e81511401018e0a680cd1a924d2485a810100c6034460a886e81a3530c3748b7e80c70d6422880d100c6055465881f71975018e70381fd00c5034669d81f71a9903362d0943d047a030417b84d518e103060948001023e)) (q (ReplayFast.packedGroup 6 0x2c30686170c3201f405e8043001215cc07080e5133626044be8983131603041a09333102a20643e987c101b1039607280e10016185c30685730c32002407c8a0f14022884519834101e603f207cc61701c218340058619017a002407c40fd878e53dc6c3933281f303e40308bea81f315cc374837f16862dfc5b29333102a1f4c27b88bc81cb038430b80bd28a10386070861700ba3742070c6170c3200cc5f740d9a7de35dc21d84dd0b45034634e86430261021e30690a729e6524201aced51ece07dc1d38e9f0bb23d62005c60d0c2e186403e80bd0086002406185a10b3e347421d93590cea002c0438421006a0b7c13f8103067a17640e980f910de28845198a07142e0364082819a806b001c7978e3b1e6a3bf4036841d03f200d478e81291aca0f0c95440878c1a01f402185a10c32030c68e800b0b3e19d4337800926b2185c05e920901a208d4043848f09260e5c07a800f04fe33547978e3b1e6a3b9477e8f25083a05a48bb40878c2e010c03e860d01a2168430c80c30016167c33a80bd001203840e994d11a3a021c07c90270ba60d9424692b701ca0ae407a40e18c2e010c03e860d01a2168430c80c31a3a002c2cf80bd0012074c04390270ba6123407040878ae6073c2ec920119da126c0548149191e266c4ce80c103b9002e005808701fa040e13e902681fb09fc043c1d30c2e010c03e860d010e03442d0800b0b3e186406180bd0ae6035421080fd256e409ca6c8ced165903f624780f5161a0a0c2ed40f58d765472068c5a10cde3e9437086b30f21021e005807d0086167c2d086750cde00249ac80c30c1a185c30c808705be034407a8573020603f4247810d0dc210847bb800717020754574410d8c1a185c2ea86bb04f61a4a07ec04300fa030c30b82df09364f5495b40f5810e002408340d183a60ff4081408780fa010c2d086750c1a18640618d1d0c2e021c0e985730206018c06882f6810f072c005807d0086030c0438283093609f40dc4087801601f402185a10cea030c30686170c3203e475085db0a6203dc00a400b80fa010c2cf85a10cea10ec30686190186185c05e8009067a17640e980f90ae6040c07a800b05ee0b7c06c80d1010d03d61b2807d0086168430686190186185c2ec867501f2167c24683530ba6038407284930bb21a2c14240e58d2627cca8e40e185be3dbc39240d382520baa061c5030b3d03064cd898b078e260204ec06f11e2323442e408da03e4c541e392f4810f370c070407d8c2e00cc00480bd03a601f404e8545063218643068303237a15cc2718087030e09a433b859509460234086846d16fd023612b944c810f10e483f867680fb002430685670c2e0274021808700fa44a421085a50976185c021814f0e5501f604386770ace02f4004860d0aca19b412694bd0086185c0e28619011a074c67f810107fa0bdc272807d097609fc060407d8c32395c03e90db074621ba046c5670aca0024061860d010e19dc30b86190ad217542ec866d049a52f40a281071662512c0808cfb096e372c6b840878012185c2ca8087084204d2043c0bd0186183430b845d0242027433784610cea021c2b48779044e1654210808d1e6e3a447828f4501ca146401c83a31f39023606980c3017a185c0e9856708ba1834090866f08c219d404385690ef21654138827f01fa0914125808c81a702f400493d10186183430b845d0242027433784610cea021c2ca8569093e010c34686870ba603d421080d301fa0a9ca8e40d3860a3cdc79d8e9101ca371420040c38c2e02ee0e980ba813b185c06180a1013a034c019858281f3027c01381ed005202841c781d3123e242444082b111e1034e06180090c2e159c30681d3123e24a43218922818702f406986170296054c0b080f90842030a07cc60d0fd208fc07c82fa8187034c05e81610aca15a40e986170c32314c0a9814b0c1a15cc00493d10086161406184b7099652ec89d80f5005a478c1f985db1fd209ec5038c851301030e32080070bc63cc471d8f2f18b2030c1bf41618c2e00cc0b040c380da030c6298cd507e22ffc4c08645031a110a0b0c31901a5054e06981d30c2e052c3068619017a010c00480330892053c8de827f18a64c5c67f8150829f010c0a785030b49053e2b480330c1a02f4021814d05be099c35c85a5097631ac162414d847e0bea0a5c67501a50516019863f0b0503864c0899b130e066c4c540d38c8219dc2ca8617001200cc07080a90312061c210813501a503860e986410cee1de430b8033089e160c05e86190c1a16540048043089210840a280e1049604d430b860d029609fc48294f303de0a9c0e3414b80660c1409985d31662099c12141358c2e04d20a2c60d0c2e04d409040e1801202f432086770c2e00cc30c860d0e6a15cc21084490b2a038407ec6170cee1de4019844f0b061654004804305ea0c4c07e82a3026f09fc0e340fd84a20964262829281c3021c00385e3060a335400584d4817b017430b80bd0c32010ca3593450c1a115c00481372942020c0709015003a10c443880fd07d504de30c94e506be010ca358457268a00241e880fd823e146a05ec00901f9010e30b8421008602f42cd8617001204d633a85d90baa183430c803304fa09dc26d83051a3a453c9e78f65020e0c240038b31148a0402021c6170066) (q (ReplayFast.packedGroup 6 0x38691992ec81b713e40fb852a80830c2402040d589860e9c73340219ada0eac01040c1a93a244a05bc5d920c9029e1a393e707f1027e30f86511cc5017e2b68f7f1145017611c80a68067075407a40219ada0ea472640038066000c16e805d0c3a184c362803f02ba209406a819d016e3464010805f0c5a03b202fc549227635b2010c03300061a9c16e861d007e03540ce80b71a320304309831b00ba057436280210cde3f4486880bd0b02091c07080ed1c3638d47148df5033e38b402f8bbd2062085c37789a9013e554206ac6c50ace1d6483340c18066000c16e80da816f00cc02e861d00c20572042c19705da24f2010c27d000700cc30b86131f0e1a9c00180c101aa0c6c05b803300063e1c06d802109260392010c0030042021408483fd0a650306019861d0c2e000c7c3850b0a0e03f2001c003087600cc7c380c102061e7c007831719f9040e01986131f0e187435382890aea12fc1c8850b0a0e040a010c0331f0e184c30e86a7090600841448575097e0e442858103971e1932010c4830066185c7c3861d0d4e00840828103247602de5a480b70fc24ada084c0330c3a185c5ce410584ce129c83283d4820700cc30e84830c2e008407ec32d00663e1c628804301cb0c5c32640db8ce23f4412085808043036c0198613000610ec060879f001e0c6c30b86a7004248ec5a4828d05aa00cc35389c7139203944e140db8066184c001843b01821e7c007831b0c2e00843cf800f0d4e48ec5a4828d15562ab40728aa4804300cc3098003087603043cf800f063606740108e9b1a31002610081fb1d55000e00180330cde4d047c38fd10312185c309861d0d4e40cc00685f9001200f679592b6801b099c06984b109761bda004c0331f0e000c33793411fa2062481985950c3a184c8df80c10bf2018468c80da800700cc060861d1f0e000c3098009237e1e7c00785f919f9002600180330c263e1c30e80c125ae002400782670f3e00cc3538011051100260198613255a000c30e80c10d4e10ac0c280091f020032004c0330d4e4ab421582d3030a4a7401986a7018218743098003255a10ac0c2800925ae3e1c28b8b7d002209e40f5400980660024006cb4b19f9000e01986171f0e1874353800d255a000c21582d3030a00f48ad934506cd000e00782672216000a01ec033001a184c30e8ccb0c2e3e1c35380fd065a145c6288d4b00790036019861d0c2e3e1c35381030006124c00684a68207003c01986171f0e18742fc80fd065a31440f540fd80663e1c24981ea81f30d346d940f584ae070c2bd40ed89fa13dc04240e98d1211bc27f86c681cb138423140e1833a187406c80870c2613fc06a815901c24adc08980e70a5103860ce953b0286124c06dc5b1024a366206ccfe104fe489a06ac61301a70b740ed40098d4e44cc833923b0a16159c30e80090b3902ce0fe80b281a31a1c14f40c7801e150a060c61d0add00160658004817b33fc07640b78a26294a04fc4f715f502460278d04810f0d5c2b78a011a5e280c0ae8001194900e601c8703045501eea388ade80c74464048404385ba1ab413384a7007b41941424035806a158493040358ac2242c01a8561268a00d4a858459113210b430280350ac21b7c03d8181079d00d601980351136194c01a8a370a26343417e88cb11361acc0008f6b129e10cc06394e50d8a442419694c900360e1a01ac56100661a9c169842a80173fbc8d58488801300247fd80e9005a3644268400989b254ac2f98f5e8003185c019860d0002185c01a806301ea074c05e8087001200f40a640098016010c2d0855f1672000430680091e8e19dc1269264810f02f4004860d001607140008617006a018c07a800f03a6186499182950086021c084853b0a8236f42ca9173038d021e2ec827d0506512c6cc830102ae0b32031c001001600d4a80860d017a010c004811f22ce04242ea863f1ec9000600580352a02186430b80bd00860024000811f22ce157433a930d274604242cf85d50c7e046a000c61703a618342b986190002018c5698c1480c7185c05e81d30012002c30c860d0ae64c8c14a8063038a040498a809f010e407a04fca93189a2e7c03c8cc104ae537c66640878b5a045c32180d10bca2a6440487d12792138a000c00100c7074c30b8619289500060e986170c1a15cc000837709c5000600481d30c2e000405e8c01146a002c30c860d0ae64c8c14a81c5152601e465a81d5007a2baa000c0090c2e407c30681d30c2e15cc08b85ad0c86179440488130c32002c14a8035017a010c00481c526660f142a08dbd22e6018406984d5000100d630681d30c2e15cc30c800b017a010c00486890d2211dc2388141010e027c05b80d5133625f44ce893901b6018c321843b0ce200d205bc00b08ee18340e986170c321a4402186890282021c346847d08e202f404f932b0bb6012402680b70a6a1684387859e813f0a0c00586170c3211dc238851b0bb21a44021800b0c3211dc344814103a6185c2cf8535013a0de2043c043001611c430680bd001205340438f470cee113c060859f0ac6499404f8379017a0024306868d001611f423880430182167c0e285350a8a185c0e9857308ee045c30c932b0bb6013440e8c930245030600580bd0c1a11c40a680870cee185c23b870e80fb163c534400b83a6) (ReplayFast.packedGroup 6 0x3c32011d079091a0cb41b384470a36051c19b91f68043008c01086b700220b740028003005a0a84a54911f005e3a8c13a8559128a26dc52a818f05ed00be00194a9223e370402992ed268a1cbc821402d80460084133801105ba564477985f50cee00a4029845701dd00a62ac8061136d008e1338003109a41f4a5480c92b2217d433b402184fa004200ec04f004e0732008c2670006004435b934b057e079c6e0801d20f20a14026879b178e00c42da832c803b079c35b8267017e02dc22f82e08023099c00e82bf12261ab476c82850022187c00082e6803b099c001801d0c3e3b6400094a9050a447c8358142803b034413386ad058252fc7f5801b050a46e42498bc68023124c28d40058042007400283291c12099c0018023005a00a40178dc129522ec40188049009a04ac1ea911f05423eeca6b8011014500be00283290006099c704801d004200b4014806a805b0ca47048267000600b2011c3291c12099c0018023005b022c05682b72b360b12011c3291c12099c0018023005302b415b838d16b1008e62a948c804300141948e0904ce008ca558021098e52da011c005004617b4a2d4023897e001400e810b18aa1a341948e0904ce000c05080ad013610bc214838d1f322ec40f691b90616357447393572776014c72b8100803b0014194801b004e00ac00e85c10a62467c1c8914f21e2026c6ae401d80560ca47048267003a008426386928043022c0558110803b00ac013801b06523824133801d16120db4277848705ba367c28d401d804e0ca4133801d004235240ce83911c1e0e3a010c329277e382413380030eaa1a4c26495b128e60ab200ec13702850016002802d066a00741338029005e2f2c199886d072a02ac088809b22ae1ab430f80010bb6147443a81a100450016002800300420adc133801180220e3a002c06d00420a8c002817b026d00160028021000631aa010ce0904ce00841c78393015617ec2f68c7e804338241338021097e12cc162807f072202b43124021800a01b416e806b071a187c0008d490042074c786406b80d60e42002d0fb229e0014035407f84ce12fc6cf86012b2101ae1338f9b098e17ecac8400580d601fc0018dc100da447c002914f21f63824133808f0aae17b45e3400580da01fc002809104fe0142051c28b114e1a52035c26700d5026648d8100812301b403f8267223e0a04035808f8546071a012ce57195e26d2002c0050302009400c8146804b43ec002914f04ce00946f34005a02a099c16e80030852453c87d82a3011e3a040029179216603fc00889f11ce63e22047c5f3229d01fe87d826700fe009623d802480ff024c8a790fb04ce000c03f803110da131ca5482ac80ff01b413e80cf0196025c04c8093229e43ec03682dd04ce01442ab860d15f21184029851f1e1a4eec54b8e4e80db01b403f85fb229d01fe8a790fb04ce4d2c263802480db3824133806d1b2207441c8406d9f3617b42fd881f276e4d2c0c284c702210026167800880b700049764009884218740638009084100f628780e90929002605180090a960e6408b82c72476023c0079357200a184c0008675022a0e545c39349007900261cc8117058e48ec02d80a3011e143c05c86c1001e0244309806d0212540414a807f0002002451e82e10fe2047a036c11701460e64047850f016a0b1c91d811b0122184c05c84dd0d92003c184869f0aa204741e280012aea01b41b982331f81047608b82c72476046c05a855108ce1a7c8a188af0fce1f7c08e84ac80db0d04562405b8732045c047850f0d82028c3468691058e48ec05c8613070a016c048800f00da0024141811e8013045c000800f00122e1c1a2834108ae2b1a08fc2c726924ada02dc2c70a960a146f7805a8147045c163923b011e143c3608613001e0b1c7b281ef2a3a006c0db84f124f20a12047c00f022e0b1c91d811b0d8e1a24047849709d6028a047c117058e1b1c354868b073248ec08d800f0172138404780a319360a140488f171ec5045e08b80b5800602d208bc6e7022d046e00782d51549045e00782d51551043600186e90185042600782d5059e2a9a082c191031e2dda081c9890dde2592061c25b186e030c30e8bd081870184511406d896a4f52035c429002229aa034c0011e19019ea008cde80cb0194376806500061b9446c406580ce000c084806d00ce21a444480010c26231c032810327fe37a2033c06700060412033c0670dd2000c442406780ce01ac12b80c300d20882061c18f018501a606187690e8601a4033815a8187214c00186e910bd01b6469810d11a6045c469885b00d2019c03687ed0e8a063c0ad406d80d201b48c4852d0a5e23f42a2846d120e140c0618cf51942066208bc90f006a1ba4493410d8dde245a084d3071181041637488968207019c035842681fb1d0c0ad40f598d60fa415e40ed83b646e426e86ad0c3a003c91d8fe1008603d434685a701a2040c08584bf22e603f424388fb008a03c4076879f224a021207ac267296e523406084f501ea31741609613090d040e356861d1fc2010c91d91b90006003c34680d1021612fc8b980fd090e23ec022840f0cea233c042c19d1b320c0412f8c7b043a021207ec19d050643bc0238b2d083e36644bd40f584ce030427a82d081db187499a8bb31aea2e92072c00325dd)))) (q (q (ReplayFast.packedGroup 6 0xce3098005002601440018fe100ba00f42878f171a52115c33a90f1285a0c240f7803307fa097202ec0130006030c0ce85790206041472180611426286a029c00301861ba44f14051809a000c30b80012725013e3748b78809b000c12d404b886e43e2024c6e9004100ae077804714aa18645c88b5511aa143407c802b003625bc00189ed038601e419c833d0092231430a85730b5246d499f8805078a1dac4a6863c80932d545cd829b06fe4c72023c00300c5010e0098a9717c100ce790813307560ea478f857d1e35004e02180130066011a009c0330026010c2b78be88067004c30b8be3010e00240ae8005009214dc561803314d101265f18087001200143748aa1009246d43fd8777052e2bb2024c0870386290a023c6e9167d010e309801280830cf4492403788ae48bc01a8435114a205c5728a5e8063000c51a81c3188d00be00093948053000430b80ee804f078451440259e1a0102010c0030042304a011c61d000900860008a4716be00845b0800313be2d9c0048de90ff61ddc011800515460a5c5784023804618745b240238d7a059a010c61302cd00761a980ea80331bac00c86e50dda000c5c54019801e007400186ed0dca006200ec021003a2dac002911900a500763768021001e1b9435f8697003a2e62010c0010dda003c6bd8781086a0abc0ae8c610d7e19ec34b8b95171a343c5b0401980322dd200ec6150009006634c80d6802f03944eb401180ca3ed2006c06523e5001600282dd0019001600686ad04ce000c00290050c261b1c00888fb29ae0afc15e80a510f20302008c675200a099c00180f4800b003c002861717c6021c0018017056e52a400c81c30022184c00e8feb1de6092c93288fb0aa63fbc654401d801e07e40034011801e001430b8be3010e00640e18003002e1ab41338e7b00220b0412590a328e6012c95b40118c2e003c0028be3010e00640e18e7b147a0b84001801729520adc00886ad04ce0acc0c29135000e21641278edd1e0a06ac00e802121ba14e2010c00f1e0a0a1c77e938300ba2ec41918efa803b003c1c880ed0bc63bf200cc005000601f200bc6170d5a0014133800f057e0af477980172146429c023804b22e61b1c00c893f165a52bc33b4019a2e6021c00c801d04ae19dc4ae94af165900767028edd05c63be200ccaed12ae095c7028cc902aa355a00bc6ad04ce0af477982bf001e001430b8be3010e23ec0ec9173038637f473d8e711d0e095c1718aec8023000c038802700e6005c0378dc1115a223ca7081cd03bd003600280032896156c002c00d04fe003413e80050d0e1adc01440058022006400682dd00463a040018021003a166c002802500521a3424d851b05ae02f46914029801a0b7400885db0c3d009600c800d05ba008c7408053000a099c33786751d4609d405780250d1a182c1538028804b004400c800d05ba008c740805100a6008400e859b0b2a0014133849b0a76146c96985fd013a2ed2011c01d08ae006600682dd00420074008800504ce000c000861f0d6e3a8c011840f080e009433b94d726923ee406482c50b42020c00c9060804b17ac2f8845507ae11dc28d402381aa000c029802304a619dc2fa809503ea0402011cc2900624d248028c5302a245c45b740218042003416e800300a601840804021802200143998457003b003416e80ee801b00341418011001e0014182879f059a42f40948d98801b0044002800f0f3e003400e8457001a004400780050f3e23ec1cb8053024e0c0200ec19d005a3662006c01d0022003c00283050f3e23ec35686130cea034c00692d3274248ec243804501090076008800f000a0c143cf85db0b6a0344a578d990c2e074c034401180221834010401180421adc008800504ce000c00e802311f6013406e84a709221a4c01b886c8047004401086b704ce000c16e802f0bd6009405080ab00464d5c33b844b2aaa0d9c0708110804b0014008802105ba099c35b802f0bd616f4001802500ea1edc9d180230cee45cc9a48151264500c64a2893912b2265c37a899a804b00140088021003a0b7413386b7054e41e401785bd0d1a00c41b683670e5a012422b86750526147c9dd802480630044010802f0b7a169c34686b705ba0cf4001803104fe125c8b985410526038428e845700a60e6c2e588032646513c98a808d265900c60088021005e17ac34682dd000609fc07094d9000619dc8a0827f092e14742a090051d6100be13380210d6e001400882a720f2007434994ed0c1619bc017872d1116123408887750b3a036c0bc8d190a9100be16e800500220a9c01086b70c1619c4328865b04ce1a4c83c801d0f6e0fac238925b1ef2146c40e8024803b09f402786b704ce41e405b83cd05c24e0c00e803080430044133800f0042013406e802f0c2e174c00081d320d6067478680fb04fe390492e84aa80430084017c61f05ba010c7f081da804300440028267000617640e986170ba600041428573033a3c3415182a70042147c9dd85491c8e10ec449845a80430014133835f06ca4974044806101990046133801105ba008430f85d30002067413f8f8904e6071a011c5c1065e1e6c2534021804209fc00840218d6e004416e800504ce000c010934929ae4d5ca7090052b2204b430686711d463bcc2f78693004615242d2802d81ca) (q (ReplayFast.packedGroup 6 0x37a401a806d007b09b4401402daae60f14042813b23121f9c30a87ff005900de02b802503860084030820704461d943ff8de923c201d430a803c801f025c0288015001e012401b805b00ae00ec01a800300da119c0e18079068e0184032807f008a01d42d494670ea101961038066808b55cc30a83c50f7e01ca01bc6e9001f025c00180550072000c02580792582014c12b86ef008a000400a803100e2106c11287650cfe16a401a806d0fa6121403a8615001d00d601a802f812a03ba016c03d0ba1004e06c8013006d007671b8d1b02521d3c6b040138026241405280d9014e004c9198c950c1a007404d916b08420b7c2e98003293a130425d80e72a9a005c087800701564f7403d80c5013e020476d401d81fe004e00e80a701b209ec00080a508de17542ec84951b3e004a00ec001005e0364052809b003a036475080bb0f35004e21082df033a00b471c80131c7500be30680d9014a000c3a782df015207c4184802f00ca017a053c61901b200da052c0a50c2e0144052c0050a0a46e400a80050a0a46e401a405d80ba268a039c02100e6004424240a3800601ba04fc09f1e71028636886230445027e79f85251c1502762d5806f010601ac0ca93228137067416f814309264ada04bc003013100be30b802e812b000400a4013873e004a049c3a1002502461d38012811f13dc009408d8756004a045c3770025021e290858280671504019408587b600ca03ec55d006501a623b803280c70024522405f801204f2026c0030099017637489b880870dc467840418686004a01bc035002900be0178024806b017c0778041002617240218035086a419c1578037006601fc32080691b06018c02e940f09ba1f8a021c05f010e010c03f91e110061f04042808b00d601f403793312645022e021807f010a00cc045808700be03bc020801328d621ec04692bb09ee503a046d03f2465022e043805f01de1374281940f25750216043805f008601fc8f087fb102203bca7491670aba0f14a2c8641010a4d14821817723290216077804109a64aec8b383c50aba021c02f807f23c2200c3e0806b07ee10ec2ce84dd011a5072021c08701de01042e480852332459c1f0883b08420014032830905be010a043c0ef0082004c19e83451e91021604292bb01de48cc37e846f00821724043922f069e1e6c06f9205013d021e07785030dfa01042e484ed0b8620ea042c03300be03bc02085c9000a17443fd88031f8e1f5c6bb84dd0c3e00cc32895730b7a3b8c1e2954f22864bfc2a293431f05017e0018084806f419c33086b1104a115c02f8036808303bc3c0808b2576021c284831f00660104046c0f32645010695d8469011a18549a180750a8a46d43fd88031f8e1f5c8a1804129ed023695d80a700d5022e3c0809900161bf4ade923300de01ac0c580f126463d0c03c809302be368c39f8e0f0ffe37a403a40898c2a16a403a408781de1e04042c06f0107070c04c4081887a004a03fc003203d005600a83fe80870054021402b802a00aa018c015006100be00a802e80fb0054046407b802a01ea03ac0150ae501ce00a948880e30054267406f802a513a036c01509c501ae00a931480d3005454b4065802a2cc2031c01511ed018600a8afc80bb00545f8405b802a2d5202cc0151561015e00a8a5480ab00545494053802a2e7a025c0151801011e00a8c2c808b0054620403b802a25ba01cc0151339009600a89ec803711c401940158d7a000c97680010006005455a40198a7600ca00bcdbf006500560de8057003220e43fe86ed0c2a1b94001844080230d04009400f89c2004a006c0610025002e30e86190016011c0088047001a002c88c80030af20c54007401180ae4d92007c42105be3c340ce8e42801b00340018182801b446400583552326469428690af07a6003c6df800328ea0032007d16500060036083842105be0092005c453001a3d041aa8fb307f6464c88c80030015003600690af00220fac00781d0802339447a0800f271219da007c00d001e3d0430a800329364052007c00d06aa127424d86890d1a1a441eb400d801a003c1aa840707b2446428892590d1a06cc0258638801f00341aa84071536005424d8045001e03dc31d400f86aa126c81f92350c42003c1cc862f03520a0c016827f002100560068355080e0f6488c868d0c72018c1b080ee802338ac70a80b31c5d003600683550936101c319950315360f6402e911900220054040823d0ced0046344801b036a020c04b8058801b0d5420386350c66540c54d83d900ba00cc143911909060fb41cc8045207e01943be9259246a1034349805b24121acc0418fef271202c4029839d0f3606940d794a9005a16cc17b8017002200347138e3300723862008ce171c6200e4712400d864600ec0088055027e1e746fb8df3001a37b2032ca9b008a0d54203950307b2017488c868909be06d402280831fde0166029800300b1018e02581b280bb1a4447789f280b70d5488c83b50df5014e052811108ea126a028c00300b5013e12e8d1a809b0cf41a18339002500fe002803e807b0d140094033807a1874019403d809a04345bf403380064bd402880030186013c0198053002604344b28021068a13dca9887d5100250e452540338066001400489e305962712019c0330d8a03a4362827f092d) (ReplayFast.packedGroup 5 0x942ee801d03e2001c0158f23002a185c90684bf005e3c7c0488f1b065244ec37f8fa1023100be0008017003a17740f88007001e00940158f23241a12fc001867500c642f4027402b802e177401690db1e360244015402d802e3c74049802b8cde3c7a00ec01d004b000c184401d8152005c00a92cd0039006e0488f1e802f003c00c40158002187400a8005002d005600280030612000491d80150036001600091b90a26001200dc283067e29740979486802b000430e80010c2600040028003061248ec00a850f1b562b9c00cc005002f000c00b4015800a000c00a8017801a097200ac001000a000c184923b002a0a141358113067d0056000800500060c2491d85272a7607bc02f804f0992149c0018309269240fc1078cab00b9003e30e800180a20004374800f000600e4016804b0002005404c8be500dd003e00b80890029000602b8015005a016c000803b00f203bc01281c3009a003c03f91e1100a1dac111820700c1003e00a8001005a016c012804d0386003c018807507be00ac0028058802f000c0068098801f000c0378003264600b4001806b002a0004007804d01dd003e00b801b031600d400180150002004c077806d01061ba436586cd2b7a006400783c52ae601fc8f087fb102248ac030401b80f200b400180150002004c0368083005e006c00c83c5006604e40ad873f0e821ffc3b385cf23c2088c2d3844d00fd00d60168034802f00b400b8035800600e402a804b00f20004009804700a600540778083009a00bc00d803500fe16ac8f0933f044a200c1e2831d0e86342c0194035802a0004077804d0006020c03c8053006201d42d4822504ae0262018c079006100be00a800101de0134001808300f2027403f802f00ea00c6ab98ee3078a08143e19330802f00b400180150002004c05180ef00da4c8c041806b009a01e400b809d00fe00bc03a9573078a4bf48c79330805f000c00a8001002616a404582252b7a54cc129817d0766021a00bc0790d3e0004077804d0036005c00c83c5006604e4017807f2ae601d42d4808b0b9e56f4401818b01f900be8f087fb100a211c3b580a080330004077804d24964cc200bc00100f203bc02686e90a8a005c00c8139078a4cc499f87bb0d021dfc1748060805b000c04c800100160032007c015001e01d200cc01b0031003e0458aee8003000c007802f00de00d404c806d0dd203bc95d82570002005401892cb043e01fc0018039000200c400a802d00ea00f46f4402f805e009402b800f03860184022807f006e01dc0778457081e102c19e83c500864782022c021001e018402b80250386000c01d802d00ea))) (q (ReplayFast.packedGroup 3 0x5a005c0010c3a002c5088001000a097400384ff0a16009413f801a801700040038013001613fa00dc08f1ad603cc49d40178c2628c200ac02300010026000850b0d5601a403e8994800f000401180150006001c373800903c100560038009002a279400a8003180d001e000861d0002184c01280170056007400a81f1000e006c78d80910059006e00b8025005e3c7400d8013003a07c400a80030afa436478f808d1e4212fc62d8fa100be013a017c01d03e2001c012801700560054049802d9e3e19d403180e28057007400b85dd03e2001c00780250056006c0168f228037516c68e801b1e3500ae0008017001e) (q (ReplayFast.packedGroup 2 0x44de89cf1016002400540078006003400340118042004c007800480171ba437389e4800f1ba40004005807e001a000c027000200a45168011001628240038005001e010427f8025002609745088367011e3d2a008c0010016282428585130a1e28645088011003e1f5440080170c2e28b200bc0010c96) (ReplayFast.packedGroup 0 0xf000e00440478019000a000c00a800d125e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36219 : (runProg 6 (evenMask 217) (s36219,get4 s36219 0) p36219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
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
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h4 h12 h64 h68 h76 h84 h90 h94 h96 h116 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s36219 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z987 4),(R Z5136 u84 84),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1954,Z5752,Z1954,Z1954⟩,⟨Z2655,Z7333,Z2655,Z2655⟩⟩,⟨⟨Z286,(R Z4184 u84 84),Z286,Z286⟩,⟨(R u90 Z1328 90),(R Z5283 u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2131,Z6917,Z2131,Z2131⟩,⟨(R u57 Z2946 57),Z7515,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z499 12),Z4594,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1579,(R Z5521 u93 93),Z1579,Z1579⟩,⟨(R u12 Z2262 12),Z7048,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3341,Z7692,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z745 71),(R Z5010 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1790 u3 3),(R Z5631 u96 96),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2452,Z7163,Z2452,Z2452⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5170 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5796,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2719,Z7412,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z326 71),Z4342,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1372,(R Z5431 u96 96),Z1372,Z1372⟩,⟨Z2196,Z6938,Z2196,Z2196⟩,⟨(R u57 Z3032 57),Z7557,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z552 12),Z4707,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1659,(R Z5558 u93 93),Z1659,Z1659⟩,⟨Z2295,Z7072,Z2295,Z2295⟩,⟨Z3388,Z7737,Z3388,Z3388⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R (R Z5059 u84 84) u86 86) u93 93),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u4 Z1825 4),Z5656,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7199,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1163 71),(R (R Z5233 u86 86) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2053 u56 56),Z5852,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2825,Z7449,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),(R Z4443 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1391,Z5452,Z1391,Z1391⟩,⟨Z2225,Z6975,Z2225,Z2225⟩,⟨(R u116 Z3105 116),Z7593,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z620,(R (R Z4926 u78 78) u86 86),Z620,Z620⟩,⟨Z1723,(R Z5594 u96 96),Z1723,Z1723⟩,⟨(R (R Z2346 u110 110) u125 125),Z7097,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3455,Z7762,Z3455,Z3455⟩⟩,⟨⟨Z864,(R Z5092 u84 84),Z864,Z864⟩,⟨(R u116 Z1861 116),Z5676,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u121 Z2548 121),Z7252,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),(R (R Z4124 u84 84) u86 86),(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5251 u86 86),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u120 Z2076 120),Z6893,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2860 120),Z7489,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4478,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1458,Z5495,Z1458,Z1458⟩,⟨Z2244,Z7010,Z2244,Z2244⟩,⟨(R (R Z3261 u125 125) u128 128),Z7636,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z705,(R (R Z4981 u78 78) u96 96),Z705,Z705⟩,⟨Z1756,(R Z5612 u96 96),Z1756,Z1756⟩,⟨Z2430,Z7128,Z2430,Z2430⟩,⟨Z3524,Z7822,Z3524,Z3524⟩⟩,⟨⟨(R Z943 u3 3),(R (R Z5118 u84 84) u96 96),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1914,Z5696,Z1914,Z1914⟩,⟨Z2630,Z7287,Z2630,Z2630⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3786,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1044,(R Z5147 u84 84),Z1044,Z1044⟩,⟨(R Z1973 u118 118),Z5766,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2659,Z7355,Z2659,Z2659⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4203 u86 86) u96 96),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1346,(R Z5299 u86 86),Z1346,Z1346⟩,⟨(R (R Z2161 u46 46) u58 58),Z6922,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z7523,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z531,Z4616,Z531,Z531⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5525 u93 93),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2273,Z7054,Z2273,Z2273⟩,⟨Z3357,Z7705,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z751 71),(R Z5029 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1799,(R Z5636 u96 96),Z1799,Z1799⟩,⟨(R u64 Z2462 64),Z7173,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1132 7),(R Z5177 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),Z5809,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7419,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z4364,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1376,(R Z5436 u96 96),Z1376,Z1376⟩,⟨Z2207,Z6949,Z2207,Z2207⟩,⟨(R u121 Z3046 121),Z7578,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),Z4732,(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨(R u65 Z1689 65),(R Z5576 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7076,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3424,Z7743,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5063 u84 84) u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1833 4),Z5661,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2509 57),Z7205,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1171 71),(R (R Z5238 u86 86) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,Z5864,Z2058,Z2058⟩,⟨(R Z2848 u56 56),Z7458,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4448 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1399,Z5460,Z1399,Z1399⟩,⟨Z2232,Z6982,Z2232,Z2232⟩,⟨Z3211,Z7602,Z3211,Z3211⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4953 u78 78) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1734,(R Z5599 u96 96),Z1734,Z1734⟩,⟨Z2404,Z7102,Z2404,Z2404⟩,⟨Z3498,Z7771,Z3498,Z3498⟩⟩,⟨⟨(R u90 Z899 90),(R Z5097 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1893,Z5681,Z1893,Z1893⟩,⟨Z2560,Z7261,Z2560,Z2560⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4139 u84 84) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5257 u86 86),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2089 57),Z6897,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2868,Z7494,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z428 65),Z4494,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5504,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2250,Z7033,Z2250,Z2250⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7647,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4985 u78 78) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1760,(R Z5617 u96 96),Z1760,Z1760⟩,⟨Z2434,Z7133,Z2434,Z2434⟩,⟨Z3533,Z7833,Z3533,Z3533⟩⟩,⟨⟨Z961,(R (R Z5122 u84 84) u96 96),Z961,Z961⟩,⟨Z1922,Z5701,Z1922,Z1922⟩,⟨(R Z2637 u52 52),Z7295,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3801,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1072 u86 86),(R Z5156 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1977,Z5772,Z1977,Z1977⟩,⟨(R u116 Z2695 116),Z7398,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4235 u86 86),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1353,(R Z5308 u86 86),Z1353,Z1353⟩,⟨Z2171,Z6927,Z2171,Z2171⟩,⟨(R u121 Z2963 121),Z7530,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z541 u76 76),Z4644,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1605 u93 93),(R Z5530 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2282,Z7059,Z2282,Z2282⟩,⟨Z3375,Z7714,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z771 12),(R Z5038 u78 78),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1814,(R Z5641 u96 96),Z1814,Z1814⟩,⟨(R u64 Z2473 64),Z7189,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3840,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1141 7),(R Z5186 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z5826,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2758,Z7436,Z2758,Z2758⟩⟩,⟨⟨Z334,(R Z4408 u93 93),Z334,Z334⟩,⟨Z1381,(R Z5441 u96 96),Z1381,Z1381⟩,⟨Z2216,Z6956,Z2216,Z2216⟩,⟨(R u121 Z3056 121),Z7584,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R (R Z4909 u78 78) u84 84),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨(R u65 Z1698 65),(R Z5586 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2321 u61 61),Z7081,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3430,Z7749,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5067 u84 84) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1846,Z5666,Z1846,Z1846⟩,⟨(R u57 Z2522 57),Z7223,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3663⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4070 u78 78) u96 96),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1177,(R (R Z5242 u86 86) u96 96),Z1177,Z1177⟩,⟨Z2067,Z6885,Z2067,Z2067⟩,⟨(R u120 Z2852 120),Z7465,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4462 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1403,Z5471,Z1403,Z1403⟩,⟨Z2236,Z6992,Z2236,Z2236⟩,⟨(R Z3237 u61 61),Z7614,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z653,(R Z4964 u78 78),Z653,Z653⟩,⟨Z1744,(R Z5603 u96 96),Z1744,Z1744⟩,⟨Z2413,Z7107,Z2413,Z2413⟩,⟨Z3505,Z7787,Z3505,Z3505⟩⟩,⟨⟨Z921,(R (R Z5103 u84 84) u93 93),Z921,Z921⟩,⟨Z1898,Z5686,Z1898,Z1898⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7268,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4154 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5262 u86 86),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u121 Z2115 121),Z6902,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7502,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z440,Z4508,Z440,Z440⟩,⟨Z1554,(R (R Z5511 u93 93) u96 96),Z1554,Z1554⟩,⟨Z2254,Z7040,Z2254,Z2254⟩,⟨Z3317,Z7662,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4990 u78 78) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1764,(R Z5621 u96 96),Z1764,Z1764⟩,⟨Z2441,Z7146,Z2441,Z2441⟩,Z3548⟩,⟨⟨(R Z968 u84 84),(R Z5127 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1928,Z5715,Z1928,Z1928⟩,⟨(R u116 Z2644 116),Z7300,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3808,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,(R Z5164 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z5784,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7404,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4318 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1364,(R Z5422 u93 93),Z1364,Z1364⟩,⟨(R Z2186 u122 122),Z6933,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3021 57),Z7541,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z547 12),Z4668,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u64 Z1616 64),(R Z5549 u93 93),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R Z2291 u76 76),Z7064,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3382,Z7729,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u96 96),(R Z5049 u78 78),(R (R (R Z805 u76 76) u78 78) u96 96),(R (R (R Z805 u76 76) u78 78) u96 96)⟩,⟨Z1818,(R Z5646 u96 96),Z1818,Z1818⟩,⟨Z2489,Z7194,Z2489,Z2489⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3859,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u7 Z1148 7),(R Z5210 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z5841,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7445,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4430 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1387,Z5447,Z1387,Z1387⟩,⟨Z2221,Z6967,Z2221,Z2221⟩,⟨(R u121 Z3060 121),Z7589,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z599,(R (R Z4919 u78 78) u84 84),Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z5590 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2339,Z7090,Z2339,Z2339⟩,⟨Z3447,Z7754,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5072 u84 84) u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1852 116),Z5671,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 Z2541 121),Z7247,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),(R Z4103 u78 78),(R u12 (R u4 Z155 4) 12),(R u12 (R u4 Z155 4) 12)⟩,⟨Z1203,(R Z5247 u86 86),Z1203,Z1203⟩,⟨Z2071,Z6889,Z2071,Z2071⟩,⟨(R u120 Z2856 120),Z7475,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4467 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u12 Z1413 12),Z5480,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2240,Z6996,Z2240,Z2240⟩,⟨Z3257,Z7623,Z3257,Z3257⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4977 u78 78) u93 93),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1751,(R Z5608 u96 96),Z1751,Z1751⟩,⟨Z2426,Z7120,Z2426,Z2426⟩,⟨Z3517,Z7802,Z3517,Z3517⟩⟩,⟨⟨(R Z938 u3 3),(R (R Z5114 u84 84) u93 93),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1903,Z5691,Z1903,Z1903⟩,⟨(R u116 Z2602 116),Z7275,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3715⟩⟩,⟨⟨⟨Z267,(R Z4170 u84 84),Z267,Z267⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5277 u86 86),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u121 Z2123 121),Z6909,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2939 57),Z7508,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u90 Z486 90),Z4562,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1566,(R (R Z5516 u93 93) u96 96),Z1566,Z1566⟩,⟨(R u12 Z2258 12),Z7044,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3323,Z7688,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z736 71),(R Z4996 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1779,(R Z5626 u96 96),Z1779,Z1779⟩,⟨Z2448,Z7154,Z2448,Z2448⟩,Z3574⟩,⟨⟨(R u4 Z976 4),(R Z5131 u84 84),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1946 u46 46),Z5736,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u116 Z2648 116),Z7307,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z992 u52 52),(R Z5137 u84 84),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1957,Z5754,Z1957,Z1957⟩,⟨Z2656,Z7337,Z2656,Z2656⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4186 u84 84),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5286 u86 86),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2136,Z6918,Z2136,Z2136⟩,⟨(R u57 Z2947 57),Z7517,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z500 12),Z4602,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1597,(R Z5522 u93 93),Z1597,Z1597⟩,⟨Z2269,Z7049,Z2269,Z2269⟩,⟨Z3351,Z7693,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z746 71),(R Z5019 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1791 u3 3),(R Z5632 u96 96),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2453,Z7164,Z2453,Z2453⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5171 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z5798,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2735,Z7413,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z327 71),Z4354,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1373,(R Z5433 u96 96),Z1373,Z1373⟩,⟨Z2198,Z6939,Z2198,Z2198⟩,⟨(R u57 Z3033 57),Z7567,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z553 12),Z4716,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u1 Z1663 1),(R Z5564 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2308,Z7073,Z2308,Z2308⟩,⟨Z3390,Z7740,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z5060 u84 84) u86 86) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨(R u4 Z1827 4),Z5657,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2505 u128 128),Z7202,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1165 71),(R (R Z5235 u86 86) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2054 u56 56),Z5855,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2836,Z7450,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z343 7),(R Z4444 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1392,Z5453,Z1392,Z1392⟩,⟨Z2226,Z6976,Z2226,Z2226⟩,⟨(R u116 Z3106 116),Z7594,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z621,(R (R Z4930 u78 78) u86 86),Z621,Z621⟩,⟨Z1724,(R Z5596 u96 96),Z1724,Z1724⟩,⟨(R Z2347 u125 125),Z7099,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3456,Z7763,Z3456,Z3456⟩⟩,⟨⟨Z877,(R Z5093 u84 84),Z877,Z877⟩,⟨(R Z1866 u68 68),Z5678,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u121 Z2550 121),Z7253,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3679⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z4130 u84 84),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1235,(R Z5252 u86 86),Z1235,Z1235⟩,⟨Z2078,Z6894,Z2078,Z2078⟩,⟨Z2862,Z7490,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z422 65),Z4480,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,Z5497,Z1461,Z1461⟩,⟨Z2245,Z7012,Z2245,Z2245⟩,⟨(R Z3263 u125 125),Z7639,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4982 u78 78) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1757,(R Z5613 u96 96),Z1757,Z1757⟩,⟨Z2431,Z7129,Z2431,Z2431⟩,⟨Z3525,Z7823,Z3525,Z3525⟩⟩,⟨⟨Z954,(R (R Z5119 u84 84) u96 96),Z954,Z954⟩,⟨Z1919,Z5697,Z1919,Z1919⟩,⟨Z2632,Z7289,Z2632,Z2632⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1046,(R Z5150 u84 84),Z1046,Z1046⟩,⟨(R (R Z1974 u110 110) u118 118),Z5768,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2665,Z7357,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4204 u86 86) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1347,(R Z5301 u86 86),Z1347,Z1347⟩,⟨(R (R Z2162 u46 46) u58 58),Z6923,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),Z7524,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z535,Z4619,Z535,Z535⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5526 u93 93),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2274,Z7055,Z2274,Z2274⟩,⟨Z3359,Z7707,Z3359,Z3359⟩⟩,⟨⟨Z758,(R Z5034 u78 78),Z758,Z758⟩,⟨Z1805,(R Z5637 u96 96),Z1805,Z1805⟩,⟨Z2463,Z7178,Z2463,Z2463⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),(R Z5181 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),Z5812,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7424,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4372 u93 93) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1377,(R Z5437 u96 96),Z1377,Z1377⟩,⟨Z2210,Z6950,Z2210,Z2210⟩,⟨(R u121 Z3047 121),Z7580,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z558 12),(R (R (R Z4904 u78 78) u84 84) u86 86),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u65 Z1692 65),(R Z5579 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7077,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3425,Z7744,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5064 u84 84) u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1836 4),Z5663,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2512 57),Z7206,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3903 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1172 71),(R (R Z5239 u86 86) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2059 120),Z5868,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R Z2849 u56 56),Z7461,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4450 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u12 Z1400 12),Z5462,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2233,Z6983,Z2233,Z2233⟩,⟨(R u64 Z3218 64),Z7605,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4954 u78 78),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1735,(R Z5600 u96 96),Z1735,Z1735⟩,⟨Z2407,Z7103,Z2407,Z2407⟩,⟨Z3500,Z7772,Z3500,Z3500⟩⟩,⟨⟨(R u90 Z910 90),(R Z5100 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1894,Z5682,Z1894,Z1894⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7265,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4140 u84 84) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5258 u86 86),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2091 57),Z6898,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2869,Z7495,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z430 65),Z4495,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5508,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u12 Z2251 12),Z7037,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7649,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4986 u78 78) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1761,(R Z5618 u96 96),Z1761,Z1761⟩,⟨Z2435,Z7141,Z2435,Z2435⟩,Z3534⟩,⟨⟨(R Z964 u84 84),(R (R Z5123 u84 84) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1923,Z5703,Z1923,Z1923⟩,⟨(R u116 Z2640 116),Z7297,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3803,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5157 u84 84),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u7 Z1981 7),Z5773,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7400,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4238 u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,(R Z5312 u86 86),Z1358,Z1358⟩,⟨Z2177,Z6928,Z2177,Z2177⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7535,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z543 u76 76),Z4655,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1611,(R Z5531 u93 93),Z1611,Z1611⟩,⟨Z2285,Z7060,Z2285,Z2285⟩,⟨Z3376,Z7717,Z3376,Z3376⟩⟩,⟨⟨Z773,(R Z5040 u78 78),Z773,Z773⟩,⟨Z1815,(R Z5642 u96 96),Z1815,Z1815⟩,⟨(R Z2476 u46 46),Z7191,(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3615⟩⟩,⟨⟨⟨Z35,Z3841,Z35,Z35⟩,⟨(R u7 Z1143 7),(R Z5188 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z5830,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2761,Z7437,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4416 u93 93),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1384,(R Z5442 u96 96),Z1384,Z1384⟩,⟨Z2217,Z6961,Z2217,Z2217⟩,⟨(R u121 Z3057 121),Z7585,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u12 (R u4 Z563 4) 12),(R (R Z4914 u78 78) u84 84),(R u12 (R u4 Z563 4) 12),(R u12 (R u4 Z563 4) 12)⟩,⟨(R u65 Z1700 65),(R Z5587 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2332,Z7083,Z2332,Z2332⟩,⟨Z3443,Z7750,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5068 u84 84) u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1847 116),Z5667,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2524 57),Z7227,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4071 u78 78) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1182,(R (R Z5243 u86 86) u96 96),Z1182,Z1182⟩,⟨(R u120 Z2068 120),Z6886,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2853 120),Z7469,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4463 u96 96),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u12 Z1404 12),Z5472,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2237,Z6993,Z2237,Z2237⟩,⟨Z3254,Z7615,Z3254,Z3254⟩⟩,⟨⟨Z654,(R Z4965 u78 78),Z654,Z654⟩,⟨Z1746,(R Z5604 u96 96),Z1746,Z1746⟩,⟨Z2417,Z7110,Z2417,Z2417⟩,⟨Z3506,Z7798,Z3506,Z3506⟩⟩,⟨⟨Z924,(R (R Z5109 u84 84) u93 93),Z924,Z924⟩,⟨Z1899,Z5687,Z1899,Z1899⟩,⟨(R u116 Z2589 116),Z7269,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4158 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u90 Z1316 90),(R Z5266 u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2117 121),Z6903,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u120 Z2914 120),Z7503,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u12 Z453 12),Z4510,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1557,(R (R Z5512 u93 93) u96 96),Z1557,Z1557⟩,⟨(R u12 Z2255 12),Z7041,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3318,Z7668,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z723 7),(R Z4992 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,(R Z5623 u96 96),Z1765,Z1765⟩,⟨Z2443,Z7147,Z2443,Z2443⟩,Z3550⟩,⟨⟨Z969,(R Z5128 u84 84),Z969,Z969⟩,⟨Z1931,Z5718,Z1931,Z1931⟩,⟨(R u116 Z2645 116),Z7302,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,(R Z5165 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z5788,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z2706 116),Z7407,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4320 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1365,(R Z5426 u93 93),Z1365,Z1365⟩,⟨(R (R Z2187 u110 110) u122 122),Z6934,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3022 57),Z7547,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),Z4695,(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨Z1623,(R Z5550 u93 93),Z1623,Z1623⟩,⟨(R Z2292 u76 76),Z7068,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3384,Z7733,Z3384,Z3384⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z5052 u78 78),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1819,(R Z5648 u96 96),Z1819,Z1819⟩,⟨Z2498,Z7195,Z2498,Z2498⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3860,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u7 Z1149 7),(R Z5220 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z5843,Z2030,Z2030⟩,⟨(R (R Z2769 u118 118) u125 125),Z7446,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4434 u96 96),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1388,Z5448,Z1388,Z1388⟩,⟨Z2222,Z6968,Z2222,Z2222⟩,⟨Z3069,Z7590,Z3069,Z3069⟩⟩,⟨⟨Z609,(R (R Z4920 u78 78) u84 84),Z609,Z609⟩,⟨Z1706,(R Z5591 u96 96),Z1706,Z1706⟩,⟨(R (R Z2342 u110 110) u125 125),Z7092,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3451,Z7758,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5088 u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1855,Z5672,Z1855,Z1855⟩,⟨(R u121 Z2542 121),Z7248,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3671⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),(R Z4115 u78 78),(R u12 (R u4 Z156 4) 12),(R u12 (R u4 Z156 4) 12)⟩,⟨(R Z1205 u56 56),(R Z5248 u86 86),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2072 120),Z6890,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2857 120),Z7479,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4468 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u12 Z1414 12),Z5484,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2241,Z6997,Z2241,Z2241⟩,⟨(R (R Z3258 u125 125) u128 128),Z7624,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4978 u78 78) u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1752,(R Z5609 u96 96),Z1752,Z1752⟩,⟨Z2427,Z7121,Z2427,Z2427⟩,⟨Z3519,Z7804,Z3519,Z3519⟩⟩,⟨⟨(R Z940 u3 3),(R (R Z5115 u84 84) u96 96),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1905,Z5692,Z1905,Z1905⟩,⟨(R (R Z2611 u118 118) u122 122),Z7278,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3716⟩⟩,⟨⟨⟨Z268,(R Z4172 u84 84),Z268,Z268⟩,⟨(R u90 Z1322 90),(R Z5278 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u121 Z2125 121),Z6911,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2940 57),Z7512,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4571,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1574,(R (R Z5517 u93 93) u96 96),Z1574,Z1574⟩,⟨Z2259,Z7045,Z2259,Z2259⟩,⟨Z3326,Z7689,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z739 71),(R Z4997 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1787 u3 3),(R Z5627 u96 96),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2449,Z7155,Z2449,Z2449⟩,Z3575⟩,⟨⟨(R u4 Z978 4),(R Z5132 u84 84),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5741,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u116 Z2649 116),Z7309,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R Z5144 u84 84),Z1023,Z1023⟩,⟨Z1963,Z5759,Z1963,Z1963⟩,⟨Z2657,Z7343,Z2657,Z2657⟩⟩,⟨⟨(R Z295 u78 78),(R Z4187 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5290 u86 86),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6919,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7518,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z503 12),Z4603,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1598,(R Z5523 u93 93),Z1598,Z1598⟩,⟨Z2270,Z7050,Z2270,Z2270⟩,⟨Z3352,Z7696,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z748 71),(R Z5022 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1796,(R Z5633 u96 96),Z1796,Z1796⟩,⟨Z2454,Z7167,Z2454,Z2454⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3825,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5173 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z5800,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2738,Z7415,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z328 71),Z4356,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1374,(R Z5434 u96 96),Z1374,Z1374⟩,⟨Z2200,Z6941,Z2200,Z2200⟩,⟨(R u57 Z3034 57),Z7568,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 (R u4 Z554 4) 12),Z4730,(R u12 (R u4 Z554 4) 12),(R u12 (R u4 Z554 4) 12)⟩,⟨(R u1 Z1666 1),(R Z5570 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2310,Z7074,Z2310,Z2310⟩,⟨Z3415,Z7741,Z3415,Z3415⟩⟩,⟨⟨Z811,(R (R Z5061 u84 84) u86 86),Z811,Z811⟩,⟨Z1829,Z5658,Z1829,Z1829⟩,⟨(R (R Z2506 u110 110) u128 128),Z7203,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),(R (R Z5236 u86 86) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2055 u56 56),Z5858,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2838,Z7452,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z344 7),(R Z4446 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1393,Z5454,Z1393,Z1393⟩,⟨Z2228,Z6977,Z2228,Z2228⟩,⟨(R u116 Z3117 116),Z7596,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z625,(R (R Z4935 u78 78) u86 86),Z625,Z625⟩,⟨Z1726,(R Z5597 u96 96),Z1726,Z1726⟩,⟨Z2401,Z7100,Z2401,Z2401⟩,⟨Z3458,Z7765,Z3458,Z3458⟩⟩,⟨⟨(R Z885 u26 26),(R Z5094 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1871,Z5679,Z1871,Z1871⟩,⟨(R u121 Z2551 121),Z7254,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3689⟩⟩,⟨⟨⟨Z194,(R Z4131 u84 84),Z194,Z194⟩,⟨(R u57 Z1248 57),(R Z5253 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z6895,Z2083,Z2083⟩,⟨Z2865,Z7491,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z424 65),Z4486,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1464,Z5499,Z1464,Z1464⟩,⟨(R u12 Z2246 12),Z7018,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7645,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4983 u78 78) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1758,(R Z5615 u96 96),Z1758,Z1758⟩,⟨Z2432,Z7130,Z2432,Z2432⟩,⟨Z3530,Z7824,Z3530,Z3530⟩⟩,⟨⟨Z956,(R (R Z5120 u84 84) u96 96),Z956,Z956⟩,⟨Z1920,Z5698,Z1920,Z1920⟩,⟨(R Z2634 u52 52),Z7293,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1049,(R Z5151 u84 84),Z1049,Z1049⟩,⟨(R (R Z1975 u110 110) u118 118),Z5769,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7358,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4206 u86 86),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1349,(R Z5303 u86 86),Z1349,Z1349⟩,⟨Z2164,Z6924,Z2164,Z2164⟩,⟨(R u121 Z2961 121),Z7525,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z538,Z4631,Z538,Z538⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5527 u93 93),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2279,Z7056,Z2279,Z2279⟩,⟨Z3372,Z7708,Z3372,Z3372⟩⟩,⟨⟨Z761,(R Z5036 u78 78),Z761,Z761⟩,⟨Z1808,(R Z5638 u96 96),Z1808,Z1808⟩,⟨(R u64 Z2464 64),Z7179,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),(R Z5182 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),Z5816,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7430,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4376 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1378,(R Z5438 u96 96),Z1378,Z1378⟩,⟨Z2212,Z6954,Z2212,Z2212⟩,⟨(R u121 Z3048 121),Z7581,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4906 u78 78) u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1694 65),(R Z5580 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7078,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3427,Z7747,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5065 u84 84) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1839 u52 52),Z5664,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2518 57),Z7211,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3955,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1174 71),(R (R Z5240 u86 86) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2062 120),Z5871,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R Z2850 u56 56),Z7463,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4451 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1401,Z5466,Z1401,Z1401⟩,⟨Z2234,Z6985,Z2234,Z2234⟩,⟨(R u64 Z3220 64),Z7607,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4959 u78 78),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1740,(R Z5601 u96 96),Z1740,Z1740⟩,⟨Z2408,Z7104,Z2408,Z2408⟩,⟨Z3501,Z7777,Z3501,Z3501⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5101 u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1895,Z5683,Z1895,Z1895⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7266,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5259 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z6900,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2877,Z7497,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z431 65),Z4500,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5509 u93 93) u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u12 Z2252 12),Z7038,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7656,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4987 u78 78) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1762,(R Z5619 u96 96),Z1762,Z1762⟩,⟨Z2437,Z7142,Z2437,Z2437⟩,Z3545⟩,⟨⟨(R Z966 u84 84),(R (R Z5125 u84 84) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,Z5704,Z1924,Z1924⟩,⟨(R u116 Z2642 116),Z7298,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3805,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5158 u84 84),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u7 Z1984 7),Z5777,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7401,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4248 u86 86),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1359,(R Z5419 u93 93),Z1359,Z1359⟩,⟨(R (R Z2183 u110 110) u122 122),Z6929,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3018,Z7536,Z3018,Z3018⟩⟩,⟨⟨(R Z544 u76 76),Z4666,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1612,(R Z5540 u93 93),Z1612,Z1612⟩,⟨Z2289,Z7061,Z2289,Z2289⟩,⟨Z3378,Z7719,Z3378,Z3378⟩⟩,⟨⟨Z774,(R Z5041 u78 78),Z774,Z774⟩,⟨Z1816,(R Z5643 u96 96),Z1816,Z1816⟩,⟨Z2485,Z7192,Z2485,Z2485⟩,Z3619⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3854,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u7 Z1145 7),(R Z5192 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z5833,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2764,Z7440,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z336 7),(R Z4422 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1385,Z5443,Z1385,Z1385⟩,⟨Z2219,Z6964,Z2219,Z2219⟩,⟨(R u121 Z3058 121),Z7587,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R (R Z4915 u78 78) u84 84),(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨(R u65 Z1701 65),(R Z5588 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2334,Z7084,Z2334,Z2334⟩,⟨Z3445,Z7751,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5069 u84 84) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1849,Z5668,Z1849,Z1849⟩,⟨(R u121 Z2535 121),Z7234,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4072 u78 78) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1183,(R (R Z5245 u86 86) u96 96),Z1183,Z1183⟩,⟨Z2069,Z6887,Z2069,Z2069⟩,⟨(R u120 Z2854 120),Z7470,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z387,(R Z4464 u96 96),Z387,Z387⟩,⟨(R u12 Z1411 12),Z5477,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2238,Z6994,Z2238,Z2238⟩,⟨Z3255,Z7617,Z3255,Z3255⟩⟩,⟨⟨Z657,(R (R (R Z4966 u78 78) u93 93) u96 96),Z657,Z657⟩,⟨Z1749,(R Z5606 u96 96),Z1749,Z1749⟩,⟨Z2423,Z7114,Z2423,Z2423⟩,⟨Z3509,Z7799,Z3509,Z3509⟩⟩,⟨⟨Z926,(R (R Z5111 u84 84) u93 93),Z926,Z926⟩,⟨Z1900,Z5688,Z1900,Z1900⟩,⟨(R u116 Z2590 116),Z7273,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u90 Z1317 90),(R Z5270 u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 Z2119 121),Z6905,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7506,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R Z465 u26 26),Z4535,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1560,(R (R Z5514 u93 93) u96 96),Z1560,Z1560⟩,⟨Z2256,Z7042,Z2256,Z2256⟩,⟨Z3319,Z7672,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z725 7),(R Z4994 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1771,(R Z5624 u96 96),Z1771,Z1771⟩,⟨Z2444,Z7151,Z2444,Z2444⟩,Z3551⟩,⟨⟨Z971,(R Z5129 u84 84),Z971,Z971⟩,⟨Z1937,Z5723,Z1937,Z1937⟩,⟨(R u116 Z2646 116),Z7303,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3821,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,(R Z5166 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z5789,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7410,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4322,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1369,(R Z5427 u93 93),Z1369,Z1369⟩,⟨(R (R Z2188 u110 110) u122 122),Z6936,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z3029 57),Z7548,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z549 12),Z4703,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u64 Z1626 64),(R Z5552 u93 93),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2293 u76 76),Z7069,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3385,Z7734,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u96 96),(R Z5056 u78 78),(R (R (R Z807 u76 76) u78 78) u96 96),(R (R (R Z807 u76 76) u78 78) u96 96)⟩,⟨Z1820,(R Z5649 u96 96),Z1820,Z1820⟩,⟨(R (R Z2501 u110 110) u128 128),Z7197,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1158 71),(R (R Z5223 u86 86) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,Z5845,Z2041,Z2041⟩,⟨(R (R Z2770 u118 118) u125 125),Z7447,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4440 u96 96),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1389,Z5449,Z1389,Z1389⟩,⟨Z2223,Z6972,Z2223,Z2223⟩,⟨Z3071,Z7591,Z3071,Z3071⟩⟩,⟨⟨Z615,(R (R (R Z4924 u78 78) u86 86) u96 96),Z615,Z615⟩,⟨Z1712,(R Z5592 u96 96),Z1712,Z1712⟩,⟨(R (R Z2344 u110 110) u125 125),Z7095,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3452,Z7759,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5089 u84 84) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1856 116),Z5673,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2544 121),Z7249,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3674⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),(R Z4116 u78 78),(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨(R Z1206 u56 56),(R Z5249 u86 86),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u120 Z2073 120),Z6891,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2858 120),Z7483,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4472,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1424 90),Z5486,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2242,Z7000,Z2242,Z2242⟩,⟨(R (R Z3259 u125 125) u128 128),Z7633,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4979 u78 78) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1753,(R Z5610 u96 96),Z1753,Z1753⟩,⟨Z2428,Z7123,Z2428,Z2428⟩,⟨Z3521,Z7808,Z3521,Z3521⟩⟩,⟨⟨(R Z941 u3 3),(R (R Z5116 u84 84) u96 96),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1909,Z5693,Z1909,Z1909⟩,⟨Z2613,Z7279,Z2613,Z2613⟩,Z3718⟩⟩,⟨⟨⟨Z269,(R Z4176 u84 84),Z269,Z269⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5279 u86 86),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u121 Z2126 121),Z6912,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2941 57),Z7513,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z493,Z4583,Z493,Z493⟩,⟨Z1577,(R (R Z5519 u93 93) u96 96),Z1577,Z1577⟩,⟨(R u12 Z2260 12),Z7046,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3328,Z7690,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z740 71),(R Z5000 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1788 u3 3),(R Z5628 u96 96),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2450,Z7158,Z2450,Z2450⟩,Z3579⟩,⟨⟨(R u4 Z982 4),(R Z5133 u84 84),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5745,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2651,Z7310,Z2651,Z2651⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,(R Z5146 u84 84),Z1032,Z1032⟩,⟨(R (R Z1971 u110 110) u118 118),Z5760,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2658,Z7350,Z2658,Z2658⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4202 u86 86) u96 96),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1341,(R Z5296 u86 86),Z1341,Z1341⟩,⟨(R (R Z2159 u46 46) u58 58),Z6920,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z7522,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z519 u3 3),Z4615,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5524 u93 93),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2271,Z7052,Z2271,Z2271⟩,⟨Z3353,Z7701,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z749 71),(R Z5027 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1797,(R Z5634 u96 96),Z1797,Z1797⟩,⟨Z2459,Z7169,Z2459,Z2459⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,(R Z5176 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z5805,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7416,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4362,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1375,(R Z5435 u96 96),Z1375,Z1375⟩,⟨Z2206,Z6942,Z2206,Z2206⟩,⟨(R u121 Z3045 121),Z7572,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),Z4731,(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨(R u1 Z1672 1),(R Z5575 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2313,Z7075,Z2313,Z2313⟩,⟨Z3422,Z7742,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5062 u84 84) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1831 4),Z5659,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2507,Z7204,Z2507,Z2507⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1169 71),(R (R Z5237 u86 86) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2057,Z5862,Z2057,Z2057⟩,⟨Z2843,Z7457,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z362 71),(R Z4447 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1394,Z5458,Z1394,Z1394⟩,⟨Z2230,Z6978,Z2230,Z2230⟩,⟨(R (R Z3120 u122 122) u128 128),Z7597,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4952 u78 78) u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1729,(R Z5598 u96 96),Z1729,Z1729⟩,⟨Z2402,Z7101,Z2402,Z2402⟩,⟨Z3489,Z7769,Z3489,Z3489⟩⟩,⟨⟨(R Z888 u26 26),(R Z5096 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1879,Z5680,Z1879,Z1879⟩,⟨Z2556,Z7256,Z2556,Z2556⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4138 u84 84) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5256 u86 86),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2086 57),Z6896,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2866,Z7492,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z427 65),Z4492,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5502,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u12 Z2249 12),Z7027,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7646,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4984 u78 78) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1759,(R Z5616 u96 96),Z1759,Z1759⟩,⟨Z2433,Z7132,Z2433,Z2433⟩,⟨Z3531,Z7826,Z3531,Z3531⟩⟩,⟨⟨Z958,(R (R Z5121 u84 84) u96 96),Z958,Z958⟩,⟨Z1921,Z5700,Z1921,Z1921⟩,⟨(R Z2635 u52 52),Z7294,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3791,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5155 u84 84),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5770,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u116 Z2694 116),Z7366,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4208 u86 86),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1352,(R Z5305 u86 86),Z1352,Z1352⟩,⟨Z2166,Z6925,Z2166,Z2166⟩,⟨(R u121 Z2962 121),Z7527,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4643,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1604 u96 96),(R Z5528 u93 93),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2280,Z7058,Z2280,Z2280⟩,⟨Z3373,Z7713,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z770 12),(R Z5037 u78 78),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1813,(R Z5639 u96 96),Z1813,Z1813⟩,⟨Z2472,Z7188,Z2472,Z2472⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3839,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),(R Z5185 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z5821,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2757,Z7434,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z333 71),(R Z4403 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1379,(R Z5439 u96 96),Z1379,Z1379⟩,⟨Z2214,Z6955,Z2214,Z2214⟩,⟨(R u121 Z3055 121),Z7582,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u12 (R u4 Z560 4) 12),(R (R (R Z4908 u78 78) u84 84) u96 96),(R u12 (R u4 Z560 4) 12),(R u12 (R u4 Z560 4) 12)⟩,⟨(R u65 Z1695 65),(R Z5582 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7079,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3428,Z7748,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5066 u84 84) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1845,Z5665,Z1845,Z1845⟩,⟨(R u57 Z2521 57),Z7217,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4054 u78 78) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1175 71),(R (R Z5241 u86 86) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2064 120),Z6884,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z2851,Z7464,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z369 71),(R Z4456 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u12 Z1402 12),Z5469,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2235,Z6988,Z2235,Z2235⟩,⟨Z3231,Z7613,Z3231,Z3231⟩⟩,⟨⟨(R Z651 u93 93),(R Z4962 u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1743,(R Z5602 u96 96),Z1743,Z1743⟩,⟨Z2411,Z7106,Z2411,Z2411⟩,⟨Z3503,Z7778,Z3503,Z3503⟩⟩,⟨⟨Z917,(R (R (R Z5102 u84 84) u93 93) u96 96),Z917,Z917⟩,⟨Z1897,Z5685,Z1897,Z1897⟩,⟨(R (R Z2585 u54 54) u58 58),Z7267,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4150 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5260 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2112 121),Z6901,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7500,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z436,Z4506,Z436,Z436⟩,⟨Z1553,(R (R Z5510 u93 93) u96 96),Z1553,Z1553⟩,⟨Z2253,Z7039,Z2253,Z2253⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7660,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4989 u78 78) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1763,(R Z5620 u96 96),Z1763,Z1763⟩,⟨Z2439,Z7145,Z2439,Z2439⟩,Z3546⟩,⟨⟨(R Z967 u84 84),(R (R Z5126 u84 84) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1925,Z5707,Z1925,Z1925⟩,⟨(R u116 Z2643 116),Z7299,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,(R Z5163 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z5781,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7403,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4251 u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1363,(R Z5421 u93 93),Z1363,Z1363⟩,⟨(R (R Z2185 u110 110) u122 122),Z6932,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 Z3020 57),Z7539,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z545,Z4667,Z545,Z545⟩,⟨Z1614,(R Z5544 u93 93),Z1614,Z1614⟩,⟨(R Z2290 u76 76),Z7063,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3380,Z7723,Z3380,Z3380⟩⟩,⟨⟨(R u12 Z777 12),(R Z5045 u78 78),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1817,(R Z5645 u96 96),Z1817,Z1817⟩,⟨Z2487,Z7193,Z2487,Z2487⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3858,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u7 Z1146 7),(R (R Z5209 u86 86) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),Z5837,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7444,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4428 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1386,Z5446,Z1386,Z1386⟩,⟨Z2220,Z6965,Z2220,Z2220⟩,⟨(R u121 Z3059 121),Z7588,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 (R u4 Z566 4) 12),(R (R Z4917 u78 78) u84 84),(R u12 (R u4 Z566 4) 12),(R u12 (R u4 Z566 4) 12)⟩,⟨(R u65 Z1703 65),(R Z5589 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2336,Z7085,Z2336,Z2336⟩,⟨Z3446,Z7753,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5071 u84 84) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1850 116),Z5670,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2538 121),Z7244,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4096 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1193,(R (R Z5246 u86 86) u96 96),Z1193,Z1193⟩,⟨(R u120 Z2070 120),Z6888,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2855 120),Z7471,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4466 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1412,Z5479,Z1412,Z1412⟩,⟨Z2239,Z6995,Z2239,Z2239⟩,⟨Z3256,Z7619,Z3256,Z3256⟩⟩,⟨⟨Z663,(R (R Z4967 u78 78) u93 93),Z663,Z663⟩,⟨Z1750,(R Z5607 u96 96),Z1750,Z1750⟩,⟨Z2425,Z7118,Z2425,Z2425⟩,⟨Z3515,Z7800,Z3515,Z3515⟩⟩,⟨⟨Z932,(R (R Z5113 u84 84) u93 93),Z932,Z932⟩,⟨Z1902,Z5689,Z1902,Z1902⟩,⟨Z2596,Z7274,Z2596,Z2596⟩,Z3713⟩⟩,⟨⟨⟨Z247,(R Z4168 u84 84),Z247,Z247⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5275 u86 86),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u121 Z2121 121),Z6906,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7507,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u90 Z476 90),Z4548,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1563,(R (R Z5515 u93 93) u96 96),Z1563,Z1563⟩,⟨(R u12 Z2257 12),Z7043,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3322,Z7674,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z733 71),(R Z4995 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1773,(R Z5625 u96 96),Z1773,Z1773⟩,⟨Z2446,Z7153,Z2446,Z2446⟩,Z3572⟩,⟨⟨(R u4 Z973 4),(R Z5130 u84 84),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5730,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u116 Z2647 116),Z7306,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3822,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5168 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5794,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7411,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4334,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1370,(R Z5429 u93 93),Z1370,Z1370⟩,⟨Z2189,Z6937,Z2189,Z2189⟩,⟨(R u57 Z3030 57),Z7551,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),Z4704,(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨(R Z1627 u30 30),(R Z5557 u93 93),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R Z2294 u76 76),Z7070,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3386,Z7736,Z3386,Z3386⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5058 u84 84) u86 86),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u4 Z1822 4),(R Z5652 u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7198,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1161 71),(R (R Z5224 u86 86) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,Z5848,Z2052,Z2052⟩,⟨(R Z2771 u125 125),Z7448,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4442 u96 96),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1390,Z5450,Z1390,Z1390⟩,⟨Z2224,Z6973,Z2224,Z2224⟩,⟨(R (R Z3095 u52 52) u58 58),Z7592,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z618,(R (R Z4925 u78 78) u86 86),Z618,Z618⟩,⟨Z1717,(R Z5593 u96 96),Z1717,Z1717⟩,⟨(R (R Z2345 u110 110) u125 125),Z7096,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3454,Z7760,Z3454,Z3454⟩⟩,⟨⟨Z859,(R Z5090 u84 84),Z859,Z859⟩,⟨(R u116 Z1858 116),Z5674,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2547 121),Z7250,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),(R Z4119 u78 78),(R u12 (R u4 Z159 4) 12),(R u12 (R u4 Z159 4) 12)⟩,⟨(R Z1207 u56 56),(R Z5250 u86 86),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u120 Z2075 120),Z6892,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2859 120),Z7485,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4474,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5492,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2243,Z7005,Z2243,Z2243⟩,⟨(R (R Z3260 u125 125) u128 128),Z7634,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4980 u78 78) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1755,(R Z5611 u96 96),Z1755,Z1755⟩,⟨Z2429,Z7124,Z2429,Z2429⟩,⟨Z3522,Z7809,Z3522,Z3522⟩⟩,⟨⟨(R Z942 u3 3),(R (R Z5117 u84 84) u96 96),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1911,Z5694,Z1911,Z1911⟩,⟨Z2625,Z7283,Z2625,Z2625⟩,Z3719⟩⟩,⟨⟨⟨Z270,(R Z4182 u84 84),Z270,Z270⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5281 u86 86),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u121 Z2128 121),Z6913,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2945 57),Z7514,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z496 12),Z4584,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1578,(R (R Z5520 u93 93) u96 96),Z1578,Z1578⟩,⟨(R u12 Z2261 12),Z7047,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3339,Z7691,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z742 71),(R Z5001 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1789 u3 3),(R Z5630 u96 96),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2451,Z7159,Z2451,Z2451⟩,Z3589⟩,⟨⟨(R u4 Z984 4),(R Z5134 u84 84),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1951,Z5748,Z1951,Z1951⟩,⟨Z2652,Z7322,Z2652,Z2652⟩,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36219 ok36219)
