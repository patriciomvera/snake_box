import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s31987 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126450682527755) (lf 90117) (lf 90117)) (node (lf 1351106279510458380) (lf 1117009263874179100) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495237412451287052) (lf 9150666050922397696102) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16174948529) (lf 936825694213242892) (lf 16174948529) (lf 16174948529))) (node (node (lf 109960357789828) (lf 1080973870792310856) (lf 109960357789828) (lf 109960357789828)) (node (lf 12550824083) (lf 1026915281496997932) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 1103489671985922086) (lf 1728707) (lf 1728707)) (node (lf 3326211) (lf 7305649325995941199894) (lf 3326211) (lf 3326211))) (node (node (lf 117110136283269) (lf 94560953008152) (lf 117110136283269) (lf 117110136283269)) (node (lf 855787295844221082) (lf 900819989488533558) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967038159) (lf 7010429355525432049672) (lf 14967038159) (lf 14967038159)) (node (lf 3424565) (lf 6789194543922755797030) (lf 3424565) (lf 3424565))) (node (node (lf 55528894275619) (lf 1035945568885194776) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670172896167501956) (lf 1026930674659786824) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16712081609) (lf 999873890375893000) (lf 16712081609) (lf 16712081609)) (node (lf 3457381) (lf 936856480538820676) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1204359) (lf 1080958476085461003) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 1117024657037197340) (lf 1433647) (lf 1433647)) (node (lf 1062963875027648652) (lf 1103490769484300296) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1859795) (lf 7231862348601457147924) (lf 1859795) (lf 1859795))) (node (node (lf 94567463469188) (lf 963886877550231636) (lf 94567463469188) (lf 94567463469188)) (node (lf 34638441930791) (lf 837768495193604148) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775721031) (lf 1103490772168654896) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260687) (lf 7305793441184017317910) (lf 3260687) (lf 3260687))) (node (node (lf 118209782145171) (lf 963864884028997656) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015844192430) (lf 963870384271835190) (lf 105015844192430) (lf 105015844192430)) (node (lf 15772442819) (lf 8191029983444245594120) (lf 15772442819) (lf 15772442819)) (node (lf 3309887) (lf 999890383050309670) (lf 3309887) (lf 3309887))) (node (node (lf 1368103) (lf 131949851967512) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 9150548943038434689100) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1071986469458690250) (lf 8781316788803793485836) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3482023))) (node (node (node (lf 2483134469) (lf 1053941275965161483) (lf 2483134469) (lf 2483134469)) (node (lf 16040452267) (lf 9150422824656682041388) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 1103472078591655956) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 7305703368091958116372) (lf 7986798679) (lf 7986798679))) (node (node (lf 113261375733894) (lf 1053967664244621323) (lf 113261375733894) (lf 113261375733894)) (node (lf 7010591510958326464662) (lf 8486457135990288580660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1103503967247908926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195163) (lf 6494019610548032061466) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 918834384642424856) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 900822188511789114) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 7305676339897124077576) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 7305766433879904206896) (lf 3195211) (lf 3195211))) (node (node (lf 1515687) (lf 1035926877187244060) (lf 1515687) (lf 1515687)) (node (lf 114912455614661) (lf 8634103163766457532500) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 7453178237092054122508) (lf 1957999) (lf 1957999)) (lf 3383707))) (node (node (node (lf 73735) (lf 1116992772206690358) (lf 73735) (lf 73735)) (node (lf 16174686381) (lf 7896161321232462676012) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 1103503964563554326) (lf 16174948559) (lf 16174948559)) (node (lf 2007229) (lf 882786896731209748) (lf 2007229) (lf 2007229))) (node (node (lf 12013723795) (lf 126452293746699) (lf 12013723795) (lf 12013723795)) (node (lf 1515703) (lf 8855491096656953032756) (lf 1515703) (lf 1515703)) (node (lf 14967005339) (lf 134705073340504) (lf 14967005339) (lf 14967005339)) (node (lf 3195179) (lf 7010555471708161441828) (lf 3195179) (lf 3195179))) (node (node (lf 6375596055) (lf 1026930672914726936) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853827) (lf 9150503904843137646664) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805726941383) (lf 855758701897170952) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473749) (lf 8191246182614638837816) (lf 3473749) (lf 3473749))) (node (node (lf 90068884532267569981440010) (lf 954873077803057180) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893214411) (lf 8855473100950141190230) (lf 13893214411) (lf 13893214411)) (node (lf 1080995317913796814) (lf 6789194529629104635916) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 116557561364504)))) (node (node (node (node (lf 155659) (lf 136348770959388) (lf 155659) (lf 155659)) (node (lf 95119232770189) (lf 1117010363385823260) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 1117021358905032810) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 6272568606372032331796) (lf 974899) (lf 974899))) (node (node (lf 352267) (lf 954875276826345483) (lf 352267) (lf 352267)) (node (lf 1387139475112869908) (lf 9150638997438796218412) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48933972369429) (lf 1103503965637296166) (lf 48933972369429) (lf 48933972369429)) (node (lf 3227913) (lf 8781397859094644441110) (lf 3227913) (lf 3227913))) (node (node (lf 954862087049461892) (lf 116553869918232) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685107381) (lf 9150503894947532996662) (lf 12685107381) (lf 12685107381)) (node (lf 6913040483) (lf 666607517547266056) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 7305739406784581795878) (lf 3359031) (lf 3359031))) (node (node (lf 11611185315) (lf 117656200593432) (lf 11611185315) (lf 11611185315)) (node (lf 98530627489893313900199942) (lf 1035937873914544200) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664420122824) (lf 6051198665889813790732) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3408231) (lf 936857580050448454) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1335435) (lf 94567060717612) (lf 1335435) (lf 1335435)) (node (lf 7449485359) (lf 7822230229749414133804) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 1103503963624030216) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 7305658332095684329492) (lf 2040053) (lf 2040053))) (node (node (lf 253969) (lf 1080980468130512980) (lf 253969) (lf 253969)) (node (lf 93696104730989123407855654) (lf 8412616116499787612212) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 1103512762401538096) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195157) (lf 8781532967083465801750) (lf 3195157) (lf 3195157))) (node (node (lf 117659959222406) (lf 1116987273641295896) (lf 117659959222406) (lf 117659959222406)) (node (lf 1564857) (lf 1026920779055136822) (lf 1564857) (lf 1564857)) (node (lf 195719848542276) (lf 6272631650169745866760) (lf 195719848542276) (lf 195719848542276)) (node (lf 3195205) (lf 7674638261661448142890) (lf 3195205) (lf 3195205))) (node (node (lf 10847144912192639614982) (lf 963864884028997660) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964805) (lf 1026932873683042380) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071985919098699946) (lf 6493929530858903093260) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3506547))) (node (node (node (lf 4630814725) (lf 1116991671687872523) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715651750) (lf 8412616112101741101100) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714439) (lf 1103483073708097556) (lf 16040714439) (lf 16040714439)) (node (lf 16712130775) (lf 7231952420594004721684) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288473609) (lf 1117018059967332363) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651826838) (lf 954862085505450036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882121) (lf 1103503967650562116) (lf 66526426882121) (lf 66526426882121)) (node (lf 3440925) (lf 882790195266093082) (lf 3440925) (lf 3440925))) (node (node (lf 12550627475) (lf 1080963973643681816) (lf 12550627475) (lf 12550627475)) (node (lf 14161600707) (lf 9150539925943575281722) (lf 14161600707) (lf 14161600707)) (node (lf 13208400238163494748198) (lf 7305703361494888349704) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391821) (lf 891809489148756016) (lf 3391821) (lf 3391821))) (node (node (lf 12416491657) (lf 98964502642716) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614601) (lf 8855473099850629562452) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856897071) (lf 7305649320498383061004) (lf 62129856897071) (lf 62129856897071)) (lf 9059926040))) (node (node (node (lf 1122439) (lf 954865384912748602) (lf 1122439) (lf 1122439)) (node (lf 3691421747) (lf 8855392013067104190508) (lf 3691421747) (lf 3691421747)) (node (lf 1080978823360118984) (lf 1103475378200330276) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8523735103) (lf 8191246162823429537812) (lf 8523735103) (lf 8523735103))) (node (node (lf 7748434236364146507923) (lf 1117021359777448042) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2039993) (lf 1080962875072053300) (lf 2039993) (lf 2039993)) (node (lf 14899888282) (lf 5534653800828964536328) (lf 14899888282) (lf 14899888282)) (node (lf 3375405) (lf 792723700276658212) (lf 3375405) (lf 3375405))) (node (node (lf 2886000675) (lf 109959619084312) (lf 2886000675) (lf 2886000675)) (node (lf 117111747322053) (lf 8855392028460266979400) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175128805) (lf 7674728314962298044424) (lf 16175128805) (lf 16175128805)) (node (lf 3178841) (lf 936849883469054008) (lf 3178841) (lf 3178841))) (node (node (lf 129205167022243) (lf 1117002666804314140) (lf 129205167022243) (lf 129205167022243)) (node (lf 15772262603) (lf 9150666042126304673878) (lf 15772262603) (lf 15772262603)) (node (lf 1080995317645164718) (lf 8191147079233580695564) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 131950455947288)))) (node (node (node (node (lf 548883) (lf 819749699509993516) (lf 548883) (lf 548883)) (node (lf 103915460010125) (lf 1080989262411497500) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 1103464381204840456) (lf 130306155323589) (lf 130306155323589)) (node (lf 1666396739890462770) (lf 675621313871790100) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1400971) (lf 1053954472319729740) (lf 1400971) (lf 1400971)) (node (lf 99517816152213) (lf 1116987274044571692) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531270608053633044) (lf 1103492970789290026) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178765) (lf 792716003695263766) (lf 3178765) (lf 3178765))) (node (node (lf 47830836387863) (lf 128649974218776) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058221) (lf 8486457137089800208438) (lf 12685058221) (lf 12685058221)) (node (lf 7181459523) (lf 6272568599774962565128) (lf 7181459523) (lf 7181459523)) (node (lf 3277113) (lf 8191183122324250886182) (lf 3277113) (lf 3277113))) (node (node (lf 12148121765) (lf 125352782102552) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 9150666034429723279432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098538) (lf 6789068428839538032652) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3441003) (lf 1071965570348023878) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597603) (lf 918833285130780683) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 9150395803058917769260) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 1103475376589717516) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 7010528441314304147476) (lf 2023543) (lf 2023543))) (node (node (lf 647199) (lf 1035945568885194763) (lf 647199) (lf 647199)) (node (lf 105015777091751) (lf 7822338320538517733428) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 1103492971728814136) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211543) (lf 936831191771381782) (lf 3211543) (lf 3211543))) (node (node (lf 31337759301641) (lf 963869282075574296) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515697) (lf 8855491097756464660534) (lf 1515697) (lf 1515697)) (node (lf 195719848296484) (lf 738665111585325064) (lf 195719848296484) (lf 195719848296484)) (node (lf 3211591) (lf 8781478934883053535274) (lf 3211591) (lf 3211591))) (node (node (lf 12282355879) (lf 1080958476085461020) (lf 12282355879) (lf 12282355879)) (node (lf 48933166964745) (lf 1053954471447314508) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726061) (lf 7453160222693544607756) (lf 15906726061) (lf 15906726061)) (lf 3408249))) (node (node (node (lf 13221568645) (lf 98965375664180) (lf 13221568645) (lf 13221568645)) (node (lf 11216124826914795126800) (lf 9150485875051465343020) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396576851988690042896) (lf 1103496267847827476) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577650871) (lf 828743701202665492) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 125353654730852) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136309) (lf 8486529193584326639668) (lf 66524279136309) (lf 66524279136309)) (node (lf 48933972287513) (lf 134703462678598) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195173) (lf 7305658340891777351716) (lf 3195173) (lf 3195173))) (node (node (lf 156132597514260) (lf 963872580610506776) (lf 156132597514260) (lf 156132597514260)) (node (lf 46734412161093) (lf 9150620990736868098106) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 7231952413996934955016) (lf 16577847527) (lf 16577847527)) (node (lf 3539277) (lf 855785090176237624) (lf 3539277) (lf 3539277))) (node (node (lf 1450121) (lf 1053942375476805660) (lf 1450121) (lf 1450121)) (node (lf 13490495625) (lf 1053958869493825620) (lf 13490495625) (lf 13490495625)) (node (lf 110621361578709332299202606) (lf 7305658327697637818380) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 98965106622488))) (node (node (node (lf 1122313) (lf 1116994970222805003) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 8486466138791496826924) (lf 12282405043) (lf 12282405043)) (node (lf 5839151123) (lf 1103492970386636836) (lf 5839151123) (lf 5839151123)) (node (lf 1040505) (lf 999880487445659668) (lf 1040505) (lf 1040505))) (node (node (lf 46731190542357) (lf 1117024658312331376) (lf 46731190542357) (lf 46731190542357)) (node (lf 1414164371814629402) (lf 9150422830154240180278) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 6789032397843495747592) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 7305766427282834440228) (lf 3522861) (lf 3522861))) (node (node (lf 15235063971) (lf 112158642372632) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 8634040106774604464200) (lf 117111747289221) (lf 117111747289221)) (node (lf 1974503) (lf 7674737322161552801800) (lf 1974503) (lf 1974503)) (node (lf 3162463) (lf 7305793463174249873470) (lf 3162463) (lf 3162463))) (node (node (lf 8633913990596238000266) (lf 1026932871938015260) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634004080183119200394) (lf 9150621013826612281444) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584210993) (lf 828739303156154380) (lf 7584210993) (lf 7584210993)) (lf 8455913483)))) (node (node (node (node (lf 1138821) (lf 963864887317676076) (lf 1138821) (lf 1138821)) (node (lf 8707655931444491223180) (lf 1117019159478976540) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963875027697860) (lf 1103478674856214536) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007219) (lf 6272631656766815633428) (lf 2007219) (lf 2007219))) (node (node (lf 80999653353768227677749252) (lf 1117004865827602443) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9002857885867424759956) (lf 9150404814656219037748) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134154714497172) (lf 1103512761998884906) (lf 134154714497172) (lf 134154714497172)) (node (lf 3326221) (lf 828744800714293270) (lf 3326221) (lf 3326221))) (node (node (lf 84023517438318590189256710) (lf 810742494416699416) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11732696719070564040734) (lf 8412679167994082541622) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15369789603) (lf 7305586267904576503816) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 882796792335859750) (lf 3473723) (lf 3473723))) (node (node (lf 15369412773) (lf 1080992560946429976) (lf 15369412773) (lf 15369412773)) (node (lf 127008023109831) (lf 8634031101774372962380) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307900137643) (lf 7453151215494289850380) (lf 130307900137643) (lf 130307900137643)) (lf 3260783))) (node (node (node (lf 1409359877) (lf 954862086377865268) (lf 1409359877) (lf 1409359877)) (node (lf 12819243183) (lf 8633895976193365557292) (lf 12819243183) (lf 12819243183)) (node (lf 14027448523) (lf 1103490769752735756) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 8781415872393642328084) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695883) (lf 117656804900950) (lf 1695883) (lf 1695883)) (node (lf 105015642841239) (lf 9150503893848021368884) (lf 105015642841239) (lf 105015642841239)) (node (lf 999917328870719638) (lf 1103512762938409016) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326231) (lf 6493992588950267789338) (lf 3326231) (lf 3326231))) (node (node (lf 48929945329673) (lf 1080962874132037656) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033730115) (lf 1080963974583681078) (lf 5033730115) (lf 5033730115)) (node (lf 15906676933) (lf 7674593206973476683784) (lf 15906676933) (lf 15906676933)) (node (lf 3342663) (lf 891806190613872682) (lf 3342663) (lf 3342663))) (node (node (lf 11879637157) (lf 900818886352863260) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852041) (lf 8486466160781729382484) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676941) (lf 6125012663782550487052) (lf 15906676941) (lf 15906676941)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 1026920779927552054) (lf 11074183301) (lf 11074183301)) (node (lf 11879702701) (lf 8486421102795223040044) (lf 11879702701) (lf 11879702701)) (node (lf 114912858317001) (lf 1103478675795738646) (lf 114912858317001) (lf 114912858317001)) (node (lf 8120901689) (lf 8191210134026410508308) (lf 8120901689) (lf 8120901689))) (node (node (lf 10403094675) (lf 1117019160485757030) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058262908980) (lf 1026919679543509044) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 103972048106303450790821912) (lf 134703731114058) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3260711) (lf 7674611236765148987428) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 102263037575192) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 1116994970625966138) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15503777959) (lf 8191183105831576469512) (lf 15503777959) (lf 15503777959)) (node (lf 3342673) (lf 882806687940509752) (lf 3342673) (lf 3342673))) (node (node (lf 58827831877675) (lf 954865381221548060) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175202411205714526218) (lf 8486529212276024311894) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 132507192090799) (lf 7231889365801174908940) (lf 132507192090799) (lf 132507192090799)) (lf 109960223064088))) (node (node (node (lf 9740205138888510980100) (lf 918844284475113544) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550856883) (lf 8486529189186280128556) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 1103512761596231716) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 6272631657866327261206) (lf 3187075) (lf 3187075))) (node (node (lf 83417800140907063963435012) (lf 131950724497520) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015911276699) (lf 8412616117599299239990) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913288357382309134366) (lf 7674476113383164837896) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3309873) (lf 891802892078989348) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 1053958868151468056) (lf 12013887651) (lf 12013887651)) (node (lf 7822338331541218279556) (lf 8486529204579442917448) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16712081637) (lf 7674755336560062316552) (lf 16712081637) (lf 16712081637)) (node (lf 3514795) (lf 7674737355146901635140) (lf 3514795) (lf 3514795))) (node (node (lf 26941055131661) (lf 1026937269984591900) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 1080989263351119972) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194321) (lf 882782498684698636) (lf 16175194321) (lf 16175194321)) (lf 102263909990428))))) (node (node (node (node (node (lf 155653) (lf 131948911755275) (lf 155653) (lf 155653)) (node (lf 1351104630041640972) (lf 116556688949276) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495239061920055308) (lf 1117019159881777254) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1085498367919390896) (lf 999876089399148556) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1138699) (lf 1117002667811340360) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 8855473077860397006892) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 1103490771497566246) (lf 1728659) (lf 1728659)) (node (lf 3350935) (lf 6789149499130388987926) (lf 3350935) (lf 3350935))) (node (node (lf 98966046916740) (lf 98959536390168) (lf 98966046916740) (lf 98966046916740)) (node (lf 855787295844155546) (lf 7822338321638029361206) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1827025) (lf 7231790284410349322248) (lf 1827025) (lf 1827025)) (node (lf 3473717) (lf 7305703377987562766374) (lf 3473717) (lf 3473717))) (node (node (lf 55528894341157) (lf 1053959967663112216) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 8634112164368642523208) (lf 1630279) (lf 1630279)) (node (lf 2040049) (lf 1071931485487562760) (lf 2040049) (lf 2040049)) (node (lf 3506533) (lf 999906875724726340) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335431) (lf 1116987274648551468) (lf 1335431) (lf 1335431)) (node (lf 3288719403) (lf 131949851967516) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 1103492968507588616) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 8191093040436098662420) (lf 1859763) (lf 1859763))) (node (node (lf 112159649513604) (lf 1035944469373550603) (lf 112159649513604) (lf 112159649513604)) (node (lf 34638441930775) (lf 7527172400960118521908) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775720983) (lf 1103496269726875696) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293455) (lf 7453367393773962166294) (lf 3293455) (lf 3293455))) (node (node (lf 100065692762246) (lf 1026915279751708696) (lf 100065692762246) (lf 100065692762246)) (node (lf 12819341489) (lf 8486529194683838267446) (lf 12819341489) (lf 12819341489)) (node (lf 15772442787) (lf 8781325793804024987656) (lf 15772442787) (lf 15772442787)) (node (lf 3350935) (lf 6789194546121779052586) (lf 3350935) (lf 3350935))) (node (node (lf 56628540203047) (lf 136347898544152) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 8486529206778466173004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071986469458690218) (lf 5682272791614206427148) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3359091))) (node (node (node (lf 4630618117) (lf 1080962874132037643) (lf 4630618117) (lf 4630618117)) (node (lf 12819226791) (lf 837764097147093036) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 1103473178103300116) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 8191147083631627206676) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 1080989262411497483) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 8634031088580233429044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 1103490773510832196) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244315) (lf 7010528444612839030810) (lf 3244315) (lf 3244315))) (node (node (lf 85231410240267290920763402) (lf 954863182198259736) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 7822338323837052616762) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365607) (lf 7674611221371986198536) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244363) (lf 7305793455477668479024) (lf 3244363) (lf 3244363))) (node (node (lf 1368201) (lf 1053941275965161500) (lf 1368201) (lf 1368201)) (node (lf 13490512069) (lf 8855464092651374805076) (lf 13490512069) (lf 13490512069)) (node (lf 62129856929895) (lf 6789140486433576091660) (lf 62129856929895) (lf 62129856929895)) (lf 109960223064075))) (node (node (node (lf 188423) (lf 1116992772475125814) (lf 188423) (lf 188423)) (node (lf 16174686381) (lf 8412670155297269645356) (lf 16174686381) (lf 16174686381)) (node (lf 14027432137) (lf 1103483074110750746) (lf 14027432137) (lf 14027432137)) (node (lf 1941693) (lf 8191237155624174780436) (lf 1941693) (lf 1941693))) (node (node (lf 14161207443) (lf 1080992560946429963) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 9150639001836842729524) (lf 16711622839) (lf 16711622839)) (node (lf 14966939803) (lf 134706147213400) (lf 14966939803) (lf 14966939803)) (node (lf 3244331) (lf 7231916400593078714404) (lf 3244331) (lf 3244331))) (node (node (lf 6375858207) (lf 1053952271081603096) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 918844283602698312) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941351) (lf 8191210127429340741640) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490133) (lf 8781541992974418231352) (lf 3490133) (lf 3490133))) (node (node (lf 102816082665643) (lf 1026930672914726940) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206509478091) (lf 9150621006130030886998) (lf 129206509478091) (lf 129206509478091)) (node (lf 1080995317913796782) (lf 7305703363693911605260) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 117656804573208)))) (node (node (node (node (lf 286731) (lf 9060728860) (lf 286731) (lf 286731)) (node (lf 130303739125901) (lf 117656200593436) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 1117024657439916144) (lf 130305886871749) (lf 130305886871749)) (node (lf 811091) (lf 6789077440436839301140) (lf 811091) (lf 811091))) (node (node (lf 614411) (lf 1026932871938015243) (lf 614411) (lf 614411)) (node (lf 11363446580124630417428) (lf 1053936879261270060) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 48933972254741) (lf 1103512761730449446) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260681) (lf 6494019608349008805910) (lf 3260681) (lf 3260681))) (node (node (lf 954862087049461892) (lf 117653515763736) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685107373) (lf 918834387998048310) (lf 12685107373) (lf 12685107373)) (node (lf 7181475939) (lf 8191020976244990836744) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 7453313359374526644262) (lf 3408183) (lf 3408183))) (node (node (lf 12148056227) (lf 1035953265466703896) (lf 12148056227) (lf 12148056227)) (node (lf 98531217785703672605851654) (lf 8855491107652069310536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 6124985642184786214924) (lf 1925227) (lf 1925227)) (node (lf 3457383) (lf 8191291226307494019142) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597579) (lf 94566456066059) (lf 1597579) (lf 1597579)) (node (lf 3154468903) (lf 8412526040109193527340) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 1103512759717183496) (lf 7449747535) (lf 7449747535)) (node (lf 2007269) (lf 747678907909849108) (lf 2007269) (lf 2007269))) (node (node (lf 385041) (lf 1117009263874179083) (lf 385041) (lf 385041)) (node (lf 93696104730989123407855638) (lf 8855337974269622157364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 1103486374658949176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227925) (lf 7674737329858134196246) (lf 3227925) (lf 3227925))) (node (node (lf 13745439023113) (lf 94566456066072) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564849) (lf 8855473083357955145782) (lf 1564849) (lf 1564849)) (node (lf 195719848542244) (lf 6493992579054663139336) (lf 195719848542244) (lf 195719848542244)) (node (lf 3227973) (lf 792726998811541546) (lf 3227973) (lf 3227973))) (node (node (lf 10847144912193109417990) (lf 1026915279751708700) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 40136939708425) (lf 9150621000632472748108) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177963) (lf 6789077436038792790028) (lf 16175177963) (lf 16175177963)) (lf 3539315))) (node (node (node (lf 9463472261) (lf 1116991672963498036) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 8486403088396713525292) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 1103486372243030036) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 7305739396888977145876) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957257) (lf 1117018061242564708) (lf 5435957257) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 8855401024664405458996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106505241) (lf 1103512763743715396) (lf 48934106505241) (lf 48934106505241)) (node (lf 3473693) (lf 891797394520850458) (lf 3473693) (lf 3473693))) (node (node (lf 102264984453258) (lf 1116992771199516696) (lf 102264984453258) (lf 102264984453258)) (node (lf 15235342531) (lf 9150548933142830039098) (lf 15235342531) (lf 15235342531)) (node (lf 16040911075) (lf 7674638242969750470664) (lf 16040911075) (lf 16040911075)) (node (lf 3440973) (lf 936845485422542896) (lf 3440973) (lf 3440973))) (node (node (lf 1515685) (lf 918834384642424860) (lf 1515685) (lf 1515685)) (node (lf 13490512009) (lf 9150621005030519259220) (lf 13490512009) (lf 13490512009)) (node (lf 69826438324327) (lf 738667310608580620) (lf 69826438324327) (lf 69826438324327)) (lf 9328361496))) (node (node (node (lf 1237127) (lf 963872584167505978) (lf 1237127) (lf 1237127)) (node (lf 3959857203) (lf 9150539918246993887276) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 1103483074781839396) (lf 1728595) (lf 1728595)) (node (lf 8523604031) (lf 7674755343157132083220) (lf 8523604031) (lf 8523604031))) (node (node (lf 1220629) (lf 128651317035019) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 1116991672091082804) (lf 1531963) (lf 1531963)) (node (lf 14899822746) (lf 6051162634893771505672) (lf 14899822746) (lf 14899822746)) (node (lf 3440941) (lf 8191147092427720228900) (lf 3440941) (lf 3440941))) (node (node (lf 11208532131) (lf 954875276826345496) (lf 11208532131) (lf 11208532131)) (node (lf 125908377215173) (lf 9150539933640156676168) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 882780299661443080) (lf 1892581) (lf 1892581)) (node (lf 3227993) (lf 8781587028970692018232) (lf 3227993) (lf 3227993))) (node (node (lf 6862972516324592599178) (lf 109959619084316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206509461699) (lf 1080981566769725526) (lf 129206509461699) (lf 129206509461699)) (node (lf 1076488969238724782) (lf 7231952416195958210572) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 136348502523928)))) (node (node (node (node (lf 548899) (lf 900814488306286603) (lf 548899) (lf 548899)) (node (lf 130303739076749) (lf 1117018059967332380) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 1103472077786349576) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 6051225691885624573972) (lf 2023669) (lf 2023669))) (node (node (lf 1663115) (lf 1080976068271767563) (lf 1663115) (lf 1663115)) (node (lf 103916265447573) (lf 7822239241346715402292) (lf 103916265447573) (lf 103916265447573)) (node (lf 1531272257522401300) (lf 1103496269324222506) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195149) (lf 7010591492808599076886) (lf 3195149) (lf 3195149))) (node (node (lf 47832447000599) (lf 131948911755288) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564735) (lf 8855392018564662329398) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 6789077433839769534472) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 8781478932684030279718) (lf 3359035) (lf 3359035))) (node (node (lf 11611185285) (lf 1080990361923141656) (lf 11611185285) (lf 11611185285)) (node (lf 127008023060679) (lf 1080973870188331080) (lf 127008023060679) (lf 127008023060679)) (node (lf 1630363545428901930) (lf 7010429357724455305228) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3457387) (lf 999910174259609674) (lf 3457387) (lf 3457387)))) (node (node (node (lf 7158066364012550996100) (lf 918833289358835764) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449600047) (lf 810742499382820908) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 1103478675124649996) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 7231889370199221420052) (lf 8523817079) (lf 8523817079))) (node (node (lf 647215) (lf 1080981567373705302) (lf 647215) (lf 647215)) (node (lf 105015777091735) (lf 8412634130898297126964) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976533143) (lf 1103496270263746616) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227927) (lf 8781587010278994346006) (lf 3227927) (lf 3227927))) (node (node (lf 48929945346057) (lf 1026919677798285336) (lf 48929945346057) (lf 48929945346057)) (node (lf 104466222612656) (lf 9150639002936354357302) (lf 104466222612656) (lf 104466222612656)) (node (lf 15369789637) (lf 6789149491433807593480) (lf 15369789637) (lf 15369789637)) (node (lf 3227975) (lf 8781505956480817807402) (lf 3227975) (lf 3227975))) (node (node (lf 15503581351) (lf 1116987273641295900) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852101) (lf 9150666036628746534988) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177957) (lf 7674521151578461880332) (lf 16175177957) (lf 16175177957)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 837769595577647158) (lf 10000375941) (lf 10000375941)) (node (lf 11216124826914795126800) (lf 900814491930394668) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901283135817486237712) (lf 134700107235348) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1117028512710705334) (lf 8191183112428646236180) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1812111379) (lf 1053968763756265483) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136281) (lf 8634103146174271488052) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426865689) (lf 1103503967784779846) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162407) (lf 6789167521225479897124) (lf 3162407) (lf 3162407))) (node (node (lf 156132597514252) (lf 1026922976333217816) (lf 156132597514252) (lf 156132597514252)) (node (lf 55530505183301) (lf 9150639005135377612858) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911047) (lf 7305739390291907379208) (lf 16040911047) (lf 16040911047)) (node (lf 3178833) (lf 7305793459875714990136) (lf 3178833) (lf 3178833))) (node (node (lf 1515657) (lf 1080963973643681820) (lf 1515657) (lf 1515657)) (node (lf 14027399305) (lf 9150666041026793046100) (lf 14027399305) (lf 14027399305)) (node (lf 110621361574202983892762670) (lf 6494019602851450667020) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 98965375057944))) (node (node (node (lf 40133852209157) (lf 1116994971498381370) (lf 40133852209157) (lf 40133852209157)) (node (lf 12550840499) (lf 8855401020266358947884) (lf 12550840499) (lf 12550840499)) (node (lf 14430150867) (lf 1103496268921569316) (lf 14430150867) (lf 14430150867)) (node (lf 1040497) (lf 1071938082557329428) (lf 1040497) (lf 1040497))) (node (node (lf 46732801155093) (lf 131949851967495) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414162721943142426) (lf 837769594705231926) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1576329145188270158) (lf 7231754255613330292744) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3178801) (lf 7305793448880598712356) (lf 3178801) (lf 3178801))) (node (node (lf 11476983971) (lf 963886874261880856) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 8855401035659521736776) (lf 125907840311429) (lf 125907840311429)) (node (lf 16711999689) (lf 891787498916200456) (lf 16711999689) (lf 16711999689)) (node (lf 3277151) (lf 882809986475393086) (lf 3277151) (lf 3277151))) (node (node (lf 8633913991695749628042) (lf 1117004865827602460) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1679437) (lf 9150639028225121796196) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 8781478918390379118604) (lf 62129856716849) (lf 62129856716849)) (lf 9329164312)))) (node (node (node (node (lf 1204357) (lf 963864887586111532) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486540) (lf 126452293746716) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 936861435992506508) (lf 1103483072902791176) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023651) (lf 6493992585651732906004) (lf 2023651) (lf 2023651))) (node (node (lf 81000833945388945089052676) (lf 1117004867103031372) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9002857884217955877012) (lf 819754096684089396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098995421161226388) (lf 1103483075587145776) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162383) (lf 8781478923887937257494) (lf 3162383) (lf 3162383))) (node (node (lf 84023517546404981246148614) (lf 819749693805658136) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819325111) (lf 8486466144289054965814) (lf 12819325111) (lf 12819325111)) (node (lf 15772475619) (lf 7453160220494521352200) (lf 15772475619) (lf 15772475619)) (node (lf 3506491) (lf 7674737338654227218470) (lf 3506491) (lf 3506491))) (node (node (lf 15369281669) (lf 1117021358502264856) (lf 15369281669) (lf 15369281669)) (node (lf 7896134315035445444742) (lf 9150539935839179931724) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407411962027) (lf 7674512144379207122956) (lf 131407411962027) (lf 131407411962027)) (lf 3285391))) (node (node (node (lf 2483101701) (lf 1026919677798285323) (lf 2483101701) (lf 2483101701)) (node (lf 16040468655) (lf 8855256905078282829868) (lf 16040468655) (lf 16040468655)) (node (lf 14027448519) (lf 1103496267310956556) (lf 14027448519) (lf 14027448519)) (node (lf 8523800679) (lf 6789194534027151147028) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433735) (lf 117656200593419) (lf 1433735) (lf 1433735)) (node (lf 105015642742935) (lf 918833288486420532) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553951382) (lf 1103489673596534846) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3408153) (lf 7305649328194964455450) (lf 3408153) (lf 3408153))) (node (node (lf 48932092846101) (lf 1116991671687872536) (lf 48932092846101) (lf 48932092846101)) (node (lf 5570601027) (lf 1116992771602710582) (lf 5570601027) (lf 5570601027)) (node (lf 15906676901) (lf 747672310840082440) (lf 15906676901) (lf 15906676901)) (node (lf 3457353) (lf 8781541985277836836906) (lf 3457353) (lf 3457353))) (node (node (lf 12416508069) (lf 918833285130780700) (lf 12416508069) (lf 12416508069)) (node (lf 12101460473106039095364) (lf 8855401042256591503444) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906676909) (lf 6272586616372495335436) (lf 15906676909) (lf 15906676909)) (lf 3219847))) (node (node (node (lf 13221666949) (lf 1053942377691824182) (lf 13221666949) (lf 13221666949)) (node (lf 1450159) (lf 8633995055385167888428) (lf 1450159) (lf 1450159)) (node (lf 14027448525) (lf 1103483073842315286) (lf 14027448525) (lf 14027448525)) (node (lf 1693419988264353848) (lf 7305793440084505690132) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 12013707411) (lf 1117019159478976523) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 8855473082258443518004) (lf 12416639157) (lf 12416639157)) (node (lf 12691900403601495359512) (lf 1103503968053215306) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3309863) (lf 765702102512386084) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 918844280247222296) (lf 4228112411) (lf 4228112411)) (node (lf 97926681115943859833552900) (lf 8486421118188385828936) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131407143526599) (lf 8781478916191355863048) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375445) (lf 8781532985775163473976) (lf 3375445) (lf 3375445))) (node (node (lf 58827831894059) (lf 963872580610506780) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291179273090748661770) (lf 8855464093750886432854) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192058031) (lf 7674611223571009454092) (lf 132507192058031) (lf 132507192058031)) (lf 116553869885447))) (node (node (node (lf 9740205143286557491204) (lf 954873077803057159) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12282388643) (lf 8634103141776224976940) (lf 12282388643) (lf 12282388643)) (node (lf 1761491) (lf 1103478676869480486) (lf 1761491) (lf 1761491)) (node (lf 3195139) (lf 6493992586751244533782) (lf 3195139) (lf 3195139))) (node (node (lf 83418980732527781374738436) (lf 136348502573176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015911211163) (lf 8633977046484216512566) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827031) (lf 630578720528236552) (lf 1827031) (lf 1827031)) (node (lf 3326257) (lf 936838888352776228) (lf 3326257) (lf 3326257))) (node (node (lf 15235113123) (lf 1080980466318344216) (lf 15235113123) (lf 15235113123)) (node (lf 8412634141899923931268) (lf 8634103157169387765832) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1974501) (lf 909801897425715208) (lf 1974501) (lf 1974501)) (node (lf 3375461) (lf 891820484265033796) (lf 3375461) (lf 3375461))) (node (node (lf 24741897609229) (lf 1035944469373550620) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 1117018060370149476) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194289) (lf 8191237151226128269324) (lf 16175194289) (lf 16175194289)) (lf 116557292929052))))) (node (node (node (node (node (lf 286725) (lf 136348502523932) (lf 286725) (lf 286725)) (node (lf 1351106279510409228) (lf 1035945568885194780) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912724082885) (lf 9150666053121420951658) (lf 114912724082885) (lf 114912724082885)) (node (lf 974947) (lf 5682272796012252938260) (lf 974947) (lf 974947))) (node (node (lf 106507) (lf 109960223506504) (lf 106507) (lf 106507)) (node (lf 31339638464533) (lf 9150620983040286703660) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 1103496269055787046) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 7305658333195195957270) (lf 3178761) (lf 3178761))) (node (node (lf 116558232961156) (lf 100059182235672) (lf 116558232961156) (lf 116558232961156)) (node (lf 846779546229620890) (lf 8412634131997808754742) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1818832) (lf 7305577260705321746440) (lf 1818832) (lf 1818832)) (node (lf 3506485) (lf 7010591501604692099110) (lf 3506485) (lf 3506485))) (node (node (lf 55528894275589) (lf 1080981565829988376) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630151028807) (lf 8855473093253559795784) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974473) (lf 5534689831825006821388) (lf 1974473) (lf 1974473)) (node (lf 3539301) (lf 1071964470836396100) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597575) (lf 1116987273641295883) (lf 1597575) (lf 1597575)) (node (lf 3288719399) (lf 136347898544156) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 1103496267042521096) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 6272640663966070390804) (lf 1728691) (lf 1728691))) (node (node (lf 918828891447050372) (lf 1053958868151468043) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772698647) (lf 7822320306140008218676) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 134701986283568) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 7674728322658879438870) (lf 3326223) (lf 3326223))) (node (node (lf 117657878806662) (lf 1053936877918584856) (lf 117657878806662) (lf 117657878806662)) (node (lf 1564861) (lf 8855464076158700388406) (lf 1564861) (lf 1564861)) (node (lf 8634112179769926238370) (lf 6272586614173472079880) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 7231916403891613597738) (lf 3547567) (lf 3547567))) (node (node (lf 10846928735012479320070) (lf 810742494416699420) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 8634103159368411021388) (lf 1646665) (lf 1646665)) (node (lf 1071986469458493610) (lf 6051207673089068548108) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3391859))) (node (node (node (lf 2483200005) (lf 1080962875944468532) (lf 2483200005) (lf 2483200005)) (node (lf 16040452263) (lf 7527172396562072010796) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 1103475377126588436) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 8781442893991406600212) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473613) (lf 1080989264223535204) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 8855392017465150701620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 1103496271069052996) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277083) (lf 7305703371390492999706) (lf 3277083) (lf 3277083))) (node (node (lf 10404098780955983101962) (lf 963870381587218456) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 15235326147) (lf 9150503897146556252218) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 765686709349597192) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 882802289893998640) (lf 3342667) (lf 3342667))) (node (node (lf 12416589989) (lf 1080962874132037660) (lf 12416589989) (lf 12416589989)) (node (lf 110514274869385) (lf 9150611997831264501844) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826572574827) (lf 7010501415318493364236) (lf 69826572574827) (lf 69826572574827)) (lf 117656804573195))) (node (node (node (lf 319495) (lf 100064618856502) (lf 319495) (lf 319495)) (node (lf 1974449) (lf 8486457131592242069548) (lf 1974449) (lf 1974449)) (node (lf 16174948557) (lf 1103503964831989786) (lf 16174948557) (lf 16174948557)) (node (lf 16376496316) (lf 7674737328758622568468) (lf 16376496316) (lf 16376496316))) (node (node (lf 12013756563) (lf 1080992562758418538) (lf 12013756563) (lf 12013756563)) (node (lf 1515701) (lf 1053941277307781172) (lf 1515701) (lf 1515701)) (node (lf 14161633435) (lf 1103512765488545886) (lf 14161633435) (lf 14161633435)) (node (lf 3260715) (lf 7305703376888051138596) (lf 3260715) (lf 3260715))) (node (node (lf 2617548835) (lf 1080973869248479256) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 8412670170690432434248) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 7305793433487435923464) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539285) (lf 7674755362948341383224) (lf 3539285) (lf 3539285))) (node (node (lf 129204361732267) (lf 1053952271081603100) (lf 129204361732267) (lf 129204361732267)) (node (lf 13758980291) (lf 1035945570495938646) (lf 13758980291) (lf 13758980291)) (node (lf 8855513644349823500462) (lf 7674638245168773726220) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 125353654517784)))) (node (node (node (node (lf 548875) (lf 9329164316) (lf 548875) (lf 548875)) (node (lf 97318390243469) (lf 1035953265466703900) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 1103458883646619656) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 7010438369321756573716) (lf 811059) (lf 811059))) (node (node (lf 1155211) (lf 1035940071326973963) (lf 1155211) (lf 1155211)) (node (lf 1387137825643986964) (lf 9150666019036560490540) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522516036) (lf 1103483075184492586) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293449) (lf 765694405930991638) (lf 3293449) (lf 3293449))) (node (node (lf 116560313360516) (lf 125351036682264) (lf 116560313360516) (lf 116560313360516)) (node (lf 1548469) (lf 7896161326730020814902) (lf 1548469) (lf 1548469)) (node (lf 6778806339) (lf 8781316786604770230280) (lf 6778806339) (lf 6778806339)) (node (lf 3178809) (lf 7674674288259443916838) (lf 3178809) (lf 3178809))) (node (node (lf 15369281699) (lf 1080989262411497496) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821732469624815622) (lf 9150639012831959007304) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076604459) (lf 6272559594774731063308) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359083) (lf 8781587036667273412678) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1335443) (lf 819754097556504628) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 8486313016404165951532) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 1103463281961631756) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 6494019607249497178132) (lf 2007253) (lf 2007253))) (node (node (lf 647185) (lf 1117009265149542484) (lf 647185) (lf 647185)) (node (lf 93696104703966975552176150) (lf 9150485879449511854132) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122609976631495) (lf 1103489673193881656) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326229) (lf 891795195497594902) (lf 3326229) (lf 3326229))) (node (node (lf 31337759301653) (lf 900818886352863256) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548473) (lf 9150620988537844842550) (lf 1548473) (lf 1548473)) (node (lf 1603336999258325028) (lf 7305649318299359805448) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342661) (lf 8191147095726255112234) (lf 3342661) (lf 3342661))) (node (node (lf 88859811120685952352403462) (lf 1035922479140667420) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 1035940072937799756) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726117) (lf 7231799293808627335180) (lf 15906726117) (lf 15906726117)) (lf 3252619))) (node (node (node (lf 10000343173) (lf 98965107228724) (lf 10000343173) (lf 10000343173)) (node (lf 1369121227842879504) (lf 8633977040986658373676) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1712209) (lf 1103489670777962516) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 7453313349478921994260) (lf 16577781975) (lf 16577781975))) (node (node (lf 5436219409) (lf 125353386295396) (lf 5436219409) (lf 5436219409)) (node (lf 1515577) (lf 9150548929844295155764) (lf 1515577) (lf 1515577)) (node (lf 66526426882073) (lf 1103492972668338246) (lf 66526426882073) (lf 66526426882073)) (node (lf 3490077) (lf 6789149506826970382372) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 100064014286872) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 9150611983537613340730) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007367) (lf 792708307113869320) (lf 15504007367) (lf 15504007367)) (node (lf 3457357) (lf 999895880608448560) (lf 3457357) (lf 3457357))) (node (node (lf 1351817) (lf 954863182198259740) (lf 1351817) (lf 1351817)) (node (lf 14027399365) (lf 1035944470984310868) (lf 14027399365) (lf 14027399365)) (node (lf 69826438291503) (lf 8191093036038052151308) (lf 69826438291503) (lf 69826438291503)) (lf 94567060045848))) (node (node (node (lf 1368199) (lf 1035930178205564986) (lf 1368199) (lf 1368199)) (node (lf 3557187619) (lf 954857687458938924) (lf 3557187619) (lf 3557187619)) (node (lf 5839167571) (lf 1103489671851704356) (lf 5839167571) (lf 5839167571)) (node (lf 69826438225983) (lf 936830092259754004) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 29139004465171) (lf 1117024658043895920) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638576050203) (lf 7822257256844736544822) (lf 34638576050203) (lf 34638576050203)) (node (lf 14094516378) (lf 6272523563778688778248) (lf 14094516378) (lf 14094516378)) (node (lf 3457325) (lf 7010591500505180471332) (lf 3457325) (lf 3457325))) (node (node (lf 11476967587) (lf 1053954470104891416) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853765) (lf 954873080621727816) (lf 117111478853765) (lf 117111478853765)) (node (lf 16712081639) (lf 8781532959386884407304) (lf 16712081639) (lf 16712081639)) (node (lf 3277145) (lf 999900278654959672) (lf 3277145) (lf 3277145))) (node (node (lf 8633859947400709554314) (lf 954875276826345500) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772278987) (lf 1117010363788755030) (lf 15772278987) (lf 15772278987)) (node (lf 1974385) (lf 7453313345080875483148) (lf 1974385) (lf 1974385)) (lf 136348770959384)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918828887084204043) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6936768500368374268044) (lf 125352782102556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 1103473177297993736) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 6493947549655459119124) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 1080976070084001868) (lf 1155085) (lf 1155085)) (node (lf 103915996881045) (lf 8412535051706494795828) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 134701583630378) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244301) (lf 7305739397988488773654) (lf 3244301) (lf 3244301))) (node (node (lf 47832447049751) (lf 136347495137304) (lf 47832447049751) (lf 47832447049751)) (node (lf 69823216705591) (lf 9150539923744552026166) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772459235) (lf 7010438362724686807048) (lf 15772459235) (lf 15772459235)) (node (lf 3391803) (lf 7305793449980110340134) (lf 3391803) (lf 3391803))) (node (node (lf 15369347237) (lf 1117019159478976536) (lf 15369347237) (lf 15369347237)) (node (lf 118211393151171) (lf 1117002667207360584) (lf 118211393151171) (lf 118211393151171)) (node (lf 1630361895557480490) (lf 7231790286609372577804) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506539))) (node (node (node (lf 1089541) (lf 954862086109429812) (lf 1089541) (lf 1089541)) (node (lf 11879702699) (lf 7822239236948668891180) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 1103483073171226636) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 7674611227969055965204) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370723245044590002182) (lf 1117010364392734806) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802102669463) (lf 8486421107193269551156) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 134702523154488) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277079) (lf 1071939182068957206) (lf 3277079) (lf 3277079))) (node (node (lf 48932092846103) (lf 1035926877187244056) (lf 48932092846103) (lf 48932092846103)) (node (lf 1597507) (lf 1053942376819408950) (lf 1597507) (lf 1597507)) (node (lf 15369789605) (lf 7231871349203642138632) (lf 15369789605) (lf 15369789605)) (node (lf 3260743) (lf 7305793452179133595690) (lf 3260743) (lf 3260743))) (node (node (lf 15503646887) (lf 94566456066076) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 1080976069211586636) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177933) (lf 675616915825278988) (lf 16175177933) (lf 16175177933)) (lf 3473785))) (node (node (node (lf 11074117765) (lf 918834388870463542) (lf 11074117765) (lf 11074117765)) (node (lf 1369155862660497424) (lf 7822338316140471222316) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 12396716465226540220432) (lf 1103503964429336596) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2039929) (lf 8781478922788425629716) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 1080990363466727526) (lf 1812127763) (lf 1812127763)) (node (lf 66524279119897) (lf 8855464075059188760628) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526426767385) (lf 1103512763877933126) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211559) (lf 7231889378995314442276) (lf 3211559) (lf 3211559))) (node (node (lf 1279038238836817932) (lf 1080966172666970136) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042054213) (lf 9150666026733141884986) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911015) (lf 7674674271766769500168) (lf 16040911015) (lf 16040911015)) (node (lf 3211601) (lf 7453367412465659838520) (lf 3211601) (lf 3211601))) (node (node (lf 828759099600830600) (lf 1116992771199516700) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 936859236700815496) (lf 1080980467258097748) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507192090855) (lf 6789167508031340363788) (lf 132507192090855) (lf 132507192090855)) (lf 100064886702104))) (node (node (node (lf 9739988966106397196292) (lf 102263910547514) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148170915) (lf 9150548925446248644652) (lf 12148170915) (lf 12148170915)) (node (lf 1745107) (lf 134701180977188) (lf 1745107) (lf 1745107)) (node (lf 991345) (lf 6272586621870053474326) (lf 991345) (lf 991345))) (node (node (lf 29139004465157) (lf 131950456062064) (lf 29139004465157) (lf 29139004465157)) (node (lf 105016045559963) (lf 7527172402059630149686) (lf 105016045559963) (lf 105016045559963)) (node (lf 1576312102153994270) (lf 7305541231908302716936) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3211569) (lf 882795692824231972) (lf 3211569) (lf 3211569))) (node (node (lf 12013854883) (lf 1026937269984591896) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 9150548940839411433544) (lf 125908377182341) (lf 125908377182341)) (node (lf 2040039) (lf 8191246156226359771144) (lf 2040039) (lf 2040039)) (node (lf 3318163) (lf 891817185730150462) (lf 3318163) (lf 3318163))) (node (node (lf 1417261) (lf 112158642372636) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 1053967665586847844) (lf 44535388921925) (lf 44535388921925)) (node (lf 7583965233) (lf 7231979437793722482700) (lf 7583965233) (lf 7583965233)) (lf 98965106622492)))) (node (node (node (node (lf 1335429) (lf 1035922479140667403) (lf 1335429) (lf 1335429)) (node (lf 8707709974640019669132) (lf 1117021358502264860) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027697804) (lf 1103486371437723656) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023635) (lf 6789140490831622602772) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017446539126980612) (lf 112159246762060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857885867424645268) (lf 7822257255745224917044) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134154714382484) (lf 1103486374122078256) (lf 134154714382484) (lf 134154714382484)) (node (lf 3211535) (lf 855766398478565398) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279848181766) (lf 900814488306286616) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819325103) (lf 8855401025763917086774) (lf 12819325103) (lf 12819325103)) (node (lf 15504007363) (lf 7674521149379438624776) (lf 15504007363) (lf 15504007363)) (node (lf 3244351) (lf 891803991590617126) (lf 3244351) (lf 3244351))) (node (node (lf 125905692565637) (lf 128651317035032) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486430125394151096454) (lf 954875279644983372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411765419) (lf 666609716570521612) (lf 131407411765419) (lf 131407411765419)) (lf 3309935))) (node (node (node (lf 4630585349) (lf 1026919680415924276) (lf 4630585349) (lf 4630585349)) (node (lf 11745452199) (lf 9150404810258172526636) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 134699570364428) (lf 14966989007) (lf 14966989007)) (node (lf 8523800663) (lf 7010555462912068419604) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695879) (lf 117657073336406) (lf 1695879) (lf 1695879)) (node (lf 135802505322663) (lf 7896161325630509187124) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108003719927611542) (lf 1103490773108179006) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3522841) (lf 6272640667264605274138) (lf 3522841) (lf 3522841))) (node (node (lf 48932092846089) (lf 98964502642712) (lf 48932092846089) (lf 48932092846089)) (node (lf 5033746499) (lf 8855337977568157040698) (lf 5033746499) (lf 5033746499)) (node (lf 15369543845) (lf 8191102041038283653128) (lf 15369543845) (lf 15369543845)) (node (lf 3490121) (lf 7674674293757002055728) (lf 3490121) (lf 3490121))) (node (node (lf 1368229) (lf 954862082686615580) (lf 1368229) (lf 1368229)) (node (lf 12101460469257547055112) (lf 9150548947436481200212) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906480301) (lf 6493947545257412608012) (lf 15906480301) (lf 15906480301)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 1080963975187660854) (lf 13221798021) (lf 13221798021)) (node (lf 16174686383) (lf 9150503889449974857772) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595533) (lf 1103490770423824406) (lf 132505178595533) (lf 132505178595533)) (node (lf 136905708437688) (lf 7453367392674450538516) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14161191059) (lf 1117019160754192486) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 9150620987438333214772) (lf 12416639157) (lf 12416639157)) (node (lf 12691900403601361141784) (lf 134704133767248) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3326247) (lf 8191120070829955956772) (lf 3326247) (lf 3326247))) (node (node (lf 6375596059) (lf 954873077803057176) (lf 6375596059) (lf 6375596059)) (node (lf 97926681115943860034904068) (lf 8633995070778330677320) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143526567) (lf 7231979435594699227144) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391829) (lf 7674737348549831868472) (lf 3391829) (lf 3391829))) (node (node (lf 90067113590792198824411146) (lf 1116994970222805020) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175328513094859710474) (lf 9150611998930776129622) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 131407411994831) (lf 765688908372852748) (lf 131407411994831) (lf 131407411994831)) (lf 116557292929048))) (node (node (node (lf 9740205143287027277830) (lf 1035937872303685643) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12282388627) (lf 8855464070661142249516) (lf 12282388627) (lf 12282388627)) (node (lf 14430134467) (lf 1103483074916057126) (lf 14430134467) (lf 14430134467)) (node (lf 3227907) (lf 6789140491931134230550) (lf 3227907) (lf 3227907))) (node (node (lf 83418980840614172431630340) (lf 136347898544139) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 102816351084699) (lf 8855337975369133785142) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 5534689829625983565832) (lf 1827023) (lf 1827023)) (node (lf 3375413) (lf 999889283538681892) (lf 3375413) (lf 3375413))) (node (node (lf 8338730055520019054755) (lf 1117009263874179096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670170696942895236) (lf 8855464086054305038408) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2040037) (lf 936823495189987336) (lf 2040037) (lf 2040037)) (node (lf 3391845) (lf 8191246189211708604484) (lf 3391845) (lf 3391845))) (node (node (lf 26941055082509) (lf 1053958868151468060) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495239061920104516) (lf 9150639029324633423974) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507191877809) (lf 7674737324360576057356) (lf 132507191877809) (lf 132507191877809)) (lf 116553869918219))))) (node (node (node (node (node (lf 548869) (lf 136347495137291) (lf 548869) (lf 548869)) (node (lf 97318390292621) (lf 1080981565829988380) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 1080992561886003306) (lf 130306155323595) (lf 130306155323595)) (node (lf 974931) (lf 6124994653782087483412) (lf 974931) (lf 974931))) (node (node (lf 221195) (lf 109959619084299) (lf 221195) (lf 221195)) (node (lf 1387139475112869924) (lf 1035922480751755308) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 48933972369477) (lf 134701315194918) (lf 48933972369477) (lf 48933972369477)) (node (lf 3211529) (lf 747680007421476886) (lf 3211529) (lf 3211529))) (node (node (lf 116560313360530) (lf 109955994845208) (lf 116560313360530) (lf 116560313360530)) (node (lf 1548475) (lf 8633995060882726027318) (lf 1548475) (lf 1548475)) (node (lf 1859683) (lf 7674512142180183867400) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 7231952430489609371686) (lf 3522869) (lf 3522869))) (node (node (lf 10773348923200854310916) (lf 1117010363385823256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687899719) (lf 9150620998433449492552) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040009) (lf 5682263784414951669772) (lf 2040009) (lf 2040009)) (node (lf 3359079) (lf 909835982286176326) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1204363) (lf 1116987274916986924) (lf 1204363) (lf 1204363)) (node (lf 4228259887) (lf 7527082324569524437036) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 134699301928968) (lf 5436465223) (lf 5436465223)) (node (lf 1108019663920054450) (lf 6789149498030877360148) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 112161729912970) (lf 1080980466318344203) (lf 112161729912970) (lf 112161729912970)) (node (lf 34638307581975) (lf 7896107282434980642868) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 1103503966308384816) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178773) (lf 882787996242837526) (lf 3178773) (lf 3178773))) (node (node (lf 963870385950048390) (lf 1080958476085461016) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819308721) (lf 9150611981338590085174) (lf 12819308721) (lf 12819308721)) (node (lf 1876069) (lf 693629115311538184) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 7305703380186586021930) (lf 3178821) (lf 3178821))) (node (node (lf 10847144907794593103878) (lf 954857684640038940) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 9150611993433217990732) (lf 44535120453701) (lf 44535120453701)) (node (lf 1062978719843958954) (lf 6272568601973985820684) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3424627))) (node (node (node (lf 4630683653) (lf 1116991672695062580) (lf 4630683653) (lf 4630683653)) (node (lf 16040583343) (lf 7822320301741961707564) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 1103478675661520916) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 7010591491709087449108) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957261) (lf 1117018060974129252) (lf 5435957261) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 9150539922645040398388) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603545) (lf 134703328460868) (lf 48934106603545) (lf 48934106603545)) (node (lf 3375389) (lf 828746999737548826) (lf 3375389) (lf 3375389))) (node (node (lf 10404224882845061103626) (lf 1026920777309929496) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 13624729795) (lf 7896161328929044070458) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219142) (lf 7231916385199915925512) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375437) (lf 7674737344151785357360) (lf 3375437) (lf 3375437))) (node (node (lf 1450149) (lf 1116991671687872540) (lf 1450149) (lf 1450149)) (node (lf 14027399367) (lf 1026937271729553492) (lf 14027399367) (lf 14027399367)) (node (lf 69826572574823) (lf 7231862344203410636812) (lf 69826572574823) (lf 69826572574823)) (lf 126452897726475))) (node (node (node (lf 581639) (lf 100064887291958) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 8634031084182186917932) (lf 1466419) (lf 1466419)) (node (lf 16174948553) (lf 1103473179177041956) (lf 16174948553) (lf 16174948553)) (node (lf 8523735135) (lf 891794095985967124) (lf 8523735135) (lf 8523735135))) (node (node (lf 14161240211) (lf 1117021358502264843) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 9150666023434607001652) (lf 16711622837) (lf 16711622837)) (node (lf 14899888330) (lf 5460866824533992112136) (lf 14899888330) (lf 14899888330)) (node (lf 3309867) (lf 7674638258362913259556) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 1117002666804314136) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 8634031099575349706824) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870067985174806694) (lf 7453367386077380771848) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359063) (lf 909828285704781880) (lf 3359063) (lf 3359063))) (node (node (lf 129205167038635) (lf 1080973869248479260) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206375243971) (lf 9150639020528540401750) (lf 129206375243971) (lf 129206375243971)) (node (lf 1080995317913600174) (lf 792710506137124876) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 126450682494987)))) (node (node (node (node (lf 286739) (lf 810742500255236140) (lf 286739) (lf 286739)) (node (lf 130304007577741) (lf 1053967664244621340) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 1103463281693196296) (lf 130305886871693) (lf 130305886871693)) (node (lf 679987) (lf 7305586274501646270484) (lf 679987) (lf 679987))) (node (node (lf 1269899) (lf 1053954470104891403) (lf 1269899) (lf 1269899)) (node (lf 1387139475112755220) (lf 1080958477025542188) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531272257522515988) (lf 1103490771766001706) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326217) (lf 7305703369191469744150) (lf 3326217) (lf 3326217))) (node (node (lf 30238650343447) (lf 126450682527768) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548461) (lf 8412670160794827784246) (lf 1548461) (lf 1548461)) (node (lf 7181492323) (lf 6124994647185017716744) (lf 7181492323) (lf 7181492323)) (node (lf 3227961) (lf 828753596807315494) (lf 3227961) (lf 3227961))) (node (node (lf 125906229436579) (lf 1117018059967332376) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848774) (lf 1053952272424058952) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098570) (lf 6493920523659648335884) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3391851) (lf 999907975236354118) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597587) (lf 837768496066019380) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 8633886968994110799916) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 1103473177566429196) (lf 6375989323) (lf 6375989323)) (node (lf 2007221) (lf 6789167512429386874900) (lf 2007221) (lf 2007221))) (node (node (lf 385055) (lf 116557561708628) (lf 385055) (lf 385055)) (node (lf 101717107957911) (lf 900818889976905780) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 1103490772705525816) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162391) (lf 7674755344256643710998) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346069) (lf 954862082686615576) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548465) (lf 1035927978309894198) (lf 1548465) (lf 1548465)) (node (lf 1603336999258325028) (lf 7674584199774221926408) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162439) (lf 828755795830571050) (lf 3162439) (lf 3162439))) (node (node (lf 12282290339) (lf 1053936877918584860) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453641) (lf 9150639015030982262860) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726093) (lf 7305586270103599759372) (lf 15906726093) (lf 15906726093)) (lf 3375481))) (node (node (node (lf 11074084997) (lf 98964502642699) (lf 11074084997) (lf 11074084997)) (node (lf 1369155862660497452) (lf 8855337969871575646252) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 62127843418185) (lf 1103490770289606676) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781943) (lf 7674674278363839266836) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 125352782102539) (lf 1204243) (lf 1204243)) (node (lf 31339772813337) (lf 963869284760207412) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426865737) (lf 1103496271203270726) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522845) (lf 7010510435711887654948) (lf 3522845) (lf 3522845))) (node (node (lf 1279038238836817932) (lf 954865381221548056) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1613893) (lf 1026922978078392378) (lf 1613893) (lf 1613893)) (node (lf 15504007335) (lf 7010591485112017682440) (lf 15504007335) (lf 15504007335)) (node (lf 3490125) (lf 1071953475720118320) (lf 3490125) (lf 3490125))) (node (node (lf 1515697) (lf 1026920777309929500) (lf 1515697) (lf 1515697)) (node (lf 114912455598217) (lf 9150639019429028773972) (lf 114912455598217) (lf 114912455598217)) (node (lf 110620845065368920025317422) (lf 6789149493632830849036) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 94567328481304))) (node (node (node (lf 1630343) (lf 1053944576715079738) (lf 1630343) (lf 1630343)) (node (lf 3959873587) (lf 8412679162496524402732) (lf 3959873587) (lf 3959873587)) (node (lf 5839151171) (lf 1103490771363348516) (lf 5839151171) (lf 5839151171)) (node (lf 14093884494345342271550) (lf 8781587009179482718228) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 29139004497941) (lf 1117024657037197323) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414164371814629418) (lf 8855274924974350483510) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122059885199514) (lf 6493884492663606050824) (lf 122059885199514) (lf 122059885199514)) (node (lf 3506477) (lf 828752497295687716) (lf 3506477) (lf 3506477))) (node (node (lf 12013838499) (lf 1117004865827602456) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 8412679177889687191624) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175128777) (lf 7453376393276635529224) (lf 16175128777) (lf 16175128777)) (node (lf 3342681) (lf 1071957873766629432) (lf 3342681) (lf 3342681))) (node (node (lf 8633913991695816810634) (lf 963882476215304220) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15772246211) (lf 8855473108646722584676) (lf 15772246211) (lf 15772246211)) (node (lf 7584211025) (lf 7674674273965792755724) (lf 7584211025) (lf 7584211025)) (lf 9060728856)))) (node (node (node (node (lf 1106053) (lf 954857688331354156) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488486564) (lf 1080990361923141660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 1103475376321282056) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007251) (lf 6789095454835348815892) (lf 2007251) (lf 2007251))) (node (node (lf 42334217805837) (lf 1117004866834595916) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759972) (lf 8855256909476329340980) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134154714497220) (lf 1103503965905731626) (lf 134154714497220) (lf 134154714497220)) (node (lf 3293453) (lf 7674674279463350894614) (lf 3293453) (lf 3293453))) (node (node (lf 84022336846697872777953286) (lf 8455946264) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732412989545260630046) (lf 954863185017077814) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789635) (lf 7231799291609604079624) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 7674728331454972461094) (lf 3440955) (lf 3440955))) (node (node (lf 12148056197) (lf 126452293746712) (lf 12148056197) (lf 12148056197)) (node (lf 127008023044291) (lf 8412670172889455689804) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307900334283) (lf 7305577262904345001996) (lf 130307900334283) (lf 130307900334283)) (lf 3539307))) (node (node (node (lf 872488965) (lf 954862082686615563) (lf 872488965) (lf 872488965)) (node (lf 11879702695) (lf 8486322023603420708908) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 1103489670241091596) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 8191120062033862934548) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433739) (lf 1117010364661170262) (lf 1433739) (lf 1433739)) (node (lf 105015642841255) (lf 8633995059783214399540) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568553951430) (lf 1103503966845255736) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293463) (lf 6272631660065350516762) (lf 3293463) (lf 3293463))) (node (node (lf 31337759285257) (lf 1053941275965161496) (lf 31337759285257) (lf 31337759285257)) (node (lf 4765294659) (lf 9150666024534118629430) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 7305658325498614562824) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293511) (lf 882798991359115306) (lf 3293511) (lf 3293511))) (node (node (lf 8486322024707295297670) (lf 819754091852234780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 1117004866230616140) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177901) (lf 6051225687487578062860) (lf 16175177901) (lf 16175177901)) (lf 3539321))) (node (node (node (lf 13221601413) (lf 963870384875814966) (lf 13221601413) (lf 13221601413)) (node (lf 1369155862660481040) (lf 8412634126500250615852) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 12396716465226540187664) (lf 1103512760522489876) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121147449) (lf 7674701299961603538964) (lf 8121147449) (lf 8121147449))) (node (node (lf 10134659219) (lf 1080990361923141643) (lf 10134659219) (lf 10134659219)) (node (lf 1405154423445291032) (lf 9150611980239078457396) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 12691760790363645214744) (lf 1103496271471706186) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3227943) (lf 7305676355290286866468) (lf 3227943) (lf 3227943))) (node (node (lf 156132597465100) (lf 1116994970222805016) (lf 156132597465100) (lf 156132597465100)) (node (lf 55531042086981) (lf 1080966173606936634) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781959) (lf 828737104132898824) (lf 16577781959) (lf 16577781959)) (node (lf 3244369) (lf 7674728341350577111096) (lf 3244369) (lf 3244369))) (node (node (lf 1400875) (lf 100064014286876) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1117009264277127252) (lf 1663051) (lf 1663051)) (node (lf 132507192090831) (lf 7010528436916257636364) (lf 132507192090831) (lf 132507192090831)) (lf 102263909990424))) (node (node (node (lf 79791760533807327459983364) (lf 918844280247222283) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12148170899) (lf 963864886713696300) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 1103503965503078436) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 6125057705276382412822) (lf 3162371) (lf 3162371))) (node (node (lf 46732801187861) (lf 131949851967499) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399583387) (lf 7822320307239519846454) (lf 103916399583387) (lf 103916399583387)) (node (lf 12913288357382309134366) (lf 7453115184498247565320) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3244337) (lf 7674737337554715590692) (lf 3244337) (lf 3244337))) (node (node (lf 15235080355) (lf 1035944469373550616) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167502018) (lf 963880279876485192) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892553) (lf 8781541966586139164680) (lf 1892553) (lf 1892553)) (node (lf 3342687) (lf 936853182003937342) (lf 3342687) (lf 3342687))) (node (node (lf 26941055131685) (lf 963886874261880860) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 9150666049822886068324) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194349) (lf 7305766414088694906892) (lf 16175194349) (lf 16175194349)) (lf 98965375057948)))) (node (node (node (node (lf 1597573) (lf 1053936877918584843) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488437388) (lf 128651317035036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062962225558880396) (lf 1103489669972656136) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023603) (lf 7010501419716539875348) (lf 2023603) (lf 2023603))) (node (node (lf 112711552835717) (lf 112158642372619) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 9150422829054728552500) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1103489672657010736) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 8781505945485701529622) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279781031942) (lf 954857684640038936) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819292335) (lf 9150548930943806783542) (lf 12819292335) (lf 12819292335)) (node (lf 15504007331) (lf 675614716802023432) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 936839987864404006) (lf 3277119) (lf 3277119))) (node (node (lf 8412526040113556504708) (lf 1117024657037197336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 8412679180088710447180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 129207851638955) (lf 8191020978444014092300) (lf 129207851638955) (lf 129207851638955)) (lf 3342703))) (node (node (node (lf 1409392645) (lf 1035926877187244043) (lf 1409392645) (lf 1409392645)) (node (lf 12819226795) (lf 819749698637578284) (lf 12819226795) (lf 12819226795)) (node (lf 16040730831) (lf 1103464382010146836) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 7231916391796985692180) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695919) (lf 1035953265466703883) (lf 1695919) (lf 1695919)) (node (lf 135801968320663) (lf 8412670159695316156468) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553853078) (lf 134702925807678) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3162395) (lf 6789149501329412243482) (lf 3162395) (lf 3162395))) (node (node (lf 10330573028832560988180) (lf 900819985864507416) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 13356277955) (lf 9150485882748046737466) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 6494019600652427411464) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162443) (lf 828759094365454384) (lf 3162443) (lf 3162443))) (node (node (lf 1450151) (lf 1026919677798285340) (lf 1450151) (lf 1450151)) (node (lf 12101460473106039095304) (lf 963886876946251860) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 8855504637150434525356) (lf 7010456379322219577356) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3359103))) (node (node (node (lf 1105927) (lf 1080963975456096310) (lf 1105927) (lf 1105927)) (node (lf 1450157) (lf 918828890439909420) (lf 1450157) (lf 1450157)) (node (lf 14027448521) (lf 134700241453078) (lf 14027448521) (lf 14027448521)) (node (lf 2007277) (lf 7674728321559367811092) (lf 2007277) (lf 2007277))) (node (node (lf 10403111059) (lf 126452897923174) (lf 10403111059) (lf 10403111059)) (node (lf 136901614297269) (lf 1035926878798266420) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967005387) (lf 1103512764549021776) (lf 14967005387) (lf 14967005387)) (node (lf 3162411) (lf 6789194542823244169252) (lf 3162411) (lf 3162411))) (node (node (lf 4228112407) (lf 963880277192015896) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342723) (lf 8855355999663247949896) (lf 112713432342723) (lf 112713432342723)) (node (lf 127008828350631) (lf 7305766411889671651336) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424597) (lf 891813887195267128) (lf 3424597) (lf 3424597))) (node (node (lf 90068884478223274941366282) (lf 918844280247222300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175328513094792527882) (lf 1026938371241181270) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407411994799) (lf 8191120057635816423436) (lf 131407411994799) (lf 131407411994799)) (lf 116553869885451))) (node (node (node (lf 13490004101) (lf 1053952271081603083) (lf 13490004101) (lf 13490004101)) (node (lf 12550824099) (lf 9150611975841031946284) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 1103486373450989606) (lf 14430134419) (lf 14430134419)) (node (lf 3318163) (lf 7010501420816051503126) (lf 3318163) (lf 3318163))) (node (node (lf 117110136283283) (lf 136348771008632) (lf 117110136283283) (lf 117110136283283)) (node (lf 855787295844221098) (lf 9150485880549023481910) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14967038159) (lf 6789068426640514777096) (lf 14967038159) (lf 14967038159)) (node (lf 3391797) (lf 6789167522324991524902) (lf 3391797) (lf 3391797))) (node (node (lf 1351717) (lf 116556688949272) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 9150611991234194735176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876169) (lf 8781587002582412951560) (lf 1876169) (lf 1876169)) (node (lf 3424613) (lf 8781541999571487998020) (lf 3424613) (lf 3424613))) (node (node (lf 1351106279510458404) (lf 1080980466318344220) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495239061920104460) (lf 1053968765098475622) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175177937) (lf 891789697939456012) (lf 16175177937) (lf 16175177937)) (lf 116557561364508))))))
set_option maxRecDepth 524288 in
private def p31987 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc5a804c0652011409e06a8063204d3f760488fdc9fbf02447ef4fcd80b23f32052c08d01490a6e317829a87e3024c1f841b780da06da0f9c09103e507ae04881ea83db02440f641ef812207ba7cec0911f3907c604881f0893318b424c439d80de0e72094c06b0251028e04680a28143023405040a7811a029a093c06b024d049603581248a7f18ac29f449d8c5a127224bc62d092d126e316849a853318bc14c429d8c5e0a7214bc62f052d1976314865c8297023c0a5439f80de0e7a1d0c06f07410e6e037839a9f6f18bc7db4fb1868e3ec27cac06d1f2943161239054a03b01ac80e50c38a4200ca860c5af0cc942fe38186ed8f421bb2825c0c9209542f620a8664a17719942dc82e5033d42e61878216a16f0844332412380d6048a37ac3110b7a085a370c6f50dc142d62de8418874701bc1d1507b88f613b2390c7750e411b6e06481310db51b5e117806502b61b5c83d47458e461d1235fc7b90d7d42ce04790aca16300c41bf4f9f81223e7a7d0c0511f41401612085ea816b02d42f99004834f01940d3408180d20202350c6a1016942be21d80c0a15b10f4060471da03e027236bc6d70e3942ae2f98452a1531cbc342468380c2022c341908aa14f096c0604fc780c23f1a852c5470f4a1e22851c33d210540be81780b4a01308ac80450a18e621d063dd8740a137024411a80c08d37018405a869b0f721a1403c8005201913e633684f8a0631fcc33887ec8e6702d481881188d3f02d434d869f0f721eb4342873321360e2284fc06d046e030284ec3b508a1426e0038078a13307d41265097854e1b6a84ac2a7209d424e01b809ca12317cc12a508f8d121b8a7e3c2551f8e4022845c42500c20cf4845508d80c2422e1d7838aa1131d4c2295087804a0302352c6a50169421605a869b0f721a1403c50838b1a0f7a840c6890ead41fe0fb824ca0fb1a6c05a5005a00a0952806d00d034d1e963de87a50c21406e030901aa0f70bb418b503b8d121bda03ec06100f9406e01d80748db7018481d87750db606940078005203540ee030868d0d6e40ea817d02f0355411e33683188e3f1e6c38f46e78eea1b9a395c7ad0e551ce63918738a03f411c05a469d8d3a02d20a1c2ed016a407c0a150798ce22fe283bc0610186026403b90758d121a520eec08903b91c563de8714a0e719c4572507192f224dc56180f1138525e64bc80ef01e627f24bcc97901ee2442837c3c708d11a8e35180b48ebb1ef43ae506d84d60a22835c26b05e141a62b885eaa0cf0b84161506585c20cca36bc7ad0dae4022831c4650c05418633a8c06a0bf06f4163505d84d60a1a82dc2c303720cca82cc2e10589415e137831505e11aa635487bb0d0d415621f80c0a0a701ac1598122a04709ac81146df8f721b7a828c7ad0dad1a263d68688a0970194825504f80c602d4818811ea0470a1c0bb82f08e271f04389467983be1b7c33c9022a09b01347e0504b807201d2349c7bb0d25404e30890130ef541263dd86e0a05f40bc36b503f80ca40fa823c69b0f721a42816c0c503fa0942369c08d00960282341c739016a1a0c352467f8da61b6c33c867f0d0a1cdc81650458d3e02d2816d02d00f1410e3d68732a0831b6c3ba8736a07f05a40d3408187a6020281ec33d094e0e4281dc0750006045a129c253016940e604c824d206f1a4c37ac7bb0de940d6049903388720302359c7ad0d6540c6359902f8f5a1a7a129c6a304a61be633f86f8a05b001c1c54a2d8b9628b2800c08d20011abe3dc86aea00701d405a90030d091b163cd86c4a0570f041bd50299f8e093280bd0170da5409e0ac8116a04b090c16350238de60932810c7b90da51b063dd86c08e5f1ee4397501f8d821eec34e5011816a4044351501d81ae048a35ac6b50f361b6280dc11700ea406635790178f721a1280ac7bb0d51404e3e087a2a01702448055011834a403e33f86da8f1f1ef43c7500d8db602d433f86a2a01708fc0f7500982d20692803c24d016a401637990038f721a6a800c05301413ffe3398a909ffb2a443398a8c9ff724ac33989269feb18b41b4849682ef3fd4389417582ea05dc31346ff8f7a1bfa7fcc62f1ff112a6320838709513fe613882989fef192c31482e30cb91c263e087089feb1f0437e4ff38b8e0e1c7c64ff182260aaa7f6c6291fd91e9e3d386109fdf1b243afc7b30ebd3fb6174865c9fd71d6c3b3c7c10ecd3fa61448fe78d921c063d987009fcb09740604fe38bee19927f0c02d005e14927efc23f03d53f7611e81ec9fb716bc1f484189fb3130c7ebc46d09193f5600d802f06f13f4e18083051fa302440b6823f03d93f3e25984ad01d13f3614880db02053f2e31782e5061a0a5a7e4c0d702053f1e36987b90de53f1618786649f8701bc1ce864d07353f0603480809f7f1cd47dec79b0d693eee1ce8fb98a9a155c3134fb7861209cc14b4fb5817202f40194fb382de05c431344b98c9a12e4037844107393ec6037844107353ebe22580c09f5b109422a47718f721dc27d5c0d702093ea6228872f0f721d4a7d3c23b0bd112fe25f861d09713e9625d84b90c9a3e8e21d806f07820cfc1ce4fa180d20f3c0404f9f848207ba7cec17303d51df63de877c9f37185c2de86649f33117c06047bf8f821efa7cbc47708f200ca7cac173047a06da1ddc3870775) (ReplayFast.packedGroup 6 0x20c1b78363117e223441f80ff100200cc13a814f010a0224101817f1f95053e04380850dde1b340a7488d810a02240c182030dd61c043bc828d0c1a14ba0aac8d3111a0d3c045808508021d4436780eb010e02140aa88008af345ac46d88e10af246ca1c0d18908010dde1bb801f070145de383828691a745ac46d887d235a228c31488d30cca46d444691b9116211b42619167091e200407b9176a2cf459c3b051b98c9211ec27d9141096e0f941f0839ca36b021c045808506a210043a886cf02a62002469c87d235a228c0458085236a22341a884010e961d1c3af878d1fb2234c45884fb228214148dbc43908d146d647085b5236719cc46b51b18e9a0ffa8b3c8e10ce6459c46b51af8e9a10028d6c475093146ae1f49140a35309cc18251a78eba1df4294860b0919130632884c0a34b194416251a388e6126a8d0c30d03320a728cfc7930b2946762398498a3370c343325199861a0a628cbc78d0dd146561b7853ea32705dc8365191889a14128c7c5c50b25463628a85a0a3170fa427351898f1a1d1a8c3c7290ea9145e28c85170065461623a84e6a3070c2c33251818d9a45fe07b8154a2fb1bc410146c78e261b1a8bdc6150b4545e60f385a2a2ef0c3441f517584c6180a8b9c26b05e545c60b681eca2df022c0449168a2db097c1995167a2ce18a446d916b8ce223828b3c79311a6459c8b2881c91a7022c04485b30b5622fc46991698a1616528b3c089010a1bb4101866511c219c446d8579061a22fc0c1883ea2cb16dc7e25163847e0bec190516180ca1cdc821900f208a002c0d3515f811a03028aec05701451cc634987309bcb032c06180c91bc9456e1c59159a15201e28abc063094e1e9c7df811ea2ab146c2d05153818a0fe4021871c9e873d147a483b71e853d161d583b11e89454602580a2a29f037c09145018a02453623d84e6a297037c0a55149a28204928a3c5bd083d451607282730295450e0af82a7022d450623d84fb09cd44fe06c814aa1fb0cfc25990fca20716b488150c38296039c2735011810e0194117815b20213e9e01d80788bfb17f47d345618a46430a2adc55b0ac2189a1a5c34b0692189a89ec7390711050e044822d028544ee80b81a6a2731dcc27b5137865e199289ac43b073944ce0b2901b202e0692898c271052d44be22383a2a25b0f0c1ce512ba0ea026a894c68f224f1d6422b51258b5e169a891c06b0181448612f86d2a23f0a8436b511d818600dc03a511b847242b288cc105021a036c14b51178bd2179c88ac51b0b4d444e2398ff4a2230cdc1c4510f8bae0302886c3d106f1431603590c4a2170494017839aa2130d0c1be51078896439a882c2471f5d440e28a85a6a04f0a9481386b5035544062d585a6a1ff01f48408450a1fb111c1cd50fb8a82439a10cc219201143e613582eea1ef0fec04d50d988da436287ac43b0735403680690f38bfe1992878c03106f543be1dc807ca1db18a433250eb894e047a844c73f211143a624580faa1cf091c2f450e5878e0e72871c29f05d60c82870c49f0a820e8a86fcfb3033d437603c90172011436e3448078a1b31a0437e50d7866e0e2a86ac0bf0641086636c871105ad085610c86630429434e06e8ff4a1a30cfc1e1837c8423015410880a0a19f00b40708299033d433612380c0a1971abc81350c98d1201f285ec68900e942de19f837ca15f16c410d4679811207dc33c50a38d1a427637c824ca13310cc2508388a11f423c03c5093818a07e4044867982ce19e21a1c3450686189a109c213216d42360ae873ea10701d480c9026a0fb088c1265077a132028281ec7090df91f0611280c5008207f43e042c98592049281cc0c520421bcc11281fd049940be062822502ca07f481481a4863319cc18c500da17a11a2164c65105850b06160861f05913f1e0d58fbba0820e2a33cc2230cf11f0604290388e3b021438e47bd80ca40323ddc065205d1ee60378fba8d0710b434147b3844a3f1a33fc0670cfd12e625c84ba8f5b032c84e47ab8116420a3d4c08b214513e621b84f88f4f10bc81e47a1810a41da3cfc06f215d1e76213908c8f370214849407980c201e203ac06100e901ee030807a80ef018403b41a580ca069204ec0850139077e04481de828b021c0a24147810e051a1c6c06707190e2e033838a8133021404c43db81160f6a1c4c06707110e460338390871f019c1c741a980ca06a20d6c065035906ae03281aa823f018c08f411980c6046208dc06302350476031811c822f018c08b43d981160f621eec08b07b9026e042809a83c302240f043df81160f7a3bfc7b30f4d1de63d9877e8e931ef43a4467d8f5a19f23b5c7ad0ed51c3e3d6870e8d571eb4355473f8f7241f233bc7b90ced1c963dc873e8e0f1c9438346f18e4a1bc2367c7250d9d1af639286bc8ec71de43b1474f8ef21d3a39ec7790e791b363bc86cc8f271e843c9478b8f421e2a3a6c7a10e991cee3d0873a8f031e843c046818f821a023c6c7c10f191e1e3e087868e471c8c3cf47778e461dda3b7c7230edd1d6639187588e5b1c8c39647758eea1e723b9c79b0ee51db63cd876c8e231e6c388467b8f7619ea394c7bb0e511b463dd86d08c231eac30847a38f521842340c7a30c21005634080148cfb19f400a467b8cf6005233bc6770029431e176815b045a)) (q (ReplayFast.packedGroup 6 0x56406a811e9baf08ac0d64dd382be047a6e2c37500b214fa6dfc505237a3e626dec7930b1d228e3c686fc906b0c1c45147fb8e0e1f763db865a8fa31f443ee890d01e627e23eec0ef01ee25d23e8c933137e03c455f47c98f921f7407b87d08feb20d43fa80f30ff520d607880ef106936ee03581251b73009c060491b9236025c4824db78a16143c5d1486d812e21b26d9c3070cc936b62398da38ca2189a145c35509261d843b287810e0e14bc306828a91cb0d5445ec50b0a51181e303860923f122de1a98528916311d428184e9227e46b2457c355234d22b6284852907fa22a63a787829137194425b48918f8e163a43ac27701fe0a6a437c78d0b1d21b60ab8fef092121ae04980912229219e6998f0707563c22429ceff1e16163478948458a16206e2958817a2ee1e123fcc08d0122097c0c882148fc344ec03c47d78fc21f5c3fc88728faf1f843eb480f85463b3a3ebc1bb23d221ac422885323da02e405b865d0c8e203c43685eb064221d443785cb102e044c3eb48179d3e3a6c1508e888fc3205c3f0480f817202dc04980910c36191c155480d81e23faa3f0c81b101a06ec05c80b70122209c4048867107223c43f08811064223fc2f3880f11d1219e04980911136025c43381d911d2440c465889b016e023401580190fc222b41bf832111fe0d5c18a8df490cf47b405b808d0122219a434c30d052d219e6ea8da705460c846eb485f90be36cc1fa8dac90bf0fdc1fc8ea4908b02dc0148575036d206e4068863102f06ec049808f09da187432e480d90ce1f8440688170ce2024c047914109d613b445e84f108d612ac3f948178ce222ba408c0930122440c046802b003216bc42f480f862a22c2246c76309191f560ec8f2e8f471d8c3d147cf8b661992155c5a70b5216ac2f441bba3da0b3417488b703761f54422881105ca1f8440787cf04de009c00c8091011e205c08480f305121bf438482ab103520e62da883890bf107c20e846306f9206e83d881a908b097c42a830f059a0234048821b042a16f42d885bb02fe19d442f88c511ca225431c826f0a160b94422905d0e061bf43c086810a5e11ac1a78357092e22a242dc52b10b31e043814855861e0234048826323e520be13480ef051120b61348288837706ec3eac7d510a51fe633888748fab0b3417287d7105e09a43fc80ef05121c143b187d50fc221a23eac0931fd6450443547d38fc204220ddc2e503ea0ba445b91ed012602340138019012200a4047810306620ca4196880d0fa607643ea882d1b7236f43e58db70c5a06ec0cf90bb1b46440c04b8890905b009c00c8103011a0bb46df8d9303f238f23eac1d903ea024c0468019012200a441687d510b603bc8818db9033e216417681831b891f4e19683290662009c00c810303ea023404880290fa620b43ea80ef188a3634716809703fa215485d8e188fa7009c00c8103011a02440478dbb1ba636fc6c681fd0fa536fe3f087ca8fa71f4c7188e19054e06ec7124dbb9b7639d47608ec3054e07f475e81bb1d6d36e6046808f1b0e07e40fd8e15038a384a6d1cda31b720a9c6df4dd3811a02446e9814d1c5936f6046808f03f607dc6de4dc59b8a07e4770483981260234232841c8fff142c29547f78a1607642c842ab84de0aaa3f0c093011e47d23e9ce05065238323e5c7cb0fee1f4c07b87e08fef03c407788388f971f2c3fb80f30ffd0aae32281130556381670482ed1c0947ee3228ff09fd711b4263848e916f20244318093011e41ec27584ed116e13c42358475115a1fb4255c6450226131c07884ab1fd6123a8fcc48f23ef0a2475cc7070ec936de0468091011e36dc75b81f91d7147d623a84ec8a97152c31351f38b6e086a8f8c7930e3147be3c08528a3db009c83d8126901b19c4406519b8c5e466a83dc093011e41ea8f5c03700ee41d43cd503da07a0aaa433c67110cd47a6324865c9d8f3944763814d1be1479e02b80a4a3cb05e40bd8626a3c7022411186a2a14310b419e839121420f7a8f0c06502ca19da896c33f2259477e218833d0a8a0e428eec08b085e1cfa8edc2fb0295102e2058664a3b33d641da8f68a3af393c1da8e48a3ab11241d051d38c02474621d8468a39f05b40f551cd809e3f028e5c6750ce22e4a8e4c67112fd46f603591bca38f142c29751c5a2d603040478304a3870fdc1fa8d94a38336740998d84a37f04ac09c8e90a37b01bc25f438f884e0ebc8ac838ea37700dc1fb809aa3730ee41da8ea6a36b016408451b38b1a0f6a85ed0bd0d29462683a8098a1d3011c874516b812208fc06051678b5e168a799c0c900e91aa61db848b00ee1aa407d4d1b9a46163468d473380c61cca470c05d00651b8628e864f0c4d0776111824d0dc2077246dc22302ce07dc0ef48d781be049a3f3c4410fcd234e17d8fde917f192c16f865c916307642e28f3291470c6c13c82fe911b1424295483f8f0e1dea086c47b09d1041e086801b020d020e8b588db0106160441f88d690fb11d47fa483f8ce6238240ec5ab0cc91f9e1a3839c8af316ec332408390fa020c46980eb0af222fc0aa88a306aa459c24984d10fcd055623a8496810745ac46d862902aa020c40e88018b7a3f123e3c529029f1de43c8408390fa234c1a781550106228c8b588db22ce3f648dc88b08107016c1a780eb0f8e) (ReplayFast.packedGroup 6 0x17c14990f308d20fcc42b8f450192000c03981cb1dea40348fe8df88d2301b47158f190526215a14ac41504220e94037806d052a3c7471483b70526215c78a4295882a08441d2806f00d60a5462e8ead1c1e0edc1498f7d1d410a5681f841504220e9403782951c823d0c65085ff85263df214ac11102c2105410883a5017a02ec037805f0046089414a81331cce334414986651ba23dec879900d0bfe11a48a38dff1f0e16bc21781ed22a607e479c4295844a1054064811102c2084427891bd212e206403783291ee9000e219805f02c2129c3e280c9044a1cfc3998685000601d2108c41500de40fc08884f1237a0e94036806b00d2017c01280171a0639447af8e991e1e3cfc21983ab1f160584253822501923d643e2873f03aa1a4429e8211052a0dec6f881f507e61e6a681c06f022213c48de806b07623a54099881989461f8a20ac3a500de01a468184151aa6355c1d48d511ba2008400b919b02051056681903f022213c48de83a5017a02ec037806b00d2005c01182931a8e309c6a68d731a3e129c87984691ce216f42d78415103207b485d8cfa9ce301a461386649a8f0444681903f0526351c73890f29a8f13c414991bd074a02f405d806f00d601a400b802308d2351c6108d491a32128c33285bd0b5e105440c81ed217633d26a3c3a5017a11a4278829300d212841d4885723f2351c03491bd0176005c01186650b7a16bc20a881903da33cc85dd0bb2229215e42b8f7c9a070e9403780691a0a33fc6078d090752340c904cdd1217b0cb4332503f865e0e940378069039e352c81f8d531aae306c1d48f7d1aa140fe6a583a500de3e2c7af8caf076e3df47a94f8b9a960e941d583b119f23d647becdd10cc9352e037921f0817102c1d88d07875e3da2205cf5f070b0ee47ae41119a0e0e1420583af076204446a581cf1ed1352e1d283ab076233e478d8dd11a96199278dc1cf1eb104461c2840b07620ebc68381111e360a4c7b44f1b9a0e0e1420581110762352a700c1690f79352e28182931ed90a5600b8023052a067a69ec183051e1f3642c853082230e941d583b119f21f340884cf990ae331a3e6c3b107560e943328dd10a063e0a088c3b107560ebc1d2806d00d6017c01280171e3e33747c08f691d623d2c33281cb0192482429c91ff1df60dec69e803b07e616f420b8e0103fa04448fe440b9a0e0e141d2806f00d6009400b8d4b08160edc1dc8f791eba3aac66781cb02663bdc1498665039e14e47a3837b0b7a105c3e681fd1bf9102e732806f074a01ac02f8025002e3d7c7568f8919a20ed40658f7b03963be4149803b243a19949048539039e0dec69e8f4907e6102c2de8417044a3e1c6ff842519f13b46115903e9a97341c1c285031a95381690a84689ba302f4208920908d135be064806f00da3b446e8803b03fa42f43cd4d4b874a02f40378f8f1ec2334c1db83b91efa3e2c1498f1a8feb3db40e78f4c870b341c1d2806f00d21fd490f83851ae639946b883b31aca01a403781cb1a5a01ac68c8c211ae2017c01280170526487433292090a72073c1bd8d3d1a920fcc20584170b7a03341128d6f19ea10940208cf983fa044438e4385a43e01a41d2806d00d6017c012801719f2309c68f8d3b1afa0e9c6b581cb1a620594149921d0cca482429c81cf06f634f46a683f3082e16f4066822519f601040fe838502231f34088881899f3487c03483a500d60eb41d48d1d1ad212940348c250176009400b8023243a0a4c33292090a72073c1bd8d3d1a96105c2de85af1032381467c42938042005c1498102a43f01bc0348d531aae0eb46aa47f58a061fd28fec22502ca07f41c2c71d013a0e1434a9051034d47e60378069184e30841d48c1ea22b07e40fe8d289a7b44548fe858890af009400b862d0c560df23fac0691ab201a46c08857237a01b469e87e309aa1fd445a4f1ba1e6199420884689ce3008400b862f0c5a0422734cd7907f233e22ffc0bd0bfe101c2344e6580de01b478e91f91e35342e77c83b91ded341e683806f00d234146858e650772399a685c06f1a0e140c7344d079a0e0ec41d78d0a9cdb15ac1be4d0b9ce2140c7364d0780d2342c68483ad0a06341a90ec021002e041288ac64d2229486e01b9002a4330eac7ab5217a17a026a90ac57b06f5484e1f485a09d9f05947675211817a0094903520f867a0f62906c1cf0c05482e0c18530a413009400b85b50a720dea903c5b50b560fc2902d2011aa5456e009800522b5480e2848528895311b42545201875e0ed47a947318e62026a8ffc025002e14e41be42df8c960b7c7da51fd8c9244528fcc06f00da01a41d683b91a6d47d614491ed90b214a28bbc817111944ee81d8250a22b01bc03590db88e612f2690c72906b1215e037806b00d2360469084a51ae91fd6171885706521fd283dc64b0cb9358e0d686b5023d1fd603580691a420a9c6b147c98fea1f227f7c0f320da1c143b18fea9f6b01b40358271058d3b862be837c9d9f08943de467f8cfe069a761c6210c4a05f2760c1f303da09e475ec30b06013ade19b83a907113a960b28e9f8462069a744c38b0166069a73ac4511c7b436c3ab4e3180963f02395c42507ea0f641ac872b0e8538967da839c9c2b11241ce4e0d81a605340a24e09845203148224e0583ea07e40f68d429beb))) (q (q (ReplayFast.packedGroup 6 0x22c04285bb0b6e230c8b787950e9e10041a7835702aa229a2ccc8e30b6e207a2c9c8310b32164c33988ea8b3316b42d888310b321d4437886731025166641886e90b5a02140458401102a16c41f98107014e16643e883570ffa03bc3ef4815811602143748401069e0552409c085011220ac46785f18306080a2ccc08b010a02246c685991b31164e3748593011602242f8916f231e20ac2dd88ce8be31ba404580850f2a1d3c1ff86750ce6113c47e8587110d164e0458085011217c42c987970f2a1bc43a78841040117c60428089102617c4100481381160214377874f0bde0ffa374c6e90b6616e44498673113d1ba6374888b0b6a230c33988ce8dd3021404486e9102620542da85af11c6208443bd16f0306213e8be8796902b204c0428089112620542d58183111e080c8cb916e902716dc2de88928dd3213c37488130b7a21dc2c3867511311ba642780850112060c10186e90f1a45bc7428509010619d4740857310ee16bc43f4e85811202140c182031cca1baa740c8e70b5e2262409c84f1026161c33a88249ce309e4161488981e63faa427c84f0ce620ac2de889e909f0214044818304061bac37487010ef21e34295853122de18341aa828d01d6213c2d791ad1149213e8d6888890870d3c24b48319062213c4214e658ef214aa420c5f507fd20ee04580890be2164a41bc89b203920c62d9883b0b5621048b787910ef2142c2da88310a520d3c1ab8155106d213e339884e9c830c2417f4e2b891603f2701c0c90cfd02ce19b803d054a380c342872f20420e2c05981aa9c53405c03a4e118c4a0b1a1c6c3370719381622282410b3a179233fd15b0cfd380e098807a9baf05a46eb4df986ae471a6fbc0f7125a133c49d4cfd9212241c2678914971f190431b863d18052e2609d8cfc97072e0c5c485c3171d2e0e2e385c51705378e5c48353175937465e583571755215e01b88569b5f059411781a49adf01347d54d5988ea13a228fc51f0065352e19f90f49a17253449e82d11345342619c83f507b133e62a98e1498bb05cc7ee48a1845e0a843dd48578186462403a481981be414a3fac5af0a420f9c2d045e380723cca2f0c5e1017e178a3f1c1e7042d102e02b80a080e734240988e1080bf0ecc1fd80c7084e0cdc02f8fa91d6d017e1d983fb0086031c2638359230e1142012c05107a23f02011c5451d3d000e001802308160e9401283b100d60ebc75883ab1d4e374462f90bc804b01ac03483a51822347c1d683a91a3a482468b4003804600941d783b10006017c205807300da3c7c09580d120961a14357914306523dda001c3a50046009402f812b01a203ac28191bd0006342c73887e3094e1fd2001c503237a017c012812b00460eac1d8806d1e323e0c78d80031e891fd6011805f00720ec4205806d1e42380c7c987f5010a0cf4825868523c2072c77e4025804620641d483ad00d2215c6b4805f025e129407583a5114231743f18025002e46747704c5d80de01ac67c88b49143008c40c805f094a03ac26788a090af017c40c812f00461294037806b0fc6140c25f48198816017c71483a500be03ac2058069184e0cb462e440b80be01a42058819025604bc6ab4819804601ac0348d1307623a62205cd4b0816008c03485031aae46f46ac84a10fc5102e6a58023076201ac74c80230762008c28191bd1eda129c3f1409d82c2129c08c402390ae017c035806f00463a54095840b1ebe140c8de88191ec1008e42b805f074a02f4037806b004a005c0e78e2b004646fc7a483b91e8e38140378e711bc6030c01c83f3013a1a1c03a409d818601bc0358e8f00da3c0c01c80210d26026c04e81cb029a3b9476281fb1bf23c9c89991db054e3d02011ce2b00be215c0648daf0256008c7388e65044a412c34686f9002e41da685c025002e1b462028187a35a0de2011cdaf0256032401c83a500de35bc732904b0d0a1a1c35786930da2072c68580231bfa0ee46ff402382ca009400b802303fa0fcc0c3852706f535be05e8025002e38141f980d10256032401c806f00ea1a1434386af0d26072c6b7914300460ca46fb402380de008c04d809d029a17fc0fa81f91c823aec4698ed69b5f032401c806f074a01ac75683b902723aac03a86870d1a1a4c37c8e711b5e3a141f9809d03fa072c7404e8580d601bc0368e85044a02f4012801708d20dec2f6853d04a207f47404e71802e104c0514e4180de01ac7408ef101a2450a715c05f1c5303ac24e82e50f9137e60378021044a08bc1158f4123b63c9a42bc06f00d2017c6a988571bf235ca707c08902d219ea6fcc06900de0e946fc8485091635948ff806900de308485e4df981d62286037806b235a228467cc4fb097d215e02f806900de354c1d288571ae235cc1d98d65065a33e26bac03f029a03ea6a3c6ab0d85340e01082f5029533e60378069184203ac62ec665235a47fa42bc06900de01ac68c85031aea128c6b947c58c42126a348c5b90b1117fe0fe809c882b0a7c3dd429582ca0692149c5c70a8d08461088d53076e3d4a108c3b107523542088c3ab1d4d01ce0e78f4a80bf044402f84f10a09017e1d2806b082a084414a83ab076233e402f8e110bfe3a9a02fc111052a0e9481f841504220eac1d8869119f2017c9048e6080bf05841d283b1075633e427891bd017a) (ReplayFast.packedGroup 6 0x3dc33891af23ae025c8c0914383060d5c8a1518181ee20d41838b2910fe0f940a091810e09475e5d488350a16060c42d91bca35f19c407b8a8114be20d42858357147e47b41f250878af6421a87bc50f0b96163a843d087040e0f5c18390ed15ae2ae45188efd8a163bf2867c0970801421e10383d7109e142c3388a3315763bf604b83570802433c3a5484f8ce22b62374c6170cc9053e0a786e90f2f1e5c18390ed14011e5e3388a028dd3053c103857b03ae0f5c1c086e90f2e160c5e7479783ae0f5c42791690f2e1bc418390ed14d62e6c4ddc183012e080a427c58317891ba61eb820703ae15ec0a783810b062b1a1c0c3810dd219c45e846e98ce22e74536884f178d0e063388ac8829f081c2bd81d707ae0c1c1c086e9029e43b450e414f860e204c87689f31426053c4d94813860e43b44e346e98702081c2bd86e90ce2287a374c1d707ae1ba433889b513ea053c50a46e983ae26ea1c0c307040e204c2bd888b0dd2075c0858efd070203dc87b9086a3232a2c8c88097235e1c0a843c30721da36cc5449087175d46465459191166943de07b83d721ed46fe1ab88bca37b297c5859191830609a414650f783ae36cc8c8861722d213a43cb814121ed464618390ed1b6629fc5d39087812e30b21c0c38121da2b8a1c0c3d721da28c456b838115713bf637481d707ae3bf407b91910ce22a2c8438bb0a3430c1c13c831b0601467e3278e70a32303dc0eb8671232245a43cb86cf1b66185c2749197828205428c8ca811752421e04b8c2d1b653bf68398efd0ce22aec56c8381812e0d5c1c091689dfb28ac77e8a26829f142c1ab91690306053c297484f8306025c4279168902700b40178812840f0c2c10390872311463e42c828ca2a71e0c3c287070ec6454c146518d887214128c4c263230f085c8bec21b22b701540515157832a085a8a9c60f0921451e3b18492a28737e44548400a2670d5c294508783c6081c8435115a3220ff287bc6cf02a1421e04982631e06421c1f850cf8ef214a285dc3f11e0710e47815089890605242744fd786ae3f5a4ddc9bb137e3bf61ab8efc8dc309e43705069868e11041f84207840e0f841858fc504c6186410d82ff08120c748349174906f20dc25f50778c9a159a7cec30f1f39418617082c0a0a71e443bc88bca07f036408150058a123a127f4cfe90ce619c45e94fe997aa19d45eb4fdd805e007c0844fa98f2645a27cec25f043d3e4e23e803282ef05dc87c4f8b82fe14fa7c3c7b10dfe1d74144860f091d3e0e22285e69efb097c0ca821e8c93192425b4f779caa17cc7274f61a3ae33fa5c2c5c50b962e127a9c5c50b962f227a5c0f701e6245a7a3c03305023d1623f86269dfb142c77e8528898311fc09084c09e8303348444f33a3b2355a793c45d1e0711143014efd829e165275dc5c317993a3e564867315893a161c3854691f70d547ec4207840e23ec27445738ace15cc1cd48fb8c2e3f1247ac2cd0cb90f96168882c833b0dcc0ce853e8597391c72a866d1ca5081e0a083e103ae024c1eb820711ea452c76b817307ca3a1475d8e751f8a18a430c86130c560b2c62a8e8f0ce619c447d8a2101ee2f4a747ce8f0cea2fec5ac850b1df93a3e5ab8b3917aa302c511826b22e60b4407b87170e020a2262acc550ce619c46024c55a0c2302247dcc55189619b462b48f587c2024c18586650c523a7c74788ed91da19cc33a88fa91db23d433888ec9d571dfc3c84e9f88ca14121f2c465029600b401081f32136090430142079f8a0f847818e9f0c5618a476b83e5040e3aac78d4f218ce219d45744eab88ca098c755837d0841081e7e283e10c52081c204915f0482180c78dcee10ce619d45754f0387c2024c18586651d1e3a7e3148e9e9dfb45cc8cf87189de303dc0a84ee58c523f120b9c173047a07ca770cae90ce22b9a76bc01b02953b163158fc49d7703640854eab8c0615bc8024e9f909a19c44234e8f83c60302742c23f23b600840604e818ce224f273ac2410bcd39063198639153538ae0658e748287056c0a14e0f81ae433a704c0471c5502ce1d580b2852718ec149472b86721caa6d6c0851c1122b61a988ac9aeb03348484d09885213da1c7c0cb071d23f60b091568db7089436d468381961a0a3d9c0c90f651f8e2d887e291d7034c6ba45ff808217fa471c0651c1d230e0ae8146918318b46d648a7818e43da452c239018112ae23684aa8f5710c43d547a9885a1ea227cc16309f11e9e03387a68f4300dc3d0489f884a3422449c2e523411e6e061879a906309cc72048218b5a463240fc23d1f39200e2db85b5014d1ba644580a48b2701540524083810616ac2c985ad118620c42d8882103061ba23fec055033d1ba604280891042080c37786cd100516662b885850739020e41885930b321ba41f987fd010616fc40f86cb1007200c043808502a5223e1f884750682126a445c01d003e204e0f680bf07e1020e41885930ffa16cc2cc80870116021404485710b06020c28785950f2e1b3c3788153102619c440348878a8a19fa43fc4e90c4a0c123fec5990ffa1ba22ccc6e90116021404485989083021c04491728b33238c2cc85b31182060c10186ef0e9e10041a7835702aa2292415c44b0482030240fc08b01121e4c2ca850f0ad6020a40ac269059e054c0778fe88ffb)) (q (ReplayFast.packedGroup 6 0x16dc1fe82e314ce2e644fe8bc1012e48241bb8b67020e25e41a98d9485c70ff40a785b70b6a081c2d9838113da280c4d389f90306142c3388a0105c648244e689e1121209a41a982cf0e950e061fe814f0b6e16d4103906910060f5c1c084010a1613940c1856d012e0ffc1a986e105c6160457b810712ba03bc16782e91b211b869048b6a8adb13940c1850b0b6a16dc5cd82e3160625ac13480ef059e216c14444e58a1616d42d985b714da2954535920906ee291c1718353146a041c48f826901de0b3c1448e6313561c0a200c5b50b6616dc5cb8a63178a025c1719209161e0ddc5b2810712ea1f4413482cf1b2a365c14483a723621c0a1c0c3fd040e053c2da85b30b6e0f5c3388bc714da142c0c18381106a204c58b438183ae0e021fec14f0b6e16d410385b310060f5c5148ab1158626f45648abf012e142c9048377154a0d4c2008dfb0e8e199c4374207829e16cc40185b707ae081c1fe8a1f141e270c4d781830ce22874171920912f224444e8828b13c90ff62da85b709ca03dc2b686e103060ff45d88671175e0b8c904896d160e2d74145c2cf09a20a2a370c5b50b662e9404b91d706a248245bd456d81ee16d42d985b714b629ec54583570ce22a2417192091472293449282cf09a220b475c849289cb16d42d985b7156e2b4c517809706ae48241bb8107126e03c46ca420787ae1b8427282070ada060c1ab887f1bf115b610386e1029e16dc2d9856d142a19c450982e32412273c4f1826906a224343e884d1059e19268fb84928adb081c37084e5029e16dc1eb809723ae0d4432486710f2e0b8c2b685b324122de457c850f0c7643dc13482e90f2247a43bf846d16dd1e5e2d9920916fd192610383d7029e1b84272809723ae0d442d992091701081e27286e1029e16dc2da90690b66081c4f889f50a16060c33889f324120b8c4ef89cb06aa09a431f91c70ef61a04235846d0c9227ba103c6e109ca053c2db85b50b660f5c07b87971122060c4458355040e15b433888a8840f16d42db8a2705c6482457a8b5b04d2081c87b4a278ce216d4454d20916c1224683483d70ce22e9c1718b0504d218fc448856d1b6e3aac5d1489188d611b43248b9e8f2f03dc2da85b30b6e2ea40c18796911703dc8a991c68f2f142c1eb852b0ef61e143c6870722d222a48de44e58dc2053c2db879709ca26d4338856d13651f1e8a3878289cb1f1c4458357029e16dc2da86e10f2e4224908865f07ae224433884e50ada03dc2db8a3d23b620b4381874d222926ae3338dbc91230f5c0a787c70dc216dc2da8797211216cc908865f09ca28fc44880f7235e0f940eb8fa90e0522462b68a909117053c2db85b50dc21e5c52f86710ada29723e3c14f0b6e1b843cb85b3150219c42b68a7e8f2f16d483483d70f2e1f1c1ab83d7237e21fe3c1874f22290b8e13c88350636192c1718c5d05851f1e2da85b714b2297c87b87910ef248244728a448f2f16d42d985b714ae2a044d58a7901ee43dc3c8875f0ce229fc9048a4906a23f642488a6f08d61922370c14f07ae1e5c37087c7139219c42b689c68f8f0f5c0a786630b661e5c37087c711160d5c04b84010e8e1d443c686cf22d2075c43f814102a5222e1eb86e10b6a2aec338856d15711f1e56c86710ada2b5a370c6e10a16222c1ab8efd139227043e390f691171b842da8abb156a43dc3c887792412239455146e18b6a16cc5598ad915a226fc87b80970f2a1d3c91244e58c9e024c8d0883509ca222c8f286e100651e5e0a785b70b6a16cc1eb8a2b144e28cc1ab92230b6e16cc515850b0f2e2242913cabb0ce22ae2912c40106a2482455452238ada19c4518464384d2190c34052218a1e172c742521584d20a1a8ffc2650665476642c828e9d573aac87b51918c9e0b1a843c47b1135241e07989069ccb3174738414f9d3e053a5fac50b10b528b68fb88889153075c41a481b863a030235ec7650d7a04fa3cbca2d14651d2e40b852e87ff1004454852e87fb0d5c04b91d6840f1e44380828c829f0ff43cb83fd029e2f4433891d9179d053e84383fd029e081c1eb881b17ea0c1c8c8850b23fe060c90a80971cca1bac3a58791040a0ffc2c7824b243b11342e08602a42b43b45cd51ffa1da29aa8c8d0ed17892fd68ec8ac6903719c441a8ac914da2f1c58b850b0306204e13482d110350ff65fa83fd143e19c48ec8a1c87fb15ec103814f17ea204c1eb919123fe0c1c90a921d0a16060c1ab8df90ef61e0c3c6874f0b1e0ff42e0844d243f0994301521da1da284a90ad0ed13e547fe8ec89b2a32319c441a89b513ea28544eb818304d20b4440b8df8a30309a41688286a28719c44e34813939219c44094bf597ea421e3158db297eb081c0a7908722860f5c5fa91812322025c18391ff06ae475a8ffd0ed17e546468ec8a88a30347645d74bf581ee19c45d88bf5106a0d5c8c8514395ca19c48ec8ae2a10f15ec103814f210e47fc1eb918101ee024c90a809722860c1c6d990ed0c32231c17f831d06563c0c0605215829e48542858183106a0c1c8768b0904d2216c1465215a3b22e9a904c4670a0947fe103814f210e0f5c8c080f7106a0c1c8768a3d10fe09a40a091db051247f638291f98d9a05428edc2cf1251476618390eca3af03dc200874b0ea21d7c367849122fe11ac0a084e8a303) (q (ReplayFast.packedGroup 6 0x45b295ece3103a942e62db90b8a5770fa427652b981ae049a8c6c4fd231a139a418c307103620c484d8332a56f03dc41646098c0a182289dc0c9227601e2958d2b114b942c602e90b1033d4ad62128452a56701740cf52b18ce2297a957c2a9055a057c08c50538c4a187c25d4e85a0a63a12876c5af21d94ab618f8332a5570c340cc92a4a55311fc25e52a785b63fe2952c2db226149e628587810f2649e429552a380ba3772701c2251c0540ce0479032a1570334855508580c24212950c55922591bee3ac86faa53f04b47ef529d854a402294dc1610946491294cc4331d6d4a5e2528eb6a52b01a48565293812208f40605291885a0cf41c4417b83de07ac0bd85a08d5300e4354528f864a1992875c16121d54a3619b83a909160d62945c59d1ce94a2628a85a2a50f032403c52858d1601da7ddc43502ca3eea941c59d07e14a062c585e49f6b193c16e8fb4a4ff01b403586230c360b1a93ec26b0d0149ee1388fcaa4f329640bf81d7042d49de051821ea4eb193c7da52738b761f1429f51798b6245e2760c24123ca3b027bec30f1ef935d61148d748db70a9436d45d58b5617520cec5bd033946562dc91948fc70c2c3f145ff818a17fa8e9c3c723a504b6184812ca4e3035c0924df781e237da6d7c2a11b5d49be2a291df208206aa7ddc5451f76008a936c3b5007a01da935c6d90d1649a603a8005034d096612c80c0a4cf1df429852658622064414b526381ee41b2930c3110cc9497e02d8378a4bb09dc14c525b9fce41b292cc23b0181495e0398e511aae04ac74c52558b46207c2b347c19e7e3bbc6f887c11e1d494e0468093083d4946047809309d9493e09084bd247612ea926c121058d48969049224a48f188c30d82c49d573aac338919e978318cc5e045638ac6189a8d3c22b0cfd0d3623e834c945719445154b8f971e469a7a2c1d903fd3cbe27d810c9e47228c2c845d58baa168a774c64d1e893b4e0478091060937567918ed303fa375276dcf2f1e7e07e46f84ddd8126491a6e5cdcb1e56379c0fd8ee89b97372c0fb81fd1bb9372e6e581f91db5368e23d8da2a49708d40f5524983b20bba453c043114d04de0b681f0825b09cc14c407380e604dc0968d1ea48f0d04019524581a20462921c2470641490611f81f2a47f48ac518523d824a0b1a5e0cb8f178117ae12385eaa477111c1ce5229a4522a4291cc2711b450b2616482c09edb3db43368f6ea46f27e427652358c9e48243135233867e4842918c2c7245f038c313522d9e7e3bbc0fb8f2ea4572a7c0ec8ae2a45330240ec8b58a44b19447a252238b4e17640f5521184ea09dc019520984f609f401951f796a6172c5a851d78ca211fc13e8626a37f189416151bd8ce222128d8c0db01ba189a582c633160946be13e82c2a34f18d45f2519fa34e467c26884c31311469e5df897f09962db28cfcb77098e25a28c1c97f228f19cc4bd514385d247a288ac4cb133543de5f584c917253bf6266897a9d573bf475584d1098e2dd2844cbd3133e131c5f4491da112133c269891ca113291c26a891ea0a7414c26284d31241414e53084cd123d3fce33a897a9fb325947d4c67312d13e963398b769dfb2ef44be84cb16d53aae4b384c3130d3a165358a75098e24a23e6c7cd050d399654d82d31279398e09184bc9bf718cc31b8bea9bf318cc31c8b389b6f07f442b4bc18c762f8a5d8ca8503062b725d4c33f073d2e9623091c49747142c2c74b9f8006220a5cec65518a92e5e3d8865a96f7044c74c4b7984d229225b7cad3052d2a561ab8a9496cb19cc5574b5d8b863a12587ca8d03062b9a583cb950ce62e42507ca0f14d12c1631e863f163d2c0e3a08754952b0d545b0493788b60302499c937152a0b4c4994af98306463c8e346098c1214aa28fc64d0c4e147628e851e95ef0d8c24d4af585c247fa52dc7790e020a3c14380eb0c1a296c24d4ad38316065c0194ad18732159a561c5b508412ade8298a58956b11ac4214a8184d20b3c4fe47a38f46124253dc6a10ee613d24a3c279128e39c2537c3871d59299e13482cf01e60a22531c3551739296e1a7852e94b3142c2c84a578306080c85f828e949b060c90582030de21e12524c1831089291637f86ba88b311640604a3983064852517c053021128b60798648945711f43134a2787ae0d3c20c4a0f8ce629b24fec0f3145927e622183f093eb0074018837893e314640c6853e93df40747d249e392d219c44b349df8c6618e431a8b2e8503143c2e1859084ff0c04181809104fe0a0401947cf8c561f3a4e8c88310c21fac1678002939f0dbc4e5c34107e1270e315827f0a32189a4dec2d51a150e060eb8380935f11241cd444f889e3fca40bc83506363992304c609102d26ae07783e492f316dc8c1497586de125a4b6c60d0519251e62e82fe926f0b4416a8946924b18b42da8db29223188c17f48a98e021de414687970a5d224633889c8829f053c3168db30b6a16cc904887f88ea125c8d6834110df016c1bd481388ca02542104803a3b2471a3cbc34f01d6126a3bfc47500ba016424d474b8b6e45d23a3c261043d1b86236848d86aa239424687828b030d5c445456da2862722272c05d06f910061ab91a687ff06d48cf43fd812e055a1c0c14106050b8e1aa888a840f03c449e414f840e053c2da85b31006) (ReplayFast.packedGroup 6 0x470c72f4e6b9e8a39ac1fc8d9a9e8b0fec1fa8d989c7b032c71e8f44a3d7030c8f5437f80ae18ac316837e8eab0fd47a2858d0eaa1d041ed52b580b6042a1bfc34106fd3d161fa92b4843b3d1410e532781960ee422b908100ed4abe0768c0e9e97015c99749c180220e22487c90f13f603cc4e042079e96081c4e4525381ca052a8f9c48b075225728e4d19b020d23e633a88f8a203024c0489100a36f16e41b7925291f319c447c4f7d8b763df27a2c01900523d128d4c0b7064206ea85fc1b5055541d60468091215d3d16130819e9c3707ec0fc8e1a9da70c1c769486b8b6221aa3fcc3090ff21f5a201c097080534fe046809123e534ae3228113207933be85f8f4499db23c433988fe99d733b46958ceb03ee33ba695c1f903f634aa0ddc1bb1a7d234633988d09a37346c68842ab817202dc0498091055534fe69f92bf0fad34fe048808f1a5106ee048808f05c206ec694c30706050c26048808f061246a2676cced1a5207f469f503b88f613ba7f9c7e7226a107243ac30d10e91f161b787c5232938a60a584ec9bef0f8427e84e699fb02440499102959b11148734abda0ea1e6a54ec1a103a92a4e1d78c6e940313ec28249f7836a16224ecc5670b1125ce42a87d6925f19c457449098ce22682482d0190235240e06580c919451f7e11282548f9340ec12a460d81a2046a0d4c1650351178e306828689131cbc3b4433ba1524a4209dc409236d03d649c8673127903b6314862d12e603b4244813b027203d450084d5067603bc4f085851fd10cee316862f0f924c9c55282e106751226316862f0c5212243ef85e3125d1f7e244862d01ee472450044898c5a18bc3148909122a240c3388f4a81db18bc316862b0fa218a4076848b091203d43ef80f7122a33f4482863904d215dc4878509139b404c29447df81ea18bc31489030bc7178c6fb47db9b7e03022f1c62f0c5224ec2c28675127103d6314862f09a603cc07889c681db25cc316862f0f924c9c50080f501da24bc26a813b025e04e4552833b03a618bc3168a930c321984608914f06520c0460e8ac9062a2a7219dc6130cc218b431786171836070c0e88577079631f4199833b158103d6500862d0c5e1f2499386130cc2185c48484d5027604bc09c89e101ea306c0e181d10aee0f2c63e833313f60cee65784b7220a151465c40f58c5a273430c866103a630448a7832906023074501831513b103b650089730c5a18bc3e4862b0fa203bc4a182d104d203b40e980f50c5a072c0e7833b0ae23fca19dc62d0c5618a42c48977266a142419d891d0a1b060c8bb433b8c5a257431586610cbe087c10b809506760ddc4b58353116e307c3c183b90e9e100a19dc4650e9609048af40f58c5a280407785e281db18b40778943140218e416880ed01ea25cc317862b0fa2198432f833b18fa143460d81cd03a231ac0c1891f043e085c71891510aee16141e583d307a225dc65784190a8a381465c450d8c5a14342f1c5851fe51436316895d07620edc6578cad1c520cfc99a8598867718b44a182690fbe1f6c330865f0342070c0df81bd1836326c63585e30302060c342891f0d5e19dc10b92af0a1a3e5438585770ae21e9419d8e2892e718b43178973159a134c4fb80ef15794d1e1db83b919894d160b29343844a069a714c62b0c5218b4656858906ee15047148caf07620e3c03d8cb30d0a10143979291196138a62a0932f0aa6156402b805d197231f461a8c6b1d4a030c71453418eda135a99fc72f0e4d0dfe206837ea67b104c8ae4731818e4a441fb8730a6771a4c04d533982be491299bc0cb24d92b36314862f15994c960159324a66b13fc2308504a66718a4316862f16d62ab4998c0f713d12b3656686290c5a2ef407b8a08a65f18ac31690b6a65b2fdc3398bfa9b7f13fc6df532b9276060c4c74a018c5218b43178ac712fa03bc5005329940203cc4e353278c5a18bc3e553258c5618b432f8019012610741bf49738c5a18bc485c931121603dc4b9528d808e4a3205ac0cd01694c8e13582f383b20bca990c2e523fd45b6174916ca63f18b416392311182049277bd13f09d934be69783b11ded43c600e90f0a44b489401952598896496298ec06100c6019c68c531ba146406a98cc62d0cc94c5e02580a4a62b4674989c05b092d4c4618a826f05dd4bee22592fa8bab146c2ea502983fa0314814530f81b20374274530d88ca1062985c09104824152984c67313454c1e5f18995098e2f2a8dfc61d237d41068208ed0a60b3f7c0f6812d1042067a443c435110d4c0e0618078a60309040f952ff88760e8297ec8cb104e060c42552fb848e179a97cc02d25c14bde0168102a5eb00ac1bd52f3806e0262978c67113214bbe33892ed8cea2682975c67125d319d451140d581aa0462973d1b102054b968f281eaa5c70bec861507d83f241f2970c53d25654b7e25284d6a5bb0f046a552db867a10b41c552d9806e01da4e5c43913954b5e2db85b514a2025c5b052d593464b4e339899ea5a3052c965c01b25950bc613782f0a59f0b4449c40b5845202d20eec16703ee0772966cd8f1b1219e46c652cb805e0dea803c089044607dc8034e779cfa0a8473b52c98e5a1a62963c0df02494b16220834707454b0e00687bd80261ef2960c34113f14a262d692888ba710dc2e952bf861e))))) (q (q (q (ReplayFast.packedGroup 6 0x361c8c9813121063b0601d90109b7336e49d1422da74608b46d08db984520c62116d3a30442033c0168db9087e112422584451b36365c6cf8d99274a06dc14f906b045a361425390eb1f7e4a42116c02d274608849d281b7185a037c07182bf0576364c760822ca74b15549d14db98442158e0108db88abb15742b153a39b1608946c793a1845e4e661958d92a46b36743bbc13d0652364227ac4290eee0f0c6ca881909e929ee3f38ce708524e2c1e18d9524da2064342877109e9206603783a5271605840ae81631b0a361c6c9808f01be2064936868f0eb24e6422088a51b1e04941c98a7a903304f440c8d9094f7110401e8429264e17b42f990e71b411d4e030806f08524e2c61690450e7e1a243a9926d273247040498347088229ec24f83a3274204a42a6801b090648d29d0c061271629ec251939f824a3612116c22d1b194e76215823320894e6e2a29392a7334e2c2268d991cd64e5e2128450a72b08ec82a5393837e362a9c8c5591b154e3e1dc8d9ca71b007c7e0538b81964d729c4d12d1b294e1e1d39110a70b071c6c45019a03201f29c0d1c119cd4df6064935d802a339a83fc22320fd4a56064901aa3c707046c85011837a362275bc03b1b1139ee1c68d949c671dcc39a4d638382362a3ccc4a31b391c7e0e181bf037a15546738d8f1b12093c6cb9363048a17a2127c03b0aaa1134224912d049e36542c583b526b61a1436f872511b636347028d991cd61b66212833907b50c660df8d8e849f091422485e4802b0c646cb8015049e364a18cd35d07960c646d08cf9003e38ca18cc1cd1b120c646c981d31b2236bc82886f70db23ef40e88d8f054235d46cd87991b0a1c7c6ce4799879607346c483191b26074c6c88daf20a21bdc0e88d8f1aea366c21d86d90ee638fc885471f9b22364c09a815f023a128c27bc5031b3d093e0e1824f1b1500566ce81d3038607440e68d8b1b12059400a8d8f044a0a5436e87391cf63684123929520223adc0128d9486330f2c3cc84f6849f07346c481d31b2236bc82886f70db21c7c0e88d8f054208bc73d8da1049e3634120809100d24c2c6cd93610181093e0e68d8903ee093c12680a9063113de03484f71b2e39ec6d082470182174600c8fc089ef01a48b58d8d039a36240e88d8f045605940e981a1002a069436a904911b61b643b985d11b4216346cc87e71f620d1c2b5937f09ee01448d6837c89ef3ec423d849f0fce15041a38da109ee36149c08d8709c612e23ccd35d088210ec03483cb0ba2368411881cd1b1205940d08d991b3600946ca81d3002a069436a8741113d17461238cf9089200ac06040159b120a7c6c580651b220a946c2914f0246361c00d80cf02523f040128e330102021c24f83a51b2a365c6cd8049084e0cdc89e8014801f36842f9842b019a150411080bf093e0e4c3cc8d8500c6057c0048d8b047a36348f187750ba219b49be400982be018c1538009208a413c828800f03590026004800b1ac51e661cb8798a707088411b82391b16364c0b482a7270306b435a8df49e8317cc7a0537f9b4210dc9bec4fb1b3d4dee6c282bb1b2548be070922ea6f3059c11581a6a6ef405c03c537582463612997c49f094e4cba9b9d36319cd4dc62598d9ea6df17cc1284327864e36429b6c58b03e54dae0e48d90a6d302241169044a6cf0f1c87a48e1868623829b2c1cd1b114d860b28225019a112c2228d9f1b32022c213806720d64d8439b9043201e41140d2816102ba0a7c6c2914f1b0d4d8e8358d8f019a00ec03c86850e5e4cd46d0844b088a367c6cc935725214cbe0938d84a52b10cc94a8d9ea327070c6734e7b83a2363c0128d95066e39ec040932f1b3539ee0128d952326013c6c4935d1cf6151439b900f1d49464e24f935f1b0a464c01283371b29464e092801b0102464c6cd5361867a10b4948838b202236842a2935d8386362a808c49f26ba4d7c8088d84a6bf12946ce5011824a4b1c0948dbb0036361c14f823b048e090412280811b1e364c6c68d8b1b3603340b49010a6bb112c9ab8d9ea6b7032c03c532fa3264cba9acc1f704a14d5e2508d9c9c03022470053558a8a10d4821905107164d4e0098022a6a34d349a7c1cd19cd4d36066823126970ebc44349cb880a272a94ac42d084e36646cd809325294d260b1815b1b3e138c6c347e18002002c3f050979b0a470484b532fa65e339a99acd8f265f08a406683af110e362c2f981bd1b1200ec3e48078a327070c0e68d8b1b123eec835c3ad1b393fe66738f81876236727a2c12301be361c0ad8d098652364a5adc0231b2d1e66119842b07360e7424f84b30a82367c33681630ba234243b9879889ef3f0400c801b003e048c6ce84b31b3e12bc24f806f185a3d1427b8d95073210ec20d8e6b1b360ecc5ad4f458966367c257849f00de30b422084f7818213dc3368d9305721ee227bc4f702c60c7c6c94e7b8a8a0cdc21a83909c7f127c25984f91b3d38ce1e58fc09c43464c83545518856032c2f9912900f9152e2a8854a9b530f0c67c4da59b4a35ac1d78f809b4b0e9c1d58d7c94530a5c7fc8059020912c67108e3303ee38fa256c4ad096205d24d3c9a703f607dc6d449a79b4a07e473d49a5840e25fa48cd209234924064808919134e03cc4d2491981de03c45144901923e240407b89189cbf) (ReplayFast.packedGroup 6 0x45c7de868b002a339c0568d8b0ba6363c8e0869da6fa01f22e9c027213d02b600a8ce7022e3ef434586b7201e0e94055855b0ba6363c05684588ba70e9405584f989f201e22add28709f300140d24117874a07746c28117015202c40ac8d87002a03940738ce709f2362c08d855b0acb0f1c6cd411b83ba3614067849f2382046a2adc4591b1e02ac0178c2d074615042ad81ab1b421b742f9912689f302a427c411783ba361406781170ac700549c0445983ba361403180ab019e00bc2b18237047208d46c58d931b1a057c0448459208a4e2c6cd83c707360e7424f85411ba6157e35a8dd689f307746c280cf005e30b40b081591b3e361c00a84e101ca339c2b283a3073a127c1d291c1120a01f222cc6b320a2047c8708dd6857f06dc1d1829f093e37d2116c6c320a205a415381a483bb08b422c8da1048a362c15f82411b1a08ec6c782471b2640241508d9101be361c176937d039607746c442bf845a11646d080df1b0e091c6c982411b1a0bb415f80cf09f21b5222cc22d08b2363c11a82371b1a362c2e986d50abe1504768455f8ba61b5411684591b1e08dc6c582351b1a05a45ad822d08b2363c11b8d8b00ca0afc06f8d87010e02ac2e9855f0d3a4e2c6cd80bf005e43922e9c0df1b0e08b422c8d8f0472364c11a8d8d05da0afc06784f98d82051a22cc4591b16037c6c3822d0486364c11e8d8d05da4df40ee901088b34df415f822d017e037c6c38087015600bc22c8d9f086e13e4673859b1b2e174c2a0869b87960e722e9d37d1d9e38046c48d8d047e364c450936a8b374df42a28ecf26c913e615f806501be361c04380ab208a410c351900f09f2365c2a280230f76004c14f8391093e04a227cc2bf01be361c04380ab045a02fc07180e1005e30b427783a50f7113be34d90850a8200f49c44459805e116421584351b36365c259936688b34df49ae82bf00ca037c6c380870156411411680bf005e11646cb8f8126a9116625983a3073615041d2869a857f08b405f80df1b0e038c07080ab005e008401380a902ba056c6cf8d93220a00541218da119ce362c15f8d97062f3e0444342bf985a12cc7dc83a2856341ac4438ce6845b009c01080c101be038c1168d97088e1104277422d89f2366c1168d8b062e0ac46c68423057e364c03280df1b0e021c05580cf08b236842258d9f02ba1a8435186c5201e230c871900888b305a421180df1b0e02ac01185450dba380439c815d08b2367c19e84431b3113e618b82b11b1a108c15f8d93045a362c06f8d870156009c21d90c5087a365c6d08d9f0a8a05747004317857e364c00a8ce701920cac6c742b1884608b46c580df1b0e02ac158815d1b3e112c223843d002a36846cb8d9b19ce1514835867e8563108c1168d8b00ca037c6c3808701561a8435190450d4a1b1480790430e8a0ac46d08317088210e46cb8d9b0a8a4d4c22cc42320d60e2a18bc0df1b0e021c0558423045a362c03286a10d8a1a943a282b11b42411482182bf1b26033c00d802d1b320c5c0f982eb1186367c223843d1b2e366c2a2833d21160e2c67383a51f810c5e6cc8423010e02ac03286a50e8a4114344858b1042108c017801b07be0f7419e833907e6365c6ca837b074a0f14673923500f90ac621180cf005a112422584451b2e367c6cc88c3067a0ac215fc22d1b16019406f8d87010e038405580cf005a0c4c0ad8317082a116436285630846112422584450d4a365c6cf8d990e8a230c19e82ed057e0f7a22cc317082a037c6c3815b045a362c03280870156008401386a10846030220ac021004e4e2c060843f1b350c5e1168d8b0042009c6d08317271603046cd843b087a10e46cb8d9f1b324d5c20a42bf8b160afc6c64415a3be38cc27c43179b42037c6c3815b045a362c0328087015611642af86a1208a1dcc8218317093e38fc6cb85450f7a0e4218bc0df1b0e021c055815b045a362c032855f0d4a1d143518775005e10546cf83170a8a365c962839f26ce36641e18d9b113e365218bc66d0156174c2c58316882b157c017912f1b2e04a41168d8b0a8a037c6c380870156056c20a455f81c2037c21b84350862367c6cb8d991f9e4b1222cc4590c9a193c094431781be361c0ad8313045a362c07080ab005a0c5a22cc5411b42037c6c3815b062608b46c580e301c202ac0168c2d0c4e146c18bc2bf1b1a05a4176831703c216346cc8e0101c2037c0178021004e108c21b842b086a0fc46cf8d9b1b2e11647e790f4862f033c37286c5028d0afe0f98ebd03d908b606f80e30042009c116938b0182366c21c843d09dd08b62af8d9700ce037c6c3822d0576364c0ad80e101c630b415f8627053e021c05590471b42420c6cd84270d461c840ad80ab005a431c18b8d8d05d6166c980508381be361c116829f0576364c2af8d97208e3684010802720a9411e033815b010e02ac0108027086a1a8c3908db90182366c0ad80ab087a411c6cf4db98386153c673455f81be08b407080e3185a0afc3138121005e157c96283a3088e13ba2b2c55f0aca189a116c0e301c200b411681b68a9f06fc99a42b187be0bac9b6422d985a04a4326854f0c4d02ae1108db91b4200b49d180ab0aaa06da055c27d053e36e46d0822d274602ac61681bf1b1e088c1138d8d1b26166c15d82bd0562189c6c28d9101ce)) (q (ReplayFast.packedGroup 6 0x36346c582a12012414481086f70d0a09340fb8d89039a03a6673813d00fa0edc1d88d951b2e039e19f8da881cb01a40358ce70db63612059c5f9087e03942a081d10aaa154c6738d8b1b2e15dc23481cf1b2236741d8813d016636542028d99085a0cf41c587390d1e01ec0e38eb6816700f419b813d016601ec6c2868500d61cbc9ca80130715039621f85fc815b0cf4218872f071615146c5806701164e6c6c7933526fa366c39f872500da058c6cf843d25261ea46c640ab9da215042f44013800200a400c802b012636642168d970aa60f1c712400d8aaa17a2000c0011b2e004c6c3800d086610b422c8d9e801b0084013800d1b3e039c07480e7001a367c01080131b0e42cc6cd80011b2e02b46c580e50156005415840e781ce02b46c5800d1b3e004c6c381dd1b0a02ac06784e31b32022c08b811f1b42091c6c9815f2129047e08b80131b0e00346cf84e31b32039c0568d8b0002365c0ee8d850156151400490a11b26163411f8d8c822f02fc073800d1b3e07746c280cf01524e2c9be8d9b1b1e045c11d8235023e36846c686b10e82004c6c380011b2e138c3d48d98815b07746c280011b2e4d7c00a8ce7015a08dc6c7937d03ba36141218d9302be08f46c680890156051a056c00d1b3e008401380ad01d33ebc6d040ad815a070c67380010a9e365a073c0011b2e07749af8d84815b00346cf8021004e02b2072c021004e4e2c056c0c1087a366a006c0ad1b160c640098d8701d2003414f802d015a362c12181b7185a039c072855d22c636340448da10a8207746c281610002365c03180ab00421a946dc87391b361e9c8198d98801b02b46c580e9048607746c281610002365c25380131b0e039c07280ab019e00b461690eb0d721ce418c904f0112022c0068d8d1b320e4417d854102e606dc2cf82bd0c4d03a60568d8b0632364c0d680011b2e033c0ee8d8501d243ac35c87390d6602b46c58161094e004c6c380e500c602ac016904f26d200346c68391047a150411681b71b42469433688ba835b02b46b140e9815a15946c540ad835a363c0008d97082a36842a280ad0002365c0ee8d85019e08d411c8d8d1b260a9c2af90ea815b07746c280ad038a03a2056c0011b2e10546d0854503ba36140b084a7015602b220ac1ad1b1e07746c281610002365c25380ab019e08ec20a822d038a413a116c0131b0e00b4044808b1b1a08b46cc41ad835a4d72193c59d260106b69be81dd1b0a05840008d97094e004c6c380ab005a02b42a28da1035a02240458d8d1b320904116c59d029207ca0d6c1dd1b0a02ac0b080011b2e129c0a3c0cf23821cca056d16125860e42009c0270026363c056802126fa051a009c0131b420084013823b082a051e06080131b4207746c28159010e00046cb80630156108c222844b087e1a946cc8d9f1b361ce419e84a720d60e22056c0131b4202b46c581dd1b0a056405580cf048e09046c98d8d05da08b40a34013815a362c0ee8d8502b200046cb80ab0a8a10d400983271b1e4df434d82a7035a364a193c0130002365c0568d8b0a8a07746c282351b1a4d7c9c140138002365c0568d8b0a8a07746c2801326fa03a46c781c5854e0a941938d92802700046cb8435015a362c2a281dd1b0a0564043806301561a8c352900f0e721a6c0e28d8f0b36008c6738013000a0e440899002838b07746c280ad1b161a6c1528d910002365c21a81590156021c03186a3201e15140e28ea51b111a6e0008d97086a07746c281590156021c0568d8b0a8a1eea074c0011b2e07746c280cf0042009c9c580c11b3610f421c8d9f11fa3662056c31902821adc07481dd1b0a1a6c1218d93015a1ad234dc08703ba36140ac80ab02821adc07480011b2e033c01681b7053e1a6a074c0011b2e077401684351b4209140db827d090603a235bc31903ba36140ac80870002365c03180ab0aaa36840e18435038206f4673873f1b223624342813120350c669be83188d6b00046cb81dd1b0a021c0ac80cf01561a6e9af904e8acb07746c280ad8546478a000c001272207746c280ad054a3644229c2a71a1106b611c823f1b1e36349be8e008237364c8b58d8c822f07746c28021004e446c6c9909f054e362a000c02f022e0e742b2802f022e0e741d281dd1b0a0084013844d271600046cf811b19ce47040d680b102be05646c98d87114a363c1e18d9524da1a3c3ac85d308a6138c73545d38bda17cc8838da08ac700f471e845989c636620d6c02f022e0e8c0ee811b19ce47049c5839d074a127c6c280cf2032046208dc02f022e1a6a000d38b005e045c1ce81dd1b0a058421480010796339a000c02f022e0e741d283a3093e07746c280ab019e046c08c87331f7a0004942411b83ba470208bc1dd1b0a02ac0678423088e110421d8d9f1b32366c0b0808b2716045c2b18732822f07746c284470f32367a056c1dd1b0a02ac06780ad0846111c220843b1b3e36646cd816101164e2c3cc904e815b4d7408b8d8f26fa00bc056839d0a820e6c0ee80ab2382046c7de926b2721045e08b8d9b005e02b41cd8021004e11649ca937e822f00bc056839d0a820e6c0ee80ab2716367400a8ce7022e046c8e083b91b1e1adc7de85d3201e1a2c6c58077000a06b208bc02f015a0e6c6ce81dd02363ef48e083b90d161a72056c1dd074a) (ReplayFast.packedGroup 6 0xa841584035817a092c00a8ce7006a09146d080ad1b36071499a8d96838b02b46cd8035047a363411080bf017a005467392a11b2a00f41da81c4815b00d405e822b074a08f46c680890486364c1228da104424df400a8ce7078e0f346cb8d95086a00f403c90850d0a058c0ad80ad1b3e11646c3422b806a08f46c682451b4202f41158d970ab21f9c11b8d98845700d411e8d8d0112090c6c982451b42088405e937d002a339c0308435045608ec6cc89cb068210142c5928906f64d2402e86a31b121b9c46d423b806a08f46c682451b4202f411bd37d049616340de92cc845700d411e8d8d044202f400a8ce71b2a00f41d581c5a6fa005467381bd00f2362434681f7213902ce20a85d5139500d603680b31b3640d46cc81c5006a365a0e2c0b31b3601b421d80c1005615641e39134806b02cc6cd806d038a367c21e92931b1a00346d0858d001a368421e80bd002a339c7c080352021071600a8ce71f0210b404580b31b3602f49be801519ce00346d08229038a3b0484241c5800207140b09374835307d412840b38166365c05e824b037a362400a8ce7007608e434686f9266a36849be871f0bda08ac0d48d8c8457088c9ac41a980da02f4125801519ce4d8c94940b3817a4df400a8ce70ab206f40598d891b3e00ec21481a91b4217cc15d41a9817a005467381bd1b121564224824f0b0a08da05ec1a91b36363c05e806f0456071c0df8d891b1608ec342902126f23a946c68da10892426a11dc01519ce00ec9c7935a8353363c0df8d8b017a10ec037909b1b1a073c12d8d910f3e023c6c3911f273102f69c981a90c0202f46cb801519ce08ec6cc84151b2a0eac6cb80bd0352180411d8d99082a365419b800d056a368220ac3cd06331014234423b9b2e06a40068da1067a08ec15acfbb270908ee00a8ff8835302f46cb822b1b3606a46cc823b1b1a024484d909f1b1601ac6c2801519ce0ad49d08682856b057c9cc42b19e8a364211dc1a91b32365c6cd9393045600546739041211506a66cd823b017a024c84f8d8b1b2e08ac0d48da105624a2c6c642b1884e005467383af2716469a11dc0bd0126427c6c58d9b1b2e17ec6d081a9846206a205ecd97045602f20d4c01519ce4e2c9a540bd817e02f405c801519ce071c0df8d891b1600ec0d48da11d4a1b7481087390d0a08e46cd90ad0872367c6cc935723bd08e61d7935a83530054673803b000200342258d9b1b3e4e2c1c783af265e0a7c0d4422b845608ec6cb422b839e15041158d9b0c020f1c8e98fa325fe1f9c20f91e90d2108ae00a8ce7038e362401d81bf1b1615041158423088211246cc8da104620ad411c8d95067e14041cf4239889a0ed47358e3d06724d6c2e186850e4a0f6a115c06f002a339c0e38d89007606fc6c58165039e36442a08001225a426c6ca8d8d076a0224115935b0d0a40846d781a5253a364c14f8d850472049c25982370562367a11dc1bf1b16096c11d8d9b002a339c0e38d890076073c6c883af26b61a148108daf27310aee15d8d9c857f0f1c6cb42bb877244a49ad42b5888e11046cf8d9901160ac61e18d951b3a0e9400a8ce710321d4a11bc06f046e030211dc541001a36842a28d9708761e7c1e3823780560e720d4c1a900764dda116d3711b09077621383a721ad047e6cb8d8b023e36240ee8da1269a4d7208fc22500ce4e2c211800126a23684222844b1b32367c045833d20d6047c351873f208a403c342904307124cbc14f84f9269d047e00081611b0a00549ab8ce725221cdc39c900f0d1e047c27c41dd84964d849b941c582c2058c9bd40b3837e36741dc844700c230b46c780b30746127c25984ad1b0a470434e86850d121abc0e281b7057e0a7c6c3811d02be364c2e98563254236520e2d38b048608f41228d931b1a36840af8089273902ce19f8d95007a0d1c6cc8d9d0772111c9c580791c7a17cc6d08245016506b615d8126828f08949be80010d12414403e855b2382047e14f8122822f0cfc9be84570be636a46d040e99b2a00f41dc85d31c7a3664347868d0df208949be87e7258a127c27a8d9f096603946c985d304a903966c2815f212d02ce34787590d0a1c94212912d1b2a470c01e8e3d067242ac1ed85ed25023682058c3b1076e365c7d18d948157145429f4035807608a49be888700f2362c342806d0dbe08a446d88871b1a4a4c6c5400d8166363c0068d9d26fa17e421f80b1006a363434286df01ca362c12280aa806b0054673843f000230b4074807d00f2470401a803d0076048c0928d951b120ad415783cd0a7a467488440e9876e0ec46ca8d970aa644b2072c0012042402414f812308a63612058c01519ce0b342fc843f01220904985912300de000c6c28d971b3a4704252807d21524a446cc8e050b3a15044e58e7a801b02cc6c7937d0bf210fc6c8800d074a0f4c1e383cd19ce365c6ce8d95027a01f419b81170d0a1b7c39790210156362c0748d8d01224c2c89180e51b0a02c494b40e9887e0004804929d053e36140939123093e004c1c440ab80da155494981bd0bca36346c4858b11b500360598d911b1e17e421f8d9d022e03a406080911b1a02ac0068d8a81d33674034806b00de339c8e08d9707621f62055cd911b3a045c9be85f9087e02ac8108685002a03a208bd37d0442091c12082451b26))) (q (q (ReplayFast.packedGroup 6 0x35a41fb8d668abb217c751455b812a269c73c81fd1d15154604a81f91ba9153e00e802d0209148e5548aa306ae2a9227cc90f09f203c407b893489f325dc0778ac089ef034c35444f58756456494844ef80c20894801428183b20a02256c0dd1f250bbe2c891f105dd116618784538b6e4c621efc05301450f7607782cf027e2914416434b86960e7a1c1c5af24250c5e3098800858b00c40f581f104821fd215fc5b50cc90aee18d91a101be416215ac5d9221d0ac61b8849a855f0c3493d8059254d094e18881912549093e186827124f60b6c82d423d805e007c081423b847603c407989c4847727fc0778ac4846f024c22180c0845b08b40fc81fb1dc60fec773422d845a07f479283fb1e5108b676a83fb1db108ae51080ef15cd07a63318332838b118c2104147a4ae00340a38e0b0272344a0a3c133025e33fa08fc61d0c4a0b1208dc62b0af1045e0ec8dd4821f098c19940e99b4a0ed46b940e5860e052a05ec51b0a2a162205ac085044607e412940b384d6060c99181d90be2053414640b18c5e4982056c5bb0a7d01f60ec931080e716c40f385a6806b00cc29181e9002b0fa4892400f8c46186c161400d80e604d409e8b8880170c349534009867246ca002c5e10bd211142d34001802a339c05e80051b2e00246cd8001089236840058d9d07721542005c00b000a365c00084471b3e058c6c98015246a339a000c01519ce00048e080051b2e02f401a8d8b001600046c2815f1b2605646c3808f00de05846cf91051b4200246cd85f322d63634112937d001a1a1434690210df24a749ac8d9103963622000c00f00020492006c00f0012366c0028d97002a339c05e937d001a01f46ca83a500270cfc1cd400f8012366c0028d9700de005467380bd006a362c9be800f1b2645ac6c680130a823b4481086851b3a1ddc8774013801e364c00580091b3600146cb801519ce02f401a8d8b26fa004c6c281611b3e36748e083b900fa44b40744013801e364c24f80091b36004c0028d97006a362c05e937d002a339c2598d9d1b3e1ddc1dc8a7b028e36643ab8451022e470a007c00b000a365c0af81630459002e0048d9b002600146cb806f017a00d46c58225002a339c9be8001016236340078d95007a0ed400690850d0a022c00590211b320694220829f22d6043c6c9400f8162363404880091b36004c0028d9700de02f401a8d8b044a0054673937d00c20cfc056904501163664220916b0182364c12080b30a82003c3f083a51f6102ce0028d9701163664220912c815b02c46c680910012366c0028d9700de02f405680b3073a45ac060839b1b26090400740b3802a339c03080bd26fa00d46c58225000a365c2208d99088e367c8ee86f30012366c22490911b4102c60048d9b002600146cb80bd006a362c112801519ce4df403080891c0241142a08689001a365419f80ad1c2a02d46d040ad802a339c05e80351b160e940a3400d807a0ed49ad4009801a00146cb843b00de005467380bd006a362c9be80b101ca45ac6c6811b0a823e8c6ca803d00121d0c344905100ea02b48044009816600146cb843b023615041ce8335001236646d0806f016203948b587ab1b19046e0048d991b4200146cb843b00de02cc05880e522d636342c680351b16004c05e82251da21b5436e87410e46173c2f6846907e60f72058c0091b32022c0028d970876004c03780bd006a362c112937d0162380408f811a816302f401a8d8b044a4df40048d99011600546738013000a365c21d84ef0a8202c46ce411f802602f401a8d8b044a4df400087bb053e043e153937481cb364c0b184f68167001415f4009800a365c08780051b2e15041e38da10166364c0028d971f62004c05e937d006a362c112849f001236146ce84af068e10ec00a8ce7185a1ee4072926b0ee638fa072c01519ce000409e8123055e3642059c0051b2e10ec037801519ce02f401a8d8b22d636341e387e70a8202cc7688d95204200f43429287076e3672009c0e50026366a087c3c70fcd03960878d9f017a00d46c5822526fa0054673811f01ca364c0028d9700de10ac2128da11b32024c8824013800a365c0098da1086236649bf8169878e3ec2009c10f1b3e02f401a8d8b044a4df400a8ce7023e03946c980051b2e01bc0099104823f00146cb8001024a12cc6cf810f885210dc08f8d9a815b0a7c000810f26e900160028d9b015a047e0068da0815b005467380bd006a362c112937d062d00161c180bd006a362c112801519ce4df49a6811f075e109c6d0867f0a8202b46c68091048203040358d8502d2001404587c31b321614702400580c21cfc82290850d3e1a14828800500fa044c0d2416982be07146c940ad806a362c00a8ce7017a0894213937d075e19fc2a0934d1b420e0c08f80ad1b26091c0b481c51b0a448c0498d99067a17ac0a3858b0e860f7a0e2c247185a05640b08d871b3e023c88380c10bee340c3324169806a362c0b48089084e005467383af017a08949be806100021cfc822869f0d0a414424f807d034a044c9cf40ad806a362c0b48089084e005467383af017a08949be8061000202b4822869f20a2127c0d282a7273d02b6213801519ce0ebc05e80351b160894000815f1b0a02b40d286dd20421a149438007024a127c89e40ad82be361401a8d8b053e) (ReplayFast.packedGroup 6 0x2afc1a88ab29b0f361c6f780cd1bc1361e06280c71e79361623d8fb09ae3025c0004d6983ee370a6b2c6711721351e042808b1b81342e685867311e323e44784d0b91f223fa17fc30b05fd29ce7cb849a945728ac9124a698ce62fda532c6710cea2ed2240c483090200ca42fcf6f0be63cfa2aec85f0aba36c41fd8eae941f16f40e24457885617cc22b40ad8a2a02b24d8c4d50992261249cc4c51df9244e222928290570244415487b810e4232407c4a301a90be617c92528db70ebc70145738186221a258c30705fd113e0a79184845b0a94407420788f612ea003c141000e13c4034820709d613a445d809307d2188486685a30b5608b21d1c67313a508b628283d30db5001e194806902823cbc1928207045a001c18f8dbb0182494431090bf0f3108b618e80c1238a1894928420787da33fa003c1411e5e04a4192832b1a8e0ca42c58321017e088411f82470486173c94491511ae216c42d585970b520fbc003862508ea137c14c81cd040e24041168ddf1e5a07f476e422d845a37a40fb8dcc845b07e40fd8eea840f00047118e372126390a003d15102823cbc27485030932001c028804f053a0e8c1168673040e113c6848a77136a28fc255892a845b15cc2ad80630dca12c411646e58476244c07b89388ae7249c4d88a3b095629ca227ce2d1c7217cc71a43a3809e01448a88fe90ae60e8c22783a5141e156c6e58063045a04bc8c1444f8dca21ec2588a6d14ca2954530844f14d112c60008dcb0962386c1d98e3490f724042ad8dcb233e04bc8a346e592ba291c43d8aa513c203bc11640079f82161c1e581cd053a3fa46b280071ad219c43728d0a800f001c33884c50d69165e310859709d935c6123823f1b09351e194804d064a351c6b84d85a2f64a3a6b8cd71004a125a6b8c04d039a4462372c2d3147e2c8458586e5165135a633889d705a6245a6b2cd651acf28943398a209acb35943398b3b134612ac5f64d65966e267c2558be89ac72fa46a5c67317d9351e23a8483020908b600080870ab6386c11681591c6a38b471c842b1e81342670d8000946728cc16a892a9a0728f48ed8a3099ff13f42754ce780aa0282361c31103220a72003cf6f1dde3da47af80071e1d0e46361839088330d5c3e391328817107420584188f4703dc23683570f45223e11e888e815b06540564c2d916e142480948b78a1222da5c7c9750c4246525c4c3870c82198c3bd87830f0e1cf4373921d07751fee3fd906c96b717fc81b902c95cb006497a4ae3876e0ea46824ae1811a0852501ca03099e27aa4d2c207134a280c0778ac8958b009c0814ac1a4c63f9c7784aa98bbe455248cc0b724122462551c05d0a7a434253dc189032600ca48cc651204a246252dc473092d2916522932901e203bc5634a4592fa245407b893a920b24148ce422b8456267a25cc47b0972139a4f7c1bf02e6085225cc47b021a452c25c49cb9f2a06dc122928892db124c75c869a926b3ae4146490f82963cba482d13f1e5d1916582864516750aee13e82ba882b10e420a48fd818a41f247dc30f22d923ae21590aa918710b490747758c2a1dd245dc06922d52286213938690db16f405848598b6a4c3240cc0c325b11f8613190b8806f00dc98147d9825e4a6a3e6c4a1253118ce32a86328e8f16dc3a347c388e64c523dec08d26491eee13e92308f5716ac91145738c8e15ca3d4c23124dd1e9e00d8e0e8f4b18bc91c46338c662e3a3a3c30f0e8d1e7e2c5814e8f3b16d479346dd9f62352c20e427f860e09fa0eece0d1a8e23aa0d4c103020e016c0aa40d582b20352011c1f925e5001e0b2802320421a1436e87390a8a10d40ee8f590f3a37c40d483a50716001c11c83d11aad1e760b2802320421a1411880410472355c81481d11e7d06a60b280230dba1ce42a281dd1eb2414437b823102fe06843cf8f67081a1e7479f81d5019a17cc0d493168f3f059401186dd0e7215148458e311aad1e762a28ea520421a143ce800704721e7a3cec5451d4a1b7439c879d0f3f07446ab431988720c62191c3230cc91676120859d22e11ade11886b68f33187470840e981d236941d883ad075235a2074c0e90f320edc1d98d708f333de41dc8d6481d303a47bd4777a40a3d723bac61b0c460d2a3b9c33f20551cde0a084ec8e431c8439b8ae08ea709bc8fd471f8e3e23ea2f3c44b0bcd1d160da90608e6f19cc5724723899a2dea352c6a5092d1c86839858315c51c7e8f787608dcf14242a346e586ae11b4078886c81d303a47c446df8b760c3c12f9156821f0c3c08746db88d21412362c52b10b21a6a361c6c31802172c60246c38b8a171c5fe43919806302c2e18c088347021403080c324350476061803700ea1a14357872f010a01840b08433013a129c8018011023a068c1c846c18592048a35bc4350a8a3f1a35acbbf09a62622354c5a70b4209042f4455b8ab6269c6d346a593de1412351c4bd01ae398a34ec11307b91a6e135828c8d234764446468383aa19fe12181b68c230c3417382970c3e1972055c5ad015517f613787a48bf7010c1ac92c9013517960c1877d0dfe178e4b6852a8ba7060c3be86ff0bc614aa2e7c0150c424aea2cfc47514b5166e7668eed054e39f22c8c5090c8218422bcc26b0f99159623a83e91dee126a2b1c06f2465002621880088abf)) (q (ReplayFast.packedGroup 6 0xace13882b3024a035c14c47bb82021eea515c461018127ae9898498926b1f0c1bd8a5a90eb13545bb46b58d6a211626284cd12fd1c5623a87148fd313ec84347bb81fe00ca3d1c67520f11c56316877f21bd0ffe18d82e107fd147e138800b0a3e035c163470b8f7648f2364c46d01ee24d424746bb95a628aa28fca6f24f511f623e851e8b9f0c24172883084e709cc1838fcb05ca065c7e9812d01b20412154c27305ca4992058cb07027e2bfc59f826f172a0c5431f8b7f01621164482896714a22dd408982a9155a0b3c81e8a3885532cfc05889e908b2294423a862d061a466c40e92d7171a076498887190dda1e4c43a8202816327a4137831516d602c455687e905522944539828d0dfa1c4c82b90f90282075c0ec8f2f171a173c2ea87a2855302c455682a90d4b0b3c4b342a9861e16dc33286150c26185c0588aad04de0c5431f92b70dfa1c1c3df87090e260aa482b90f9034205040eb8f2f09d21f845ba84f102fe11b42c8866f108a2e1c2e088b3171902c6317830d057e02c440e8b6114a22e340ec850b26221c5c3bc913287cb1c4c87c413f827e36bc169867112d104fe338813e85e311cc352919c827f36bc5838b410e2a04fc178890516ed0bc62668968827f27ac1788313027e46746e280eb02a21b2438083e50e1504fe178831313d62ddc8d6896901d6375c08986bb027d375e37f882f0e17373455742f193d62d04385919d1b8a03ac17891f90e351c2e5a089eb16ee09bc4b491fb02261c2c37f882f155e0b940948e988e2b2db45c087151ba7134c4b4471593d62db438a831312d203c46e68aaf256e1c143b18dd31fd62dda6e9cdc51581373618693208e2b2db44f586390e2a2e5a3aec4fb040d1c5637f87150eba4adc1788aaf1b8a18bc1868b771fae0afc5b14dc582823cba6e0c1b3064121d60bf916910ea0f5c7144db984be4af47ce4db185ca1b0a583d1cb160d36be3388b008bbf19c45c045dd8bba177c06048b391664552447c88f13f136a68f281f08e6f0f5c39b4ceb81de1fea2adc55b026633aa6d3ce9b0bde3a5a6d2c77b0f1a29626d0c625092d367e466849899ef4c3c0d4455d84d6292216fc55d05be04c4553caa719ee0fdc1fa8dea99ef3d541fd8dec85bf0b7c73483f507f633da553cdef1eca0fe47ab492d955a24b42668aa694e729cc5564d9d804a0752539c18314a1241e45c89068537153c14d4003800629ca415c00310552ace0018ab28903000c2404a2b800628aa4e1c003138529ee0018a7a84ff000c13f49198006246211bc003046d12b600184ac8a3b000c28e451f8006147a15ac0030569238600188e09b37000c9514d9980064e526cac00321991f6e00187da8a2f000c28b4d8b8006429a12cc00304b133ce00190549063000c4184ba5800649625cfc0031bb9206e001881a96df000c9084937800624da5aec00317492b4e001920894df000c56949d18006426a4adc00322d524fe00191c4914b000c45249118006457a476c0032209237e00190ac91b3000c7f240c18006030246ac0031f3100ce0018032919b000c7cb48c78f1e1e2245cc0f701e224b245ac35712b522ce7d885668f472d845ba8b8713d2190428487a2913b07641774897a18613aa442c5c1174510062008b96910716f4772488185aa0b4449f486585a62e5a430c0950835213628d9254806b0d8c1b8803485f7000c95d918b07d216ac17d91050b49211e0f3891100e520a61ba8dc50935208e05291e700a6126a405c0a523ce01540554015802a0bec95d40158b5e0fa400a85a50a36441a402d18b0c420fa400a92e309d51fbe5b58a9516fd00d6001837b2576052401a47eb87ae433a2b0c0030ac11fa69988b6a8f4b000c5b746638cc64722241c3e9231613ac241814a8b37000c0468a2f00663e5c2b9c363092d157e1ef810321a6041a20cd22f02490b7e2af8cf284a7143c5ae422d8b3608b473b8e7e817708c42b9406f866e3eea036c5af233501ae2da931880d316c42d1401789a603c420c40038006161447685870007000c03780170b0601a433882d30fdd01a600b829f00de220400182cd0176211c317830d23fe0afc3f48321112e201441185710af604b404b88d9118e03ac45b80219b2e055a00bc25300de005c2c18860802f005c7fb87ea802f01b4001806b00d2008400b8103001901b60358003059a01b493f879905be49d43d288b484a701bc00186710fde219416a884d1f6a49ec12992ab0c5e0c34005880b11be05fc41488cd057e03ac446889d0f06217604b86cd02ad01be03788ed1fee2174432406f80de23b23f4c06d00d2097c6c5406f9102000c166806f00d647a43f488830996044c442857514de2352442c06f00d619cc2ba8a6f11bd220e459867311711c7e1aa85090e3d211e4e88846910346f444088828007000c6cc8b9f0ce222146ca8d998b0e000c440c583110219cc4424d978ef21b225cfcb9f1b2b16144764d9399d6372c099855a9b23408434292869b1f109c1c447e98fd219cc3f74d8d815201da6c5c19103a936262528f0e916b01bc035806911061fac45a88d909960e1c6b981311d592176339885c852714241c38529107e0a4a058c5b7016102ce3bd87850e261bc438380b293b306f44ec4abf8b42169c12092e4938718ac4e18f469567023c06045238a46) (q (ReplayFast.packedGroup 6 0x22bc32e861f0c8e467c14c85e100b20414017839f039a0a045c28e9b1ec6356c252813312bd0a0614087c91ab50a062e28f530b96130c5f0424f85022c1c172824e8a9f19cc59d424f8a9e0a041278af68f5f002c4b5864f2361093e186856b0f5e09c4327824f036a29ca3d7c8af1d3212343d78bbd02262c52246c48d12f91ebe3ea81130f5d1f564ea8923164d1ebe504892317b91af66d88f588a9f0a041728af717a6267c51080f11ca2153c18687af04e62a345aa81f10fa90a062ba82810d7a0b9c76088af0bc22e0c74d889d9f521e340898fa48f1b19cc580428185021af2246c78d08da123433989908f1b19cc4c4478b8a1e170c76a42818aea15f41738ec1115e0aa4139878b0f1a2274140867317bd22762be846d16f612343398b288f1b231c4c48921128a0c544a8478b85ce0aa413985751d8222bc3c6889d12862c345df8b47062a09bc3c54943822625da44ec5e11dca3aec74d478d85ce0aa4139897f1286253c18a826f11390a06472877b0f1a248c50289a90502276a491c0f10f8d24864c08921128a254428785c31c7d231e236848d1d72248c4c588c712a51e2e173857505522ee43c58a6092ef2c445768a3504a6231e4638280913b0b9c2ba82a912ee247c3c5c50f0b86227235ecec10f1625944f38afd16e62da440680f102261af23c5cec11dce1e2c503898501e215f45ed87c786aa1f1c472478b9d823b9c17388af1dd61e2c4e981130aea288c2f08a170b963a6a3c5cec11dce3bac40687610f1615d42be846d091a2fe45f78eed8c7a4882775c46d0afa12344c64ee797762f544bd82e7115e2c4c08985751dcb17847a98e9a9dc7123c3b086ed0ce62edc5489229012e08026a5c46d1a953b760ec8a6a8f930edc1d88f5b17523d8a118cf6f1aae3cfc7878df1046203243e4911c9db348041d38d509dab0e1c8524297852e0a6402c8faa95ef0e4457b4db19aae0eac7af4da19b4221a2479c64b04e249ec173830d049e06f4539486591e60a72154c30d04be36c4154819110ca4462767c67313393b06173830d24f6002c138864b12d6035c82f4a2797be13344c8478f8efa1e3c45e8a2717453ae64c6825313152e6623a8b99068213b275bc5071f153abe0bf82028c17182c2484e43a28a390a10ec5b70122023410e821a9d470c3c98c4e2383ee23e26e2c50b0a522ad655a86809a8f0dbc24e46e189921b825ccc475246e3562243c48711792d0e0eb93108dcb15ac0ca85bb0afe2a7211dc6e5047625ea57bc5e11edd241e32684731c4522e645c890713712a7610b821f1f2a4af2322c07115391446312851088af033422b46378c6e1912011c0c3004520be167882e9587119456148478616211a514c0871a8d27be23b8af68d3f019c34f498382da4c123aac4250ea902d606280b489df0324277496b84e228a2418c309106113d601e84f48aa3092c2a844f7827213da262c4c5260d23e6064931a910f08c444342538c82094a479c05b223122be95c812704ee46623d7c2a904be0b9436181910aee219488c86f585ca1b0c08082a904be1bd43d7489b89aa13244c1431186a62e6209fc13f055204fc0c8857705ca36c412f88650dea06441728db104be21942bb83110f5e4462432c053009a27bc0ea47af84be36c4172819102021ebc05189ee8deb064437a81730f5f06447e081d48f4f2b4c1f885fda27e37122e7c6751271147e1aa835312d504fe2b58571027d11c6156849685bb133c26a897e856719c435a422f86aa0d4c5a1413f827e193c13881b505ba0b1c186927b0f4e09c432782dd036a0b0c163830d056623e428f413f827e19d42bb91cb113637e432a86711fd2268459c886517f104fe3fc846f061a04fc98c85cf1bee16fa09fce3d0cea37e42a08655027e19c462a89a117d62d5c4798b3917f223dc285826f05a6196c3d887af0efa17f43ff88bd08e20124117413f8caa26c42bb813e90cb22bc432489b899e13544bd451fa4f6062c157800b095a0abc138864f05ba06d4161851f0a3a0e5c44d92fb20ed3a5e32a84991d55144613a87bb05622dba237c2e5061a189423c84770f490ab61b683610f76367a117c709022647ec1568165045e069c36a867b0a2211bc34042f384de0bca731d14f1cc5083610680a48e470b4c3914e93824e4ae423c84989d17055443e8475231a38e41b083f0927324e45dd84d313092c6631b86391631353e74981331a9d39fe112913a9cfb040c0198361000539ee00e818924ed39e618785b722fa1f8258dc635163539de5e384d3132139a65e684d3132d398e83484be85f30be4721d13f05310e4e326839308e61a8c8ce491b9236250214dc2750535370e0c180971b8538fe137889c963718dc31c8b1a9c7b13ec178464981ee192271ccad3235938de8ce823d1269270e2de93188a27144c32684730f86296c1b389c29c6b2a5c16a89489c670d9c13a87ba9c47467449a83970d45386e08380009c2346c40824e0f88fe377a701c4791bd9380632a8fe89beb4aac78d4ded8336063401946bb863e0b021b2c3650d7537ae22585049bd318ac28a91d69bbf19449274ddd93f2053a6ebc45d018113162628bb9099a25da262c4d3098a260257ac30706362bd26e2cd5908862b4a6d7d271058105ee0bd85a4968312749688d5895a711d477b4a73858e) (ReplayFast.packedGroup 6 0x7b40f880bf10610b7e2c481bd12a50a6e2df919a831f063c1b3824e85031bd4088424f96de0a02088c11105ca0c343bb81cd022104de40d8fdf1b2a16a2088c137140a044208ece910f663a32088c98105ca04dc1868111023a49ec14d886514c202ac2c4411d82222604172824f026e0c340cc8197031606443ba811d109a1ebc48d80a51fb2251447983330cfe257c16f8acd0176260c4bb8d551aa6354402f8cf092ef25dc09a8d191a2e017c67449839ad633ec1fd8d7c928b04440cc858892371ebc0cc8191026e0b940cb818b023a3f6a3facd3b1a6604d468740bb8b4e1fd448d81331d2a36ac05d8e9a923737c47af80bb1edd1fd609e81311d5a3ad405d8db48b4f169c78781331d05169e09e81311d0d04761bb837d068216bc3fa802f0a42169c120811c909b04dc17289810222065c0c887750f5e03a23bacfb1073e0e848ea8775005e02fc2d085a9020a260c0f447af833204442c4813700da11a47f6861d23191ea63398bba836734dc1d48d34822326041728137061a146c3d7811110d23edc14e81d50c3e44642ac81b30aaa014c277884d064207a2277c5b11f3904462ba81370ad60b940cb818b032213bc0888b0689df146c1bb837d068216bc892802f155204760f581050259044608881910316065c09b898105ca03a47d8851b0c5e154c2ab91550b52384494f81e8822306440c58197026e146c3d787f9061a15ac2ba8eab0a822604172824f00da02941bb846906661774211843d087210ec2d488d3160e28a40de878b0d7a04740888d731a3e35ec6c18d81128a129c3d4411d823a089450b84ef19f6347c152891a89df0eac01e8ecb1f1e0574277498185ca04dc186826504be071c93d829b10ca21a47db829d0156187c311924b2232007c4d789810c2216224c0c7f90aea02c407481bf130126be7d889af0b510fae0d983eb018243540f44a618aea1a0a1f5c5dd036645541f580c0946b28d469c83b71e2d28d61dc83b31a69285e76490271d4d28162d5919a93cb18bc33249db9ebe341c6ab49d39e120ebc78649a9800a168a10cc24103d504de1868219026e0b943bb4137861a086414d927b026e0b944ccc2650ae21a0a4c3cd311df60ebc77c448d80b60df210cd1cd05ca04dc0c885831d561234186862f0506093c1998fd121e615ec2b88197037a09cc17c89870b6a17dc05389990016051c10c80b093330ddc0828027005e0e7c07480b1063e141427e80c0930f0c3409b833304e60be490f85eb088a33fa246c265026d08c643482750d05086613285ed243e08c42da837712a2123410c82a523723ac24a8c9511a75123668f82a50919254678c83b51e3d086610c82d70e221a2c88e8dd9076a376a3eacecd1b9e07ec77f478b8f1634ea08ecd4d1d223d247a6811d1bcd12ae69d8f1d075e3c7a09bc4ab026e1f5462a44ab895604dc3088c5489570b9409b830d0332065c0c881c706663154139813705ca0c3445f865d0aea187c86a895105320e84082802f06fa4c3c278850301d227945b88b6709562bea4a8cecf13311ebe16d87ae826f04dc09f82e52556093c391c6750ce22ce45f58723134122be6e5889d8cea19c4547478b9e320eac78e448d85ae08643868d1121963492154c0c9044a093437b868920a249a209fc655027e1622127c30d115e09c414b4137826e093c166830d12a221a4898829d04ce446475588af009a0aa42b5848d0bc20e4475a81311b0512364b3899f130e25f44ca864108da1e2a154c24f059a0c344a8829d2232014c026805b003e44c445781371d560aa407587f910d2188c30f8fb70b1202c4246889d03aa3704199489d8b12092c0df898101d23ec416f841b17362ecc6a5889c9303366487a856692a304dc12782cd061a071c0cc8197037a07340c8858904e63aac4a988af0162390c2468333001a4354082802f01ba0df41cd895092a70c34138864f12a60b0a246c48d133d254e138864f14e51ebe186862f0f5d22765cd8bb31dc627ca3e4cd451b0616346bd41378faa15d44a985e1049e0b343e492ff05523f6409b813d026223cc4578611032e06f40508db51d5a3a1c05d8eb4826f093c3e489530c2215d416682a91fb209cc97f85e1038e065c09b850311e60284094931d1302347c6a28d831ae636046a68cfb113a10d40b080b48f9315d44a985e1049e0b343e48fd9027a04c430882a911e622bc1398575061a071c0de833321aa0e847588e911d5a3a1c9a68eb48f9315d44a985e1049e0b3418688bf0c2219740e381bd0322187c199829924e209cc7ec90d5074226043e48d831a7635cc9aa86f69303467c09a8b851a4525de6be81351a39257e5af867316c5254e186824f059a15f42ba82a904e622fc308865d038e065c0e6861d0c3e0ccc14c913f21aa04141d0802f06fa2546074894f8a0613a2088c13102223ab24a2c135054a34ea341c6830665250e317810504ee03747f086269243016c02e829c91fb231c1d883b9223a37f2463c8c7075a33d46a488fd1a81231e6bf8d790b1a350a3eac1cd0c211f266be8d4d1aea360a3ddc673176d1e968e68fc102020a723bbd04d0539191e3bb8ed924323552288c30d08de125c24c836301fe14443d24385870a35541d68d52870b0ec41c242e782ca40e49a142818f760a62127c30d049e3aac45f861105ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ac58d865b0f621d2432a80ab0af618ac32985ad1b66145423a8abf07ae0d3c3388675113a29948678a228ac310fc6f5454b8cea26c45b984cd12c9151e19781d50a6f413424c452b9d8e1f02240cabd2239062e7ea89f506f212040c5438387d20e0c354843f0815100633892ed09a61002290c67105bb0b746e98b6c880319d45ea4017802e134c30284008a0f19d43388fe90a0e144626989a087270e4c48345078cea2f542008a64897f13345f544239222108a052ced7014912b628d88b2895736943ff420d80aa0832238ca75012e2e82211c93708390fbe77b89f9227e13a2148c38705210a6614c92cb1c5104f609e87ee87cf06bc0d8812c81ff03fc5d9439d8c4214841bd849a86c700cc25680d7097508e601d823886bf342470c42498492448a09bc13706010d161e8849686870d1429242198a0e0862186c46524190c2631a86390cea2caa17cc5af26310b9625f8eaa858b24e484442af817e06da156cbed1346044c59d41979336267c2e289a283231f9c0cb803103210a764ae88b512c105ae156829d02d50ab67b88d5d07623dca14ec3b70752357a14cd2c116810a5e8fb8b58852314242a3883f0a5509de5e78edd169104fe29082c5027d0646290819084eb09d41d683b91aed09d66bf83b11f1906665e985c517ad04f609e8199178909ce27d84b8846322348e38bfc843316bc89282190b4106661a88355174d04f61a98355173504d641381d910e504c609881351a9d04c674e8d6102623d4209ac135027a34520cbc39d1c2a1f9c05f817a832316ac3d585a082d735841d58f74825b07ac4d4411d80da161418682e500da18bc08e88930d86002c14e82990ff2065c5b780a1025a06441af846308360d1c0b541918b7e1992096c2e5023a0c3414e8197001604b414c87f916de09dc312818b87de38a208ec30d05ca066408e896b004e0644148829704620c7c06080dd231904760c8806d0b0e062c685811c84630ccc0dc82c0833306440cb818b0ff2047408280dd01b20a440cc806d0c5e15dc2c38f2f0ca6466c4a185970c4d047603682ad02390646186806d05ca18bc7e592a51f6e189430f862304ea46a42388e1100fe064418692a500da0b942bb823083233f2c31282e51f6e0c34952825b23524634060416b839a0f5209fc3e7224903fe1ab8bd280db0b9403681cd00da0c343bb40b586a60d5452a406d85ca02d4186819124f601b43e7862f057e194413884ab14b60d0c49a406d832249ec05a865105ca09c403682c702d60c3400582af036a03fc4b5802f1c1d03fe3178a5b01fe436c1a18e2480db0c3405a927b0ca209c48f4862f02420a5c2398a5b11823ecc470853715ca01b409f8cec83230c34172854b06c60c24199862f016a14440c890f305f2206c27f82f104e616ac1cac2b5243d0be618682e5016a0ccc17c8f2e86c70e540c8839505ca02d418686f508460d8c14c86250c3e09dc25e82e5016a47a40cc8a6f072e16221b1c54b0dea0e5402c830d05ca108c05a91e90332062c25685890c9a0d8a2a5c1c7072b0b9405a83950a231fe4434861f0c4a0c3414e8231203a0d8e1b184bc872b096c172830d053a21a43fc861f0c4a02d480e84bd01820e641ca923b20a50c2618683091a7e1f5a1b1c62f0a220164148818b0a9a0d8a288c55903a908c6186823089570a5c82f447d8c9a14742b3446fa0d217543f34455946a2542211d01d24ba048a1f5c89d1ff90d9e4c6835512f50d8e774847d00650cd67358e5f1cb90b5e48e8a6b09a224a2127c02f06f9069e75891b91a3d04462ef8b7e816b0b9405a40bd9d4a069c1128f4e816b044418687a502220c3405a80bd0b564c620c7d1a1063604de96382c0817b02d4088830d0eea248409b82d724f621a47db829d0ff2187c13a85631c66093c2c480bd031e075205ec589017a06fc2ee856685bf15540ea42d7822204dc0cc82df0ff211bc24c830d0eea24840c88111016a04dc0cc82df0ff2062c127834108de16240e380bd0c5e0a442a591550b5207a446984ec826f18441868775124215f408880b521da4b2c572856108de43c45cf8191038e0ccc8c6813685030e144ed418f837e0faa080cfb123aa208205ac111061a0a0405a927b10d20a7437a82750202466c127818f06c638cc4cc85be831f04446d080b582220a04186862f031e02d437a8197031611bc12782d70b0615c424c82910ca60d0a16cc9d31a650b5e0888281016a1bd408ec46f092d02d60c785ed02220a04186862f05060a7c00582af04e203fc8008455092a22fc035853d21e20dec57283671b3637341328335068a0cfc41a814b24e20c7c31380c126320af421184610bee047405a82d7171a258c2668b7085af278c05d87f51a3604d46a986b71ab502d698e80b50176278a08ec2d7023a226c88a8be6823b4c74255811d016b349c6a28cfb1a9a02d468f42d785b20b5c32c838485af12ac3e4811d9bca144408e86fb02620b5a16cc70d070a0b6438787110dee1a2c463813d11f91c3625587c91bca144416c86fb9ed20ebc7af45118e1a1c3c81086f720121f7c7954455822209c431784970c3a18840de870a816b056405a429b8df611520c7c28102220c343ba805d0f5e1bd40c782810f5e1bd4088851105351ebe3ba853d117e0b7a3bac15502211bd618487d686cf) (ReplayFast.packedGroup 6 0xe4a1b1c01703520b8493d80a71e4219c433a8a65113a370c51143618ca2296c3e1919d06c2040c016802701ae0d8c48c84ff01810e4e6fd8b57134233ac511438f802e06a4170927b020e19c44d284011ca102d6170825f257e0c6c05a89f703a902d612f91511f8213bc10a801d2481005e0d48af524f615c40ba8017016a18cc1c7884f0ce228544c88a2719d62d3a1c7c175035249ec00b80b50ae20e3c2c286330ce21ddc3d28b96816b161471b401783520b8493d8175020e005c3e8858506ee392429186710e19005e0d4838f05c249ec00b858501690e3e13282e10b6e21543f0830f257e39ec18d895b24820ad4230874a816b05d41bb81070ce2269416e8e1d1c9218440c180b5148d005e0d4927b0ce22b2455d89c9002e24f2184c1750f4506a60ba81a906120e4c08e85210a0e19d44998b19131a0e3c5ed8707099a1f72283c52106120cb633a811d065a20c437086710a0d1b8608e892e865b24bc338832d13422ed45118a8f0d871c14077885c8b7f454c90545978dc21c82184c11d0a420bc43e441a98cea06a408e852102ea0c24418892f0ce22fe4283cdf9065a301c59c87030dfa09a43c08dc486131484200811d0a420bc4184438f931a284456a882f16490c26290811d0612196c3d886ff0ce219d4196c9a115d2288c4d58b3885e30bc433a92cf1c690bc616986c28353231c3e481a90a421c8c3e4832d0a4204740d482f1014e467452d87c309fe40740128103004e030412d81d51f2a1bd2196c1a90f920cb477780a71be2010429081750a0e140c7b4872313be196c3d8877d023a127c52d834f0786009445992031ebe0e3c6ab4507823a22fa196c52102ea19542c442f185e20cb20d4c52102ea04740d4432d8ce219d425f41a98a0e18b432a832d0cca16fc3168e3d235a194c0d480d90b2e46c2283c4010a0d1f26290817508020474283c5070f91231e08e889a8a430474290889b8ce2158a0ddc1bb01811d7624c89eb092e4b2c08145218ae214842c2811d08b2041c2db8fc50c2e184c44d8e970eba13ec8a7810c8a4315c42904637893e18da2b9c4770ae5223e221888e900b047486f459b80a6166a3aac3390ea9157e1318e7885f7014c2af401585f6005440246db884e1b6a44dc9df0cb61ec437f85210fc23e54132874722a216142db830f03ea17b408e817508b2199408383770ce2226c4d28c0f188e3134621803d0fea298c73f48bf99ee46b2290c8bf023a05d42c285208f4b1df43d248bf82ea161408e88b313be196c3d8877d0ce21e9645a85d30f4922d655d8adf116e2aba3d2ca870f4a294a459c9df0cb61ec437f867111351e9645b8a5e8a43148471b87a4915f2d7430c90f28f9319c43e48bc69137264450a8ad9105e2ca2449c671157521d61d58cc690d319c44d248659fd21fe614183570a621e1438387f8853311d474585df05321c3a283c6550cea37e4283484d88c2180a41fc74b0b8249e2418c62d104316c47e244bf897e26823fcc9a5051d1c365e389911cee1c32197c32f0c091c8e74987228feb0d5c1a98b6c8fdf0d5c29847df9392025c55d47c9942a192456c44cf899e3fa23d7c08f012613aa3d5c67504751e9e2338a008f4b19c43bbc777099a13244b4477790ea26223bac651026d1bd633a8671151e156c4d041758afe05d22a5c2e1021d062e71c91ad02aa0d043d34175823a062c37a81750eea15ec2a547758ad616ca3a4d1a108ea1c4624c89eb207d1bd6290818b8ad6062a1b5c6710caa1c420c5c36b04be062a28cc279060e0c6c4a3853f0c3623020c5c18b02ea04743ba85b30a3214fc3a486330caa19c497486751bea1bd4976477582ea04743a492ef0caa19d46fa8fe904760b54308474984ca0daa388c6751e363fa43248a228e1f177c24e436b8ad60daa386c0f30c210dae1b5870d0b760c3c10f915d07be49ca386c51906d6062c0ba811d0b6618cc2bd853f0cea19c44d08a2315d21bd65ab82d519d516ce8ce87c308e608f46ef81028a8f0c6c920453f84f20c1c18d883518ba04da28cc2e102e90dae0c5817506d616cc2dd870d05c207a480580a7115d0dae2a3818b02ea18ac29f86230c3614646d9836b061e085c0b9924120cd0dae31585471b6615ec053818b0a7e14641b545478a8e16ec37a45478a72151a386c31b05c207a22a3c57b0316479c4fa862b0cca0c1c1b5c1f1115d062e28a80ab0b5a05d4315818b06d63f143328db30af615ac170847507ce151a37dc2c102963cbc092418b8b5a02ac0c5825f0deb0c3c8ae821e831716b43158515015633f40ba857b0afe15ac6d989f505c20f9c096818b04b601440ea46c38cea38d235bc3cd0a09192607b86118c0e3e1c32d4605856a180a2efc23d0f4d05d60ba85d58b763b120bac57b0afe05d22b3c11d1e4105d62b381750caa38042678b068acf05d408e86750ce22f545da8a2316722ba45c9835104d20b443244175823a05d423a91ad231a05544f589cf17322b4c0a481028ac719544de8e6482eb05d42bf85ad015618ac71e8fd50cca0c1c48741758ad61954329857f0156145408e81751d5618ac1ba92e7235905d62b5857f0af616b4055851519fa18ac0ba89f513961994183812d0316096c028832d03a905d62b586550ca615fc2d6862b0cca11d42b182cd0a8e18ac0ba89ca8ac7)) (q (ReplayFast.packedGroup 6 0x149c1b8803505321c8403981d90b822adc050834f158500d61328acf0c5a20741c985850ae22abc0dc80350aca0d3c5c441b9955e22d455d8353171104de31682791b660c6c1838519026e07a486081b9002d12b633883351466149c166865709de08644c48371127a11d425687890a3a16144b4451d8a4e14740cf802d020646b228ec0170ae201cc4cb85c120090dc623a877f002e11942da83710562014c21044cd836a4642260c059033d0b1e2e58ab6843319443e1919d020600b413e8121033e0b1c00b81b5222616ca01ac4750a4e086443e918b0a0600d2256c77d0bca1e5c905447d87ae102a1ccc9a50ce608ea12cc30f01820964956434da48205cc16143358a4e0b3414f811d0bae12b418783350bda16dc2b88261043a2bd408785b3020e0c7c0608461065a1c346dc8189039a49048c38671134a0afc6238c0f18861ecc6224335895a175c08e86550a4e0b342c48541036a097c95f831f066a16f46dc81cd1d46041c37a80c1126e0e6433889a5251e311c6078c4318a21b6c6274335859a4afc18f811d0caa149c26680b506ee041c8ad834d012602e43e58469066a19d444a434d832606d406084ff0732130428e8a7b08fa0d342ee8f828bcf1fcc16a8850895b175c32a8527059a0c3c39185bd0e6e193c2b881b51b72100437a878f063e24dc28284ad018219942f384470c2a27623c7c1b50c9e1d148d781248eab49c48c847378b7a047432a82cd0b12043c22c81071d5619c44d28c53251d1c8e08e87230ae213ba256c5b110d617742564723802e06242eb86550a4e0b342c48af510aa043c18f855f018207cc230832c8e1b06f40b987e08deb0064015808d01260df420f46498b7a118c95f8505063e13fc32446e1a4a237dc0604649846e244420e4611863639c2304c09115c11766016827b035e48f22ebc585023a13ba2bcc50b0d89147e7248e3b1c5e393c7268e550a3e17cc3aa451f819a03246aa450790ea33420d4c11d113606a226fc3071bee206c6c58332890f11948ba403588ea00d47ed41a9823a06a21b4c46306d2141424b849d09be400420d44018b7a3a8a16ec73722d106a60d484010c5a2004243840105ba19c40d485d70cea141c4928b3916f22a3a283c51f04d2292444e8a430b0a294c49580ef09aa141a28fca3f0aba2bca243c1a905ba19c432a8e411e36119449e85b50b0a487c55785c109aa1e3c5cb4401890e15e416e86710352195458b82691492100453644878af206a416e8671090e275c2eb86751446147c38189a51059121e33884870bb1175e4da8b7913ad15e63388ac9035219c416e8e410caa15e478d851f0f6a175c32d45798caa3c6c2bc85d789a624f22bcc4650b6a196c3d880730a4717043c7448784d218e428592b70c921c0c37e8781090e1a02200c9a5105a3fa428f870285bb06a416e85bd1d460b7429184010ce22f4450f864909a62672200c4010caa19d47f4836b09a62422291c2dd0e423c84200c1a9065f215423282b50e95086623a83e90aca38a41a7802d043214a216ec32f05ba148c5ce81a90c5a19c42d78db3035222742d785d30306100433a87b116ae196c2bc834f14b6127487b90010389148e790832f85ba06a4232832f124a1f5c2da86711d3e102c221823711b218143018b351516176c134818322ee2ffa200c1830c110cbe16e87210c5a06a440e89250fae16d4232832e85bb0b74291889d0ba619d43d88df90802196a291cf2105bb148c33882dd136a29b432484d312550b7633885d303061ec42eb85d90c7209a432d91771cd215bc16e45d9962e1924269894c8baf174c3d8818313ae18e4134865b22ee280c2b78a1a8a4706a43908839084701cc2da83e90bae17642114521861e3e6c24b451f861e16f41318465107d01ce23288390b6a180c20583e111b100561f48073108e188400a41a9823a06a2196c8550e96043c2eb8d9483530cb40d48a64816702cc3ff432d8ae20cb40d4851f065a06a400b817f0a4209a48bb8671175914863388b0a865b224c0d4c6710ac619c429081a90a4618441964645a1e24aca308c01702fe18442b88b2f242a1c0c3c085851bc614c2308d177111a09a43c28707051e03bc4a64523802e05fc32a88650ff22c5c13491770ae22f320d4c6710a4619540d48f1a8a4719d42918585125d148e00b817f0c6a22343c087b50cb62abc26a893c8a4322443388523112219c4290801702fe275c1348287002e05fc38187810a620d3c24b849d08f2016408145218a42148e16889d68a43005c0bf89d704d245dc90a86750e061e0429883570fea27ec2b789fe89230d5c248451f85a20b544a045078c721fea1c9c11d15d206a62b88ade802f06a493d8017072613be79082d525dd0e4e0d48017059a13bc93d817504ca15c41c980a70b0a0d8c166850705aa19c44b4892b122e25c44cb8989070e060c1a980971b8e2ea46e445078caa141c49684c909aa24c2283c6330ce22abc55d8acf116a2b7c1a983870ef61e0c28487870e7a152432283bc89df21543f08747021e0c6c18f80c10146118400e874b056a4902266c3611c6d0e4e0d4838f8ae216141844363909e0b54978429d8a3e0a72184d1410fce1fa200bc363002e0c221b1c38f002e06a4170927b02ea19541b192bf016a0c6c1b08f210ce219d44d08beb099a) (ReplayFast.packedGroup 6 0x15c45f88387142629fc56b898f01de132c0ed80a708462e9a0edc26515ea164c1b8831f03b50a460819271005a0d5a080c1010afe0a421b9c37312510a460808587006a2fdc2c38035045719cc1714219806a4cb2080c2910afa15ac11581071d56291429f81011cce0e0c40580011ffa2c1c6b38097043114fe1c885e11ce50e0e2dc8515070508ae148857d1e360b341488285014e15ac2be822b172a2a445f689a3180628945db8387099603bc21144cd8c5636cc2d6853e84570a14053857d0ad619cc5c88a8d17d2267c510822b18022ecc1c384cb0847025c000823d073e37fa142c57d0ad616e41b784230db627c41cf84cd072217840f882850ce62e545f68c0324520e1c79d428597222a345f48c0116aa30141c38284899b16e41b789f1084614541ab927109390a4601a8ff715ae2fdc3398290884718b46d985af0a7d0dce4b78107148a029c6b8891486af0f9c35d812c85c70a4456c42b5827e00cc6f6837301550a5e2b98b8f1c0625d2148c99105aa2fea142c1d91e7509f63398a0684ef27d40964267a2a614c210acfe702ad064e5e580f714310626312827d13d6040c24c40b5800234240fe8e2c806b00d4293811d016a023c00c8027099a1fb442591a110e6202408180ef026e0c3c12f860920ea05fc2bc88e8826f023400c80910052023c97e8827033e38647098d0905da0cac70f40b5823a00d405a8583031229143169165059a02d42c1811d006a062452283610326099c09b8285046208542c285830ae209dc0778a25143227a45048a1d1782172c1484267859a00d405a81890b060474522819304cd09de4cd825981662452118c9b301de24a20c9c62d0b564a3c07f4189859a02d41328af503120c3c08785850b6e09642308603065a23b438686c91b723a7c8ad4189859a02d401a8193031208c409bc585063e04742c18a3115ea0994556857106e22ae41a98136846304743908583127616145568267158e13443e34193859a02d457a8583006a064c520818303122bd42c18b5313ba161459f821505c62d2210ac58315ea161459f8b5906c215c45a58bc1052e0a445a84193859a02d457a8583006a064c10a8313063e0d5c15a869b0e061bf43c0871321f209dc2b88265046216141b88a94856b161415a4357863e2bd4132811d0a4e0dc414c421584ca160c0f4858504ce0ad434d87030e0a1e0436685710a4e08c410a834f027a204c0ab42b58b06060c5288a6b15120b5c3e3426795ea149c0ed4215911a28620edc11d0bce0a620c9c0b5059a062657a826501fe061618f865881ff2bd42d58265056a196430181b10a060b048df914b09d102d67fb82cd006a099c08e8f1b1ace02d411580ef261102d66b392bf063616fc08e8f1b0626097c187859718aa06247f480b50d36222c382834f06ae0d543668b0702ae025450787bb01fd02d6187825f257e0c4c08e8f1b063616fc6b3859703123fa40838c550a160c7c293817f030a02d42de8217084605cc3248db8816b315408e8f1b04d6097c0fa80b5074a23542bb83910bc20bbc7378e4503ae076c2fa913b042a4544686418998aa142c95f831b0b7e047478d85270cae05fc0c481930d36233438187811086471a32bd2bf0cae15dc20080b48caf315408e8f1b063616fc135831304be0c3c1c882ef1386075c10a83df22ba12722cbc5b10b2e1a6c0bf821f042e02540eb81570d8e43e22cbc6fd0e0a1c4c36690f902ae075c04a90ae8847087c10b809503ae43e438b871b0ebe1b340ab89151fd62822133cff7059a047401a82670bc63c6c21185968bc7205c328853e8b7f16fc5ac45979e363ff40c18c550a16165c36285bf8ce62d52133cff7023a00d478d8267084708ac33989a301de2892133c11d059a3fdc78d80351ffa099c7f484230aee060c58383550b7d108e08e8f1b006a3ff40c182cd08460c6c41a830703ae0ccc12581ff0dd61c043bc85e284cf047478d8ffd0306195c32781b50a364c7c133828d0e061e0432781b50a364c7c31286fb908614c232bc11d0e92108e78d8ffd0306108c3398b551802142432b442396b2108c60146dd84fa493236dc23d13dd1b2610d821f02da151a32cc5ab01820ad4781817a8caf2b9c58786c48c97177456845e7a57e04742eb80c11b1606c40f482c1237e1bec8a5802d003613a4050819f0a06367421045d789fa0f8444b4361823a0d848ce87c3095a040a2cbca911812289457580b316b10f8e2d783e308b6102a2c9c5af03710d861b085b28acb060c148451d8c421894385451986aa2ac2266c64b11e912b613e80d7099902ce0c180b288471424362441f94a6060c55743959f621b7420f4393976e0d5c5eb43718b6a375c06083358f3a102a163cec3092d08665d08387175504de575872115ba48ac1634035806a047433885e6806b047432c8035066a04dc1b882d50ce211ec7978651020e28cc4d284ef04322bd43d3807322960c242a984bc86e30cd401a81371d0219c451989a512fe13bc0c18af50f4e25644b4835512d904de01a8335026e0b543388107146626945678ac909de08642c284230b2e2aba10cc0170b261f7c0004137806a0cd474086711466245c4bf898909de060c3648af504d6256201ac659095a0b5419a8527059a086409b8671146619d401a84ee837311941ca40359542))) (q (q (ReplayFast.packedGroup 6 0x7640bbc17720d90e064f3806d15563fdc57e826907022594261882f0dfa1c248fd9143091d0e061c08b8b0afa2df45c98ff715fa01b455584cd149e060c134863f13ce145c5b4851d01de259228ec50b03060a3457c8ab50df9145e07b84ef97ea0a321c0cb931fee2bf418a8b3d060e43b44f384cd149e2e4c7fb8afd00da2aac18a8b3d060e0c4c2be8b7d16be025c4b282cf01de20541c08a56899b0c4c47d44c3801a0b3c57e44ad862a0bba254c1d91e4641b2247cb77091e2ddc2c1867316e5123e3388b748907261c69783b9075a34b223cd0bd0269108e4ea8a3d07fa2c221f7c067011610b48224295844a0a521f3c54105cd0e66046809308390e0e0b6811d033d0dd618782cd04be1b921a2c18306890dce23285b50a46180a1b2c46d0b21071631581c4868b047454c432385c212b2164c2911606227a159c55323a90a4621283f50f590a1609c911c849f1abc39784a70866270404e421196fa19cc5c041f38036093a0e2c5b90cc9063e4bd84c3130906269c6839e826b084435e40e3828e049400d802f01c612641be412d9eee38ea05dc969132e0e1c4c44081887e17a2007c07f0afe0b84006812d026a0b8403f812d010218ac15481890176413400741898a7a125a007c62b05c207540ba85b9232a0c8c0074135820e0d12096c2e100fe00342be812d1d56041c5228e50825b0b8403f862b01020aa429b82e100fe02042ea818f0c560aa42b5857b050a04b40c6819b0a6a14ec29e8003052208f41f7412d85c215ac2bd862b0552063c0ea825b026a177c28a85ad025a20a497b41358c560aa424d8539226d020603f857f026a041c03f8189052e02020c4c07f026a08f417085d5099a06d42bd81bd050a06241ba84950a7214cc14883ee831302ac387413580fe15fc03f857d05c200348d68eab1ca204d403f857b0f5504d62be8a4481771f140ba4081837a05d203fc0bb020e01fc09a80bb031207cc18f88d503a20b842c3800d068a0b84006829f148a389c71d8e4f044a033404081f5049a1bdc8288295039a3872040c2e1001a38ec71386d300020894006829f039a387481c829480ff07cc0c480bb026a074403f82e1257e02841608587001a07a4092802d033e02041e583d1038a005c1b98a451c9e39447258e4900be00020f9c135017606240f9832b026a02ec170800d0b0a0e6415980bb05c204d42c3818903e616141cc800d063e23547278e511c7617d484441f385c2161c16092c703e60b24056800d053e389c7238e170dae38ba164c2e1257e063c925802d04f60b220f9c2e1257e07ca0c4c0bb026a041c0c4434590d20ace1598e5083130d140c485850b9d0d160d88587148a06fc170800d1ca2161c71d88d5018216147278561211217cc72a41898b0a00341b540bb85c204d42c3800d0c5a06241b2838305521d5424b8ff513d60d3c081802d01ae0b0418f88d501820cac2828561088e0d141ef858501d60e940ea817f098220c405d8f21051e1c0c3c085310f4502ee96a83910176356a1c1c2e1026a06c41b28383063617f4060438385c20d940d892710182047c8c643658932127430e847906da176473e43578f562912171d32b12510aa630e851c84ef0b8495f419da5d6359a09ac277036a067418d8ff705c2003419581351c6247348268fc1004a006c092814b0f32126c755852a826b067418f80c106560b8413b864f0bb206d42a08ff7001a075409a81f505c646443cc8fcd0932051c7558d571e7e0aa478742e3824a038c8c6413585c20c6c0068ce7033e4b8400d8059024a052c3cc849b1d563b1c09a42bb827a3d6213bc19d063e3fdc2c480c108c213f4282419d85c21e3c170819d1f82006c09281c3058106767fb819d04ca16220cec2e1257e07a40ce81f38582075409281ab805a006c0cf419d836203042b0858908c2487a09ac2e1001a3c3c18d831f053e0cac79f82250356414437b81351c6247343e041359e1e3cfc1128d5703aa032412681f5239e1ff476d41019ec2147a05bc23b134a171c27c4035826a23a2006c11d0202023c7978101004e00643e980350afe040401a857d00323f0405b80b91b7600348184035823a00d4080883d020200d43f282d51196160c46888c48203047408040ad90d2291204fc2bb032a15fc2dd8db91efa027c36f862b0ca206bc0d880ad04ee07cc28b82791b4502b63158515015a06741b2422b8ca21b72080c22b0af608ac0808583006a0b8a080c22b0af608ac2c181010b0a00d456b85b704c20b34187810f15ea263c5098313063e2d3407785970e1a1b246dc915b1f361b8215dc5bb061e097c36f8f7d257e39ec8ae80ad0a8d08ae11585d5020108ae01a8ff70456076a13bc6df057607ca0edc1db17ed040613b81010caa00d42bd82e38ce20b8a13bc4ef0201076e56a82d5131905f628a82770155040608081db0afe05f215ac7bb176505f62b58308827f18ac2dc8db30a2a37a41f183e7027e0ad46f6827b02fa362c0ea88bb0591076e166810123d200d45fd81db0433161453441db8202076c2b8830883b70b348f48218820304042bd81010b0a040457a8583006a2d345098bdd14fe2b5c5bf857117e219040ed8bc508da03dc261848f0ec21d6c3a6876724fa12a428784f117e6120c44b8ba7027a1faa0edc1010b0600d45bf8bdd059a) (ReplayFast.packedGroup 6 0x2647858731074a3f0416c4099a03a389c01f914f1d7e053409180cf005e006c016832b1e0a056c0a18eff046a09fc04c416d80863c1c0b6822b9c4e00940f6c2dd1a6505b6115810900863c1c02d8103065609c4360410980863c1c01280431e0e047469981d500ba3c3c2d381391f92389a027cd3307723c3a021cdcf018e0fec02183a5074e0ed47848d33039a3f040e88ecd003e3c040fe85ff19f21a5c78986f904524dba021cdcf07f6010c1a7844d009e05b40f6824101263c2c20d833906b204742428027003220cc08480f31c4d090669983fb00860bcc71541ed809e34cc6e7872d05bd05b60278d331e02373c14583fb0d2a1d0c3ab879b0bfe23ac0fa81f91d9a3c4c77f816d0b3a09040f68f0b0b161b62027cdcf065a007c0278ecd07f60c9c0e88f010bfe1a643ac88eb1e2633e417c432d9b9e3f04193c3cb05f33c3c02f8f0885e710ac2148f13174a3c42119c3fb0bf507ae08e8106813302140f5832703ea3c4c04c8233203d0b7e347803685bb04e478742db884a3c2a155c4a11e1d08e669982391d990a2e3448036850f0e0c77f427b89c63afa133d1eb0bfe07d40fc8ecd0b3a3bfa12ecdd70839086e677905c840b22e44ae89e101de2a920d8c30f0389064e0958480830b2374102819316a206c40c2821b0e96118440d421b8362086c22585f90a09086e46e819316a2206c0c2ca190362081408e810f030a072c3a38095132a2b7410d8b2c8327300c0c9857b04cd064e102825d0b620c3c0c993191795064e15581b1030a2cb46018315090a0814131825d061e28640c9859684bb06c41558bfd04ba2f2c2c28bf1170e061459688e50f0a1c1c533899484bb06c422c8204843703bc10a882e840b0614596811d15ba09a413d8bf1176209745fe8205032613ba102c25d17fa047413d8bf1030a2cb4102836904362d444928588840b2a1450c8bab012e09ec5f8825d17fa142c08e8bb1030a2cb456e82691c7a11d45f1882311521bac32989bb040a1c5412589950252044c4d3425d823a09ec5f88bb1030a2cb456e826904ba2d441458bab05b638f4143428b84ba2d4408e8add030a2cb48d5828797c60a1c4ca425d823a09ec5f88bb115ba0c1c12e8bab05f2300c5e581930ce630040c28b2d0b0a26541458b8684bb0c1c08e827b17e22ec40c28b2d15ba09a416d862d04b90b6e1f98bcb0326374414691530e0a14bc3b1860a850f2864167882f0dfa1c243a98315180509ee2bd81b084bb20740d8421b950a076456e826908ea142c5d888a90e2e1e4416e82f2830b06c450c8185175609ec12e87050d9a086c1fe8a8484f7286408e8add01de265212ec21b150a09ec5a8811d15ba09ac00682db050d086e0d8827b16a2047456e8a19001a2654077906d0e0a1b340a8814108b22f2c7f78f2f17c50616015800d04f62d445fe811d04ba2b7416f821b065a2fc454281d9030a0b84798857b0bc10cb654281d915ba2ec452c88a320b9086e50c811d15ba06142de81b1061e09ec5a8800d04c61f8410d817f132a025482e80ef04290b7e5fe839105be152c54242df980609ec5a8800d03b20b6c82e86fd0cd20f9216dc1830af62fc212ecc0304ce0c7c0c288dd0b6a375c12e921f0bd61114205425d91ba0c7c6eb831304f62d4400687e10e9603040bf88ed088a07bc81182aa83df0504275418597fa09ec5a8800d11ba075c16d8add030a30040f78313063e402c87c8dd70e2e1c643a587010f2617048368a5901d6064c6a38bf083df0614600827b03de0c5c7cf807283df0614600827b02e607bc12e82e1066646fc08786611b5107be0c28c0104f6152c0f742db82e609c400582db24f605b41a692410ca236ba155c11d15b909ee57a81b084cf19cc60041b1980206163398c0282fb0474556417b8fa206a4522413fa4860cca09bc269164d047e07b826681ff0e940c48ba9073e4bfc0178127034d02d605a835e8173007497b409f966e06a4592402b81fe0cac08e802b001e03fc18f82e104f20d8405c811f0a2a16b42bf856b013e26a409f91cf02f9047e08e802b001e194407f831f0182047c28d81b50c95047e17080ff063e00ac08e800f017203048f48dbf0b1102e601580ff063e0b8405c810194560cb205cc02b04f2061407f402b81fe047413c80290032009c0158cfd02060cac080819f0172160c2c2883922020dec00b8621093621cc3e5813682030c3c83a40b984f203fc67e8019023a0cac014831f05c200340cf811f0b5e005c0bd80b90b0e33b205cc093012216a400c8027020633f405c802b0ba20dec234839d0f9604020bdc0b905c217a42bb85d105bd047e05c80930122445c0bd40ff81fe0b8408e800f004e04949238745055503fe170865104f603fc1f69061023e12f40d8844101810fb613c914b1e5d09ee08e802905c24afc67e8019033e009c8f4800d06c21f2c08188111c3a005c97e40ff8ca20b848f492bf04f203fc1f686250c32188c13d8abf0b5a07a412d924b0b521f6c2ee858887db0b8495f80ff0ca247a413c82c3036a06c440f91030fb6162213cc2791da604741f69141001d0fb618d830705c20ccc13c8ed307da362a28fc31b060e09e43ba8610852f46dc14b4517801a220400686a515fd1336266838100da2d92266c3811f520034167878c87032e4c1c08d648987)) (q (ReplayFast.packedGroup 6 0x26e1f9809b06ee3ec402e849f02ea136a003c14502ba00cc0288007078a3ec43f38179a33a15ac85b409b8682061a003cf0d028a3c3c0ae816d0066389c01f80431e12026c1f9817901f61a9c35686bf0ede001c78884a109ad001e1a080331c4e138c4fc8ebf1c1a056c0038f0482f3026c1f9814500a205741a084852219026e7868f09084e0514787815d02da031c0198e27007e026c34c875908a105b61d680dd1e11057678781451e1a031c0198e27007e010c78583f701361a643ac815d1a6605b41d68f091f5a07440738f010be63c4a0b6c0331c4e00fc7868f0b07ee031c04d86990eb24e5a0aec3b905bd05167868f07028a0ecc78741459e1a3c1c02180331c4e3c3c45386950d56031c24590e9002208ca0a1c09300862064271802380463afa08cc3a501ba0b643008318821734cc76680431b6e3c02084c0511f8103761d283410fce3ec401980dd02123c3418c8569233a0dda084c44d074a00cc027919d00a20de206ec3a51f621f9c1a08033080a013c8ce80511cd9036e04280331c4e010c06881610e66088455940238066389c0a680d30d0a1a1c35f8693028a00cc713814d02ba056c7888f050886256c452802281530d0402883cf0da10136026833f015201441e2837d0ad62ea2054c04d01230cfc1e1839b088e3c445d48f0d1a6631f478783b9091e128c74185570a9a1062029d33721020a42026c0331c4e3c1c7868f0f0766122c021804d1a664cdc0a1868b0d1e1db43ac84dd0522195478592c50ade3fa2026cf071e1a3c3c1d980331c4e122c02183cb12b900ce0198f07009a3a0c0548f0d046a02446b78d33041e373c0298faa815302a4784843b01ba036c01980a91e120e6c52d81ea81b702a478480330692125c06d40dd81520f1c784404d809a00cc06e849703d501360548f0900663c1c787810907660edc7868d33009a04740858a5b092e11dc9b3410980663c1c63e81091e22140c7868235023234cc107834d1b9e10ac80083df1e2621b4109882b145e0b1c2cd4119809a0474081410982123afc78780430946203c35c876f09ae12140f54109a27e00cc0aa8105820e041402c8fb6815300cc7838f0f00860ea40f5848501523a0c25292df0ed21cbc357824f25220354788827b1e1502a60f580330123296c93840339e1e010c0198f0901223c3499e8dcf02123c2c08c8d330152128417c411981223c341e7904c8213024478680331e123c3c0848d330762024478681091a660d04202933d1b9e00cc784804310321a2c3b68119090a0f3492f41199e1e010c96f84d71d06127c9384109868210141e7925f10fe15ec18c4091806602440f540db823a3f72048c4851e123c3c1d6809101b634cc06582391e1e0eb416d820b1b9d036e7848f0f075a05b41e8848e8123125427d8836806700cc0848d32806704646e780db067e016c0218c7d04823c3496e8fa30c9a08ac24a826707e625d424081f5100a1f547dc809102f200ca133c3c11f4610ec02d87730ad211a2120c1191b9e036c19f805b041e0fcc1fb8f0b012611045cf83c3225a08ac878839b0a2609ca107c0431e1e0ee440c868f0eb21a1c34980c308a210ac2128f131e16024c13382f31e0104667878043267a3c340848d3301960ee412082da82130f1482640db867e3c3c02180cf01ae03647418ebf02b2036c6e783df267a3c34138820f02321ae43ac810905b74cf478683df1e1e032c1dc82da84e3010c1d283c51a66032c13840db867e0f0c06b8e8301b23afc0ac80dd01b6033c787804318fa083c08c8fbd0d164134699881907723c3421d87b8847308e43ab434d808608d499b90810f590cee1db8f0e865b0ec478742db87e6103416d845080473bfc0118f00809f013c78643279e2608a478042f98a063c4216fc819018644aa16ec6850e4a0f62145cd33008601ea138c3f3081a3c2c21290fe848343243ab42399a66010c864423587e60fec1ef8dce8457047495a420f893e128c1cd84471e21050e02193370d1e1d64345876d09ae0a4424f8142841705b4021881926821a2a0f6c41b216a1b4a0b6c4a524e23a0a0a1cfb11e1504be99b83f506723484343412b89121362084d04d1a6502a61d880a8815f0ec425280a986762062021c0431a66169c78781391c4e49c480e80d71e5e147c0a54099823a003c094404380863c347d08099093a013408e80568133010c78683d31e1e41347e08e270036047409782051d06135409291e91489015e083810301ba125a021c0991e12109c021844d18fa050c0848d3305b202a402b8109015202bc63e80430286026478481f51f8a084c1078f01214608e2084c0991e12109c021844d18fa050c69982d90196042402bd001014e028471383f30036015c09584511e0e3a0c3ab8337024a410c24f8388821331f402181431a66032c04c8f09084e019c1098fc51d9a082c10781088287454440086d282133c048038efe8133010c04c83cb1c61026602181ed1c4e400402983df1a66042404c85211f5504260218c7d02120f7c80084171f8902662d38d32808702640218f070b4e0094699409980863c1c04c92710455042616e8e268133010c783816d0246407400d8e2701323c3c09c8d33078a3f0204ccdcf02da4074713803f229e3afc0a681090246009c179801b093e031c2268f0900ce) (q (ReplayFast.packedGroup 6 0x3c2c1f983f9015100fe0038f0b00223c1c011803f1a6501160088f07004634cc00580071e16010c21d80531e190046011800b0022127c96e80908023004400580230122001c8a040118046002c21d8045002211a2022c00b25ba001c1f980451d0643f425784e6808b002c99e8dcf0876001c78580e71e2610c417c80231a66030c0198e270072010c0b080db248a3afc358814d2675008e0058023078a0422011c0331c4e3c1c02380071e16008c7868f0f09160ecc395402380160f24019802325ba3e8c02881788047002c1e4843b000e008c74191412215008e7878f0700160f2421d8c7d039a3b340118dcf0da60c3c80640238066389c0688063000e3c2c19c80470116011433d86b1004501160038f0b06720fe40198e270916011c026835b01a2010c0c080fd008a1a9a026c0331c4e1c9c022c6af00471f6417c400b8046002c00391410251002e0118c7d008a00cc005907b1c4e467405640458552001c96384ec80473c247418d890046001c7858f09008a1ac43a088c28097112c2f54045800e3c2c7848e8300460cf4216804b0066389c06880670116010c306809d01aa4ce414f8f111d7e3c140e68ecd008a01341ed87430cfa059c8b18efe809b023c476800722c6214a025ce831e12001c78580331c4e010c69980390096013c0269290809f34cc1968f0880973a0c6c48f08807f010c02940238066389c74180d1000e3c2c784842d00860fcc0258f0d007e3c1c1fc8dcf22a2219c01182f8809b1cd439c8fbd0d1e3634922403f9d06012c78683f31e1201346e780551a66140c7888161007e0314027403f80aa34cc78784a5079e00cc71380d1000e3c2c21680670116010c92287330d66074401f8f0108d236b421f8f1280ab001c7858043015e3c3a026c04b267a3c32025c3f3000e3c2c1fb83f51b9e4574783403f8c0217e41934023813a129c35c87392221001e02a80071b9e00fc02580231e223c3c0198e270086028c204840d093a3c3478383b3091601d426b849f009901d621483b30096028c1f9876b0eae114406691211e0101560038dcf007e012c0118f111e1e00cc7138f090942028c1f98409081a3c3478388a1267e4a3201fc0231e22001c6e78f0f07ae34cc01f807701923c34780840900ea083478483b1094200cc7138043267a005c783848b02561f32011c09b000e373c011840f18fa3f12011c0331c4e001c6e7809b081a3c1c2048f0d093a0fcc0118ebf01a602840198e271e1e122c02383b30086012c02a8d331d9a4cdc3438729202a0d747048183123d026e0038dcf014e00cc713809b1e0e011c0118ebf01a6021c0038dcf008607d4063801f009601544fc8d331d9a162c03082370442079477f816703be1b8c344867d266e0cdc78680751e11031e00380a98146373a04dc00722ba373a011c023013501de69980cb007d008e0038dcf07ae31f421c840909c63c448a880a3014e34cc01f801f01920fc478085b1226d001e78780930086001c69980771e120ec440c8023000e0f5c06380de80ef0f5c00380c71e2234cc787827b018600cc713814d09ee050c06e8f06800f02a400383c900ed02a601980e51e0e02a400340e59e123c3c07c80fb1d0600cc71380e505f2001a07dcf0f0066389c0218fc1003601440928f07234647ca07cc3d3000d03963ec8fbf0f99001e0198e27000e053404d8ebe81bf138c788409b89c6141203bc0331c4e3c3c63e8077080a3c1c2458407068e11047e18fb10136081c08680df01ca1992063cd33018600fa04dc0331c4e010c25984e31d063afc0ac81dc80ef0d1c2208fc30fce3ec483484691b0a146c2378f2f09f6189c17e84b880eb31f41e38409068e110409d92070cca0c3c053404f83a23c0201fcf0f1e1600cc7138d330072010c01f8f0d077210a403b93270d0a1a2c397876d00ea013c783848b0f9a135c784849f235a013203acf0b088a17bc789404f9e1e00fc7868d33077210a402180331c4e00e403b868f0eb211441f986850d5e1f64741868b0eda024c03091ad0182088443d8ebf01be013c1bb89f50136366c78481750942136a027cd331e1e3c341dc80331c4e010c01c80770d0a1dc4214932707863c24250867309e500fe78780331c4e34cc01c804300ea1a14345872f0eda00fc78383b709161f3426b8f09093e05a201fc415002334cc0088ecd008617b430084650bf23c0478980c904524a5434686f9205a09446e781f523cd00461e6803300ba14f401f8465002100fe29e805d00660f3401f801186ee2b94008403f882a3c2c0198e27008631f41f984130822116c6e7803f029a3afc33285031566430c17a8f1104423c142178163034500fe06180331c4e00e40219216802343c46cf4007807e3c040088d33028a001c02e80430a7a013c3d081f503f20a1a01fc1c7000f001c008c0250289001e0038d330086215a003c10b1a6600cc71380070022051478680c7007e025402187d513a201d434286870e5e1a4c8dd8f0b023211042218f091e220aac6c74007828a3c340198e27007e02540218f0f02ba0d040b680071a660b7c40c87a107e61a1c0fa901501f603e42428283030e3c2421381eb0faa244c78985ef264d07ae29e90b0830f00cc713803f00863c340a28f0f02ba05b40038d3310321a1c80a80fb090a1a2c3b682df0786) (ReplayFast.packedGroup 6 0x18c430e91e90b8e01a40038543016e123c0a7c49716da436441640b7802215d48f48135073e4bfc017801f02063d82034c5c70b823e54018813501f22e0c034850d14a500c61cf83a100620aba051c65d0c3a00440a1814f016e028a0a7c01123d23fdc159904d1c92394472583a9091e12940948e0a8287413424d40b78afa09a40088289008a171c8f487030e0e1cec05b80f9091e0d945b640b7808a070c00385450b8e17040e8807123d2467c42f83be8147413472a4045808a0a0c32e861d014602dc18789c30baa161c3ae40b78b06197430e80a30932125c02d834f008a0a0c008857523d23fdc081802d25c2161c2be8ba90eba060405b814317b22c8c506898b030e03e20a1c14314e228dc4d6814f1496061e1678113070a0f720a1c1831a7a120c26640b78146197430e8587008a0a0c2be875d03021264800849700b6040c01692e1004e160c04780110c62186c2ba8ff70c52116c18c84111b161aa46d981f1028602dc5418d931325050e53c8d93131502de3398b2f17fe2a1c134851c814715d405180b70b062f2205bc583014601142ba91e91fee2f845958a811325028e022857523d23fdc3398be5165e2f345408996811f47a47fb8e92808b04742ba8adf0b060112008c1910022197430f80eb233215d427c40458ce62b6a008c58323d20114008865d01d6187424c87a9177d011600880eb0b06011432e861f233246b474740458afa161c2c1865d0c3e03ac8cc861d0932011411d82050fa2050c14989a4808b03ac32e861d093215f42c385830c3e46643188575062e02dc10287d10aca2402008c045011e03dc00891e914150046008808f808a197430f80eb233247a456785870afa2abc38f8ad8808b023c022865d0c3e03ac8cc85830b0e15f405180f1015d028e4e289b9137e0d54149408f808a004623684850022197430f80eb233218c42ba91e904d203dc07985830b0e15f448680b7014614248524045808a03dc8f4858304f9011632e861f01d646648f48583008900460c385831fee004404780f70745023e0c88583030e3fdc04741918cba1874075849880233fdc32e861f01d646640c385830021061e32e861f01d646647fb8a9b0c3a275c07b8499162d060682682b11f8105e633a8ee082eb15ec62a416d8cea19c425f85850eed05a608e800e820b2cac1c38b1c80b30364082913e80af0dbc6a38b8f00b2015a0aec7ff023a060c057415982b2255c338895882b32564339858312a9015e02b849c829f160c7fd414d92d203942c189e2828b2e3c0ba41438fa20e941a98355053a27b40778ab0825f00546ee412b887641ba092c2790bc504662da830c817b059405e41118b560642086c4d11245042e1d282d6821315ec8e540fd8076364414a40fb832a06c40ba40f98222160c10840f588e646743e18fc909750396339838081bf09ac0c1905d0e061bf43c987130fee19a492440dd8ce22ca206dc25f061e0c6c83240d5931a13445e140d384d234ac41640d188e22822066c929146203cc53540a1814228f2065c28f051a0034134894a818f26742e18996815f03d47408583127502a613c81a88147081427c83871215026e8fd848e80ab1c842e58aea802b15ec2da8015013616144928db304ca1bd430c8055096102861a28b26813b198430c830481370c1c2da809b07d2027433283e10c32256c180409d85ee138c332862f029d026e23280150b6a102a00ac5b5061600543e7886d043a098404d821703c620ac6eb86028137026c2da830b0cca1f3c436821d002a02740f1820904b902761308619061608742da82ff11da180c22e881a8137005418585b509c60f84332830b0c323af44ad8304802b1ebc00a830b0b6a1ba42734015802a21b40a7404b823a012c56b857b1e350246183826523fe01562da8465066a206a025c091060e012c08e884b059a3c6c13291ff063a0dc408e8f1b0b0a018c2b8818501220c1c1668047109647fc40d800d0096340c02a88b7012e0d4c3c186cd0e9e054c867814107ae33fa048c11d1e36024408e884b0b5606e40488571030a16ac006811d15322bac54f831504de18fc02a858500c622dc616877b0f7e1c4c82b931103ae026c2e085a5243e0f5c22688ac813705042358aeb0cde13c42744091801a047454c8aeb153e0c54137804b0e4248fc28582ef0b8a172c57385710309012e08e8f1b01220b3495f85b70ae2157c243832f00963a7a048c2cd257e04740488ad704be0c3c575800d03ae08fc19081e70e423c6c2c285b70ae2061454e85cb02fe12aa048c00d06e9023e3398b1280ef00340d4893280eb00342b18b3a809f013c59b40638a2e2ab202ac00d15720b3c5844053948a386a027c00d0a9d01362a7809e808f011c16782d3023a271a023c00d13aa0b5408e89b6808b19cc5654043860e078c18e8302807f00340d440338062007c0cf40238192236c01d908e802319cc54b400b83b209bc25640078022002c00383c31e0d001e0198e271e1e122c02180231a66001c785800b002200e41d2812f078e3c32008c0231a660044783833b007e004478380331c4e010c78791a30916257201fc03f1e1a011c02282f8808f00447838023067634ca022c0331c4e008c69980390516001c785842f008a0044783833905b9011600580450736007c0088f07000e))))) (q (q (q (ReplayFast.packedGroup 6 0x41c0d7801f092a11cc007834b00e1007e3138343092d00762c28e31004a2b0c0e685851c621d1c7e0801d03e2009482680110af6009c00f80b104ca005c02280471462297453f823106a63922023c0271baa02d4077922a808b28744d9811713b9007e2c281c3039a15c42bd8fc1003a007c2928045008e1114225801b0ba2003c0a5903a808f099402381e91099011e2e88265001e38c414f8007008e0ae46d18c35193640bc63540478ca21e6425e87e70a0101160e685851c621d1c1328fc1003a07c42e881c3008a011c18f80c0808f0924160404584ca16142b88fc100a2007c00d8e31038617e42fb8421217617ac8a482c0804f009c16782d300960b340084027804e011c1668044808f009c05d82d5030a15c4006856b0099009e02380bb059a009a023c00d01760b54023857b00ea2cda023c54101760b540068b270a12013c2c4804701de018c0068b27059a47fc95f83070142031a031c0bb0a82013c2c482cd008e03bc16a8063001a2c9c284886301b20c1c18e809108a6040458a810d16650246166800d164e218c05080910846365c44640d9801a2c9c57880ff061e036207fc00d21aa2bc41668265164e04fc4ad80d50146036605086c481ab16d483140c78d8a2bc2027c0bb05aa00342c2804e80eb19cc03a40bb859a004402580b780ee15ec0bc40a38b6e4622047c831233a047452d836d020603648898b98811b46740aa805b023a0206081808d02420202046c11d020e0c8c2d940818ca20f0c954407181260234553864710f101a6624866480bb2c1431b8bec80631384388402f85d200462c1811d005e009c7fb80110ce62a6a008c027015e3fdc8f4857500220114013802f0b0e2d940188673159d00c6089805c805f04740188027008a00442ba91e91fee2a5c0578113005e01761c384cb01fe3ab495c8e668063009c8f4811d159500be2c38380804f00bc0aa80270b06161c1c0857d005e0a0c00891e91fee0174018919f020e01a472482cf031d01a61c080d506ce0d5426587a880bb009c2c18587070215f4017828300223fdc0838e511cc201741b382cf164901767288e6106ce0d541678b1280632c744a484c7162500be2c1805d0062009c022857523d2161c2be8ba901f22f6c1c3802f1319017601880271fee15f45924031869e009c02280110cba18c42ba91e91fee142401885831672017451d85e50306482c36287890f0a1c1c146826d24161e143788183163a14242c38381020a159477685490b9a069436a905120921bdc0f08a4d03fe031412a405da3d2009c0188ff70b062c7459c80450a12149c1a780110cba18c430d85750b0e01741c0817f020a14b43bd87850f0e1c1c77686e70d362cc42e0917915dd00c62c18269008a14241a780110062463c2964031804e00c4167852702fe060c493805d9106097c18785870cba18742ba8ff706ee43c429b8682806309a40228509069e00448fa40278ce6161c013402f859e132c7af4027a3d215d40178ba9006200440138069209a0172034c02723d215d40178ba900620a0c008865d0c3a3fdc02e805b2572040c01680d900d202ec1678e990226123c4a7828080d33ab47af82a3054a3dd433f8f1c80bb394473382cf0175009e01782830cba18748f480270a7a01748cf84990eba040c18b92f8804f197430d861d050600bc2be91e90aea2ea40188ff7233e023c24c89eb0eba0c5c800828302060364013802d047a41340348f95036e06fc33f824504fe459c038855b14ee132c5294071922e0564495899101662672034c5ed050607546c5832b08b615841f1822d00d209d414082cf018d01a620f8210806315f40228ff716521424017834f0a521dec3c3865d0c6247a4590858716020e1c2a481a10dce17041298b350f061cf40388031089a01a41dd4071808a47a47fb8b21070e01c41de806989962532018c0451fee2ca4284801100d21b14018830715e501a60bf818303aa097c51f40319fee2c048f485751752011459485090506004432e861b0c3e1b142418af3038e45e4199864507c60c7449f402f808a197430e91e91fee00bc3398b210afa2ca40188587160100c624b871f162d00be2c3828300d20b3c339802f0022197430e857523d2050c0838189233e02ec733402f8bda133402280110cba18742ba91e91fee020405185c90b8e170c05b839f25fe00c4017801f08aa049c15281a70206126c8cf40b7899a028c0a7816b016e151409380d71cb62b8c733416b9f2a05ac05d92711a0905ae0df81bd02d63d0c1d883ab01923cdc33c8ef482d706f40df8f43019205ac1db8f350cf23bca0b5cf390cf23be20a7c4cd029e02dc7ca80bb02d6061c79c81bd037e060477c416b899a346468282a302d602e433f41879f2a0edc1d88f35037a06fc77981819c463d0a0a7c2a50a8a3ab468c83b71d4102de3c581b3076e0ec478a4081899a004432e861d0aea47a47fb82b301d20204123824502d6125c15182a1020e04a470340a3814602dc7c88f850756360a05bc0b71efe0ec46b640b787520edc6bb40a3873e4bfc018802f08aa049c1528ea91d6a0ecc75940698aea47a40518069016e04d497f91d51e66356c1db8f5a816f197430e80450afa004431891e901f2123c284867304d2053a034c0a31fee15d432e861b008a15f413482830022) (ReplayFast.packedGroup 6 0x30d2057c03d007631b204ecccf07623372046c09d011a18a4316809b1d56073c65a40ab8766309a051c09b1835027604d808d0c5218b40e881cf0b0a306c65a809d058a19d400d409d8cc2197c099813918b649c4034409b8c5e009c315862900ee006a048c0ed1881023631581cf093e18b4317808d00ee041c022408d839e18a4330862d0cbe18bc00d8027011a041c034408d8c5e009c24f80eb0089022e6b78044809f18f418a8ff0805300bc01491cb011603e401481a9009e0532045c10900532e54072817d0af627a4045800d0052294407c8b95011a2cfc06f802b17190236045800d0052294407c8183002a09e441a8b61171a075c04b858104062dac2cf86ea811700a452880f903062bfc058801516c2025c28b92150e061bf437687091376075c00d8269102a05046948f2f0626026a014c17d0506022c2db857b1f8a116499980288117098c00a832f0af602c406a85710bae17ac13b40898a8a001a023cdd5008e35a46f04087869e2a9a040c0890cea00340408dfb02da196a040c6710cea02244d0808109a602345ea4081801a19c433a80891342196c08e8f21010e2f548ce87c30102296a044c38f02da003432d85710c65021e0798606801f003c34f4085801e4212041c00f23c101d6007867a80e3003c33b406b801e1a82031c00f0e7d01460079044808b011465a404f823a0b84008404d86a61462025c4d11459011e6ea855103f63b7a022c0ed189100c62a98588805b047400fc08d00fd006e00d811d2612267c2bd801f05c611648b28585148a00a60838377027a313200fd309133e15ec4c7811d015e245400d896f003e266c2c0897d08ea0a64227888f006213b200dc029023a02bc3f68915005a006c0ac8307008a16f47cd8f9d01b602544a58269042a0a2416684de808b007c4cd801b02b20c1c0e2898f005a0474057892905c6032c381878102b9006e02282eb005a00a400f811d03ea0c3c2de8f9b0802041c3328df71882097c7ce8217188e05cc621822511f2303c718858508c6267c73a801a805b245400f899b023a02bc0758a451a8e263c016815901661004494402d823a291449292d4805300a4016830f023a291422992d48053007c4cd8029131e05fc08e80af17ea032a016c02d02b201164948029131e007c4cd811d04b202ba016c11d005a03ac8d68a44805b04740579309133e00a457a894b04d200cc00f812f1252263c4cd8af9069e21644b783530b0a259a014c57b25a9007e4d192d30fda164c2bd898f023a25bc4d18571030a09942c2802b029a252c45b877b0e26007c0bf82e30fc61f845a18158803f15ec4c7896f023a15c40c28585029a268c31d8509015e00ac4a5826906a6273423585ab003e0564362875d1489007e08e80af060e4c644be811f1229007655c89c7012e28c2007c029003a007c338811d15ea0b8400787f0803f15ec00e81a9003e0072014c01d0ce219d447b402580561c8200fc671119d00760178807005a239c01488c90af623bc0228825003a22ac0128087010a02248bf86cb0dda1e4c41d8200803b201c0228825005a239c01488c90c56007c043808b010a02248cd8db3109221c499187190dda1d343c9801d04063adc2ca404580522324315801f1f8900a600f802d11ce45bc3ca8029104a0c3c0228ea3115500a60148024805b0094403802d104a021c04280890506020c023830710e2210438c871b0dda1d3436685f122fe2324455801d1d5e02aa023c02d104a199404280890c5e197c31686610c56212445588c9008a1bbc2f8402d900e0214044830f106216c445580450e3600b443881e70cca18bc04e8c311092052451780f7188900b61878841005901164038087010a1b348bf802d93ca2122014c085011221da012c11d1091007e08e8082803b0d3c0458085011217c446490cf06de226200dcc51188e17cc62b4011801e0c1c8ff831d002222bc013800f15ea0c1c2bd82650bda16142b8801b0b6a16dc2fb80a7003a007c05c904d09821a0a00fd19d0252051c012849c803b361c083817b06ee38ec7278e55000239246ba842b07f60a6a00dc57b2632180c083817b18923f8a007c265001e00ac00e858308c2119400d810f12b6157a00ec9730b56181200dc00f0b0a15ec01580b10ae204440138465003a07347d08fc1209a005c00d85030246127417282ba803b009c132800f0b5615c42bd8585022217e4232801d03aa191409a401d8056070c7ca85a30c2a11e44588376801f00a401380110b0a15c400e800f003e15ec2d980e3093900a601380110b0a15c400e800f003e00a401683091d5500b60138e50805300742b885850af600441328027148a13e410290710fa218d426a865b0f621df43ff817f03aa05cc386922d1201007e0138011003a003c2bd801f0c5a05ec624401f802215ec2c280b112e6009c00e800f0ae2051c04c8123233a3f8423f80e103e6189c25a8134801f15c42c2857b001e02c400f832504ca02e40838683248201ac05184c0803f15c42c2857b04ca47fc08781e90cc202e411e84c103aa06dc05f82450b3203544378478801f15c42c28029003e47fc33180190b66003a00cc019158900a63168106803f15ec00f928f0b6e1304014802d02e205bc00788c12369007e13281d5056e0af419285710b0a15ec94790f30b6a)) (q (ReplayFast.packedGroup 6 0x115a01ec0090082003c2aa8577038206f40148049007a33541d78cde80932a4c639403d805218ac30a862d0cbe18bc01e8ccf196610d41d58027198a4a541bb86850d0e0fcc39286930bfe30ec1bf85a119ae317419e83db0b1a324a01ec62b0c5218bc1d785f3007a32ba020c00f001218ac314862f184a15540e081bd1856306c60985f3007b076c01f8b0e801f00240468ca31832156465083af0aee00a2004c00f08be0022007c05b00120e94007803d008231d41e683c7198e03140248c870382014604d8cb4809300ec0468ca5250e1a143978cd1066e1a2406480610c26185c11280fd00de020c14f8ce3019e441c67084b70866049c0289111022a317a020c05b00120e94007803d00ce01d41e6804900e2256c03d808d0e5e40840428065268a010464087cd0a063222042cc671da231a2032cca118f6327c19b806480e300f4004800f00b6019c03a83cd0092256c038807b8d0a0e94943807a80e3090c1e683a50e5e02140388c8f25b6324404988d4810b0e946378c6d25b61f346388c770126237a038c72f00c20e940468167010a328464f8337071a01c424f84a5019e06b462c4085874a032411181f7214601e203ac3c70011019e00483c7007a003c004805b079a150402490fb074a118c033895b015e237c11080170cbe18542d1808d0cc2085c2a08629072232a463c8c9903ee3ffc89d40678012016c007808d0c2a184c314865f0c2e12dc057895b11aa168c12180b902da03241c88ca880b7016c30b8439087a139a02dc009078e0f3401e800f074a15dc8738c2b017e004e0e080a28013003c01e808d0c5618a401485890a82004c60c8c271826016c60f83a9184210ec2a98559185630549a282e70daa30343a0813b08d2308c1f9800912b6305a02dcc13011a3064315862d0cbe0ddc20983f30dea30342ff845b0d2a4144060934504863052009c62b0c5200f42c485410052019c21d807518ea0edc63680130166127c02d809080eb18ac314803d011a16242a080670ab2154c21d800f010a01d400980b31e96127c02d80ed0186311a03ac029001e18ac314803d0b12150403385530ab202141db86150cbe031c6408075268a04ec81085a10d0a02d2042c43b011a32946718c87017a0b9c36a8c3d0e8204ec7a5846919b2331c1f9800912b63252033c029011a18ac316862f010a032c0334041811a32849a28c82801f003c2bb804080f70e94046862f00f201ec05d813905f6311a062c3a50a8202346138ca519a20f3401d80c9198e01e419b86850e5e40841c5843519c61554643806582ca3a22020c065001e150401e808d0c5618b43178029010a01046138067994a33441d58cc706ee104c1f98c3d03fa12040138cb505ce07046434041805200f4046862b0c5a032c60c8c1d1842089c03383a9183e0ddc202841307e6308c606842d008203140fe871d02c6140c61440cb8052023431586610c5218b432f83b70762330c65083770826087c61c81fd021502166098c6f076231d2032c03d0c5618b421d83c7005201946098c75076e31b4009833f091a127c0484065801e0f1c2ac8553087602140328468818f023460c83b7193d0196014800f0a820234315862d00ca30646548c7b076e3a9464f902108260cfc246868518660a14623406587e6003c01485410c5618b432f8065072a127c1cb80ed0186123403a83b7182a0b9c60640c398860b9c000407599020b9c61b4065807a00a409d8f4b0092019464083b71829019632f86150b421504316862f00ca05949a186d520421d0434280b5183e30ac6118339086201d41ed80cf018613240768a2f181d030e314862d033213440cb40b58c5218b41db9295199613542688199179d0216046800f078e154c2ac8541194a338c6438ea505ce1b5461e874102763d2c0958cd9198e0fcc19c843107b1003e2818613007a023431586290c2e16241e383a508c61adc25b8049018e02d40078c77194e334c113808502be056c63092c718c902160468ca7019201e4344808507de10d466d8ce51c0a178406a8c96801f02340b180c3193e330c66380c9044e10cc250800e816b023464e80b501924562061c08d02c6030c6528cd10192089c21980848187058c030808d019601e4342872f0f9a328463782270186477466a8ccd1c0a178464780d58b16008a065c08d019202ec65083df094203b462340c7811a306460f8c1d184e308461482270942019c21987cd02c603b48218051181e03141ef8c0c8187058c21b8084817f307c6108c1300de305205dc08d0192030c61940b9874a178401e86130c52185c1e683c7009212dc03c86850e5e02e41c8816d19a2221c64340b999aa338c6658ce5066e426205accbb197a32fc3e68cc0815f185c9284049815e307c0248c12807b072c04d803c816718ac31683c1216d00f601e8cad183618b41e68aa3005232bc1d88cb4807b00f404d8c1b037a001c05983c700520edc65a40b3811a326c0648cb90c561854309862913b232bc1d28886807b026c04681bd0062184c30c8c9b1836001c65780c9007a0eac19b8029250e15dc3428687196a1cbc3e68cb7220e0b0c65580b31c0a323486e88e3054e033c62d8127093e407402240b3996a306c0468c9b0192185c65884f5093e129462d88d709d900c63158629078e00c2058ccad0826) (q (ReplayFast.packedGroup 6 0x36ca020c005226d00f60028820807701dc013801a80730474013403796b22bac5fd8a910aba3022019c0a1164e1a4454c4003800a00c4009818d032a066c08e86550a7614f429a856b1b66296c32987d7000500c60098145006600c408e80290caa133c1b540338af6004a018c013004715ec08e82f0802706a4014801309aa4bc2009c1a900da0d8c00986711652264431c865b0f621bfc4178a14802701b40d4884e801f0d4c004400783061a42001d2e700050016002862d004635bc002800f0136004c00386130c5218b430b81d3079615dc0e18cb9195e12f40184023800a003c04d8013000e18a43168023093e074c1e58577038632e4657803181121312011c0050136074c022400f801e004c00286290c5a026c755849f209a0112009c00503a60142003c007001f074c00240078136004c01480071966003c31586290b12154c65783ad1969004e0038cb3011a326c00286610c5218b432f862f07960f446578cb50a0a32b44158c8d0026006c02f8c3505f607340348c6b042e07dc0664013800a32d4309862d0c2e19c435a8845011612f2003c00507a610fc002800f011a326c3158629005211a40e680310b1231ac65781c30a82001c17380b1075232d2007c5f9196632d4009800f195d004e00280e7079632b41d98028801f0eb40044005804600cc007802900260ec41dc8005007211946674033801e00a40098005006e023432f860301ce4d1a009c037001e00a4002808d0cbe180c61283ad076630840738c1e801f309c007808d0c5618b4019803b194a331c1bb8f4b067e43f41f98c3d091a139462f8c53002631d201dc029076a337401bc503001d00ce014862b0c5a00cc01b4039805218ac316803786ee00da019c029006e3344315862d03e600a41d780050c2e337420280151c51003e315862d0c2e14140078023005200cc01b8377080a139a01bc507076e0ec46614033806e00e401180290066003c28280050c5618b421d846506ee00f41db803b0c5a18bc24f80ed189a3f742cc403d8bf203240308ce3045210dc01d849f065232fc0b1866d227201aa01dc57125fd00de01180290a0a0014046862b0c5a329401b80c6807333840118029001e1414002862b0c5a0edc664803788ca0dda019c0050a0a003c04d84670c5618b4014846506ee32d41db8cac802707f40c9400f8a0a001430986170026309c25d800e8047161400240138a0a309c0468c19000a1984314862d0cbe18bc007849f01da303c06b8a2f236a303410f8c1303fa042c2338028801f18a431684671d5500262c28028800b0024316862f001e00140838c50800b004c0048005001e321401b8033004618ac314862d0c5e072c63980fd053e05ea007c0130bea003a01bc00f011a00240198903004600a400980050aee026c65980070be6089465c809b011a198432f8333220e32dc214803b0d0a1bcc01b8079049a30d401c81f5200201a201dc09b00c218b443d806318c6058402c8c5b258e127c022400f811a002401989030046004c002862b0c5200ec1708329013e01040fa800f18fe089c12a86f70d1201e401c803c801f18ac317822504aa1bdc3448fa700f200e40078c41189606ac1538123187d0106046890304ae1bdc3448fa700f200e400781cb188100f6316862f020e310a01dc0090066008c0098005011a240c01486610cbe18bc04d8007044a095437b8689006e01e461a803905f601a2019c033001e303a019c03b0066307c314862d184e122c0768bd3093e05b2019c0330396028a01dc009002617d4612403380121ef401180290786309c61080330076127c2528099182100ee61380290c5e03b417d8c0e8067309c04680051826305400986130cc218a4316865f0c2e087c60681fd20723a1414a849f053e1a8c957402380260014004862b0c520e940118c25182a00cc60f803d182616242a082e7181a3d2c01d403d874a18ac31680230066307c0048c2509ca0cfc01dcc21075a309a019c009004602ac61240238012008c019934719b900ce0048023074a0274315862d06ee00240028c850026197c19f8f4b09ca3fcc61d83e718e5008e1d28013000a18ac31683b5075e008c6408c8306ee3d2c55180e707e630bc6338c8b045217cc5ad4023875e0ee41da83a5002600243158629004616240e58541198e18ac316865f0c5e0ddc2728aa3068200cc657841d0412009c7ee8c8f189e3b4480b904a8047004c1dc83a50c5618a42c48c750a820ebc1dc83b5074a4d1436a8693198e18ac316837707e617fc6688f4b1879004e007808d0c5218b43178357188d003e316862f020d00160078009000a004c0468ca3120618ac3148589038206f41d28cb318e63e9c006868d1f2a1be483f8c92802707040de808d00120014481800f0c5618a42c483a500263e5404d8c9b18d6323401d80231972162c2f040138c5618a42c483a5011a003464d8c6b002607d40fb8c8d103e09e462e40139f4e1a3437c808d1936095c04685f5193500160048c25011a306400786150cc2197c0e081bd1836304c0068f95182e085c0fb80131856091400240138c5618a42f98a8d007e29f2007c013007a07d400780090c5e15642aa8577038206f4014804900b6337c0208cb280b718bc1d78cd5195e0106114802711f100f62ac803c807700ec943868f0eb2) (ReplayFast.packedGroup 6 0x3b8400e8de10bea37ba003c11d005e099478d802f04be0994003824b023a006c013805500a609a441686fd0e120a7c02081cf005e099408e801b004e01c433988f11b1613fc22580910252044c8fd86691d3501c602081cf04b6099408e802f0036009c049807311be362c27f844b0252026c6d3405387d6027c1ff802b0146003410d856b0306000a020c1cf005e097c1328041000e047400d802700aa02b432680f50656029c08380531ca6391c1f5819d0cd6025c038401f817e007c24940b18ce60132056c1cf015a097c01181290082096c132811d005e006c01380550656029c6858d8b0186033c8268505026233cc8e880c501363db405e8133016233c2062cd131d32031474a40cf9ca6000470580b10136129c16584491c95030e01782651a16096c06140ad84b609940178d0b015a030e46a8504815b00bc1328d0b02d2073c056811d005e0cac02a8129018644fc6ac40c38036009c7298e471c1619ac04d40ad805e047402a801b004e041c7558e5080d315ac01b404184b609940178d0b008224dc2824041805e099468584fd1b1500de00180371e3600341f580df014500a604b8068800f001c0178265019e00a4056809880530474017801b004e010401483311ed615fc0e885391ab6030c7ad402984ca047401383310b7215fc0e885390256356c7ad80291ec5033e2f080ad8b5a010204fc04d0ce601b203dc11d1e35001e01780af04ca04740018f1b04be099408e802f0036009c02a800700f61c0c03183ea80f71e044468673013d001e003807480ab033c08e802f0159005608e80550029002e285800b05c201ea067c0eb235903360c183ea8197489c2bd800f0005032605d85051e36113401c856d0af611942338003244e007405c84030ea21b3c0ab8153015a05046ac40c7814e014a03fc04500fd00a61d58028818b0ec401440c3876a00a205fc4d1005102f626580288023047400840bb80263c6a03cc65101e901ae2bd800280b301ac03c831500b102e61a98028816f09ac134805e816b060c5fa80628167489c0c192b0802b15c405740038006005201bc003006d00ce0018032803b000c00e401b8006006a02ec00300b9028600180a08163000c068405580060152029c00300a502be00181848157000c15a4035800600d2054c0030725028e00185be813f000c587409d800604f204dc0030559026600183908127000c47f409180062fa2046c003163d022e0018b4a8113000c5844085800627ca041c0031441020600189b280ff000c54f407b80062a6203cc003162901de0018a6a80eb000c54840738006302a038c003176d01be0018bec80db000c59d406b80062f5a034c0031689019e0018a4080cb000c5aa405f80062bc202cc003169101460018aea809f000c51e404d80062cda025c00313b900fe0018a248077000c53a4039800628c2018c00313a900968fe882c802f20bc07791fc801b31540068013861e16dc02f400d801a004c62a400d801a062c00b4013800604743908a8902ea00540c1800d16a6004c82e87030f02005c446818508ea23a40398df70bb623641b84017800600345a98a89023a1c840ba80150306004c82e87030f0228745e78c55023e22341aa81850ade00a2009c11d02ea00ea006c11d00062874001802316662a2462a80030e420c1c2bd8059002a00ec00d8baf0d8628e2004cd630007004c006800900060b8406d81248027005c015800d0316003414b8012802f003400180098afe00242c287a2801b003407d8012801b19c401c8031002615ec00b800d0cea008c0128b391bf205fc01f40398cea004c01c802502fe00c42bd8017001a37e459c803fa3021c1c3db85110cb500e601880130af6005c00680810f621bfc33a8b5724c6288a018c0130af63802012c57f0061008e17081248027047400486710f4626442c2801105c2004a00bc11d0caa3c6c004857b002d003608e8655001a0b4405b40178ce200e2006c00d001203740068022801300fc0048475004a005c0bf8009035202043d8877d0df500260d4804b01021ec43be802500121fbc0bf8016801300240128a6480973804004c00901021ec437f8025023a005c0bf804b0152499c026905d045d012e04087b1004a499c1aa877d0ffe0c449334025809219c402781a901021ec4006811d0096174c012404b823a012c0d482e1002224aa027c04b04ca06a404087b10efa1ffc0bf8373002d012e44e81a9001a02043d885d30acd00e608e8ad8803f0d4401440159426007c5e28015169a019c141803917ba3cbc01d8141158100e603382830076019c00f8bc5002a2d3413589fd131d007e0338283007600545a68a13003603bc83686fd0e1209ac5fd88cb120a2f74027807f164d005601c8bfb14d2014423a8015104629fc5098ba7012e047400f8ad700ca000201ccbfb14262f14034867314fe2fdc00a8ba7012e00e400d806b005201b409e8ad700962bd409b406b942603c43d38bdd101a1d943678156807300e44c7401f97f608640838a1300362b5c014801f164e38f45ee84cb0d39007e08388cb003d01a65fd867300a22fda033c11d15ad019650980eb01ee46b45e240498b7a0122031c183051d018607483d50051001600290bc80bf0014332405b800a430202cc005057d01460028978809300147e24045800a)))) (q (q (ReplayFast.packedGroup 5 0xfc0ce80df00d5004e00e802f0026067200ec11d005e02ec00d802700aa00740208047007a09da020c82d0026036c04f401d803a1c143668037800e01548cb8d58803b00bc00e8013009202aa00ec02f0036001c08e830f0026009c02a803704ee00f438286cd02a2046c0a0800309d211ac00e403d823a02ec0098072806f0fcc017801b000e047405d830f0026009c02a8037007a046c001801d1fd211ac30789fd09ce13a47318008806f20b404f401d8e0a1d8c2488fe8800f00bc08e801d017600bc08e801b000e0b8400e803704d20c3c0098055007a003427e84fb02360174001850b00ae1c0c37e87050f261c2434086cd08d601040ce8313037605440a084ed00860f5c05182ed22d1015e013882c806f004c04f401d805e001c1708057023a006c0138037003a00ee2bd800300aa16142b880af0a1200ec958804f017247b4416403b8306216c0314021811a00ec037807d01150076017803700ae0474065857b000601542b880af0ada0074010920280af00bc08e8f1b005e047400382e1006e027c02a801b004e015c4164041804e01048fd806e80af1c1405583eb10ba067201bc02f000e0b8408e801b004e012401b85b50b7216bc001800d00ae014403a8b7900d9015e006804909f63c6c058850b004e01540208503105a015c381866907ae36f202bc82d019a1c140ce88030d9a055c1a788608083009c3398f1b01a6024201bc005000d00b62bd8119110a000a003c007023a00bc00d8027002200b402092bf03d2140c0228399081601ec27d83e902d200dc05b80571fd227f40044047816e0a22020c11d005e006c008802d00923c6c016802f000e006c008811d004e01540238083060e0c7402d81c50a0608dc00692fb00060104060844700c20d3c066880280c307b4030408386260c8405b8247047e0a2437e871301460fac924800d0b5e0fa42d2404786260154011802b001a0fac26180a2805b00bc00d8011023a00b478d40418036009c4788019025900b6017811d0036009c003801100820c4c02a80470a0600f497d85d500e61c0c37e87050f021c2436680ab005a055c0ce402d812a000c006811d0036009c041802d1c9e0fdc1fd8e4d25823922016c01b002223c408e8027020e08f4447802d154e0134437826923f6023c0484083825a041c45e888f010d01ce02a882d00ca0c6c04f4047805e047400d8027000e004402083eb033a13f4053805512b6011c0bf828f00e31c14366805380ce055a020c11d00aa4afc0f480a70a0601140208053033a019e1f58097015500a6014806680cb015483680a280a737846f785f50106019492d81568083) (ReplayFast.packedGroup 4 0x1c4c6ac84e900ee11ec4fe8169004100260178005001a004c00d811d001200e40288f1b0af600442da80150006002c03f4009802600bc00d8005001a001c08e802700aa0064004882d0e061e4c01683eb006600ec2dc80b5000500ee006811d004e0154004882d0e061e4c016804500d100b600885b508ca11f4016403380aa20b437e800d015e143c321846b0e061e4c04c858f07ae139a00cc02f000a003408e8013000e006c013805505c2004401580990bc2395400c810700f205a2015c1b500460b8402a83eb00ca028c37e81d90e2605dc8b98313028246fc2744009823a01b400480af0ce615c40264009809e015428785cb0952017c18381c50065001608e802f007616bc0028f1b007600ac2d7800500b60c1c08e802f000e006c0138055008e1bf404f8041007e0022020c3e9229900fe38480b713fa47ec02c83e9230900ee015811d002600bc00d8027007a00ec04f802f002600f400e811d0036009c02a8071105900f6003802f023a0322018c04f012e022200ec013023a00bc00d802700aa02042b6801d010a00c4006819d0af6000c0c1800f801e200a018c11d0ada009c015803b03390076017801d001a16bc0ce8005805e006c0028010803b00bc08e856d0026020400d8027003a012c1838023038a00c45bc8002803b)) (q (ReplayFast.packedGroup 3 0x24006801d023a004c003801b004e015400c857b0022000c007882d0e061c143c986cd0ec600dc0838e59005202cc0c180770b0a007a014c57b0006200c70f80a9013a072433384671a022e8c1648e56801f15ec00180890142003a00cc009003a004c01780670012004c01e802f003a0474003801b002a050440a809e800300f40178009003a004c00d8001004604740138055003200a4194801080531c14366805500a50066417828f00da0284339857b0099000601e8009000a007408e8013005e001c02a800b00520054052913f000100566ac80c68017003408e801b004e41b41358e2102ee1bf40a0803503b2) (q (ReplayFast.packedGroup 2 0x7ba000c02f0036001c009801d000a002401e80010016003408e802700aa011c37e87050e261b343b1803700b22224010847b09ce398c274400b801a047401382e10022029c01580990bc2019c6f94003801e027a000c03d005e001400980070036015400082e10046004400580a28003000401e802f000a) (ReplayFast.packedGroup 1 0x15408e802f0036009c0038013003a00140068009007a002c000800f002a05040128002801f00c403380170f3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31987 : (runProg 6 (evenMask 217) (s31987,get4 s31987 0) p31987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h64 h79 h80 h84 h96 h108 h109 h112 h116 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u78 := (R u112 (R u96 (R u80 Z800 80) 96) 112)
  have u76 := (R u112 (R u96 (R u80 Z803 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z804 80) 96) 112)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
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
  have u110 := (R u126 (R u112 (R u109 Z2377 109) 112) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s31987 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4103 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5019 u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5866,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u116 Z2923 116),(R Z7027 u108 108),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4502,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u121 Z1280 121),(R Z5302 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6418,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3327,Z7208,Z3327,Z3327⟩⟩,⟨⟨Z486,(R (R Z4734 u76 76) u78 78),Z486,Z486⟩,⟨(R Z1496 u125 125),(R Z5453 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u109 Z2438 109),Z6739,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3566,Z7578,Z3566,Z3566⟩⟩,⟨⟨Z873,(R Z4871 u76 76),Z873,Z873⟩,⟨Z1764,(R Z5697 u127 127),Z1764,Z1764⟩,⟨(R u116 Z2709 116),(R Z6878 u108 108),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3780,(R Z7808 u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4243,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,(R Z5054 u78 78),Z1129,Z1129⟩,⟨(R Z1976 u110 110),Z6002,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2961 121),Z7087,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4554,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1346,(R Z5339 u127 127),Z1346,Z1346⟩,⟨Z2194,Z6506,Z2194,Z2194⟩,⟨Z3386,Z7265,Z3386,Z3386⟩⟩,⟨⟨Z535,(R Z4775 u76 76),Z535,Z535⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5480 u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u121 Z2550 121),Z6761,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3611,(R Z7627 u108 108),Z3611,Z3611⟩⟩,⟨⟨Z917,(R (R Z4902 u76 76) u127 127),Z917,Z917⟩,⟨Z1816,Z5723,Z1816,Z1816⟩,⟨(R Z2766 u125 125),Z6900,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4299,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1171 71),Z5233,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),Z6114,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),Z7121,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),Z4679,(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1388,Z5377,Z1388,Z1388⟩,⟨Z2241,Z6590,Z2241,Z2241⟩,⟨Z3443,Z7332,Z3443,Z3443⟩⟩,⟨⟨Z599,(R Z4802 u76 76),Z599,Z599⟩,⟨(R u65 Z1692 65),(R Z5531 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6822,Z2613,Z2613⟩,⟨Z3663,Z7698,Z3663,Z3663⟩⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z4947 u78 78),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1845,Z5775,Z1845,Z1845⟩,⟨Z2825,Z6926,Z2825,Z2825⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4362,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1221 84),Z5268,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u112 Z2064 112),Z6222,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u126 Z3206 126),(R Z7148 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4707 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5412,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u109 Z2334 109),(R Z6690 u108 108),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3519,Z7513,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z723 7),(R Z4843 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1740,Z5661,Z1740,Z1740⟩,⟨Z2656,(R Z6852 u108 108),Z2656,Z2656⟩,⟨Z3712,Z7751,Z3712,Z3712⟩⟩,⟨⟨Z1049,(R Z4992 u78 78),Z1049,Z1049⟩,⟨(R u109 Z1899 109),Z5808,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R Z2872 u127 127),Z6982,(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4116 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1108,(R Z5027 u78 78),Z1108,Z1108⟩,⟨Z1954,(R Z5871 u127 127),Z1954,Z1954⟩,⟨(R u57 Z2941 57),Z7041,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4515,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5308,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2140,Z6438,Z2140,Z2140⟩,⟨Z3353,Z7226,Z3353,Z3353⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4741 u76 76) u78 78),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u126 Z1533 126),Z5462,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u57 Z2509 57),(R Z6744 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,Z7590,Z3572,Z3572⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z4875 u76 76) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1787,(R Z5701 u127 127),Z1787,Z1787⟩,⟨(R u116 Z2713 116),Z6887,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3786,(R Z7823 u108 108),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4250 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1139 7),Z5198,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),Z6018,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7100,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4580,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1363,Z5357,Z1363,Z1363⟩,⟨Z2210,Z6530,Z2210,Z2210⟩,⟨Z3413,Z7271,Z3413,Z3413⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4782 u76 76),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5498 u127 127),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6794,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3633,Z7638,Z3633,Z3633⟩⟩,⟨⟨(R Z941 u20 20),(R Z4928 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1820,(R Z5742 u127 127),Z1820,Z1820⟩,⟨(R Z2771 u125 125),Z6906,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4307,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1177,Z5252,Z1177,Z1177⟩,⟨(R u71 Z2022 71),Z6130,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3047 121),Z7129,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4687,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1392,(R Z5381 u127 127),Z1392,Z1392⟩,⟨Z2250,Z6618,Z2250,Z2250⟩,⟨Z3454,(R Z7373 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u109 Z644 109),(R Z4810 u76 76),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1700 65),Z5549,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2637 u52 52),Z6832,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3672,(R Z7714 u108 108),Z3672,Z3672⟩⟩,⟨⟨(R u84 Z1010 84),(R (R Z4951 u78 78) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1851,Z5780,Z1851,Z1851⟩,⟨Z2832,Z6952,Z2832,Z2832⟩,(R (R Z3974 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4384,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1239 57),Z5274,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2079 u72 72),Z6354,(R Z2079 u72 72),(R Z2079 u72 72)⟩,⟨(R u64 Z3220 64),Z7155,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z436,Z4716,Z436,Z436⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5416 u127 127),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6714,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3527,(R Z7518 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4848 u76 76) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1749,Z5669,Z1749,Z1749⟩,⟨(R u116 Z2693 116),Z6858,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3725,(R Z7759 u108 108),Z3725,Z3725⟩⟩,⟨⟨Z1067,(R Z5000 u78 78),Z1067,Z1067⟩,⟨(R u109 Z1905 109),Z5814,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2876 u127 127),Z6989,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4038 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4196,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1119,(R Z5044 u78 78),Z1119,Z1119⟩,⟨Z1962,Z5962,Z1962,Z1962⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7049 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4540,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1322,(R Z5312 u127 127),Z1322,Z1322⟩,⟨(R (R Z2161 u46 46) u58 58),Z6470,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3372,(R Z7244 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z500,(R (R Z4747 u76 76) u78 78),Z500,Z500⟩,⟨(R u126 Z1544 126),Z5468,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2524 57),Z6752,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3585,Z7594,Z3585,Z3585⟩⟩,⟨⟨(R u84 Z901 84),(R (R Z4893 u76 76) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1791,Z5705,Z1791,Z1791⟩,⟨(R (R Z2741 u54 54) u61 61),Z6891,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3805,(R Z7829 u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4271,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),Z5206,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),Z6054,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z7109,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z315 7),Z4603,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1372,Z5363,Z1372,Z1372⟩,⟨Z2232,Z6546,Z2232,Z2232⟩,⟨Z3424,(R Z7283 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z554,(R Z4790 u76 76),Z554,Z554⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5503,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6802 u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3644,Z7651,Z3644,Z3644⟩⟩,⟨⟨(R u84 Z948 84),(R Z4934 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1827,(R Z5749 u127 127),Z1827,Z1827⟩,⟨(R u126 Z2807 126),Z6911,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4312 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1205 u20 20),Z5256,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2052 u48 48),Z6150,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z3060 121),(R Z7133 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4692 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1398,Z5403,Z1398,Z1398⟩,⟨Z2257,(R Z6638 u108 108),Z2257,Z2257⟩,⟨Z3489,Z7494,Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4817 u76 76),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1723,Z5579,Z1723,Z1723⟩,⟨(R u116 Z2644 116),Z6840,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3679,(R Z7737 u108 108),Z3679,Z3679⟩⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z4962 u78 78),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 Z1860 116),(R Z5785 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2850,Z6964,Z2850,Z2850⟩,(R Z3986 u76 76)⟩⟩,⟨⟨⟨Z141,Z4415,Z141,Z141⟩,⟨(R u121 Z1265 121),Z5280,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2099 57),Z6378,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7167 u108 108),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z453,Z4724,Z453,Z453⟩,⟨(R (R Z1470 u30 30) u61 61),Z5429,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,Z6721,Z2401,Z2401⟩,⟨Z3534,Z7532,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4858 u76 76) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,Z5676,Z1756,Z1756⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6864,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3750,Z7769,Z3750,Z3750⟩⟩,⟨⟨Z1074,(R Z5006 u78 78),Z1074,Z1074⟩,⟨Z1920,Z5855,Z1920,Z1920⟩,⟨(R u64 Z2887 64),(R Z6997 u108 108),(R u64 Z2887 64),(R u64 Z2887 64)⟩,(R (R Z4047 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4218,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1125,(R Z5049 u78 78),Z1125,Z1125⟩,⟨(R Z1971 u110 110),Z5986,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2953 121),Z7083,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z268,Z4547,Z268,Z268⟩,⟨Z1337,Z5325,Z1337,Z1337⟩,⟨(R (R Z2185 u108 108) u110 110),Z6490,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3380,(R Z7253 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z515,(R Z4768 u76 76),Z515,Z515⟩,⟨(R Z1578 u32 32),Z5475,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 Z2542 121),Z6757,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,(R Z7608 u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u84 Z905 84),(R Z4898 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1808,Z5713,Z1808,Z1808⟩,⟨Z2755,Z6895,Z2755,Z2755⟩,Z3822⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4276,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1163 71),Z5218,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2007 71),Z6074,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),Z7117,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4618 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1379,Z5371,Z1379,Z1379⟩,⟨(R Z2237 u108 108),Z6566,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3430,Z7309,Z3430,Z3430⟩⟩,⟨⟨Z561,(R Z4796 u76 76),Z561,Z561⟩,⟨(R u1 Z1666 1),(R Z5507 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2598 116),Z6813,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3651,(R Z7669 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u84 Z997 84),(R Z4940 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1836,Z5756,Z1836,Z1836⟩,⟨(R u126 Z2815 126),Z6919,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4348,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z1210 96),Z5263,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2057,Z6190,Z2057,Z2057⟩,⟨(R u64 Z3090 64),Z7142,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4702,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1416 u20 20) u32 32),(R Z5407 u127 127),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨Z2266,(R Z6658 u108 108),Z2266,Z2266⟩,⟨Z3503,Z7507,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4825 u76 76) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,(R Z5586 u127 127),Z1734,Z1734⟩,⟨(R u116 Z2649 116),Z6845,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3696,(R Z7744 u108 108),Z3696,Z3696⟩⟩,⟨⟨Z1032,(R Z4969 u78 78),Z1032,Z1032⟩,⟨(R Z1893 u45 45),Z5802,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2855,Z6974,Z2855,Z2855⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4472,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u121 Z1274 121),Z5298,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),Z6398,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,Z7203,Z3318,Z3318⟩⟩,⟨⟨Z461,(R Z4728 u127 127),Z461,Z461⟩,⟨Z1485,Z5448,Z1485,Z1485⟩,⟨(R Z2427 u45 45),Z6726,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3550,(R Z7548 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),(R Z4864 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1760,Z5693,Z1760,Z1760⟩,⟨(R u116 Z2703 116),Z6869,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3763,Z7798,Z3763,Z3763⟩⟩,⟨⟨Z1079,(R Z5015 u78 78),Z1079,Z1079⟩,⟨Z1931,(R Z5861 u127 127),Z1931,Z1931⟩,⟨(R u116 Z2910 116),(R Z7012 u108 108),(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4068 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4111 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5020 u78 78) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5868 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2928 u128 128),(R Z7031 u108 108),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z194,Z4506,Z194,Z194⟩,⟨Z1288,Z5304,Z1288,Z1288⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6422,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3328,Z7217,Z3328,Z3328⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z4735 u76 76) u78 78),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R Z1497 u125 125),Z5454,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u112 (R u80 Z2489 80) 112),Z6740,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨Z3568,Z7581,Z3568,Z3568⟩⟩,⟨⟨Z882,(R Z4872 u76 76),Z882,Z882⟩,⟨Z1765,Z5698,Z1765,Z1765⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6880 u108 108),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3782,(R Z7812 u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4246,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1132 7),(R (R Z5055 u78 78) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,Z6006,Z1977,Z1977⟩,⟨(R u121 Z2962 121),Z7092,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4571,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1347,Z5352,Z1347,Z1347⟩,⟨Z2196,Z6514,Z2196,Z2196⟩,⟨Z3388,Z7266,Z3388,Z3388⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4778 u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u96 Z1634 96),Z5494,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u121 Z2551 121),Z6763,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3613,Z7633,Z3613,Z3613⟩⟩,⟨⟨Z935,(R (R Z4903 u76 76) u127 127),Z935,Z935⟩,⟨Z1817,Z5738,Z1817,Z1817⟩,⟨(R Z2767 u125 125),Z6901,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4303,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1172 71),(R Z5234 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z6118,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),Z7125,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4683,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1389,Z5378,Z1389,Z1389⟩,⟨Z2244,Z6602,Z2244,Z2244⟩,⟨Z3445,Z7334,Z3445,Z3445⟩⟩,⟨⟨Z620,(R Z4803 u76 76),Z620,Z620⟩,⟨(R u65 Z1694 65),Z5532,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2626,Z6824,Z2626,Z2626⟩,⟨Z3665,Z7705,Z3665,Z3665⟩⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z4948 u78 78),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 Z1847 116),Z5776,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2826,Z6949,Z2826,Z2826⟩,Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4364,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 Z1223 96),Z5271,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u112 Z2067 112),Z6254,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u126 Z3208 126),Z7149,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4711,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1427 96),Z5413,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u109 Z2336 109),(R Z6698 u108 108),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3521,Z7514,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z725 7),(R Z4845 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,(R Z5662 u127 127),Z1743,Z1743⟩,⟨Z2657,Z6853,Z2657,Z2657⟩,⟨Z3713,Z7753,Z3713,Z3713⟩⟩,⟨⟨Z1051,(R Z4996 u78 78),Z1051,Z1051⟩,⟨Z1900,Z5809,Z1900,Z1900⟩,⟨(R Z2873 u127 127),Z6985,(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4118 u78 78) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1112,(R (R Z5028 u78 78) u127 127),Z1112,Z1112⟩,⟨Z1956,(R Z5872 u127 127),Z1956,Z1956⟩,⟨(R u57 Z2945 57),Z7043,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4531,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1312 u58 58),(R Z5309 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2151,Z6446,Z2151,Z2151⟩,⟨Z3355,Z7227,Z3355,Z3355⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4742 u76 76) u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u126 Z1535 126),(R Z5463 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2512 57),Z6745,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,Z7591,Z3574,Z3574⟩⟩,⟨⟨(R u84 Z892 84),(R Z4889 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1788,Z5702,Z1788,Z1788⟩,⟨Z2719,Z6888,Z2719,Z2719⟩,⟨Z3789,Z7824,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4251 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),Z5202,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),Z6026,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7103 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4583,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1364,Z5360,Z1364,Z1364⟩,⟨Z2212,Z6534,Z2212,Z2212⟩,⟨Z3415,Z7273,Z3415,Z3415⟩⟩,⟨⟨Z548,(R (R Z4783 u76 76) u127 127),Z548,Z548⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5500,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6795,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3635,(R Z7639 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R Z942 u20 20),(R Z4931 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1822,Z5745,Z1822,Z1822⟩,⟨(R u126 Z2800 126),Z6907,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4308,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1182,Z5253,Z1182,Z1182⟩,⟨(R u71 Z2023 71),Z6134,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),Z7130,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4688,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1393,Z5387,Z1393,Z1393⟩,⟨Z2251,Z6626,Z2251,Z2251⟩,⟨Z3455,(R Z7379 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4811 u76 76),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1701 65),Z5557,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2640 116),Z6834,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3674,(R Z7723 u108 108),Z3674,Z3674⟩⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z4955 u78 78),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 Z1854 116),Z5781,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2836,(R Z6955 u108 108),Z2836,Z2836⟩,(R (R Z3976 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4388,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1242 57),Z5275,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z6362,Z2083,Z2083⟩,⟨(R u64 Z3221 64),Z7158,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z440,(R Z4719 u127 127),Z440,Z440⟩,⟨Z1447,(R Z5417 u127 127),Z1447,Z1447⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6717,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3530,Z7519,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z840 65),(R Z4849 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1752,Z5670,Z1752,Z1752⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6859 u108 108),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3727,Z7762,Z3727,Z3727⟩⟩,⟨⟨Z1070,(R (R Z5001 u78 78) u127 127),Z1070,Z1070⟩,⟨Z1909,(R Z5815 u127 127),Z1909,Z1909⟩,⟨(R Z2877 u127 127),Z6993,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4207,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1121,(R Z5045 u78 78),Z1121,Z1121⟩,⟨Z1963,Z5974,Z1963,Z1963⟩,⟨(R u121 Z2949 121),Z7054,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4543,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1326,Z5317,Z1326,Z1326⟩,⟨(R (R Z2162 u46 46) u58 58),Z6474,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3373,Z7248,Z3373,Z3373⟩⟩,⟨⟨Z503,(R (R Z4748 u76 76) u78 78),Z503,Z503⟩,⟨Z1553,Z5470,Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z6754,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z7596,Z3589,Z3589⟩⟩,⟨⟨(R u84 Z902 84),(R Z4895 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1799,(R Z5706 u127 127),Z1799,Z1799⟩,⟨(R (R Z2743 u54 54) u61 61),Z6892,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3806,(R Z7837 u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4272,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1149 7),(R Z5207 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),Z6058,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),Z7110,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4610,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1373,Z5367,Z1373,Z1373⟩,⟨Z2233,Z6550,Z2233,Z2233⟩,⟨Z3425,Z7286,Z3425,Z3425⟩⟩,⟨⟨Z555,(R Z4793 u76 76),Z555,Z555⟩,⟨(R (R u96 Z1654 96) u128 128),Z5504,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u116 Z2589 116),Z6808,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3645,Z7659,Z3645,Z3645⟩⟩,⟨⟨(R u84 Z950 84),(R Z4935 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1829,Z5750,Z1829,Z1829⟩,⟨(R u126 Z2809 126),Z6912,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4316,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1206 u32 32),(R Z5257 u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2053,(R Z6154 u108 108),Z2053,Z2053⟩,⟨(R Z3069 u127 127),Z7134,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4695,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1404,Z5404,Z1404,Z1404⟩,⟨Z2258,Z6642,Z2258,Z2258⟩,⟨Z3498,Z7502,Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4820 u76 76),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1724,Z5582,Z1724,Z1724⟩,⟨(R u116 Z2645 116),Z6841,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3689,Z7741,Z3689,Z3689⟩⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z4963 u78 78),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u116 Z1863 116),Z5786,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2851,Z6971,Z2851,Z2851⟩,(R Z3988 u76 76)⟩⟩,⟨⟨⟨Z156,Z4416,Z156,Z156⟩,⟨(R u121 Z1268 121),Z5282,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2112 121),Z6382,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7169 u108 108),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z456,(R Z4725 u127 127),Z456,Z456⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5430 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2422 u45 45) u48 48),Z6723,(R (R Z2422 u45 45) u48 48),(R (R Z2422 u45 45) u48 48)⟩,⟨Z3545,Z7539,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z849 65),(R Z4859 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,Z5677,Z1757,Z1757⟩,⟨(R u116 Z2700 116),(R Z6865 u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3754,(R Z7772 u108 108),Z3754,Z3754⟩⟩,⟨⟨Z1075,(R Z5010 u78 78),Z1075,Z1075⟩,⟨Z1924,Z5858,Z1924,Z1924⟩,⟨Z2888,Z7000,Z2888,Z2888⟩,(R (R Z4048 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4220,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1126,(R (R Z5050 u78 78) u127 127),Z1126,Z1126⟩,⟨(R Z1972 u110 110),Z5990,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2955 121),Z7084,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z269,Z4548,Z269,Z269⟩,⟨Z1339,(R Z5326 u127 127),Z1339,Z1339⟩,⟨(R Z2187 u110 110),Z6494,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3382,Z7256,Z3382,Z3382⟩⟩,⟨⟨Z517,(R Z4769 u76 76),Z517,Z517⟩,⟨(R u96 Z1580 96),Z5476,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2544 121),Z6758,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3595,Z7613,Z3595,Z3595⟩⟩,⟨⟨(R u84 Z906 84),(R Z4899 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1813,Z5715,Z1813,Z1813⟩,⟨Z2758,Z6896,Z2758,Z2758⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4291,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1165 71),Z5219,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2010 71),Z6082,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3029 57),Z7118,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4619 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1384,(R Z5372 u127 127),Z1384,Z1384⟩,⟨(R Z2238 u108 108),Z6570,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3433,Z7313,Z3433,Z3433⟩⟩,⟨⟨Z562,(R Z4797 u76 76),Z562,Z562⟩,⟨(R u1 Z1668 1),(R Z5508 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2599 116),(R Z6814 u108 108),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3656,Z7672,Z3656,Z3656⟩⟩,⟨⟨(R u84 Z998 84),(R Z4941 u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1839 u52 52),Z5758,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2816 126),Z6920,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4356,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5264,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u112 Z2058 112),Z6194,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7145,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z421 65),Z4703,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1421 96),Z5409,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2267 u48 48),Z6662,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3505,(R Z7508 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),(R Z4838 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1737,Z5658,Z1737,Z1737⟩,⟨Z2651,Z6847,Z2651,Z2651⟩,⟨Z3707,Z7747,Z3707,Z3707⟩⟩,⟨⟨Z1038,(R Z4970 u78 78),Z1038,Z1038⟩,⟨Z1894,Z5804,Z1894,Z1894⟩,⟨Z2858,Z6977,Z2858,Z2858⟩,(R Z4009 u76 76)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4473,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u121 Z1276 121),Z5299,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6406,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z3319,Z7204,Z3319,Z3319⟩⟩,⟨⟨Z462,(R Z4730 u127 127),Z462,Z462⟩,⟨Z1487,Z5450,Z1487,Z1487⟩,⟨(R u112 (R u109 Z2428 109) 112),(R Z6727 u108 108),(R u112 (R u109 Z2428 109) 112),(R u112 (R u109 Z2428 109) 112)⟩,⟨Z3551,(R Z7557 u108 108),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z856 65),(R Z4865 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1761,Z5694,Z1761,Z1761⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6870 u108 108),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3775,(R Z7799 u108 108),Z3775,Z3775⟩⟩,⟨⟨Z1082,(R Z5016 u78 78),Z1082,Z1082⟩,⟨Z1937,(R Z5862 u127 127),Z1937,Z1937⟩,⟨(R u116 Z2911 116),Z7013,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4082 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4114 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5024 u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1951,Z5869,Z1951,Z1951⟩,⟨(R u57 Z2939 57),Z7037,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4510 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1302,Z5305,Z1302,Z1302⟩,⟨Z2136,Z6430,Z2136,Z2136⟩,⟨Z3351,Z7220,Z3351,Z3351⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4736 u76 76) u78 78),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R Z1498 u125 125),Z5458,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R u112 (R (R Z2501 u108 108) u110 110) 112) u128 128),Z6741,(R (R u112 (R (R Z2501 u108 108) u110 110) 112) u128 128),(R (R u112 (R (R Z2501 u108 108) u110 110) 112) u128 128)⟩,⟨Z3569,Z7588,Z3569,Z3569⟩⟩,⟨⟨Z884,(R Z4873 u76 76),Z884,Z884⟩,⟨Z1771,Z5699,Z1771,Z1771⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6884,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3783,(R Z7814 u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4247,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1135 7),(R (R Z5056 u78 78) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),Z6010,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),Z7095,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z296 u72 72),Z4575,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1349,Z5353,Z1349,Z1349⟩,⟨Z2198,(R Z6518 u108 108),Z2198,Z2198⟩,⟨Z3390,Z7267,Z3390,Z3390⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4780 u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u96 (R u80 Z1635 80) 96),Z5496,(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨Z2556,Z6767,Z2556,Z2556⟩,⟨Z3620,Z7635,Z3620,Z3620⟩⟩,⟨⟨(R Z938 u20 20),(R Z4921 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1818,Z5739,Z1818,Z1818⟩,⟨(R Z2769 u125 125),Z6903,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4304,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1174 71),Z5247,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),Z6122,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),Z7127,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4684,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1390,Z5379,Z1390,Z1390⟩,⟨Z2245,Z6610,Z2245,Z2245⟩,⟨Z3446,Z7346,Z3446,Z3446⟩⟩,⟨⟨(R Z621 u45 45),(R Z4804 u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u65 Z1695 65),Z5540,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,(R Z6825 u108 108),Z2632,Z2632⟩,⟨Z3670,(R Z7708 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R u84 Z1007 84),(R Z4949 u78 78),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1848,Z5777,Z1848,Z1848⟩,⟨Z2827,Z6950,Z2827,Z2827⟩,Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4366 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z5272,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R u112 Z2070 112),Z6282,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),Z7153,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4712,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z5414 u127 127),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u109 Z2339 109),Z6706,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3522,Z7515,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z814 1),(R Z4846 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,Z5666,Z1744,Z1744⟩,⟨Z2659,Z6856,Z2659,Z2659⟩,⟨Z3715,Z7754,Z3715,Z3715⟩⟩,⟨⟨Z1053,(R Z4998 u78 78),Z1053,Z1053⟩,⟨(R u109 Z1902 109),(R Z5810 u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2874,Z6987,Z2874,Z2874⟩,(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4120 u78 78) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1114,(R Z5042 u78 78),Z1114,Z1114⟩,⟨Z1957,Z5954,Z1957,Z1957⟩,⟨(R u57 Z2946 57),Z7044,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4535,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5310,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6454,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3357,(R Z7234 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R (R Z4745 u76 76) u78 78),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5464,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u57 Z2515 57),Z6747,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3581,Z7592,Z3581,Z3581⟩⟩,⟨⟨(R u84 Z894 84),(R Z4891 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1789,Z5703,Z1789,Z1789⟩,⟨Z2735,Z6889,Z2735,Z2735⟩,⟨Z3801,Z7826,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4256,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),Z5203,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),Z6030,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7107,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4584,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1365,Z5361,Z1365,Z1365⟩,⟨Z2226,Z6538,Z2226,Z2226⟩,⟨Z3420,(R Z7274 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z549,(R Z4787 u76 76),Z549,Z549⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5501,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6799,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3641,Z7640,Z3641,Z3641⟩⟩,⟨⟨Z943,(R Z4932 u78 78),Z943,Z943⟩,⟨Z1823,(R Z5746 u127 127),Z1823,Z1823⟩,⟨(R u126 Z2803 126),Z6909,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4310 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5254,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2030,Z6138,Z2030,Z2030⟩,⟨(R u121 Z3058 121),Z7131,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4690 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1394,Z5388,Z1394,Z1394⟩,⟨Z2252,Z6630,Z2252,Z2252⟩,⟨Z3456,Z7491,Z3456,Z3456⟩⟩,⟨⟨Z657,(R (R Z4812 u76 76) u127 127),Z657,Z657⟩,⟨Z1706,Z5575,Z1706,Z1706⟩,⟨(R u116 Z2642 116),(R Z6835 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3675,(R Z7727 u108 108),Z3675,Z3675⟩⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z4956 u78 78),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 Z1856 116),(R Z5782 u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2843,Z6956,Z2843,Z2843⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4404,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1244 57),(R Z5276 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2086 57),Z6370,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3231,(R Z7163 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z446,Z4722,Z446,Z446⟩,⟨Z1461,Z5421,Z1461,Z1461⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6719,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3531,Z7522,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z843 65),(R Z4855 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1753,(R Z5671 u127 127),Z1753,Z1753⟩,⟨(R u116 Z2697 116),Z6862,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3729,(R Z7763 u108 108),Z3729,Z3729⟩⟩,⟨⟨Z1072,(R Z5002 u78 78),Z1072,Z1072⟩,⟨(R u109 Z1911 109),(R Z5816 u127 127),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2878,Z6995,Z2878,Z2878⟩,(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4211,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1123,(R (R Z5046 u78 78) u127 127),Z1123,Z1123⟩,⟨Z1966,Z5978,Z1966,Z1966⟩,⟨(R u121 Z2951 121),Z7057,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z247,Z4544,Z247,Z247⟩,⟨Z1331,Z5321,Z1331,Z1331⟩,⟨Z2171,(R Z6478 u108 108),Z2171,Z2171⟩,⟨Z3375,Z7250,Z3375,Z3375⟩⟩,⟨⟨Z512,(R (R Z4749 u76 76) u78 78),Z512,Z512⟩,⟨Z1566,Z5471,Z1566,Z1566⟩,⟨(R u121 Z2538 121),Z6755,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3591,Z7605,Z3591,Z3591⟩⟩,⟨⟨(R u84 Z903 84),(R Z4896 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1802,(R Z5707 u127 127),Z1802,Z1802⟩,⟨(R (R Z2744 u54 54) u61 61),Z6893,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3808⟩⟩,⟨⟨⟨Z35,Z4274,Z35,Z35⟩,⟨(R u71 Z1158 71),Z5212,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),Z6062,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z7113,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4614,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1377,Z5368,Z1377,Z1377⟩,⟨Z2235,(R Z6554 u108 108),Z2235,Z2235⟩,⟨Z3427,(R Z7289 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z556,(R Z4794 u76 76),Z556,Z556⟩,⟨Z1659,(R Z5505 u127 127),Z1659,Z1659⟩,⟨(R u116 Z2590 116),Z6810,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3647,Z7660,Z3647,Z3647⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z4936 u78 78) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1831,(R Z5751 u127 127),Z1831,Z1831⟩,⟨(R u126 Z2812 126),(R Z6913 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4328,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5258,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2054 u48 48),Z6158,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3071,Z7136,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z398 1),Z4698,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1410,Z5405,Z1410,Z1410⟩,⟨Z2262,Z6650,Z2262,Z2262⟩,⟨Z3500,Z7504,Z3500,Z3500⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4823 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1726,Z5584,Z1726,Z1726⟩,⟨(R u116 Z2646 116),Z6843,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3690,Z7742,Z3690,Z3690⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4964 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1866 u108 108),(R Z5787 u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2852,Z6972,Z2852,Z2852⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4420 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u121 Z1270 121),Z5283,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6386 u108 108),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7176,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z457,(R Z4726 u127 127),Z457,Z457⟩,⟨Z1476,Z5443,Z1476,Z1476⟩,⟨(R (R Z2423 u45 45) u48 48),Z6724,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3546,(R Z7542 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z851 65),(R Z4862 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,Z5678,Z1758,Z1758⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6866,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3756,(R Z7778 u108 108),Z3756,Z3756⟩⟩,⟨⟨Z1076,(R (R Z5011 u78 78) u127 127),Z1076,Z1076⟩,⟨Z1925,(R Z5859 u127 127),Z1925,Z1925⟩,⟨(R u64 Z2898 64),Z7001,(R u64 Z2898 64),(R u64 Z2898 64)⟩,(R Z4058 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4235,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1127,(R Z5052 u78 78),Z1127,Z1127⟩,⟨(R Z1974 u110 110),Z5994,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2956 121),Z7085,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z270,(R Z4550 u127 127),Z270,Z270⟩,⟨Z1340,Z5330,Z1340,Z1340⟩,⟨(R (R Z2188 u108 108) u110 110),Z6498,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3384,(R Z7261 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z518,(R Z4772 u76 76),Z518,Z518⟩,⟨(R u96 Z1581 96),Z5478,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 Z2547 121),Z6759,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3609,(R Z7614 u108 108),Z3609,Z3609⟩⟩,⟨⟨Z909,(R (R Z4900 u76 76) u127 127),Z909,Z909⟩,⟨Z1814,(R Z5716 u127 127),Z1814,Z1814⟩,⟨Z2761,(R Z6897 u108 108),Z2761,Z2761⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4292,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1167 71),Z5220,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),(R Z6086 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3030 57),Z7119,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4620 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1385,Z5373,Z1385,Z1385⟩,⟨(R Z2239 u108 108),Z6574,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3439,Z7320,Z3439,Z3439⟩⟩,⟨⟨Z566,(R (R Z4798 u76 76) u127 127),Z566,Z566⟩,⟨(R u1 Z1672 1),Z5529,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2602 116),Z6815,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3658,Z7692,Z3658,Z3658⟩⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z4942 u78 78),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1842 u52 52),Z5759,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 Z2818 126),Z6921,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4358,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1217 96),Z5266,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2059,Z6206,Z2059,Z2059⟩,⟨(R (R Z3120 u108 108) u128 128),Z7146,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4704,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1422 84),Z5410,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2268 u48 48),(R Z6674 u108 108),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3506,Z7509,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z720 7),(R Z4839 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1738,Z5659,Z1738,Z1738⟩,⟨Z2652,Z6848,Z2652,Z2652⟩,⟨Z3708,Z7749,Z3708,Z3708⟩⟩,⟨⟨Z1044,(R Z4977 u78 78),Z1044,Z1044⟩,⟨(R Z1895 u45 45),Z5805,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2863,(R Z6978 u108 108),Z2863,Z2863⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4495,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u121 Z1277 121),Z5300,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2123 121),Z6410,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3321,Z7205,Z3321,Z3321⟩⟩,⟨⟨Z464,(R Z4731 u127 127),Z464,Z464⟩,⟨Z1490,Z5451,Z1490,Z1490⟩,⟨(R u112 (R u109 Z2429 109) 112),Z6731,(R u112 (R u109 Z2429 109) 112),(R u112 (R u109 Z2429 109) 112)⟩,⟨Z3563,(R Z7561 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z859,(R Z4866 u76 76),Z859,Z859⟩,⟨Z1762,Z5695,Z1762,Z1762⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6874 u108 108),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3776,Z7800,Z3776,Z3776⟩⟩,⟨⟨Z1088,(R Z5017 u78 78),Z1088,Z1088⟩,⟨(R (R Z1945 u46 46) u54 54),Z5864,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2914,Z7017,Z2914,Z2914⟩,(R Z4083 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4115 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1105,(R Z5026 u78 78),Z1105,Z1105⟩,⟨Z1953,(R Z5870 u127 127),Z1953,Z1953⟩,⟨(R u57 Z2940 57),Z7040,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4511 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5306 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2138,(R Z6434 u108 108),Z2138,Z2138⟩,⟨Z3352,(R Z7223 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R (R Z4739 u76 76) u78 78),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5460,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2507,Z6743,Z2507,Z2507⟩,⟨Z3570,Z7589,Z3570,Z3570⟩⟩,⟨⟨(R Z887 u20 20),(R Z4874 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1773,Z5700,Z1773,Z1773⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6885,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3784,(R Z7819 u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4248,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1137 7),Z5197,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),(R Z6014 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7097,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4579,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1358,Z5354,Z1358,Z1358⟩,⟨Z2207,Z6522,Z2207,Z2207⟩,⟨Z3412,(R Z7268 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R Z543 u76 76),(R Z4781 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u96 Z1637 96),Z5497,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2560,(R Z6775 u108 108),Z2560,Z2560⟩,⟨Z3632,Z7636,Z3632,Z3632⟩⟩,⟨⟨(R Z940 u20 20),(R Z4927 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1819,Z5741,Z1819,Z1819⟩,⟨(R Z2770 u125 125),Z6905,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4306,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1175 71),Z5248,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),Z6126,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),Z7128,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4686,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1391,Z5380,Z1391,Z1391⟩,⟨Z2246,(R Z6614 u108 108),Z2246,Z2246⟩,⟨Z3451,(R Z7358 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z625 u45 45),(R Z4807 u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u65 Z1698 65),Z5542,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u52 52),Z6831,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3671,Z7713,Z3671,Z3671⟩⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z4950 u78 78),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 Z1850 116),(R Z5778 u127 127),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2830,Z6951,Z2830,Z2830⟩,Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4368 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,Z5273,Z1235,Z1235⟩,⟨(R u112 Z2073 112),Z6350,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u64 Z3219 64),(R Z7154 u108 108),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4715,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1433 96),Z5415,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6713,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3524,Z7517,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),(R Z4847 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,Z5668,Z1746,Z1746⟩,⟨Z2665,Z6857,Z2665,Z2665⟩,⟨Z3716,(R Z7755 u108 108),Z3716,Z3716⟩⟩,⟨⟨Z1058,(R Z4999 u78 78),Z1058,Z1058⟩,⟨Z1903,Z5812,Z1903,Z1903⟩,⟨(R Z2875 u127 127),(R Z6988 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4031 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4192,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1118,(R Z5043 u78 78),Z1118,Z1118⟩,⟨Z1960,Z5958,Z1960,Z1960⟩,⟨(R u57 Z2947 57),Z7046,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4539,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5311 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6466,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3359,Z7241,Z3359,Z3359⟩⟩,⟨⟨Z499,(R (R Z4746 u76 76) u78 78),Z499,Z499⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5467,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u57 Z2518 57),Z6751,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3583,(R Z7593 u108 108),Z3583,Z3583⟩⟩,⟨⟨Z899,(R Z4892 u76 76),Z899,Z899⟩,⟨Z1790,(R Z5704 u127 127),Z1790,Z1790⟩,⟨(R (R Z2740 u54 54) u61 61),Z6890,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3803,(R Z7827 u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4260,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),Z5204,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),Z6050,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7108,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4588 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1370,(R Z5362 u127 127),Z1370,Z1370⟩,⟨Z2230,Z6542,Z2230,Z2230⟩,⟨Z3422,Z7278,Z3422,Z3422⟩⟩,⟨⟨Z550,(R Z4789 u76 76),Z550,Z550⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5502 u127 127),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6801,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3642,(R Z7648 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u84 Z945 84),(R Z4933 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1825,Z5748,Z1825,Z1825⟩,⟨(R u126 Z2806 126),Z6910,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4311 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5255,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2042,Z6142,Z2042,Z2042⟩,⟨(R u121 Z3059 121),Z7132,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z387,(R Z4691 u127 127),Z387,Z387⟩,⟨Z1397,(R Z5389 u127 127),Z1397,Z1397⟩,⟨Z2256,Z6634,Z2256,Z2256⟩,⟨Z3458,Z7492,Z3458,Z3458⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4816 u76 76),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1712,(R Z5576 u127 127),Z1712,Z1712⟩,⟨(R u116 Z2643 116),Z6839,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3677,(R Z7729 u108 108),Z3677,Z3677⟩⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z4960 u78 78),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1857,Z5784,Z1857,Z1857⟩,⟨Z2848,Z6961,Z2848,Z2848⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4408,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1248 57),Z5279,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2097 57),Z6374,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3237 u61 61),Z7166,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z452,Z4723,Z452,Z452⟩,⟨(R (R Z1469 u30 30) u61 61),Z5428,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6720,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3533,(R Z7527 u108 108),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z845 65),(R Z4857 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,Z5674,Z1755,Z1755⟩,⟨(R u116 Z2698 116),Z6863,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3732,(R Z7765 u108 108),Z3732,Z3732⟩⟩,⟨⟨Z1073,(R Z5003 u78 78),Z1073,Z1073⟩,⟨(R u109 Z1914 109),Z5854,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u64 Z2886 64),Z6996,(R u64 Z2886 64),(R u64 Z2886 64)⟩,(R (R Z4046 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4216,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1124,(R Z5048 u78 78),Z1124,Z1124⟩,⟨Z1969,Z5982,Z1969,Z1969⟩,⟨(R u121 Z2952 121),Z7058,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z267,Z4546,Z267,Z267⟩,⟨Z1336,Z5324,Z1336,Z1336⟩,⟨(R (R Z2183 u108 108) u110 110),Z6482,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3378,Z7252,Z3378,Z3378⟩⟩,⟨⟨Z514,(R (R (R Z4750 u76 76) u78 78) u127 127),Z514,Z514⟩,⟨(R Z1574 u32 32),(R Z5472 u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2541 121),Z6756,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,Z7607,Z3593,Z3593⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z4897 u76 76) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1805,Z5711,Z1805,Z1805⟩,⟨Z2751,Z6894,Z2751,Z2751⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4275,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1161 71),Z5217,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),Z6070,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),Z7115,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4616,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1378,Z5369,Z1378,Z1378⟩,⟨(R Z2236 u108 108),Z6558,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3428,Z7308,Z3428,Z3428⟩⟩,⟨⟨Z560,(R Z4795 u76 76),Z560,Z560⟩,⟨(R u1 Z1663 1),Z5506,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,Z6811,Z2596,Z2596⟩,⟨Z3649,(R Z7663 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z969,(R Z4937 u78 78),Z969,Z969⟩,⟨Z1833,(R Z5752 u127 127),Z1833,Z1833⟩,⟨(R u126 Z2813 126),Z6918,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4334,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5262,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R Z2055 u48 48),Z6166,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u64 Z3078 64),Z7140,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4699,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1415 u20 20) u32 32),Z5406,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R Z2264 u48 48),Z6654,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3501,Z7505,Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4824 u76 76),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1729,(R Z5585 u127 127),Z1729,Z1729⟩,⟨(R u116 Z2647 116),(R Z6844 u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3691,Z7743,Z3691,Z3691⟩⟩,⟨⟨Z1023,(R (R Z4965 u78 78) u127 127),Z1023,Z1023⟩,⟨Z1871,(R Z5788 u127 127),Z1871,Z1871⟩,⟨Z2854,Z6973,Z2854,Z2854⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨Z163,Z4471,Z163,Z163⟩,⟨(R u121 Z1271 121),(R Z5284 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),Z6390,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,Z7202,Z3317,Z3317⟩⟩,⟨⟨Z459,(R Z4727 u127 127),Z459,Z459⟩,⟨Z1481,Z5444,Z1481,Z1481⟩,⟨(R Z2426 u48 48),Z6725,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3547,Z7547,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z853 65),(R Z4863 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1759,(R Z5679 u127 127),Z1759,Z1759⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6868,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3757,(R Z7787 u108 108),Z3757,Z3757⟩⟩,⟨⟨Z1077,(R Z5012 u78 78),Z1077,Z1077⟩,⟨Z1928,Z5860,Z1928,Z1928⟩,⟨(R u116 Z2905 116),Z7002,(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R Z4060 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4239,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,(R (R Z5053 u78 78) u127 127),Z1128,Z1128⟩,⟨(R Z1975 u110 110),Z5998,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2957 121),Z7086,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z292,(R Z4551 u127 127),Z292,Z292⟩,⟨Z1341,Z5338,Z1341,Z1341⟩,⟨Z2189,Z6502,Z2189,Z2189⟩,⟨Z3385,Z7264,Z3385,Z3385⟩⟩,⟨⟨Z519,(R Z4774 u76 76),Z519,Z519⟩,⟨(R u96 Z1584 96),Z5479,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 Z2548 121),(R Z6760 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,(R Z7623 u108 108),Z3610,Z3610⟩⟩,⟨⟨Z915,(R Z4901 u76 76),Z915,Z915⟩,⟨Z1815,Z5719,Z1815,Z1815⟩,⟨Z2764,Z6898,Z2764,Z2764⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4295,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1169 71),(R Z5221 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2013 71),Z6102,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),Z7120,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4675,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1387,Z5376,Z1387,Z1387⟩,⟨(R Z2240 u108 108),(R Z6586 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3441,Z7322,Z3441,Z3441⟩⟩,⟨⟨(R Z569 u16 16),(R Z4801 u76 76),(R Z569 u16 16),(R Z569 u16 16)⟩,⟨(R u65 Z1689 65),Z5530,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z6818,Z2611,Z2611⟩,⟨Z3661,(R Z7693 u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z4946 u78 78),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1843 u52 52),(R Z5760 u127 127),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2821,Z6923,Z2821,Z2821⟩,Z3880⟩⟩,⟨⟨⟨Z88,Z4360,Z88,Z88⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z5267 u127 127),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u112 Z2061 112),(R Z6218 u108 108),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u126 Z3204 126),Z7147,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4706 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1424,(R Z5411 u127 127),Z1424,Z1424⟩,⟨(R u109 Z2332 109),Z6686,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3517,Z7512,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z722 7),(R Z4840 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1739,Z5660,Z1739,Z1739⟩,⟨Z2655,Z6849,Z2655,Z2655⟩,⟨Z3710,(R Z7750 u108 108),Z3710,Z3710⟩⟩,⟨⟨Z1046,(R Z4991 u78 78),Z1046,Z1046⟩,⟨(R Z1897 u45 45),(R Z5806 u127 127),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2864,Z6979,Z2864,Z2864⟩,(R Z4011 u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4499,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u121 Z1279 121),Z5301,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),Z6414,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3326,Z7206,Z3326,Z3326⟩⟩,⟨⟨Z476,(R Z4732 u127 127),Z476,Z476⟩,⟨(R Z1495 u125 125),Z5452,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u112 Z2432 112),Z6738,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3564,Z7568,Z3564,Z3564⟩⟩,⟨⟨Z864,(R (R Z4867 u76 76) u127 127),Z864,Z864⟩,⟨Z1763,Z5696,Z1763,Z1763⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6877,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3778,Z7802,Z3778,Z3778⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5018 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5865 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u116 Z2916 116),(R Z7018 u108 108),(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R Z4084 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31987 ok31987)
