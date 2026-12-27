import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s38414 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 57349) (lf 57349)) (node (lf 53328528744465) (lf 105557948628999) (lf 53328528744465) (lf 53328528744465)) (node (lf 14161633475) (lf 7822338320538517733428) (lf 14161633475) (lf 14161633475)) (node (lf 140202699612319) (lf 16442982432) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 9740205143286557491204) (lf 3227975) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 88859811120685952352403462) (lf 1080989262411497483) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 9150539923744552026166) (lf 1663051) (lf 1663051)) (node (lf 108203214755541699262988326) (lf 8560172030501967134728) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 11879587985) (lf 3391859) (lf 11879587985) (lf 11879587985)) (node (lf 7449600047) (lf 8265096191712208519192) (lf 7449600047) (lf 7449600047)) (node (lf 101553310987325458780586000) (lf 1144046255204073530) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856897071) (lf 104464342564896) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10330573015638421454856) (lf 1026915279751708683) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 135802505322647) (lf 7822338316140471222316) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287234073) (lf 1080990361923141704) (lf 53332287234073) (lf 53332287234073)) (node (lf 8121147447) (lf 122059079008326) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1204357) (lf 3326231) (lf 1204357) (lf 1204357)) (node (lf 15101075617) (lf 119855827861576) (lf 15101075617) (lf 15101075617)) (node (lf 117111747289283) (lf 8855419039062914973748) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709890961569) (lf 16443441240) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 9887652990688889487364) (lf 3178833) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15637717129) (lf 9150359763266782461976) (lf 15637717129) (lf 15637717129)) (node (lf 44535388921925) (lf 981890277923356730) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870067985174806694) (lf 118756651761676) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124826914795126800) (lf 6715425585324827770924) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 9371864829330008408128) (lf 14698569875) (lf 14698569875)) (node (lf 17114718439) (lf 118758262374436) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269787) (lf 918833285130780683) (lf 1269787) (lf 1269787)) (node (lf 483373) (lf 8855419034664868462636) (lf 483373) (lf 483373)) (node (lf 52232909905947) (lf 8412697198885266473044) (lf 52232909905947) (lf 52232909905947)) (node (lf 206716307161192) (lf 8560181067388035842110) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 1008918476045942860) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 9372026952319524274228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007331) (lf 1103509466953613406) (lf 15504007331) (lf 15504007331))) (node (node (lf 81605370723245044590002182) (lf 3359067) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 819738699897421848) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 954875276826345530) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175145191) (lf 122055723565076) (lf 16175145191) (lf 16175145191))) (node (node (lf 12147925125) (lf 864774700667502616) (lf 12147925125) (lf 12147925125)) (node (lf 16174686353) (lf 7527091331768779194412) (lf 16174686353) (lf 16174686353)) (node (lf 9002984002601856041108) (lf 9372026958916594040896) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107241) (lf 1044926379995037734) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14832378005) (lf 1144013269854748679) (lf 14832378005) (lf 14832378005)) (node (lf 140200551833775) (lf 9150404814656219037748) (lf 140200551833775) (lf 140200551833775)) (node (lf 999919527894007962) (lf 9150666047623862812768) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1720444884563509310) (lf 8191264204709729747014) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 11074183301) (lf 3391797) (lf 11074183301) (lf 11074183301)) (node (lf 11611185285) (lf 1035947767908483083) (lf 11611185285) (lf 11611185285)) (node (lf 57729259986953) (lf 8486367065097252634678) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041039229124) (lf 96766150443016) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1187857) (lf 3391845) (lf 1187857) (lf 1187857)) (node (lf 130303739076749) (lf 8412580072309605793816) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 1080983764853276730) (lf 13893198023) (lf 13893198023)) (node (lf 130857723248810) (lf 8560172038198548529174) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 10671546515) (lf 1143997877296545816) (lf 10671546515) (lf 10671546515)) (node (lf 99517816152213) (lf 7822284272944942678060) (lf 99517816152213) (lf 99517816152213)) (node (lf 14966907031) (lf 1144030862041055304) (lf 14966907031) (lf 14966907031)) (node (lf 2007267) (lf 8560145030894435418160) (lf 2007267) (lf 2007267))) (node (node (lf 4228112407) (lf 116557561364538) (lf 4228112407) (lf 4228112407)) (node (lf 12953567408) (lf 8043645206227906461748) (lf 12953567408) (lf 12953567408)) (node (lf 12913153249393756454942) (lf 1103500665089097736) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3482023)))) (node (node (node (node (lf 548869) (lf 3293455) (lf 548869) (lf 548869)) (node (lf 10625756967207516225552) (lf 954868683447631936) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55530236715075) (lf 8486421107193269551156) (lf 55530236715075) (lf 55530236715075)) (node (lf 1843297) (lf 1103500666968145956) (lf 1843297) (lf 1843297))) (node (node (lf 10268844169) (lf 3408201) (lf 10268844169) (lf 10268844169)) (node (lf 15503581351) (lf 1080990363735162982) (lf 15503581351) (lf 15503581351)) (node (lf 12175256455500821782538) (lf 9150593966940080570422) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 131407277777095) (lf 972852292208951304) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1812111379) (lf 3375481) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 9150539907251877609496) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 981890277923422272) (lf 1728595) (lf 1728595)) (node (lf 13503521126143398363182) (lf 118757993938976) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 88520954929289) (lf 1080958476085461003) (lf 88520954929289) (lf 88520954929289)) (node (lf 1107986125593821334) (lf 8486421102795223040044) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12691900407449987383320) (lf 1144046255204073544) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17114800375) (lf 14496235600) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1204359) (lf 3162395) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624741008) (lf 123154631229512) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 117111747289221) (lf 8486511179185817124916) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709958062240) (lf 1103509464806129726) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 11611021453) (lf 3293521) (lf 11611021453) (lf 11611021453)) (node (lf 1044931881714614408) (lf 810731500642664472) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1495239061920104516) (lf 1080969471201902650) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 57731273498697) (lf 82473304375316) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 46732801122309) (lf 83571943604235) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702701) (lf 7527082324569524437036) (lf 11879702701) (lf 11879702701)) (node (lf 1531272257522516036) (lf 9150539929242110165056) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114718383) (lf 96768163708966) (lf 17114718383) (lf 17114718383))) (node (node (lf 10671579283) (lf 981883680853491723) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 8855464070661142249516) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275482) (lf 9150593983432754987092) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 136905708437736) (lf 1071961172301447230) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 2483134469) (lf 3227943) (lf 2483134469) (lf 2483134469)) (node (lf 55528894275619) (lf 1008922873824018516) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503777987) (lf 918834384642457654) (lf 15503777987) (lf 15503777987)) (node (lf 55531981545509) (lf 7231790284410349322248) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1433745) (lf 3162463) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 918817891968040984) (lf 3020251173) (lf 3020251173)) (node (lf 8707854107422429315212) (lf 1080976068271767610) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712016101) (lf 1044916484390387732) (lf 16712016101) (lf 16712016101))) (node (node (lf 7822230218758660702340) (lf 954846692946640920) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691421747) (lf 94562832302124) (lf 3691421747) (lf 3691421747)) (node (lf 14564352199) (lf 1008918473160097864) (lf 14564352199) (lf 14564352199)) (node (lf 132507124990184) (lf 11409162282) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 120957017735316) (lf 100064618414134) (lf 120957017735316) (lf 120957017735316)) (node (lf 1144019871287656606) (lf 918833285130829876) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1810651) (lf 9150666049822886068324) (lf 1810651) (lf 1810651)) (node (lf 140204243271870) (lf 8560262136579375169606) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 73735) (lf 3522871) (lf 73735) (lf 73735)) (node (lf 15369281669) (lf 1026943869671735392) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745221) (lf 954863182198407222) (lf 57730333745221) (lf 57730333745221)) (node (lf 9003074085041038983332) (lf 111059801817096) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5435957261) (lf 3359079) (lf 5435957261) (lf 5435957261)) (node (lf 1062944631225090188) (lf 9371810764144247308312) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714439) (lf 1035951066443415610) (lf 16040714439) (lf 16040714439)) (node (lf 1974509) (lf 91269800181786) (lf 1974509) (lf 1974509))) (node (node (lf 1253401) (lf 819749699509993516) (lf 1253401) (lf 1253401)) (node (lf 134152566636692) (lf 8855301941074556616748) (lf 134152566636692) (lf 134152566636692)) (node (lf 1108007568621060246) (lf 1080983764853276744) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2023635) (lf 118760007204926) (lf 2023635) (lf 2023635))) (node (node (lf 10805829783) (lf 125351036928007) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 8855301945472603127860) (lf 1597507) (lf 1597507)) (node (lf 123710025195727) (lf 134699570298892) (lf 123710025195727) (lf 123710025195727)) (lf 3178761)))) (node (node (node (node (lf 286731) (lf 3227925) (lf 286731) (lf 286731)) (node (lf 12953329823) (lf 1035933476740448320) (lf 12953329823) (lf 12953329823)) (node (lf 55531042054213) (lf 8265096207105371308084) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332287299617) (lf 134701986218032) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 221195) (lf 3195211) (lf 221195) (lf 221195)) (node (lf 11879637157) (lf 6641602569237720039448) (lf 11879637157) (lf 11879637157)) (node (lf 120410282221763) (lf 9150611981338590085174) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407143526599) (lf 81373255860236) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10403094675) (lf 3473785) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 8855446045267516456984) (lf 12819226791) (lf 12819226791)) (node (lf 1745107) (lf 1080969471201968192) (lf 1745107) (lf 1745107)) (node (lf 16175194343) (lf 882793493264105504) (lf 16175194343) (lf 16175194343))) (node (node (lf 119307817394325) (lf 819754097556504628) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959840795) (lf 8265096202707324796972) (lf 3959840795) (lf 3959840795)) (node (lf 14564368537) (lf 9150539935839179931724) (lf 14564368537) (lf 14564368537)) (node (lf 17114783975) (lf 127557845188696) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335435) (lf 3293467) (lf 1335435) (lf 1335435)) (node (lf 2886000675) (lf 126450682888203) (lf 2886000675) (lf 2886000675)) (node (lf 954875284410613892) (lf 8486529193584326639668) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6778806339) (lf 1103503967650562116) (lf 6778806339) (lf 6778806339))) (node (node (lf 13758472325) (lf 3424597) (lf 13758472325) (lf 13758472325)) (node (lf 1400875) (lf 8264952076524132401176) (lf 1400875) (lf 1400875)) (node (lf 1495239061920055308) (lf 116553870278714) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 66528037642341) (lf 90169885884436) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10268876947) (lf 123154362793995) (lf 10268876947) (lf 10268876947)) (node (lf 132504104607919) (lf 8412526040109193527340) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531272257522401300) (lf 8855446067257749012544) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1974385) (lf 111061815083046) (lf 1974385) (lf 1974385))) (node (node (lf 981871590588432522) (lf 1026919677798285323) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34638576148527) (lf 7084369478396991160372) (lf 34638576148527) (lf 34638576148527)) (node (lf 121510733373595) (lf 9371972926716181774420) (lf 121510733373595) (lf 121510733373595)) (node (lf 2007277) (lf 8560199085085080240196) (lf 2007277) (lf 2007277)))) (node (node (node (lf 4630814725) (lf 3195179) (lf 4630814725) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 1035944471856726100) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166964805) (lf 1035927976698921014) (lf 48933166964805) (lf 48933166964805)) (node (lf 1603338648727093284) (lf 7969669054559328321544) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1695883) (lf 3375457) (lf 1695883) (lf 1695883)) (node (lf 26941055082509) (lf 1026904284635545624) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 1008922871206674490) (lf 6376005711) (lf 6376005711)) (node (lf 16040960203) (lf 104463671476246) (lf 16040960203) (lf 16040960203))) (node (node (lf 84022336846697872777953286) (lf 1026904284635267079) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170915) (lf 1008900880973905964) (lf 12148170915) (lf 12148170915)) (node (lf 14967054487) (lf 1117004865827602504) (lf 14967054487) (lf 14967054487)) (node (lf 132506990739632) (lf 8560172049193664806954) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1302559) (lf 1008906381418037302) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1026919677798334516) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 1103472077786349576) (lf 14832804045) (lf 14832804045)) (node (lf 3162371) (lf 1044953867785797712) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122439) (lf 3547567) (lf 1122439) (lf 1122439)) (node (lf 125906229436549) (lf 1080987064931844192) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852041) (lf 1080963973643829302) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273252903) (lf 127552476479496) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288604689) (lf 3309935) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 1026904284635660312) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192783) (lf 1035953265466703930) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177957) (lf 108861986488346) (lf 16175177957) (lf 16175177957))) (node (node (lf 18143619768329) (lf 864785695783780396) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307581975) (lf 954857684640268332) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 1035951066443415624) (lf 1777753) (lf 1777753)) (node (lf 1728691) (lf 13153992772) (lf 1728691) (lf 1728691))) (node (node (lf 12819095707) (lf 126453166161978) (lf 12819095707) (lf 12819095707)) (node (lf 5570617411) (lf 954862082686779444) (lf 5570617411) (lf 5570617411)) (node (lf 17114603743) (lf 1103500665894404116) (lf 17114603743) (lf 17114603743)) (lf 3293449)))) (node (node (node (node (lf 548899) (lf 3162391) (lf 548899) (lf 548899)) (node (lf 12953329817) (lf 112159246352456) (lf 12953329817) (lf 12953329817)) (node (lf 97926090784102505085681668) (lf 9150539922645040398388) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457250336) (lf 16443277380) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1269899) (lf 3391821) (lf 1269899) (lf 1269899)) (node (lf 15637815463) (lf 7527046284777389129752) (lf 15637815463) (lf 15637815463)) (node (lf 14698537163) (lf 9372062982216054931510) (lf 14698537163) (lf 14698537163)) (node (lf 135805189808295) (lf 107761535320076) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622125) (lf 9150611964845915668504) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794259) (lf 8265060184905422045248) (lf 1794259) (lf 1794259)) (node (lf 140203907735783) (lf 96768029491236) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 972865490711134356) (lf 864790093830291508) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 32439015923739) (lf 9150539918246993887276) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709622493337) (lf 9150611993433217990732) (lf 123709622493337) (lf 123709622493337)) (node (lf 16577781943) (lf 882809985938522174) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597603) (lf 3244321) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 136348502523976) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276964839556) (lf 8855473082258443518004) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369789635) (lf 1103509465611436106) (lf 15369789635) (lf 15369789635))) (node (node (lf 647185) (lf 3178841) (lf 647185) (lf 647185)) (node (lf 11745468587) (lf 9150395792063801491480) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849485) (lf 126450682888250) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789404901) (lf 107762072190996) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12147957909) (lf 819738704125280280) (lf 12147957909) (lf 12147957909)) (node (lf 106114751766673) (lf 9371756731943835041836) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 9371972915721065496640) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129454063665) (lf 127554489745446) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094669) (lf 1080962874132037643) (lf 10403094669) (lf 10403094669)) (node (lf 106115691372703) (lf 8264961099116549947444) (lf 106115691372703) (lf 106115691372703)) (node (lf 999920078253867210) (lf 8855446081551400173658) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2089087) (lf 8560262135479863541828) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221568645) (lf 3211569) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499043) (lf 1144030862041055243) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729796874311) (lf 7527136373262611120182) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307766132933) (lf 90169080578056) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1433759) (lf 3490145) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 1143997876692008984) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 1117009263874179130) (lf 7449731147) (lf 7449731147)) (node (lf 16040878283) (lf 118757322850326) (lf 16040878283) (lf 16040878283))) (node (node (lf 10256632915856606773254) (lf 1035911486507892760) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 819754100241744018) (lf 1116987273641410604) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14967005383) (lf 1026937269984591944) (lf 14967005383) (lf 14967005383)) (node (lf 811059) (lf 108863462883376) (lf 811059) (lf 811059))) (node (node (lf 6375612447) (lf 9328721978) (lf 6375612447) (lf 6375612447)) (node (lf 4362477601) (lf 1144013269854797876) (lf 4362477601) (lf 4362477601)) (node (lf 69825498701915) (lf 1103489669972656136) (lf 69825498701915) (lf 69825498701915)) (lf 3252619))) (node (node (node (lf 1122313) (lf 3260741) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 1117015860944044043) (lf 56628540203047) (lf 56628540203047)) (node (lf 99135754491495030974873608) (lf 9371864823832450269238) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 61029808136231) (lf 855758701360300040) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10805715085) (lf 3457393) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 7822338305145354944536) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192777) (lf 1080990361923141690) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906676909) (lf 8560172040397571784730) (lf 15906676909) (lf 15906676909))) (node (node (lf 48930482233365) (lf 918828891312324652) (lf 48930482233365) (lf 48930482233365)) (node (lf 11437512780695877238806) (lf 1035922479140896812) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426865737) (lf 1035953265466703944) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007253) (lf 130855037943876) (lf 2007253) (lf 2007253))) (node (node (lf 14966841503) (lf 136348770959418) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 1035926877187407924) (lf 15235326147) (lf 15235326147)) (node (lf 14967070927) (lf 134700241387542) (lf 14967070927) (lf 14967070927)) (lf 3244301))))) (node (node (node (node (node (lf 90117) (lf 3211535) (lf 90117) (lf 90117)) (node (lf 53330676293657) (lf 105562176553024) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235375299) (lf 8043699249423435006004) (lf 15235375299) (lf 15235375299)) (node (lf 17114587343) (lf 1103509462792863776) (lf 17114587343) (lf 17114587343))) (node (node (lf 9740205143287027277830) (lf 3260743) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12282290339) (lf 1080989264223535204) (lf 12282290339) (lf 12282290339)) (node (lf 50033081294923) (lf 9371900852629469298742) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407277777123) (lf 891787498379329544) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 792721505079361672) (lf 3424627) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11879702699) (lf 8412670144302153367576) (lf 11879702699) (lf 11879702699)) (node (lf 101553901283135817486237712) (lf 1144050653250650170) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 69826572574799) (lf 107762877497376) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 88520954929301) (lf 1026915282369413164) (lf 88520954929301) (lf 88520954929301)) (node (lf 855784546461073558) (lf 8043699245025388494892) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769369) (lf 1117019159478976584) (lf 66526963769369) (lf 66526963769369)) (node (lf 8523800679) (lf 127556637229126) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1335429) (lf 3424537) (lf 1335429) (lf 1335429)) (node (lf 106113677861009) (lf 123151745351687) (lf 106113677861009) (lf 106113677861009)) (node (lf 125907840311491) (lf 9150566944242804670516) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709958095064) (lf 16443490398) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 9887797105876965343236) (lf 3211601) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15637815433) (lf 9371720692151699734552) (lf 15637815433) (lf 15637815433)) (node (lf 44535388921869) (lf 1008911876090232890) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908841) (lf 127552744914956) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (node (lf 91882494649641645491191824) (lf 810742494819418156) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1744981) (lf 8265096213702441074752) (lf 1744981) (lf 1744981)) (node (lf 16040911055) (lf 127554355527716) (lf 16040911055) (lf 16040911055))) (node (node (lf 50031738740763) (lf 954862082686615559) (lf 50031738740763) (lf 50031738740763)) (node (lf 532533) (lf 8855446056262632734764) (lf 532533) (lf 532533)) (node (lf 52232909840411) (lf 8412724220483030745172) (lf 52232909840411) (lf 52232909840411)) (node (lf 206716307161176) (lf 909831583702794302) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 1026932871938015239) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106405347334) (lf 9372062981116543303732) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1859779) (lf 1103512766159634536) (lf 1859779) (lf 1859779))) (node (node (lf 1187979) (lf 3391835) (lf 1187979) (lf 1187979)) (node (lf 26941055131685) (lf 9371765728147973521432) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 981896874993221690) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712016103) (lf 127553281785876) (lf 16712016103) (lf 16712016103))) (node (node (lf 14295408773) (lf 83571943997464) (lf 14295408773) (lf 14295408773)) (node (lf 132504104607889) (lf 9150404810258172526636) (lf 132504104607889) (lf 132504104607889)) (node (lf 9003002017000365523092) (lf 9372062987713613070400) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107185) (lf 96768432144426) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14832377997) (lf 1144013269854748683) (lf 14832377997) (lf 14832377997)) (node (lf 140200551833759) (lf 9371765743541136310324) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305051) (lf 9372063005305799114848) (lf 15101305051) (lf 15101305051)) (node (lf 140204310257855) (lf 972886377069412422) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 13221666949) (lf 3522869) (lf 13221666949) (lf 13221666949)) (node (lf 15369347237) (lf 1080983766665396314) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852101) (lf 9150449851752004452406) (lf 48933703852101) (lf 48933703852101)) (node (lf 9003074085041039229092) (lf 104462731952136) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1140957193) (lf 3424613) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 8486367048604578218008) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 1117012562409111610) (lf 14966972619) (lf 14966972619)) (node (lf 130857723052202) (lf 891795194960723990) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 12282159251) (lf 810742494416699399) (lf 12282159251) (lf 12282159251)) (node (lf 134152566751396) (lf 8265006130714777223212) (lf 134152566751396) (lf 134152566751396)) (node (lf 16577716375) (lf 1008926169741606984) (lf 16577716375) (lf 16577716375)) (node (lf 2007251) (lf 107764890763326) (lf 2007251) (lf 2007251))) (node (node (lf 6375596055) (lf 119852807700491) (lf 6375596055) (lf 6375596055)) (node (lf 12953567392) (lf 8265006135112823734324) (lf 12953567392) (lf 12953567392)) (node (lf 105785658228184424664121374) (lf 1103509461182251016) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3514795)))) (node (node (node (node (lf 155655) (lf 3326223) (lf 155655) (lf 155655)) (node (lf 87046201075363972919787536) (lf 1008911878707740736) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55531042021443) (lf 8855355988668131672116) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690018385) (lf 16443031590) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 684626317392527492) (lf 3457353) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15503646887) (lf 1117024658043895920) (lf 15503646887) (lf 15503646887)) (node (lf 12175256455500754599946) (lf 9371954895824997842998) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407277777063) (lf 1044909887320621064) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1812127763) (lf 3408249) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 9371900836136794882072) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 1008911876090298432) (lf 6107603027) (lf 6107603027)) (node (lf 13503584177088541343790) (lf 122056528871456) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 119307817394327) (lf 1080958477897957420) (lf 119307817394327) (lf 119307817394327)) (node (lf 1107989974220062870) (lf 8855355984270085161004) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 103972048137830297449857048) (lf 1144050653250650184) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712130791) (lf 14898937936) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1335431) (lf 3195163) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 125353386082376) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 8855446060660679245876) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709823844512) (lf 1103490773510832196) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 13758505101) (lf 3342673) (lf 13758505101) (lf 13758505101)) (node (lf 127554490237064) (lf 7527082313574408159256) (lf 127554490237064) (lf 127554490237064)) (node (lf 12248998395249496195084) (lf 1116998268757737530) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 66528037642343) (lf 7969669061156398088212) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10182836929063844724740) (lf 100064618266635) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106114751783085) (lf 7822230229749414133804) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531272257522515988) (lf 9371900858127027437632) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 140203773452495) (lf 104464745218086) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14698143899) (lf 981883684142137396) (lf 14698143899) (lf 14698143899)) (node (lf 35738356244535) (lf 9371981911925203976236) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224209946) (lf 9371954912317672259668) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 136905708437720) (lf 891820483728162884) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 4630618117) (lf 3260711) (lf 4630618117) (lf 4630618117)) (node (lf 55528894341157) (lf 1008922874092453972) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503843527) (lf 954863182198292534) (lf 15503843527) (lf 15503843527)) (node (lf 57731139018789) (lf 7305577260705321746440) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695889) (lf 3244383) (lf 1695889) (lf 1695889)) (node (lf 24741897609229) (lf 954846689523875864) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097415308) (lf 1117004865827602490) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16712081641) (lf 87970996813846) (lf 16712081641) (lf 16712081641))) (node (node (lf 1237015) (lf 954846689523597323) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 918828887084318764) (lf 3959873587) (lf 3959873587)) (node (lf 14564352151) (lf 1026932871938015304) (lf 14564352151) (lf 14564352151)) (node (lf 1085498367919587504) (lf 118758665027626) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 120957017735308) (lf 100064886849590) (lf 120957017735308) (lf 120957017735308)) (node (lf 1144019871287591070) (lf 954862082686664756) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101305045) (lf 9372026978707803340900) (lf 15101305045) (lf 15101305045)) (node (lf 140204243140798) (lf 999910174259544138) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 188423) (lf 3391803) (lf 188423) (lf 188423)) (node (lf 99517413499013) (lf 1035951068658057312) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166948361) (lf 981884780365283382) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 9127460872) (lf 1892455) (lf 1892455))) (node (node (lf 2214731785) (lf 3424615) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693858444) (lf 918817891968155672) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 1080987063388209210) (lf 16040845519) (lf 16040845519)) (node (lf 1941733) (lf 93468823470106) (lf 1941733) (lf 1941733))) (node (node (lf 18143619768341) (lf 94561892663303) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499191) (lf 9150449846254446313516) (lf 1499191) (lf 1499191)) (node (lf 1108004269683425430) (lf 1117012562409111624) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2023603) (lf 127556100358206) (lf 2023603) (lf 2023603))) (node (node (lf 12819112095) (lf 125351036928011) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 9150449850652492824628) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862875) (lf 1103500665357533196) (lf 140202833862875) (lf 140202833862875)) (lf 3211529)))) (node (node (node (node (lf 548875) (lf 3277077) (lf 548875) (lf 548875)) (node (lf 15100813471) (lf 1080969473014235200) (lf 15100813471) (lf 15100813471)) (node (lf 55531042086981) (lf 8412670159695316156468) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457315920) (lf 1103500667773452336) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 352267) (lf 3244363) (lf 352267) (lf 352267)) (node (lf 11208532105) (lf 774702702684110872) (lf 11208532105) (lf 11208532105)) (node (lf 13758980291) (lf 9371972910223507357750) (lf 13758980291) (lf 13758980291)) (node (lf 127008828350631) (lf 91268860657676) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 12013707411) (lf 3506553) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 9150593950447406153752) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 1116998268757803072) (lf 14698586323) (lf 14698586323)) (node (lf 17114734831) (lf 1044923081460154400) (lf 17114734831) (lf 17114734831))) (node (node (lf 119307280490633) (lf 98959939239947) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959775259) (lf 8412670155297269645356) (lf 3959775259) (lf 3959775259)) (node (lf 16711950553) (lf 8412724216084984234060) (lf 16711950553) (lf 16711950553)) (node (lf 2089207) (lf 127558247841886) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1597579) (lf 3326235) (lf 1597579) (lf 1597579)) (node (lf 11208532131) (lf 126453166161992) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878448541828) (lf 8855464075059188760628) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6778806307) (lf 1103509465208782916) (lf 6778806307) (lf 6778806307))) (node (node (lf 13758734477) (lf 3473749) (lf 13758734477) (lf 13758734477)) (node (lf 90067113590792198824411146) (lf 8412526029114077249560) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849541) (lf 119852807815226) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129454227529) (lf 91269397528596) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12147925139) (lf 810731499300257799) (lf 12147925139) (lf 12147925139)) (node (lf 12953460909) (lf 8486313016404165951532) (lf 12953460909) (lf 12953460909)) (node (lf 119311307530389) (lf 9150593972437638709312) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856913489) (lf 11140726822) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805797013) (lf 1026919680415924276) (lf 10805797013) (lf 10805797013)) (node (lf 69823216705591) (lf 819754093060210740) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066955) (lf 9150666041026793046100) (lf 122610245066955) (lf 122610245066955)) (node (lf 2007261) (lf 972885277557784644) (lf 2007261) (lf 2007261)))) (node (node (node (lf 9463472261) (lf 3244331) (lf 9463472261) (lf 9463472261)) (node (lf 11611185315) (lf 1080980467862077524) (lf 11611185315) (lf 11611185315)) (node (lf 57729259987013) (lf 1080963973643714614) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474425541) (lf 84671522357256) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1302663) (lf 3408225) (lf 1302663) (lf 1302663)) (node (lf 3288702989) (lf 1035911484024504344) (lf 3288702989) (lf 3288702989)) (node (lf 7449747535) (lf 1026937269984591930) (lf 7449747535) (lf 7449747535)) (node (lf 16040960171) (lf 107762206408726) (lf 16040960171) (lf 16040960171))) (node (node (lf 10256524826167014998022) (lf 1026904286984699928) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12148170899) (lf 1026915279751823404) (lf 12148170899) (lf 12148170899)) (node (lf 16577667271) (lf 1144026463994478664) (lf 16577667271) (lf 16577667271)) (node (lf 974947) (lf 7969885246033140170794) (lf 974947) (lf 974947))) (node (node (lf 2214846491) (lf 105557411708939) (lf 2214846491) (lf 2214846491)) (node (lf 4362592305) (lf 1035926877187293236) (lf 4362592305) (lf 4362592305)) (node (lf 1810645) (lf 1103473177297993736) (lf 1810645) (lf 1810645)) (node (lf 3187075) (lf 1071984262045827152) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1237127) (lf 3178821) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 1080987065200279648) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 1116992771199664182) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029808365639) (lf 130851011411976) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 5436088337) (lf 3375473) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 1080947480969412632) (lf 4228259887) (lf 4228259887)) (node (lf 53331750395977) (lf 1080989262411497530) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177933) (lf 111061009776666) (lf 16175177933) (lf 16175177933))) (node (node (lf 48930482233367) (lf 94567060275244) (lf 48930482233367) (lf 48930482233367)) (node (lf 65424633159703) (lf 981879282807144492) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332425) (lf 1080987063388209224) (lf 53332287332425) (lf 53332287332425)) (node (lf 1108019663920054450) (lf 118760409858116) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14966579355) (lf 131948912001035) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 981883680853655604) (lf 13356277955) (lf 13356277955)) (node (lf 15101321375) (lf 1103509461987557396) (lf 15101321375) (lf 15101321375)) (lf 3326217)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211543) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813465) (lf 112159514787912) (lf 15100813465) (lf 15100813465)) (node (lf 97926681079912863791333380) (lf 9371900851529957670964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401054597152) (lf 16443293766) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1400971) (lf 3440973) (lf 1400971) (lf 1400971)) (node (lf 15637733513) (lf 7822194189957278826520) (lf 15637733513) (lf 15637733513)) (node (lf 14698504387) (lf 105557948629050) (lf 14698504387) (lf 14698504387)) (node (lf 9076870068535266394310) (lf 108861046964236) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446959) (lf 9371972893730832941080) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728707) (lf 8412634137495366893632) (lf 1728707) (lf 1728707)) (node (lf 132507192058031) (lf 107763145932836) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 972861642219094152) (lf 98965106786356) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11584834533905444192282) (lf 9371900847131911159852) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 136903762026649) (lf 9371972922318135263308) (lf 136903762026649) (lf 136903762026649)) (node (lf 2023607) (lf 8560172060188781084734) (lf 2023607) (lf 2023607)))) (node (node (node (lf 7158066364012550996100) (lf 3277089) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 136348770959432) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 9150620987438333214772) (lf 1630279) (lf 1630279)) (node (lf 15369789603) (lf 134704670638160) (lf 15369789603) (lf 15369789603))) (node (node (lf 385055) (lf 3227993) (lf 385055) (lf 385055)) (node (lf 11611234467) (lf 9371756720948718764056) (lf 11611234467) (lf 11611234467)) (node (lf 130305886871693) (lf 131948912115770) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835916005) (lf 108861583835156) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14295441557) (lf 83566776221703) (lf 14295441557) (lf 14295441557)) (node (lf 132504104607917) (lf 819749694074175532) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510330671253) (lf 8855473088855513284672) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657386792662138960) (lf 130853024677926) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14832328853) (lf 1080962875944468532) (lf 14832328853) (lf 14832328853)) (node (lf 140200686117047) (lf 8412535051706494795828) (lf 140200686117047) (lf 140200686117047)) (node (lf 999920078253867162) (lf 8855464099248444571744) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 69826438225983) (lf 8560289157077627813956) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 10000375941) (lf 3244337) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 1008926169741606923) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 7822284278442500816950) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307766132901) (lf 91268592222216) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1695903) (lf 3514795) (lf 1695903) (lf 1695903)) (node (lf 130303739125901) (lf 864774696171208728) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 1144030862041055290) (lf 6375989319) (lf 6375989319)) (node (lf 16040878251) (lf 122055857782806) (lf 16040878251) (lf 16040878251))) (node (node (lf 10268893331) (lf 1080947482513244184) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 1144008871808286764) (lf 1482805) (lf 1482805)) (node (lf 14967005335) (lf 1035944469373550664) (lf 14967005335) (lf 14967005335)) (node (lf 679987) (lf 11811815472) (lf 679987) (lf 679987))) (node (node (lf 2080595991) (lf 112155286781963) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 864790089333997620) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825498701903) (lf 1103490769484300296) (lf 69825498701903) (lf 69825498701903)) (lf 3260675))) (node (node (node (lf 9739988966106397196292) (lf 3342661) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 1144037459715145824) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99135754527523827993837576) (lf 8265096208204882935862) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 65427854647335) (lf 7305793433487435923464) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 11879456909) (lf 3482023) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 8265060162915189489688) (lf 7449468971) (lf 7449468971)) (node (lf 53331750363153) (lf 1117019159478976570) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906480301) (lf 1044919782925271066) (lf 15906480301) (lf 15906480301))) (node (node (lf 48929945329673) (lf 954857688331354156) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642841239) (lf 1080958476085690412) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972287513) (lf 1080989262411497544) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007221) (lf 111063962566726) (lf 2007221) (lf 2007221))) (node (node (lf 1318945) (lf 139646432919559) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 1080962874132201524) (lf 13624729795) (lf 13624729795)) (node (lf 17114587355) (lf 1103500666028621846) (lf 17114587355) (lf 17114587355)) (lf 3260685))))) (node (node (node (node (node (lf 155653) (lf 3244303) (lf 155653) (lf 155653)) (node (lf 10625612834976808763408) (lf 105557948629003) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8338874188302428700867) (lf 8265060178308352278580) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114587295) (lf 16443015204) (lf 17114587295) (lf 17114587295))) (node (node (lf 9731907717) (lf 3293511) (lf 9731907717) (lf 9731907717)) (node (lf 15503515811) (lf 1144039658134208519) (lf 15503515811) (lf 15503515811)) (node (lf 99739700883462732043010058) (lf 8855419040162426601526) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608643271) (lf 7969885227341442498568) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1204243) (lf 3506547) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 8486457120597125791768) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298487312) (lf 918839882200711232) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 69826572574767) (lf 108862389141536) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84122774184073) (lf 1035922479140667403) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107989974220161190) (lf 8265060173910305767468) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426767385) (lf 1144040757645852744) (lf 66526426767385) (lf 66526426767385)) (node (lf 8523800631) (lf 130855172161606) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1597573) (lf 3490073) (lf 1597573) (lf 1597573)) (node (lf 123708011454617) (lf 123154362794056) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377182403) (lf 9371927873127721943092) (lf 125908377182403) (lf 125908377182403)) (node (lf 1013431976714764448) (lf 16443572328) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 81000834017446539126980612) (lf 3244369) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768164659336) (lf 810731499703140376) (lf 96768164659336) (lf 96768164659336)) (node (lf 42336231399437) (lf 1026926274868150330) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243941) (lf 8560145011103226118156) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 46732801122323) (lf 3473791) (lf 46732801122323) (lf 46732801122323)) (node (lf 11216124835161333678096) (lf 7084360466799689891884) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48933972369429) (lf 8486457142587358347328) (lf 48933972369429) (lf 48933972369429)) (node (lf 16040911023) (lf 7969885242734605287460) (lf 16040911023) (lf 16040911023))) (node (node (lf 10404224882845061103626) (lf 954862082686615563) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 532525) (lf 9150593961442522431532) (lf 532525) (lf 532525)) (node (lf 50033349713947) (lf 8486511196778003169364) (lf 50033349713947) (lf 50033349713947)) (node (lf 206716307046488) (lf 972881979022901310) (lf 206716307046488) (lf 206716307046488)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 1026932874287022156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106338197510) (lf 864791188308705334) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1859747) (lf 76974940848136) (lf 1859747) (lf 1859747))) (node (node (lf 1187975) (lf 3440987) (lf 1187975) (lf 1187975)) (node (lf 3288703019) (lf 864774695634288664) (lf 3288703019) (lf 3288703019)) (node (lf 1062962225558880396) (lf 1008918473160097850) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905372803301) (lf 130851816718356) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14295670933) (lf 83572212432920) (lf 14295670933) (lf 14295670933)) (node (lf 8855301943827497320592) (lf 9371765739143089799212) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9003002018649834291348) (lf 954875276826345544) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192074417) (lf 104465013653546) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14832279693) (lf 100059450884107) (lf 14832279693) (lf 14832279693)) (node (lf 864796144030826654) (lf 864790088797077556) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853205) (lf 8855473108646722584676) (lf 14832853205) (lf 14832853205)) (node (lf 140203773386943) (lf 1044943972181082182) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 13221798021) (lf 13221798021)) (node (lf 12148056197) (lf 1026943867054456839) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874309) (lf 9371810780636921724982) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003056068993060733092) (lf 107761266884616) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 2214731789) (lf 3457381) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693907620) (lf 8855301930079440338968) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 1144034160575987770) (lf 16040714443) (lf 16040714443)) (node (lf 129757540335786) (lf 7969885235038023893014) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 12282224791) (lf 810742494416699403) (lf 12282224791) (lf 12282224791)) (node (lf 134152566751380) (lf 8412580083304722071596) (lf 134152566751380) (lf 134152566751380)) (node (lf 1108007568621060294) (lf 1026940568519524424) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2007219) (lf 108864402407486) (lf 2007219) (lf 2007219))) (node (node (lf 6375858207) (lf 119856096297018) (lf 6375858207) (lf 6375858207)) (node (lf 106115624206496) (lf 8412580087702768582708) (lf 106115624206496) (lf 106115624206496)) (node (lf 12913288357932668928030) (lf 1103512759717183496) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3547567)))) (node (node (node (node (lf 548871) (lf 3178773) (lf 548871) (lf 548871)) (node (lf 10625756967207516176400) (lf 1008911878976176192) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 46734412161093) (lf 9150503893848021368884) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018337) (lf 16443113520) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1138699) (lf 3490121) (lf 1138699) (lf 1138699)) (node (lf 127005875298467) (lf 1144046255204073483) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416455883) (lf 8486529194683838267446) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805324288199) (lf 8191327221019652587528) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5570224147) (lf 3424633) (lf 5570224147) (lf 5570224147)) (node (lf 12819226795) (lf 8412724187497681911832) (lf 12819226795) (lf 12819226795)) (node (lf 5704933443) (lf 1026926274868215872) (lf 5704933443) (lf 5704933443)) (node (lf 110621361578709332299202606) (lf 127554087092256) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 119307280507017) (lf 1116987274916986924) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653868811560468630) (lf 9150503889449974857772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 8265096220299510841420) (lf 15101272277) (lf 15101272277)) (node (lf 2040055) (lf 15570108496) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1597575) (lf 3244315) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 125353654517832) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 9150593965840568942644) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 134703328395332) (lf 1859683) (lf 1859683))) (node (node (lf 112711552868493) (lf 3375445) (lf 112711552868493) (lf 112711552868493)) (node (lf 127555161342088) (lf 7822230218754297856024) (lf 127555161342088) (lf 127555161342088)) (node (lf 1495239061920104460) (lf 1144019866924613690) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129454243913) (lf 87970862596116) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10182981044251920580612) (lf 9060286475) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953460911) (lf 8043591158634331406380) (lf 12953460911) (lf 12953460911)) (node (lf 12544182333624451366932) (lf 8412724209487914467392) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140203773452463) (lf 107763280150566) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14698111123) (lf 1008905279020367883) (lf 14698111123) (lf 14698111123)) (node (lf 69823350956091) (lf 9372026947921477763116) (lf 69823350956091) (lf 69823350956091)) (node (lf 1558295504352788506) (lf 8855464092651374805076) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1121531563521933528) (lf 7969885260326791331908) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 2483200005) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 1026937272601968724) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035941177349128326) (lf 1008906378532044854) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1603338648727339076) (lf 7969660047360073564168) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1302667) (lf 3318163) (lf 1302667) (lf 1302667)) (node (lf 3020251149) (lf 981868287690752024) (lf 3020251149) (lf 3020251149)) (node (lf 5436465227) (lf 1144026463994478650) (lf 5436465227) (lf 5436465227)) (node (lf 1117024664621465828) (lf 7969714098252183502870) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 30238247673875) (lf 1008889888475185176) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691405331) (lf 954857684640153644) (lf 3691405331) (lf 3691405331)) (node (lf 14967054535) (lf 1035940071326974024) (lf 14967054535) (lf 14967054535)) (node (lf 132507124990128) (lf 127554758180906) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 120956615032972) (lf 954863185889493046) (lf 120956615032972) (lf 120956615032972)) (node (lf 9371810785588483047582) (lf 981883680853540916) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101305037) (lf 9150666050922397696102) (lf 15101305037) (lf 15101305037)) (node (lf 140203706269886) (lf 1044946171204337738) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 319495) (lf 3350935) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 1035951066443415563) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 1008906378532159542) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029942616135) (lf 118756383326216) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288473609) (lf 3457383) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 954846689523990552) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 1117015860944044090) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941709) (lf 104463939911706) (lf 1941709) (lf 1941709))) (node (node (lf 13745439023113) (lf 94561892663307) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307680279) (lf 9371810775139363586092) (lf 34638307680279) (lf 34638307680279)) (node (lf 1108007568620961942) (lf 1144034160575987784) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1859795) (lf 108864805060676) (lf 1859795) (lf 1859795))) (node (node (lf 14966595743) (lf 125353654517818) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 9371810779537410097204) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195679) (lf 16442884116) (lf 123710025195679) (lf 123710025195679)) (lf 3227913)))) (node (node (node (node (lf 286739) (lf 3293461) (lf 286739) (lf 286739)) (node (lf 123708011454623) (lf 1116998270033264704) (lf 123708011454623) (lf 123708011454623)) (node (lf 55530505150469) (lf 8486457135990288580660) (lf 55530505150469) (lf 55530505150469)) (node (lf 12986944728738332016672) (lf 1103509463866605616) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 614411) (lf 3342667) (lf 614411) (lf 614411)) (node (lf 15637733541) (lf 7084324427007554584600) (lf 15637733541) (lf 15637733541)) (node (lf 14698520779) (lf 9371981917422762115126) (lf 14698520779) (lf 14698520779)) (node (lf 135805726941383) (lf 93467883945996) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14161191059) (lf 3539321) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 9371954879332323426328) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 1144019866924679232) (lf 14295916739) (lf 14295916739)) (node (lf 16175194319) (lf 91270471270436) (lf 16175194319) (lf 16175194319))) (node (node (lf 119307817394313) (lf 98965375107124) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576115739) (lf 8486457131592242069548) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101272217) (lf 9150593979034708475980) (lf 15101272217) (lf 15101272217)) (node (lf 17114783927) (lf 130857453863016) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1335443) (lf 3178785) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 131950455947336) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276495052932) (lf 9150611980239078457396) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504023779) (lf 134703462613062) (lf 15504023779) (lf 15504023779))) (node (node (lf 7527046280383705464964) (lf 3490133) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10994466657705893576714) (lf 8486313005409049673752) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130305886871749) (lf 123151745351738) (lf 130305886871749) (lf 130305886871749)) (node (lf 66527500738633) (lf 96766955749396) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14295408787) (lf 810731499300257803) (lf 14295408787) (lf 14295408787)) (node (lf 11879686289) (lf 8855247897879028072492) (lf 11879686289) (lf 11879686289)) (node (lf 117112149942421) (lf 9371954901322555981888) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856913457) (lf 118758396592166) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805797005) (lf 1035926877187244043) (lf 10805797005) (lf 10805797005)) (node (lf 69823216672815) (lf 7527091336166825705524) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245066907) (lf 9372026969911710318676) (lf 122610245066907) (lf 122610245066907)) (node (lf 1941725) (lf 999906875724660804) (lf 1941725) (lf 1941725)))) (node (node (node (lf 10000343173) (lf 3309867) (lf 10000343173) (lf 10000343173)) (node (lf 12148056227) (lf 1080980468130512980) (lf 12148056227) (lf 12148056227)) (node (lf 40136939708425) (lf 1116992771199549494) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474425509) (lf 87970057289736) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1433735) (lf 3440993) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 1080947480969297944) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 1035944469373550650) (lf 5302214727) (lf 5302214727)) (node (lf 15906660555) (lf 108861718052886) (lf 15906660555) (lf 15906660555))) (node (node (lf 10256632912558071889926) (lf 1026904287253135384) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12282388643) (lf 1035922479140782124) (lf 12282388643) (lf 12282388643)) (node (lf 14564253847) (lf 981901273039798344) (lf 14564253847) (lf 14564253847)) (node (lf 974931) (lf 1044928579018293290) (lf 974931) (lf 974931))) (node (node (lf 2214846487) (lf 105562444922938) (lf 2214846487) (lf 2214846487)) (node (lf 4362592289) (lf 1080962874132086836) (lf 4362592289) (lf 4362592289)) (node (lf 1810637) (lf 1103478674856214536) (lf 1810637) (lf 1810637)) (lf 3195139))) (node (node (node (lf 1368199) (lf 3195205) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 1117015860944044039) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 1144014369366540342) (lf 57730333745161) (lf 57730333745161)) (node (lf 56631493189671) (lf 7231979435594699227144) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5436219409) (lf 3408241) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 1116976278525247512) (lf 7449485359) (lf 7449485359)) (node (lf 62127843418185) (lf 1117018059967332410) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177901) (lf 10335420442) (lf 16175177901) (lf 16175177901))) (node (node (lf 48929945346057) (lf 94562832187403) (lf 48929945346057) (lf 48929945346057)) (node (lf 11437512784544503578662) (lf 1008900880974020652) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769429) (lf 1117015860944044104) (lf 66526963769429) (lf 66526963769429)) (node (lf 2040053) (lf 122058944790596) (lf 2040053) (lf 2040053))) (node (node (lf 12819095703) (lf 131950724382778) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 1008905279020531764) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862863) (lf 16442900502) (lf 140202833862863) (lf 140202833862863)) (lf 3178765)))) (node (node (node (node (lf 1106053) (lf 3227927) (lf 1106053) (lf 1106053)) (node (lf 12953329809) (lf 116557292929096) (lf 12953329809) (lf 12953329809)) (node (lf 97926681115941660810297348) (lf 8265123228703135580212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025212121) (lf 16443326538) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1663115) (lf 3457357) (lf 1663115) (lf 1663115)) (node (lf 11879620745) (lf 8264916047727113371672) (lf 11879620745) (lf 11879620745)) (node (lf 8043708269824413548682) (lf 918839882200645690) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870068535266394278) (lf 111060070252556) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12013756563) (lf 3359103) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446957) (lf 9150666008041444212760) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728659) (lf 8486421113790339317824) (lf 1728659) (lf 1728659)) (node (lf 140203907735759) (lf 108862657576996) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 972865490711134344) (lf 98960878764043) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 532539) (lf 8265123224305089069100) (lf 532539) (lf 532539)) (node (lf 1117015867454554264) (lf 9150666036628746534988) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 2039929) (lf 891817185193279550) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1089541) (lf 3326241) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 139647037456456) (lf 12013854883) (lf 12013854883)) (node (lf 56630151028807) (lf 9371981916323250487348) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892579) (lf 134705744511056) (lf 1892579) (lf 1892579))) (node (node (lf 647199) (lf 3277145) (lf 647199) (lf 647199)) (node (lf 11745452195) (lf 819738698957897752) (lf 11745452195) (lf 11745452195)) (node (lf 121509793800333) (lf 136347495497786) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638257893) (lf 9932767252) (lf 15638257893) (lf 15638257893))) (node (node (lf 99516071190661) (lf 83566776221707) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460881) (lf 7084369473998944649260) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834406084) (lf 9371981922920320254016) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1657386792662138928) (lf 7969885243834116915238) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14832328845) (lf 1116991671687872523) (lf 14832328845) (lf 14832328845)) (node (lf 140200686117039) (lf 8486322028001467220020) (lf 140200686117039) (lf 140200686117039)) (node (lf 999920078253801626) (lf 9150612004428334268512) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1720444884563640414) (lf 8781695121958818873412) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 11074117765) (lf 3260721) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436579) (lf 1008926172627337306) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745223) (lf 8265006136212335362102) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108474179749) (lf 7969741112153366380552) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1695919) (lf 3539297) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 7822284261949826400280) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 1008926169741606970) (lf 7449731143) (lf 7449731143)) (node (lf 16040681643) (lf 127553416003606) (lf 16040681643) (lf 16040681643))) (node (node (lf 10671562903) (lf 1080947482781679640) (lf 10671562903) (lf 10671562903)) (node (lf 3557072917) (lf 864785691287486508) (lf 3557072917) (lf 3557072917)) (node (lf 14161600663) (lf 1080980466318344264) (lf 14161600663) (lf 14161600663)) (node (lf 1666396739890462770) (lf 118759067680816) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 4228112411) (lf 112159514787898) (lf 4228112411) (lf 4228112411)) (node (lf 106115691323553) (lf 7527136372163099492404) (lf 106115691323553) (lf 106115691323553)) (node (lf 69825498701855) (lf 1103492968507588616) (lf 69825498701855) (lf 69825498701855)) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 3162439) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144907794593103878) (lf 1035953267949748324) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99135754527527676485877768) (lf 8486457137089800208438) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108203214782563847118798918) (lf 882780299124572168) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10805715081) (lf 3506545) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 8412634115505134338072) (lf 4228243495) (lf 4228243495)) (node (lf 62127843385361) (lf 1144040757645852730) (lf 62127843385361) (lf 62127843385361)) (node (lf 1957999) (lf 91270202834976) (lf 1957999) (lf 1957999))) (node (node (lf 48930482233353) (lf 981879286095626284) (lf 48930482233353) (lf 48930482233353)) (node (lf 100617327796375) (lf 1116987273641525292) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865689) (lf 1117018059967332424) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523817079) (lf 13288210502) (lf 8523817079) (lf 8523817079))) (node (node (lf 53328528793625) (lf 139646432919563) (lf 53328528793625) (lf 53328528793625)) (node (lf 14161600707) (lf 1116991671688036404) (lf 14161600707) (lf 14161600707)) (node (lf 14967070879) (lf 1103509462121775126) (lf 14967070879) (lf 14967070879)) (lf 3293453))))) (node (node (node (node (node (lf 286725) (lf 3260687) (lf 286725) (lf 286725)) (node (lf 10625756950164884619280) (lf 105562444988480) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1613893) (lf 8412634130898297126964) (lf 1613893) (lf 1613893)) (node (lf 9371954918371161129118) (lf 134701180911652) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 10268778629) (lf 3342663) (lf 10268778629) (lf 10268778629)) (node (lf 12282355879) (lf 1144039659006836836) (lf 12282355879) (lf 12282355879)) (node (lf 12175202411205714526218) (lf 8855446061760190873654) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 135805726957799) (lf 8560181037701221892104) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 8855392002071987912728) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298454544) (lf 954868679756546112) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 69826438291503) (lf 10738073632) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 119307280507029) (lf 1035922481624170540) (lf 119307280507029) (lf 119307280507029)) (node (lf 1107989974220161174) (lf 8412634126500250615852) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12691792317210304249880) (lf 1117024657037197384) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 7986798647) (lf 13556645962) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1138823) (lf 3522841) (lf 1138823) (lf 1138823)) (node (lf 123708011454609) (lf 123151745351691) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377247941) (lf 8412724202890844700724) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709958095008) (lf 16443621486) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 9887797121270329483274) (lf 3260753) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 127555161342116) (lf 7084360455804573614104) (lf 127555161342116) (lf 127555161342116)) (node (lf 44535388872717) (lf 1035933474257109050) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755045) (lf 1044912086343876620) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46732801155093) (lf 3506559) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124835161333661712) (lf 810742495758942252) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 48933972254741) (lf 8855392024062220468288) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718415) (lf 93469628776486) (lf 17114718415) (lf 17114718415))) (node (node (lf 10404368998033136959498) (lf 954862086377865268) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 434221) (lf 8486529189186280128556) (lf 434221) (lf 434221)) (node (lf 1558297154224275530) (lf 8855446078252865290324) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 136905775456473) (lf 1044939574134571070) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 1035940071326973963) (lf 1351717) (lf 1351717)) (node (lf 13893165251) (lf 100060390441014) (lf 13893165251) (lf 13893165251)) (node (lf 1876069) (lf 81372987424776) (lf 1876069) (lf 1876069))) (node (node (lf 1302673) (lf 3473755) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 83567716024344) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097464460) (lf 1026932871938015290) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175145189) (lf 7305793440084505690132) (lf 16175145189) (lf 16175145189))) (node (node (lf 117110136283269) (lf 918817895927611416) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466419) (lf 864785690750566444) (lf 1466419) (lf 1466419)) (node (lf 14967054547) (lf 981896874993221704) (lf 14967054547) (lf 14967054547)) (node (lf 132507057856689) (lf 108863060230186) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 87971266199692) (lf 100064886734902) (lf 87971266199692) (lf 87971266199692)) (node (lf 1144019871287656622) (lf 98960878813236) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 14832853197) (lf 9150621013826612281444) (lf 14832853197) (lf 14832853197)) (node (lf 140204243271902) (lf 8191327255104513048646) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1105927) (lf 3424567) (lf 1105927) (lf 1105927)) (node (lf 15369412773) (lf 1026943869403299936) (lf 15369412773) (lf 15369412773)) (node (lf 44535120437257) (lf 918834384642572342) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074083391570215076) (lf 108860778528776) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288473613) (lf 3506533) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907596) (lf 9150449835259330035736) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972615) (lf 1026943867054456890) (lf 14966972615) (lf 14966972615)) (node (lf 130857051963562) (lf 1044917583902015510) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 6715326495144419672198) (lf 810742500255236140) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098977826827436180) (lf 8486367059599694495788) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 999917878626533526) (lf 1035947767908483144) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2023651) (lf 12751339582) (lf 2023651) (lf 2023651))) (node (node (lf 10805829787) (lf 123154631229498) (lf 10805829787) (lf 10805829787)) (node (lf 12953452704) (lf 8486367063997741006900) (lf 12953452704) (lf 12953452704)) (node (lf 15101321435) (lf 16442818572) (lf 15101321435) (lf 15101321435)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 3195157) (lf 155659) (lf 155659)) (node (lf 10805829785) (lf 1026926277485690944) (lf 10805829785) (lf 10805829785)) (node (lf 55530505183301) (lf 9371864822732938641460) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332689952801) (lf 1103489672657010736) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 106507) (lf 3162443) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 1144046256076603504) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893214411) (lf 8855464076158700388406) (lf 13893214411) (lf 13893214411)) (node (lf 128108608413863) (lf 8560262102494514708488) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 8486511163792654336024) (lf 16040452267) (lf 16040452267)) (node (lf 5704933395) (lf 1035933474257174592) (lf 5704933395) (lf 5704933395)) (node (lf 13503584176538181550126) (lf 130852622024736) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 88520954912905) (lf 819754091852234763) (lf 88520954912905) (lf 88520954912905)) (node (lf 4228341787) (lf 9371864818334892130348) (lf 4228341787) (lf 4228341787)) (node (lf 16711885013) (lf 8855392030659290234956) (lf 16711885013) (lf 16711885013)) (node (lf 16712130743) (lf 15972810832) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1204363) (lf 3277083) (lf 1204363) (lf 1204363)) (node (lf 2885984291) (lf 126452897726536) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276964839618) (lf 9371954894725486215220) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6913040483) (lf 1103500669115629636) (lf 6913040483) (lf 6913040483))) (node (node (lf 11610988677) (lf 3391829) (lf 11610988677) (lf 11610988677)) (node (lf 127555161325704) (lf 8043591147639215128600) (lf 127555161325704) (lf 127555161325704)) (node (lf 1495237412451287052) (lf 112155286896698) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 66527500755017) (lf 7969714097152671875092) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10182981059645083369476) (lf 112159246352395) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16174686383) (lf 8264952087519248678956) (lf 16174686383) (lf 16174686383)) (node (lf 1531270608053633044) (lf 8486511185782886891584) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9372026984762097385646) (lf 108862791794726) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 120407194820755) (lf 1008905281906409524) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823350956087) (lf 819754092120686644) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610379350219) (lf 9150611997831264501844) (lf 122610379350219) (lf 122610379350219)) (node (lf 136905574121688) (lf 8560181070686570725444) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 4630683653) (lf 3162411) (lf 4630683653) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 1035944469373550603) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453701) (lf 1026920777309962294) (lf 44535120453701) (lf 44535120453701)) (node (lf 1603338648727339044) (lf 82472499068936) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1433739) (lf 3342687) (lf 1433739) (lf 1433739)) (node (lf 3288703013) (lf 1008889885857628184) (lf 3288703013) (lf 3288703013)) (node (lf 5436465223) (lf 981901273039798330) (lf 5436465223) (lf 5436465223)) (node (lf 16040960227) (lf 91269531746326) (lf 16040960227) (lf 16040960227))) (node (node (lf 30238650343447) (lf 1008889885857349643) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282405043) (lf 981879282807029804) (lf 12282405043) (lf 12282405043)) (node (lf 16577716441) (lf 1080976068271767624) (lf 16577716441) (lf 16577716441)) (node (lf 132507124957360) (lf 8560145027595900534826) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 120957017686156) (lf 1008906381149601846) (lf 120957017686156) (lf 120957017686156)) (node (lf 1144019320927797406) (lf 1008905279020417076) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1843421) (lf 1103458883646619656) (lf 1843421) (lf 1843421)) (node (lf 1148553160883421374) (lf 1071967769371213898) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 581639) (lf 3440961) (lf 581639) (lf 581639)) (node (lf 125905692565637) (lf 1080987063388209159) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333810761) (lf 1026920777310076982) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616103) (lf 122054918258696) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5435957257) (lf 3285391) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 1008889885857742872) (lf 3288719403) (lf 3288719403)) (node (lf 62127843434569) (lf 1144037459110920250) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941677) (lf 107762474844186) (lf 1941677) (lf 1941677))) (node (node (lf 48929945346069) (lf 94567328596012) (lf 48929945346069) (lf 48929945346069)) (node (lf 30239992635415) (lf 918828887084433452) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568218308758) (lf 1026943867054456904) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1859763) (lf 111063828348996) (lf 1859763) (lf 1859763))) (node (node (lf 10671579287) (lf 126450682773515) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 918833285130944564) (lf 5033746499) (lf 5033746499)) (node (lf 15101321423) (lf 134700107169812) (lf 15101321423) (lf 15101321423)) (lf 3260681)))) (node (node (node (node (lf 548883) (lf 3326229) (lf 548883) (lf 548883)) (node (lf 10805780625) (lf 1144019866924613643) (lf 10805780625) (lf 10805780625)) (node (lf 55531042021381) (lf 8855392017465150701620) (lf 55531042021381) (lf 55531042021381)) (node (lf 1585320401457315872) (lf 16443228222) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1155211) (lf 3375437) (lf 1155211) (lf 1155211)) (node (lf 11879637129) (lf 774702703623634968) (lf 11879637129) (lf 11879637129)) (node (lf 13893198019) (lf 9372026953419035902006) (lf 13893198019) (lf 13893198019)) (node (lf 131407143297191) (lf 96766418878476) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 8855464059666025971736) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 7822338327135587500096) (lf 14295916691) (lf 14295916691)) (node (lf 16175194287) (lf 93469494558756) (lf 16175194287) (lf 16175194287))) (node (node (lf 720660063086346376) (lf 864790088797028363) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638576050203) (lf 8855392013067104190508) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711884953) (lf 8855464088253328293964) (lf 16711884953) (lf 16711884953)) (node (lf 2023655) (lf 7305793463174249873470) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597587) (lf 3211553) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 131950724382792) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 9371972909123995729972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876195) (lf 1103509465343000646) (lf 1876195) (lf 1876195))) (node (node (lf 253969) (lf 3539285) (lf 253969) (lf 253969)) (node (lf 10994520702000933650442) (lf 8855247886883911794712) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 112713566560397) (lf 125351037042746) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642313) (lf 104463537258516) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 117110136283283) (lf 810731505138958360) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686381) (lf 9150395803058917769260) (lf 16174686381) (lf 16174686381)) (node (lf 121510599237829) (lf 8855464081656258527296) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129856716849) (lf 122056931524646) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14832378011) (lf 1035926879670681652) (lf 14832378011) (lf 14832378011)) (node (lf 106115691372719) (lf 7822239241346715402292) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245001371) (lf 9372062998708729348180) (lf 122610245001371) (lf 122610245001371)) (node (lf 16376496348) (lf 1044942872669454404) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 11074084997) (lf 3178801) (lf 11074084997) (lf 11074084997)) (node (lf 15369281699) (lf 1144030862041055239) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852103) (lf 864791188845625398) (lf 48933703852103) (lf 48933703852103)) (node (lf 125909316706469) (lf 7969714090555602108424) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695879) (lf 3473761) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 1116976278525132824) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 1080980466318344250) (lf 6375989323) (lf 6375989323)) (node (lf 15906463915) (lf 10066984982) (lf 15906463915) (lf 15906463915))) (node (node (lf 10256632915856673923078) (lf 1035911486239457304) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12282388627) (lf 1080958476085575724) (lf 12282388627) (lf 12282388627)) (node (lf 16577667223) (lf 1008922871206674504) (lf 16577667223) (lf 16577667223)) (node (lf 811091) (lf 107763951239216) (lf 811091) (lf 811091))) (node (node (lf 4228128799) (lf 9060286522) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 1116991671687921716) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 16442785800) (lf 1826911) (lf 1826911)) (lf 3227907))) (node (node (node (lf 1630343) (lf 3227973) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 1117015861950873696) (lf 56628540137507) (lf 56628540137507)) (node (lf 99135754527527676485877828) (lf 7822338321638029361206) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 65428391780423) (lf 7305766411889671651336) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 9731940489) (lf 3441009) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 1143997876692123672) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 1144039658134208570) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676941) (lf 118757591285786) (lf 15906676941) (lf 15906676941))) (node (node (lf 18143619751945) (lf 94567328710700) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512784544503578646) (lf 1026915279751938092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287332377) (lf 1144037459110920264) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007269) (lf 127556503011396) (lf 2007269) (lf 2007269))) (node (node (lf 14966579351) (lf 136347495383051) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 1026919677798449204) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862815) (lf 1103489670912180246) (lf 140202833862815) (lf 140202833862815)) (lf 3195149)))) (node (node (node (node (lf 1138821) (lf 3277079) (lf 1138821) (lf 1138821)) (node (lf 15100813457) (lf 116557561364552) (lf 15100813457) (lf 15100813457)) (node (lf 97926681115943860034904068) (lf 8412697181293080428596) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123710025179297) (lf 2007120) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1155085) (lf 3490125) (lf 1155085) (lf 1155085)) (node (lf 15637815461) (lf 8855211858086892765208) (lf 15637815461) (lf 15637815461)) (node (lf 1679437) (lf 954868679756480570) (lf 1679437) (lf 1679437)) (node (lf 9076843046387410583718) (lf 9395896332) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 11215908654132681342992) (lf 9372062965723380514840) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 8855355995265201438784) (lf 14698569923) (lf 14698569923)) (node (lf 140203907735727) (lf 11006509092) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 972865490711117960) (lf 98965375221812) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 483381) (lf 8412697176895033917484) (lf 483381) (lf 483381)) (node (lf 1794139) (lf 9372026965513663807564) (lf 1794139) (lf 1794139)) (node (lf 1693419988264484952) (lf 7969885257028256448574) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 872488965) (lf 3195173) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 1008918473160097799) (lf 15235080355) (lf 15235080355)) (node (lf 12027628456416746422278) (lf 9150666023434607001652) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15504007363) (lf 134706147213392) (lf 15504007363) (lf 15504007363))) (node (node (lf 647215) (lf 3342681) (lf 647215) (lf 647215)) (node (lf 783720904639398026) (lf 7084369463003828371480) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886822541) (lf 139646433034298) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803303) (lf 118757188632596) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 117110136316053) (lf 83572212318232) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174817457) (lf 819749695013699628) (lf 16174817457) (lf 16174817457)) (node (lf 9003002018649834406036) (lf 9150666030031676768320) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1657386792259289136) (lf 972868784883367974) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10805747853) (lf 1116991672963498036) (lf 10805747853) (lf 10805747853)) (node (lf 140200686117023) (lf 8855256909476329340980) (lf 140200686117023) (lf 140200686117023)) (node (lf 990912328639266970) (lf 9371972933313251541088) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1720444884563640382) (lf 909835981749305414) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 13221601413) (lf 3309873) (lf 13221601413) (lf 13221601413)) (node (lf 12148121765) (lf 1026940571136852058) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964745) (lf 8412580088802280210486) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307497435301) (lf 93467615510536) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7600842271574581133446) (lf 3375461) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130304007577741) (lf 8265006119719660945432) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 1026940568519524410) (lf 7449862223) (lf 7449862223)) (node (lf 130857723248842) (lf 882787995705966614) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 12282175639) (lf 1116976279532273688) (lf 12282175639) (lf 12282175639)) (node (lf 1387137825643986964) (lf 7527136367765052981292) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16577716423) (lf 1117009263874179144) (lf 16577716423) (lf 16577716423)) (node (lf 2023669) (lf 127555160834096) (lf 2023669) (lf 2023669))) (node (node (lf 6375596059) (lf 116553870163979) (lf 6375596059) (lf 6375596059)) (node (lf 106115624206496) (lf 7822284277342989189172) (lf 106115624206496) (lf 106115624206496)) (node (lf 12913288357932669026382) (lf 134699301863432) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3350935))) (node (node (node (lf 9740205138888510980100) (lf 3211591) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912193109417990) (lf 1080989263955099748) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99135754527527676485861384) (lf 8855392018564662329398) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108203214782563847118798886) (lf 7969876220142187741192) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879456905) (lf 3359091) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 8855355973274968883224) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192721) (lf 1117024657037197370) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574823) (lf 747685504442744864) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10330573015638421454868) (lf 1008900883859898412) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015642742935) (lf 1144008871808401452) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769417) (lf 1144039658134208584) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147495) (lf 118760544075846) (lf 8121147495) (lf 8121147495))) (node (node (lf 53330676293663) (lf 139647305891898) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235342531) (lf 1144013269854912564) (lf 15235342531) (lf 15235342531)) (node (lf 140202699612367) (lf 1103509462390210586) (lf 140202699612367) (lf 140202699612367)) (lf 3326221))))))
set_option maxRecDepth 524288 in
private def p38414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d423ecc5d5039108c604881dd072e042c03682fd04620dc43ec513f82d241e6029807120f1200632e843281830304268860f1002245c41a88a104160c7428247d9856e1f64429513d8c0e44ee28c85bea2731bbc173489590da2252414c917105144de04780e705a201240505135820e05ac0a85133806e008421a513183d2037a428c851056d44be16880e720f944b685e827d80da09f2045c0710115030607a84d1018144ae3569032900f201c060512982120692884c01b22121fe2893c32d01bd449619780de902723bc409512388b6448639b8502a23f0f5c102511d8c3e15aa886c87d0fd11f7e03480950fbe443288ac87f11232464448510181360c0c06f48818cf24402402c0c11002201448b89070fd2220488a843ea23701d418280dea233119c28040838106445e867820aa22b002403f5113849a0e8c18f51118166132a887c03f01494436266806907de116c220510b9142140a405c80b0181442648387d6a20f030440089170fd201fa882c06902e2054a7ffc60f1ffd440e3f688a4a2031f7c22150ff9002030287ec33f07c941fe83f827c9203246c480875ca1eb01a487a50fb8fda216a87cc0eb21ef01a404150f5808601ea192c3d7064943ce3078506a1e301a40b88156a12f030484b820aa1df42d441650a18036030485087d490ab233442a4877920e21da876c23505cd221e4368886a15f42bc060480390060302851c3970182428c0d24fff8182141c7ff8800a1d70c243a450e9a19e0812873c06901c6028403e90e58fda1fe2159c3970565438e04982b290d7246c43550e1915621b43ff50df90aa23343fe50dd8bb221a2437c90d10dd1f763ee88aaa1b7142c2be906c8fc71f8c45a50d9a05a185a813c77d0f41230e48d88c2921b243c486480990120302457c91b115d213e4279027063d435e11083e4a1ab07c41e74fe98d4e3fa248ec91f123a418a407c80f12321faa869c4eb0c0d214606090a110a1434648b884e9093241c42450cf90721fb648387eca19b05c4102481d80d62072865c0db079d207606088050fb31f6440e8158a16f214485b83208fef24643fb50858eba421446f50c992322142863c22107cd43160e980c1014642be40089170fe9213607382d106412116029805503991f7e44387dd81821f7c40547d3908a21343e987dd0fd2221485750c3900a0302857d0af00fd43064838880a17f181c2b250bd909a2334442502180aa408285dc0a1063e42e63fb90b792322162859d0b3018142c685880c0a16b241c40e50b3903a241c40250b1900e207c0a8485f8fba217a857c0090881206648b8818a12b01ac84a50ad80d6010c075817100f641ee060907b0fd120be477882ea1570f3c0f583e6a15321f441a508da11a2112853c3110711429648b884490572464415487d922e21f2851c82b21432464401509f860e42761ee83caa13720d4103509981e208140609097a0f620d284ac10b2127030440287d9103a054a848c10f02cd423e40c908d922e1fa2845c2050256422641b90879232203a842c91f11fd420e078907ca103014c0c4808aa0ff213406087dd101106c604c8117036141f618f80c110ae41ee48b880091f3031c06483ce8fc31f8447c507981ee022a83bc77d0f7e3f767ee879ea0eb099c1b15073813206c27f0c5690ad6139c7fc43c98efa3f821e3c3c901b20f1a838c0db079541be19f8750a0631c643e448698afe13e435b90308fcb1f9443447ab8ef2163c3d5423d847a08fc3b9503b8baa40ea836c52b20d722d43d187e38fc6244a834d0530fcf1f9c48e506782be0e22832c77f0d5e1e7a831c77d0f81218648d8860a0c31dec83047e78fce24243d15061869e0d9282fcb65073a2d4a82ec78f208d416e3ba86cb0f5141663be87a2a0af08e401d5055916214aa828c7750a22163c82850538f0a1f02828c1450a7d219648f8864a09f184c826c8af1236234a825c21702760722824c7790a2216442e9813b0a7d411e3ba87aa9207240c3ae48b1921e22c2822c7890f9120963f18824a08722b4460c91f11814106460891f121140fe110862aa07b0f94198c3430662037a81dc21d0156072a81cc7611fd940de18682bea06b1bb42e38495098140ce3de873b123a247c47950318f3e40be309902d921a243c46a502b804200dc2184ffb87f63fea1b1c77b06c540a68148e8908b23a12814d0251d1611747415027922e215a812c46f08ae3a1a811c0770f2e1132810c07101fa063c045501f8012001400084cf08ae10fc0a9901d9106207e477881ea0371134342868d0ee5406606880d7007508e611b82390ee5159e3cb856700ee138422650178e921d44184901589d6037a809c5cd098d40463b3876d0ad1403e3c587aca01b133428246198bb21862805c0fd00e20654045500983221672464c91711911ebe3ba87aea00f1dd43c487aaa00b04041a250038a02400643e8fff922e22827fec3090e5d3fee04e84e1093915b62b687690acd3fe603b83f308993fde28d851d0ee21d8c1b18ff584e2097401d4ff38f02160c3d14ff18df63fbe3b18fed8baa1eda7f5c23b057d3fa63d0864f1fcf242c470c91b11c13f962e687b69fc71dc43b4828b07113f863d08fdf8f7e3f764848fdb923e24727ecc7810f453f5e28a851700753f5611d830b051d365627a84f91b29) (ReplayFast.packedGroup 6 0x48b60488095241e41562859055118948ae3bd92298dde1eda913c33f07cd489618683caa4471ddc8a352218406186a90fc1430a85487631d8639007529b62ba8529080e132a4c2c5130b71231e4638a6d0b9e261290dc71f01bd087e10f821301bd29860a28366949f1bac3db4a478f261f2a518c4950b7127be36887b6936b163431148c7918e26164c287b70ef626d41cf89ee918f024404a808f0ba617242ea8a4f14c2291c90788c7113a12b42798a30a4330cec3a65217812a023c90949858dde26141d089eea42b0ccc1f0521389ee12b2908c1450a7d483e28585aca1ab0c3486a520d812a1364447520b812e03e406f503b8baa40ec06f8097039548262e385bea40f1fdc43f52058882480e886807e91ff011c03580e5014223fc900c8190fe947fe31e86dea3fb173c0e751fba21a01f28fcc5f90a3216e28fbc6fb099147d60508837040d47ce0f0837102a147c628c85c30bce16e28d4c0e90096129c05251438dd646a285bc2c3045e42da7e5c1e907ba08a27e0c64522853efe7e084d109b63efa7e0cfcb099e3f0234ac6910d2a1dca8f7c7790f6d47b62e987b6a3d71e543e351e987fe0ff43b9485181260be4428880b0032221c21f50a381260be4851485181260be41cb8850a3cf070c3db51e58be2188a8f1c5110a79478647588c50b4d477e38e87c6a3bb0d3c1b151db89a2223a8ecc07303ea037a8ebc7930be21f2a8eac03f08ce129c03e91d3a1ca028a8e8c1f702cd473e37686e4a39b1c9c3e3509b9032426a8e5c6370cc1472637491c78e261b8a898c07322614716071803f00f5470e17d90c2a38307e41e251bf8dea0ba28dec1f9202946ee07f808aa3731cbc31e86e4a36f184428051b587d610fa8d9c71501bd46c60328430a35f19ac22648378fee20da8d6d1350869468627591a0a3570e041bd8772a02b0c5480a51a98c6e1b928d3c63d0d3d469637486e4a347433c10351a18f8a46328cfc829034d453e165914ea33b129c051519b893e10c28ccc611040d006e0a9881f0035465e1f98430a32b00e42195193801210fa8c8c7750f6d463e447909aa217223c885518d862a1cba8c5c13304aa00ea8c4c52702591c2e466870aa2e745cc1e25187858202d28c0c55d123d43de8c090f6a30b1fb403f518389d23fe2891c0ed08e2448a8c0c7e922ff20640a9517d85c21eda8bdc65d055945e602b808aa2ef1f141e55175878e0f143c99173862a1f1a8b8c3eb088145be3c987c6a2db1bbc172516b83ea45a60878166a2cf076c0858152a2cb13a406f50b785de42dc15a5163914214028b0c81f02a5457e37687b6a2bb076c0a9515b8f8a0c541e651598cba10d28abc7ed00f545561f98432a2a719748a8c3f30869213e16382ef012641fc003884ea29f012411780a121be0ad28a6d0b502a5452e847807aa26b0fe41fb877285c3017417084bf016944be0ef888ea2471cdc2698502a2330f141e38315221f1e4c2f887c6a20b236430950ff8292174c0e550f385e2439e073804905a241fa862c0e705e2012411682d104f6211c3fb80a09097212c40f815887171e6c1c2438387061dac1c550bba17a1102856c10b02b1030607a80c0810701a4041484f85de213a83fc08f217540a6047912ea04b01b483f501b81ca431248fc0772035246e02a808a923303d489147df89aa1f7a3e9c06f0fa5245e0ea90ac8acf159c2b442b381260aca487c0ef2231241e26890f2864b0bcc1924905811e439a481c6a3205123fe0ea913491f7075488248f1811e443a477c471204901fe034807e80f701a403d408180d2020203ec06900f9069604881a484f701b413d40a5811e029215ac0930569069e04881a6888301bc22040a1811e0282243c095090d10fe037843e888b01bc222444380de110a140c06d050109fe036827e82b301ac0ac415380d6054a0aac06b02a9055e035815682a301ac0a84485812a1212244c0950911028e04780a2814f023c05348ed89ee12a215bc093056d122e04a848a91d7243c48148e3921e23aa433c90f10cd208e487882291b7243c4714899923622623ebc9070fad22ee48388ba9083241c4204811920e2042447c91721fd1f4648b87d090e3245c447486390e2218a413c871104d236646d88d8916b236c45a489f91b6227a446c8db111923a647d88ec913b23ec44e488b91f6222a472c8fb11c91f6e48f87da919f247c474486d90da233a45fc86d117d22ae43688aa90f721b443d48cd919a23c2421c8cd108522f647788bc907723bc41d47d592321f5243ac91910e920fe48c883e8ebb24143ae47db91fe1d7200dc7db00351f5e3eb801a8fab1f5400d47d18fa2006a874c0eb00d243a2825c5d3209544a60e99128a0a3174c82847ab8f1a1eaa81bc09b206d403e3ba900e893b027424e40b5812e02d2331c7770cc50d9e3bd8366851f01d414742bf81360afa7f5c09b1fd514fe3bc853e889b01dc226416780e6059a330c7770cc119a63bb86688ccb1ddc33246678eee199a2a2c7790a8915063bc85408a7b1de429e45438ef2150a1b2c77b06c90da63bd83688f531dd43d447ad8eea1eb28a4c05920153f5603a8fd4909f213c15a51478dee1eda840c0f900e642028a2c17d040d43a6874807aa12307a40398183212144a60489128810718442388082a287190c01d51418dd2)) (q (ReplayFast.packedGroup 6 0x46e43b69047258215ba299c78d208e15c43d486a30bae4d0c3ba899101a2030c04e80970066007c04d8099039607343db821902461d048a186ed0e8e1f2c3e383dd0dfa1c84299808b089a15bc1528509048e4d3447b83a1131625dc4bc934f89ea1cea9a6c8db116214ac528927f14991d1e2eb878d0f521d044c880d1019e00cc04d86c30e5e1134965876d0add1d0606780cd0e821d1c3e3934b879e0f829a4c09d013217242de45338eea025c01780310132174c0e687b70a6605141ac86cf0ee54d1e2ea9330a687033c018828f26864d163c587a8a687033c01886c3051d4d0604e80970dee131a99fc5c913994cf6279840d1ee14cee2c9925e92d30e844b45339844a0f9a99bcfdb0f7d4cc604e809b2286025c019801f0dda4cc28e3c6e9238d1d763ae9335916a14a2999c6f10f6d4cbe2ea84c6a63f1b9437386e90e5d25f6388874a92d325a499a897d12f525fe2e1931e92fb1e0498e897f265e142c99985c912f94cbe2ba809d012e02643d1890b122622bc46c932f0a5614a40fd81230c3607342ea8979094e128474e53358ba6025c04c81cd028a0e7c4b35333813a0264284850b0b7e25f2998c43509914cbe04b80990396071c2e48123263225f2996c26305c54cae04b809b06764c52994c7b505cd4c7604b809926394c9e1d38994a64b172c2c6923ca6471c344668808a6430ecc1e4531f813a02642f585bca63b173c11081caa63715dc98cc50b0a55263604e80990b8a4c6245bc3a11319218e43188b6a1ff025c017801f013243fc0e353198a2616fa98bc7b503951a0e3418772a62b1bd417353138f6a4c3604d809726194c3e04e80990a3217ec2e051c7813a026c8e3530d86660b9a89dc25f05d124563c08914a0db089477647e58fca0dda48ac3770f461f963f289149e8b0a741f34eed8be21892504c5d90b51273604e80992275269e01f807d21ca23c24c8d06d005e03340b3930d261e2734504930f005e03340b3904920da033c04b8099078a08644e881c70396048c09c85c9134e0e7c4c849a7813a026c1a58781073e269c4d789ab0a1615d429588ad0fb618b437249cd939a283610c83e29413025c04c87b5039642440e649cda626412404d809913a227347a283931dd9274604b80990b9e086c0e549cd93a215d450483ab1399274650683ab13a14c4e04d80991dee3d2c1cb8f68a61f00bc0668167261a41b4987821924be4c461ce8a14a61f00bc0668167261a025c04c81c70272497c1cf89bea0db00bc0668167261a41b492f89f8a0db00bc0668167261e4244091904913c2271c04b80990f02072c2e485cf13ca279c285857520d94c3e01780cd02ce025c04c81c70432275404b8099039a1ed4987836507462652987c09d01361dbc372530d812e02640c3818b038d4c2e4758922a6131c4c3a653078afe2762982c78d0b2e411a981c05f01693f860af85111fc214f2980c24104861dca97fc8d30c2d4bf626a83ef088a445424552fb87ee144421852f980da08b43e852f78b8e49aa97ac09509ae223a979c2fd03ca430a978c60b0bc94bbe07d82d701694bb63c187bea5d70404974c1eb01bd4b9e08092e583da037a7b9cf7308ce3e22971c30305aa4b8611a82bea5bf07ac18383dd07894b7635a86b11b014b6e35586af0d4e35ea48ec91d12114b6635886511fce1e82963c073258d4b5e2e7858d2423144490852d58f021e7a522d2d31432104452252d38826103451552d18e7a4b3e3f08910a59b242c457852aa3f747ec21f52cb8dce1bb424e52c98d861132963c0770ad94b1627487c6a587133c22d920308854b062a683ff0f8e1a4422652b78f1a4ada95fc03f0946028a95ec5a30909437e16390dea57701840a450e38fea028286fc0a121be438a95cc697051d4ade2c985f10ad112263fd80a2856f076c08581a48347136417d80e90946028c3fa90d110e2121c244800d003248340d182b6a56b440c28152b392e20e8c4b35157a2ae1fe2958d0e501414abe1ad8358a313013c8c452ad81360c3406f52ab9ff64aa637686e0a54f17240e6480f88d6149c407807ca54b047483985fb078d203e407812ca547047483952a18faa1faa849c06b21254a7e31f87990ee54a76177822f05860ad294dd0b90641499e2709266a16707548598156a53307c418683c4a52f1634218529585be4a4e07d80b4a5230f8c0e087b6a0d30ecc834528f8baa02cc0e7528d860e0f3a945c4eb1ff94a267ed87bca50f2f641d38b5aa50b0e9c5a85283844a172c315528183f6185a93fc62f0c9d49f633f88cf11bd49ee30b927991b2249a93bc33307cd49d612f8362a4e704e41b252718b961eda937c5cb0a7949b63be90daa4d714642dd52698dd21eda933c3fb089910e63788750885f10bc0128438a4cb017c25b926387ea10c2930c76f0ccd497e3c69046a4bb176430b525b8b8a144c29f5259892a47c292bd255080e40d292ac8af11c219343ab8528a4a7104c25752518eee1eda927c26d06cd48fe2e3877d0c6e12542dc923f0dbd49362138542a497057c924c79b0add491e3cd8386a48b0cfc3a552438a221502920c26706d148fe37e85d70f7948f6288853ea477109c33352398ef61eda91bc6370dbd48d611083e29463171c518523391a6184a918c79b02be16442b4522f8c7600ea2d5c5d90b55) (q (ReplayFast.packedGroup 6 0x53498287d094ff18bc32648eb86760f9a3e8c6cb276e250a287d39f1cc9105e2e39238829b497c1b7877501ae034c03b807500e601c4014801d02d244143d3814d273a4ecc1c487710f5605242b78607069a17243db93b9082e143c3e8844f1ccd1f460388e648a1f119c0b68ed2882f01dc20b845b08ce3b1a20bc07700e2392c2278e48881701cc03893a4869b266c13bc39f13ad053692f858f220a01c4016801d27821b241a68435029a2894524841714cd0536016801d06de1b2421a807300e2019c361850f125a272450e8a2b145e1b2c13c8277146a13fc2788e4f1cca053c0a6840a8a1f13e4365807114a629fc20bc4111cc9102e20b840b21410d361b780ef220a4f04364925f0d4615c4039802d003a10d49e2892d144a272450e8a2b0d861b2c5178a350f0e09e413b862f09e24bfc0338045081601fc3f4888f0fa207f41a6850f11d6185a9e3c14f029a428297fced324aa05c497f53c580ee4f0e22d84671ed94f06882836f277a4f0403a802d003a4e7c79653c181de01dc03a807308ce01147678f2f02e205b426783eb1dfa3acc21f81bf10fe3a4c3fb919ca77f1fa443e843ea77b01d40388e5aa777481c05153b9805a007432c84349f8f049c2984e8d80ee01c4746845b1f8d4ede4a684f912b54ed687a87e904f2223a9d9c78f0c294ec63c686bea1f743ec19046bf80ee01cc288856a86df0dbc92f44899cda05cc727436f86de1afc2448f8aa74b3ab49d28e4700e601c49d6c16b1c9d4e960398ead00e23952756cead02e205dc7544ead9d5a05b476552d390960a02244d3a501ae034c303859f0b1e153c03b8073005a00743d493ad1d7a06fc0d986c9086a4ebc7be8ed71d3e3bd47b8803f01c6042c0ed8455034e287441792d309114ebe0388e6aa75b01cc0388e6b129305b476b48d182e23c2a35fc6bf220a0dbc2b88597129a25843c1861311a23f6c3de86ff0d96256a35fd1050ae2165c4ab86bf0d761eac4a453aba5122342493c9270f8144163c687a8924f441449353a98f1e1ea29d3ca251286080c50152618b921eda1b7c7ab06dd291603b807300e23b5473381711e090dbe2cb857106dd19d637c826d24c20d8a30ac07500e60d3c1c4436f8f121ea406980c5005a007436186cb0d9210d44a493a503f608a49ce807700ea01cc0388ed71efa3ccc7358f71148a115450e8a25139228bc51086150f0e0dbc33a850b11d723ac46a53a580e601c49d1ced71cd605c478349499286256c4a68953246625229d0c07700ea18d434f539f8d9210d2522c0711cd601dc7be8f7108aa28743649035148948ce9aa9232a73b01d403983bb07054e6e3f7888308b610fc004807c8fa71f4c13e53998eda1dc41225397823a044c0e453958b92073a9c9c3eb08a210fa9c8c22d271f0bfc13e538d8292174c29e51858a024614452538b90ee224a9c4d01908994e1e274844ca70b18f43735383896e4e061fa849ca6ff031c06485fb079d437e08481a690631e543e445b585ea039c86142b38b6a41ca0d2c397058e0acc0d28005002a437a159c831105e21543fd82b3000e028286fc2ef21bd42b60ed90ac901301ac0f18808a6fb146c2018772a6f7018c21953798b8e12348fc53778db21dca9bac2270c4d4dce0e591fd022241ca4dac5f113694dc610f9360a6df242c470864ca6db1c649b5c7910f8d4da63bf879ea6cf14449b2c79b0ee54d8e3ac835ea6c3173c313535f8f2a0eec3e5535d8a3216e4933856ea6b7103c35a864ca6b307ac95653578efa1e7a9aac5730d664d4e2089254a6a323d439f534d8f6a4d2e0e581c900b602d29a3c49509914d0e354862f0c9a12a444f88e6a67b198c330806524c54c9e3cd8564a60f0d4c09b8366a0cb00ec7eb81350a7d40ee2ec85a6a0631bec05982e69e9b048c1b44ea39cb63cb422a8f2e94bb236c47b4a4b92d2009a4bcc09701361be413682e892d3025c04d833304be0b8a299c25f06d1009e4b48533149627e44bc89f5138e1e044b780270f421e8c35889ed074e265498e924113ce05142ba89e0804f4c744f3891311b224443f089f5260e009c2eb87930f8e1bf44ee873b09f227624eec6b713b1009e98e89e701a2033c06680270132185c30981fb09ee40ec4ee49698a66292c4fc89c7019e03341e78969263a279a4b4c9ff07c607ec10c893f1fe6160c48988d90c2e175c2ec896892f3297401880cf1d4625e41474ea3867e2974299896f054e3a8c13393269d4729742998a4b13f225bc751897913e13a8e4f6833f012e026c3538f4d1d460b1c7af4a5d8a66292c4fc896f019e00c435186c7067e1b044f6828f13e2276498e89e70afe29748328fe724fd2976061801f048e092c152899501160da40c783e6949714cc99d878d0f521b2c4b789f513ce276427c809701363a7c7a482c705963d6c14f8f1e92d34d244f245338a664cec4b488b68a6725a429988b694831e44818497b85a23a524bcc0cf019a0cfc3a78719269514ce04b8033003e14cc3d5925f267e15c49a3843112f2292c5148a5d1482142c20685291d3222b446085a709463dc24bcc7ab0066007c9a38431074225ec4bb933d12f11d1e091852a8a674cfc29947418f1a416a299c5330f6a1e343d48991019e033404e809b0dc61b943a091c70e8a4d2a3a0c78d0bae0344067809d0136) (ReplayFast.packedGroup 6 0x1b3230ec91700e239bc9d08157122e2924038861d14ce113c49885991bae39944af87b6926301c4016801d12623992538c029003a1dec3bc814894cf245c9d74a499516245e48b8467080e397248bc15700ee00b400e89170c3a299c2cc8a49086a257c9284a67a74201dc016801d126229269e18f7092bf00b400e84350dee10c2498c539086a10c437b920c922f01dc7c0845b1f1519ee016801d086a488c21844fd8eee1bdc7f64157a742257c0a68a7702ae19ec2b884fd14d61abc3bf879f121622bc498845b08aa3c942b88591122d24c64af814d14ee13f453586af0cf615c43bf879f121622bc0ab93a100e239ac2278e650a72245e2988a4889fb19ec2b8815712be053453b8931274201dc03a807300e2019c016801d1e7e299c35193a50a724ef47378e4f2012167421a87971caa05a435c865314e21a8473584fd0dfa133c48b8e6320ee1f1453d53a5a742055c33d8f3f00e24a26732844f1cd5299e79f814d14ee01c45338e709e7f116c2308f8d005a007479f853927493cfe22d8e5d80ee425233dc15712be4ed472e845b08c2117c94480750cf63cfa72ed3b512be053453b80711cba1afc53586af278a3a3a72ed3b502ae257c03a80710d464f1472e867b25131afc535467b829a29dc33d86790f3e3c2c484928914f54ed60ab895f029a29dc0388a490af24ee49da8e7f089e3a229dac95f029a29dc524857900e24ee403b840712064ed29dcc95f029a29dc524857902ae11542308a49276b4ee43d24f3d88b63eca0abc1571e793a169da8e849e7b01dc0388e6727863cf2859c6a321652a2e03b80711ccd299e35786b50d6e29ac5338a8b14e14ed67d684671f8513be2e891e282af257c9d080771e7a055c29c93c51efd055e0a68a7700ee29242bc8f7f005a007421a893100ee01d4039807100ce40247338a451e5e3b5478280ef08e607547c18f531e3a43d43f486c70d7a20645388a6b02ae13bc9da53c592be053453b93a10b0a04ec4a653c1a78211c42398fc8a7833f0c23a8fc4a7434e8403b8ebaa773242c4578530a76714442a153a1a7424e9e22d8ebca74b1af421a53a180e2391a9cfc7db12114bfe203862d0ca6193453352af9106430440f90c3001e054a4afc60912bd4a062298e7ca49b18d433151ef8eda1d9c2b5495f92be47ba906c029003a0524902c77b1fd922364468912a3df01c417b8e6aa037024480d46bf8f2e1afa8aec4551f6d44462e8923c92bf0bdc75e82f712be44440c88f24a2230bdc7c4807705ee117c7be4f25829a01dc888495f829a01cc4af81690b02291422a8f250b3a14e48acced302e23c0a792ced902e23c224afc2f7029a01cc0388f25033a257c2bf8f889e4b0bdc0a680771e4a44462ce8539212942ce859846d08aa3e0a859cf6d08c23dda84acf7d1f3f11547b84f2585ee01d4039802d0052007401585911e7a11542308e1f1f163ccc76b8f071ee23e342a7854701d6075421a8f530c8e194c78f8f250ee53d4e016801d22b13cf603b8f7c85ef053403b807500e601c40168029003a00ac27d88811c36399c7978ed51f0211c423993c31efe3e0c17b8ebb0a721674804843502d2153c2a38f050c8e194c32e81d50ee63c74792c04321ea08b43f487eb103220fc0ab825106d64aba17bc077110201c473380731daa13cc27d812302da041c79287e90fd620643fb8f3d1d360bdc0cb81b522ba3bc217bc88100e201dc73380731daa05b409182f69e7b01c403b8e670082028a792c07100ee399c02080731daa05b403d42ff85fe4832787d1570145255e25f87b692a719643db4947820e13b68a588fa85ef119c2398471110213b427984fb09f2053403b895f128e1e944858909122623847ed88d90c2e255c4a98f0f1e4a167417b8fac9e4b14442e8924c9e1f3f247d784270b392a2e35c87972741255e4ad8a7f12ae2a2c37e871912c23b963be87bc951701dc03a87970d4218b43264a53892a1b7a48bc37105fa42ca17bc07300ee3b940ea80751e7a00ac323865d1e4a010c87a822d0fd21fac40c883f11f6055c127800f06e20b0448b8f9f05ee40dc7a949298df64442440c4f9029a115c22c845b089e24a454587a51216244c45788d91102294c2988617024607ec03980711cda065c2ce48819e1e116c22b8071110239b2787c45908b601c4738492988b6116403889291ce13c06016801d0de61bc42194929889e116c03889291cc93a361f78484925f076c84a4929805a007449486c7086924a64948457125e3a347808f0b8f261afa780c77901ae034c3038e4b8b8a1eda497c9290a6e47ba440c44f08b61de40388e650a6e22043db8929805a007437986590865220622d844f00e2399429c80731c9e391c2b886a309f2053454587a51226236444093b702d6185a440c07300e24a040cb450f80e2023c04a892f1c8a12dc734436fa1261644494414d86de497c882814d0b1e01dc038802d003a143c733939f2785143e038802d003a116c227850e869b4f0c733414da4be392c0a693b306990536069814d018a05a4114836f00ee01d4039807100ce24b49d389c91e0a3bf472a8ecb1e16133c1b880ef029e3c048ad8f0f05fe2202850c07700e2399c22c8e709d8f006400392049c97165c4a14e498f121ea20a6c14d22091f46022807d083621d43f5414d86de)))) (q (q (ReplayFast.packedGroup 6 0x425628985ba9fbb190401d4f478efa3f743de4f258d124e1a785c0e3256201ea771c05108ca192c20d4e45879647ac1e24a8b89c616dc3034a7b8dda190c24986de94ef00941fa937d069e4e32535c7970d35299e119828e941718bc93f86ff24f9273e23184a7009603a426783eb272621fc8608875114a10642bb850092a70164045494d8efe18bc9b787a092931a9c9cf87a0925719e49c748818baa073a437c5d10a85210e28585288f871f9c3de450f908e09ea1b9c7630ebe15ba0abc1d502ad0dbe71987b685ef1e942858f2481af01cc03b856d01ae034c92d8f0b0c0d055e078909281ab055c03882f706de03540b6816f1cd903561b780d500e601c4727845f1db10dbe0ab82f700e20354039836f1c9e116c4a4436f82ae0bdc0b6928900ea01c417b815702da396c73587c31cb208b4850836f005a00742878431086614dc32c83728a1f0bdc0ab816d093e143c08380d500e2019c2ea8373097e12d47228e6901d2028c1f791088f87007401682f702ae05b4850865d08663d4c29b86ed06e701c417b815702da375c3db436f80e20bdc0ab816d1bae0314023804f009a39147328e5910de45f217bc0d502ae01cc03882f71c9e041c5338e6b089e133c8508e6506e6078c1b78e611256210c3e1807105ee055c0398e4f020e39ac06a844f1cca253440d9087214201d472d8dd700ce22044af8f531cb208b43ea83ef1cd212cc3db488180e201cc72781072345210e03882f714ce39ac06a844f1cca42846eb802d003a10c4219853712a51f0e4a6881b210e0bdc03880d51cd6113c732815700e6393c08380030a1e127c9ee436f80e201cc72780751cb600b400e82f101ea424c1b7919b0a1d0dce42182f700e20354735844f1cca428422c8a670ae201d472d807700e639bc30f8881029a29dc1b989cf07060ea479f8a7b0f8a1f0c73983890cf21dbc3508a6a86e7053453b80711cde01cc72780751cb601dc1b883731cc63cfc3cf8a7b12161f143e188e11ce619e453592ff0d41253642182f700e20354735844f1cca428422c8a670ae2055c0398e4f020e01d472d807723e6398c1ed8e6f0c3e22040a68a771e7e29ec3e287c31ce619e453586a10ede4bfc1c488e5139e24441b9879e90870bdc0388e6b02ae01cc72781071caa075407993cd229a210a495c04d053e3962421c07100e6393c0ea88159072081a17bc0d508b611847c682f701da035422d8f5b14ce01dc06a845b212a0bdc0718e9f10de055c0398ed7020e01d47998e1f00820a7c78f822d12ae0314016801d086602d49ee864705822054421824e90df00b400e84bd27a50bde0ab804100f60354230845b1f1a1fac17b886f02ae035422d80731dae041c84387f7008200b400e93db093e12dc0518e9e90df055c06a845b00e63b5c08380751e661fac84387e900823e1c04a83ef25f23c7c8d18f528d7f0754310c10702a50f6e0f1815285ef035422d8f9e81ab01dc54580d527863df206aca8b00ee03547c184731ef903560ab807300ee3b54545816d00823df407793bd1516055c03980771daa05b40838ee30d7e3df407782f70c3e3e040f184d107b6188470d886f1eb20f7406a87b690df01dc03a8f2f00e2019c015831705e2223c049808f1e8e3a6c15282d9206d0bde545815700e601dc76a816d020e0bdc7c081e302a62a2c03b8157008201cc76a816d1efa03bc083881b103e421c3f7812d21ea148c7a98f1c87b701cc03b8ed500ea3cbc03383831eca0bf41b8892b21610bde03b8ee300e63b5435f8f7d0d4615c403a8f2f0bae053417b8a77129a0f6c1d483710706273a1edc0771eb207ec7b283dd14160f6c43787a4929b2a2c0ab807300ee3b540b686bf1efa175c17b894d00ea01c418b82a50b223d4a35fca8b00ee1afa9eec02d003a4f6e8d18430a7b3496c21853d785a202820a8c1e302a13c06780846708da3f12780cfab08e63eba06ac0d5018a00b400e8f01068a1bec37c84329dc701dc7718f04a7ab148c21851a38a4604b2771ca8b01d6055c020807700e63b8c9e691a31da94f3630493cca1d307548744ee39516055c03980771dc613b6083817701d6010427653d38a6e10c29e8c5c7098d468e0ea91a2a79f075407591a2a79b183c17b53cb81ca028a9e4c5d324793976023812c82af39740ab928980ee01c49448e669d07119474153c580ee01d43cb869ea503116494053afa59e1cea8d1c171234601ea72ed3af08ce055c72e53bd8fd201ea9dcc2d101494ebe9d7815700ee3db29dac5e110da20829d7c45b08aa055c7b853a78fba14129d2c80b10da17829d0c22d04f519f637f867c8fc71f8c3d2467b8eda1d9c2b7415782ae01dc038867b0a72391c9d38eba8cf719ec016801d02ae14dc2ea8430a58f1dc43b5856ea41b399c2358f6c9eff117c2288e649e4b1f8c294415782ae175c9634a6780ee299c35fc6bf08be116c7c446bfa75e3dfa30ec45f08b611847e84157a742055c30e920d274a116c22a845f0d7e3c947d946bfa41a4e9430e845f08c2115422d8fd11c763ecc3db8f010cb21afc4af53a58c3a483403b93a5275f11c47be53a580ee3dfa7f0c79b1fc1483630e8a669e7f24748134f25805a007429d85cd0861299e03b80711cce39b422b8e6a94931e243d6493182e6075410549178e421f2235fc6bf2762) (q (ReplayFast.packedGroup 6 0x536611481caa9af07240e680f9045153560969089040d4cce3bb9332a9a71adc3d254d189e62deaa67c7990516533631a86bd0d39532e9689026a9931bfc355873aa98f13e435b93af204d53161d383a316c516b60d085aca01f165c361900ea98707ec0e454c182ce15baa5fc6f3232152f604582aea97713cc30954b9874e2d72a5bc3a716cd478e2b891e29f5711bc234845d1f55436686c87a29fcf3f9c3cf537b8b8a144c29e925b07ea4deaa5ac63b04ae198aa59c7970ee551fe378947ea9630e9c5cd52198dea4862a57c3a516554cd699a88e6910b233444254ad97ce0e9459954ab824e14aaa53c3f528212f8ea538be2a953104c92a4b9f874e2e7aa53c3a5165d5296a5283a3074e2db2a52cb39074a2fb2a51c78d0ee552863af87610d3514c629888e6a93f0e945ee48cf919e24227f4c62f0efe3fa2a4ec3410ea148be3348663085648baa4dc33f07c143ae8758750a9331b1c3a854978f320e22a4ac5970f5d524e1d38b64a9230e94593548f874a2cc2a46c33f0e9944961a09124a9171e3c82d54898f121f1aa3cc77f28f1521e37e874ca90b2104126548387460e9c5b054818862199a9b4c6a726d114c645a8530a7ef49549fb547f88060fd43638660a8fb18d435c8662a8f7027c17554798d4e1e82a3bc413129951d619b8750a8e7098c1724a2581aa2892a38c9a5073e277a50bc3d70f76285aa37c04b20fd4b6e96d856ca8db1e4c3b9546b8f161a82a34c7970d41519e04e8fd70a7a14fc1fa81350075519635886b517f5518ea318d6f0b0a2c32a31c57f0b062bc2a30c0db0799410682085aca8bf517c9f0521f8ba210a490f545f87460e7c64d4a3981aa28e2501c0d5140551761109372a8b707c41e5540b873e502aa2cc037004a0522a2bc39d179929b62ba8a6d0f4951561ce8bd2a8a72f3ca02c39d17c5500ea01839f280951461d1839f1945513e1d1944d873e3282672c39f19c9512e1a4835ea89315d43cf890b14da23843ab864f048e4ff2a23c51b0075511609390daa8870cdc1755441841e037aa1fc1a1039950f63a9879e94db175448588af14d950ee2038928a87322d447354378f221a82a1ac40307ea1982a19c6ab283e4fee9fd8922a86316542b2542f8d564da2a16c5750af235caa15c6b70f3d509e31a9426a8531bfc35590768eb71d6c29554278d7a1a6a39ec6b10e79509648587a0a847242c3d25055a0aa506aa10c8f50e754fb619993eca83f1e0c37f87bc85ab0ab416a82aaa83b1e2c34d541b8a1640ea477c51d0ee5187630e88eea087142c90790430a51506628e81632491505e2089415a4aa242aa09c5d91e7d50460328434a81f03d48854f739ee639b2a06c4e50e99502e1d18caaa81333ac9ef8ce8a80f0ce417554058746327aa01cbcb073a2f7aa00c0d9045140b630d902d0f494ffe48e87a2a7fb0ccc1754ec58d7a198a760ceb71d8a1eec76053fb921a409a976c6ff25d94fe60f380dea7ef242c9ab53f58ae615d46be53f388224b629f8c2630cc54fbe485879ea7db098c17553eb81aa28729f4c7890f954f9e19a82eaa7cb03544cd53e38ae615d45fe53e197b60e745e3518581de46129b9c5cf26e5069617981a4a583154c96050698f0a41a2400c065100147d607291f4a47f1bb491f518b84ca462a851c1dd2145020e0778082a0ff039c83f4a0b8d4a282a4a6c6a712994f5e07893d68cfb1e0c33e539b81de4e6a2dac08f0b694d0e2079342a5e701b4979514581d64512978c4d125e14b0e07792c29fc316447f052a583f24a92427c0e7109d246626989188fbf03bc3ef5015812e40527e5c1011f9539760848e5ca77301249dc528188c24a029a3c5c7268d4d9e3bc9366a5bb1a9c96e519d81d24672975c30725d541b62ca906ca3ab03a48ea490781e6241a192c0f10649241601f8904951707cc54540d7a64a035a9e5c047279524a62ea8928a663173499853df8d4a49fa95cc3132571456e0fc915a91e3038c47852378dd648da159c1f305654ec62c793b09fd704e4830430b86163faa9eec05d04e54f6e360844ca7a719e419153cd89d64f0618780dea77b13dc309539f87460e7c4e9538f895a1bbc1cf83a712d94e3619983e493031bbc375898092eb0e9c4ba536f8d561e8297fc22126c14be63648e4893130e9c4c4489f8c361cfc0fd831707cd12b625686ed134112b63778965133a1ba44dc889f0dd626c42078095011e13d4256889b11b61acc1678650a5b74c9c848489f913e1ba44dc49ad8742264a44fc6eb1362227c35186a50d62231c9a289bc913f1bb44d086eb1362227c207899c913f1bbc4b2808f074a265c37689a10dd626c43da8095095e226c44f890d11b623f4326873f0ea618bc27b88c7135a4b2c11089bd0c5615c43cf52cb8d864d12958c3bb10614a263c987c8a4fb004c21f51f38ede1a7a8f5c6370dd6198a8c3d2cb0dc14236846807a8fa71dc41c443239d8e1f4a0ffc8a50e6e0bd486185070a0607fc24f91870645468e27581f90f8a181a8bec7930a3217ec2b2514d873e0e745534f018d621aac6784dc78d661ab435b8dc69207116c780461d8c3a240a477c61d1d1623bc747461d8c3a4f02884c79b0ac20e22858c6a50d661ac46c150a19afa4b6c6bc4f0b807e3c2a159c11f0565405603880f7202909ee11682fd04f5) (ReplayFast.packedGroup 6 0x572c9b25619827208a2acfc1ad2b3d4d9628c9364ac2f3224993561586060c24370547d8c6e1bc4a3e871125c61b82b09c303057d58461d483c8ac1f0194330497d8de21ae44be560d873a2d6a8cec04b2339582e0f7811702cd58260f890729c9b39344a1560787ea00eaaf1d5e3196a15e466855e38aea578a755ceab246d52061d3839f16a13abe1d0839f16713aae37886372bb2008c01c94809ca3037415f4e4d9ca23abc72681711d5551fe31b86f10dc21b9438a8ecda8fe127272bc5751595394672b8e5102ee3b3272bc16b02da395a7dfc4d71f7d58161d98cb0ac07100424e47458c6e1d1263dcc7b0afe57b2b00c165071157fe273844cabfb06a40e481e90241326668183ab193157ee2b8856cabf307e430380dd079557de83981c8abeb18dc37892370dca08d4aec55f3869e4d92af8c49b246d42fe06c80dd089a42faaf7c1ab0b7557b66348c6d0aea31ca3f2c77d0fca4162656c3a1074a32b2af5cff52ba657aa631c7992b961dca62acc5518c557ae0998364abd30eb462355e7808201f2af2c3f32ba5578e2bf8cb082370e2408d8772abc3032406383caabbf11642398e66abbb1e6c47755db8cc61dbc1b155d98dca1c5c15f55d7826600eaaeacb750aea2dc25cec8431739574e1a8835300754c1e2129306ab970d54ae555d196fa2e942b98b988aaf155c2a58772ab9f1464ace55cd8be6189a3a2c7450dc1572e1ab803aab93572457685831aad57262be857515dd3f7e3be8fde8f871df43e15307828a4c1aad4c20329fd54cead494d698c732ac1d98c62a9ff13cc30d54f5a9fe53d4a998da8ab8f32b41cf8beca60f4c1c1b38351007557160a28368841f06a4098820f038d570e3cd851d06ae1dca832c5d320c956fe0e781cd041e41ca9fdc5d727f556f6adf94fdab7a53f2ae0ccdb073e306aa7bc0b3265d492e0af83829a6704e41b44c89a4961672640cc89190134a6a7b8d131a5215cc69954f7a9ee15e42ba8d0aab7f362c6db85731b8556f62bc85751aed56ee7b48f5d07ae3c22adcc3ab15b156de64f83b318b531561d783ad18a9367e6c484f31b3d56d64338922ab67173c8c855b1822604543b955af8196036c1145441842e5102ad6c1eb079556ae97e8f9cab5307b40e455a78baa47daacec5c90b714fc611481c68e8b18dc37793f10c6e1bbc37284e504c60b943a2959cab4b1764a9155a38152072aad0c21f01be02a49b9559f8a4216eaa7cc7a1204e53e2acec66305ca1af47fe559b97620ecc5e25599981613cc5fd559784c60ba29fdd3fb1dc956568688834ab271bbcac8c5cf0f6d563e2b8905cab1b2ab4ac5c58517e15626ac485790afa2a5aac4cb710b0a2a6aab4c02f2ad1561e1d393e4ab0b1e5c34e55838ad647442b24c978efa1e0464b55818d4e1ac461c557f8d622deaabec0d5074e25caabdc2d11e1555e639b93a6aaef032406383ccaaeb0a0c1c455738c4618ac2fa821eaae312848c2555daaba30faab7c2ad22f20a9a6e6c6a91b9952e61109226904f52e4413556daaa60d8aab5c51b26fa1012ab2c4132ac955a600f814929b5559e87085048e8f22bc3a3556588223542ab1c4130822351aab0c5d30a7d5536aa68b9286630cc41f3555f8432489aaaec6b317f9556e3cb87731fbb18fc7ee550b8c82542aaacc8ab1079555e37e87c6a7ff1df49ff55558ae248f2aa9c25504ca00eaa58d4b1183555463cd9066aa9f146c94f554d874e304aaa5d0e10a01552638c8748aa8f290468855458c061f1aaa1c4130822353aaa0c571116a210aa62c4130822352299bd33711e52f8ea628be2aa7f06840e452338ae648ca46dc8db11a954f62c7923c973f2e7c60f527ba4f61f02a9dc6a3268952fe2ea94bea9c3091c1b354b987465382413c82717d14eae9d5861691bb1a8c3d44827874e2da20c0c1810c36209c46e523389f248caa10c4f90d664d54a105493828a073aa48c6a31c91459603b916497b752445ed548fa9260e8ca475493a9262f925edd4b917b552461d19490a93f0e8ca4f55398826210ca1c8650aa6f15a42b584e70c0d54d627a84a89fbf3f7c3d155338b02357aa98c6fd0bae5222a97c30f251154b63c887c8aa57146ca36552984ce1992a93c51b0ee55496843887ea9a313dca685523881a13cc2b99521a09e210aa8fc8c51162210aa8ecd8f09f2351247ec8d911f9546e27b84f31ab95466a82951780be0732a8ac76b0f51544e36487a8aa2323649de550fa9924b3ca1754c38342530aa86c1272635542e142869eaa131bc4a3e506b8f0241ac4215507881a210a817d02f0f4554160e481cd01f202d2a81c023007210c2504c50b141119a636382690cd153fea7f94f4a95f15d42bc857d15dd2f7ea4194af17bd540627c94c8a9ff15dc2bd8d74a9fb36ac2bf8d60a9f736ac2c18b0a991332242b98c72a9ef53dc69154f98efe30f29f1d3e317fa30b42b98c18a7c753e49f1857f17e153e65fa8579182153de2bf8d0698f731ec2bc8c6ca9eb2c4ca79caf50ae62c22a77d4ef27c953c606a8942a9df0e8c50154ed8efa1e043bf8c94a9d715fc55454e989ee13e45f754e78b0a2fd2825c5d30276412c98181cca9cb138c2729488a93f527c59454e3874a2c829d7c4f5275d538659a83a517d1537e0f581c8a9bb030c066822921fd536e04c80970399))) (q (ReplayFast.packedGroup 6 0xe401b835922690b0e04982ef058641f2b55cf2f06e23d92b54c87b0ffd5a9e37795b2ad4b03f40f48228a33303cc8cc56a38c6a1aec33154d7a9ae07a40e456a180aa0522b4fc0fd045146de22b91b6ad3b2214384569589be134c309565f8dd6597a762c6351d890de6035806d06f11a0635386809ca341e41524b8d892a48225c3c7030bb61ef20cec15f03391e2e5c48b8d2d2a2e245c6878b16de1ad47288b86a1f703b487d807ead370c4c5335699ad22572caa85697899a140ab49c39f16955426032827297131a8c882478b8d4654245c69515170e1ea43c58b890d522dbaa8ac2672a2a0d8aa84d50917121abc5b75509ad26099ca84969597161adc5b75693970e1ad45b756918c7e112434f530b828a41823e0d30b0f815a3e271849cad1b1dc43b58568953b5a3454e857515352e965cc8ba50aee2a82b46c5830afa2e4294fc77b253d5a2e37f86ab26415a263769190ad0f13d420796858e762974326568385161e64b40c63d0d391c56a0687150dbd59fe1dc83deacfb099c8ee567b893616e2b3cd2cb0d924ea4b3bcfd5054d59d610c83de87cb0cec1f2567380ca581ab38c5fb2b9d3f3e26b84d109be3f3ab37c8e1115e19441ae852eacdb03d4890509d83d64272b35c55f0ab24c02883c069220d5916020810901d6069cb22807cacd3078c310539389b64e4ab33c4cf2725599626a83ef087d598e08481d3034d090e15f82430dbd598630681d92289203e020880eacbf18dc370565d8e261d2ab2dc2630549596638986e0a12b171484a56579e6a0dc47b448d19db62344737492b89ba08b4495565589021b7a867c0eb040a433c03e50d98aea436213bd3e501aa09dab28c5192ca118563cd8614aca7175c48e56518bf615ba967d2cf0f4157e603a80732b4f1dbc3b38388a5434a8403f52cda59a1e7a505c78314154f5e02393d6a737133c9cd46bf82d61afaacfc78d2bf13efe2eb8fbe9d9b1ba4766471b8d821c6a9e3c0b32b4d48ee37b923aa02b07e480a53b981ce4ee29a3c6ed268d4eb62e193aca55f1724acf41ff90b607fa53bc40114ed42ee03593c690a3077442840c183b20302262c06b255d130e26287b5098524ae33c90bb12555936233804500f947ee0b8939b08b6207c47d8017000a47ea497c091125d0ce602b905686570ce419580de9cdb170c73655f98b261eb2aeec7910e5a1f22a77c063086153661a98364a437089c75f471d8e3a486aa03c48d0b7142fe75f87c90f960f8c1f08f4386124b9a75fc3bf077a037a736c5eb0c4d26d62e589b49c9b3afc736816d1db1247648e93568993176482943418152501a107c05f00c6071a069c6f10d8e034c13395da8353026404b94d881a71bc472880d30166098ca2140d38de258ec728820f0baa1bc436394b520de034c213964d0cc21db42a18135020653bc01d4103812e027426440d382063944837820f0b3a06a4014807100e60314069814904524fac51c80d5295e39320d4c6f10d8e06a48e5432f813202742df41a982061674728906f041e175437886c7296a108caee81a90c6a195c19783412b3e57fc0b191ee86831d9c3b695dd0b3a3d0a197c34101920cbca5e4f43a17e0d04755c1630ad657fc2b44341851e3aac1a082a683531bc436394b51ca2083c8378103084657742ea81a90a4206b424a85be9def058c1c4423189ae168c74641a983521bc43638663296a41bc0818f432bea594415f8c811ca21bc436394b5041e41bc21195dd0b3a175428e8231021e0584a6b4231a4ce15ac2b3879b2bf20a3c77b8f4b1ed23b641188f3483531bc436394b51ca2083c8378103084657740d48663005e57d42479651293a037aaeec03b1a864fc604c8097018603349f8513d81320274066913d26911c6e197871b0e9d19a6ae595dc8207394436386f10c6e040c2138660841f1bc421586688207394483786f10d8e52d431b86610cc610acafa9265091e5944a77809d2c0e083c06f94410682040ab28c32f0e2e1d3a837c6c70de241baa3ac0ab098d394637886c728ea3942b27c0f70169593631c84250cc1069607381a4ac731724b1c4e518de21b1c7288750ac9718ec12b82830489592650886af140d3aae04582aa9ca30cbc1a0833f1d561b1c37886370cc2198c212842d2606095c72895f5093253bc4c685d320ca581c06f85392b3e06b40f681c6ac8f16548f7564590561faa755c6c71d55590e11091fcac83064c156563f803a00b42184abd875a2af2b1ec6f12c771ddcac854998de25262755c6f10c6e4cf47555639ab3a16fc8fc81f301bd58de3cc869eac6b1bc436386370cc5040e044810299034f8c1d18d2898f731ec6405307885a4c1aa6ec5d329b604eca6e563381925002b18c1e720e558be0e781cb02224aea6a1c0630291326664c8d42ac5b07ac0e3562b8a361012b14c09920e6034c01d55278f36549ab13cc1110863072af5c2712bd5547ea8f941aac47073c0e581332c454a7e1a7929eac4b160c6c6547f873a2c8a9d6c5e724d53ab67568e55275a391a766c7110dc13946afa947f1d9a08d472848ef8f2e23bab11c09900753d0e31b86f10d721c44370830b2b093aaeafa8eaa9e2f07acaf0822892f73d0c4bd8f16ac433d2c7ae82c71d41536606180cd29b1581e04e9606ac3f04e410b81ceac3b0ebc1d68b3aac37) (q (ReplayFast.packedGroup 6 0x5a1e3599686ab1717ec8b754f38c461ed43a45425a1ca23c2896c0fd22f109f622d846704f905560aa807aa237175c518510d891e1b7a85ec6a10d99423e995802682ab041c847815484fb09f471b4da9ab0230c43558c329b4b03bc0768e1095cf446c34e4add820e0552292c8e10ca11176b4e8442800f1ddc0038add1b4a049c573857915e22b740038da5024e2b9c2bc845d0ae21de4ae490bd15ed117656e845d000e149c2928da5024e2b9c3be966f28492b9e3ba877929e62b9a589d10d2cc92b9e3ba8571162636943ba87b30c5608841d18ae69b4b36943bd8b098af215f45544add800e1dd43bc877b15ba2ab4ac58c1895bb2b7400387750ef236a4584857f15d936a63ba8add0ef216042c18d5e95bb2b743bc80070eea36a458085852b912b760038123225a1de41d38a9b2e2a590c1d18adcae2b1de45768777160641e40598af9085e103c6f18dd8a25b001c22e812302de05ecb8f87b3039a5c541b5912cae3f41e46eb57159c4a375c6f382a305420a6c7068e05218a382a896d60b1be942f63d991e4a11b08843124e1d8bae159258cd0850c99001e003845d163238941518dd384320f9a58cc57102465c5213ece3300ca2c72003c007010e374c58e87790eee10d41fa83e916321dd484686cd05420a6c151866b1c0a382c7068e1b1c3a08b417884d504fa42f4222508d88ba38926e9cdd31c32118c70f4dd39c321de43bd8dd29bc711ac2388e2c9bbb0bc413e4dd38a4e374a003cdd71632001c0b4845d1bba1ddc3ba8e251c321b343358de31c364b0c70f4de38cd62c74344868f00be01947138e0b1bce38149c880e3211937766eb87790ef6149c2358dd397e20e8c683400788ba1ddc3ba8779007a001c0208047009e01346f18dd91b9e3744366915124ca0a5414f866b1bb637746e98dd51bbe13541788457225a110ab8ec87d10e54eee074966509464eeab8dc28f05495c4e0f08620ac9b03bcb2656d98946461258ccb192db15c3e3af87630ad1477e30191deadb31de43ba877b2abe3202a4ec71d0e994fd618982aca1d736bc9fa8dbc9c6315e47184af59ade4fd46ac445d95ea11743bd87750ef24f8c80bc39f2bc538c62bf8da295eb2bd458cc5712e3d2bd622e8b190ae21a8c3bc971315ea5724b8887b30f62188c875862b0ea217bc9734af58eee1de42bc971c88bb2c643518af508ba11bc23a84690eee1de47168ddf1c6a383e02c9150963b1ddc3bc915095eb5c4c09187750ef21dec6af8bfd024e2bd458e87b129392c762b897110ebe1ec43b18b1d1c1e159427487489c1f036c3d89016963b15c4b8887b1163a43acb6c4b1d8ae25c443af87b10ec615a40ae90eb01bd2c662b897110d46048c3bb877516322c74b89971b0a4e5c846c38d7d21625c7c6ba8e0f1c62182c70f4e0f8ae21ecc3bb87750ef2032406380cb0112085cb879715039e34a405480ab2ba210bc18e8e0e9c6315c4b8887770ebe1de43b197230aca15a471884490896057421a80df010e019414482aaae4715c4b8887610ebe5c8cb6c844b09d61a6ab6cd44101be07ccb6c57238ec20a243929584ae3f1eccb8f5721963a5c6c58c85710f661ddc3ba85732e425c7c6de57218f661dd4359971f1b815c6e3bb87750ef25c6a58ec7770ef25c8458e86b50d6e36b2b90cb190ae21ecc3bb85790aea5c84b8f8d6eae431ecc3588d732e3f086c3154b198eee2c64b8f85790afa2bcc3588af0ae3f1ddc3bc8b1d2e3b161435a8b02963b1ddc3bc8d590d62357258cc7770eea1de458c8b1d2e3736bc6d986b31abd2c760938da496331ddc3ba8b19163a1acc57a4da58eea1dec55c857b17f92c166d2858316092c3e2ba857d161d5c662ba857d16215c5e66a839f18295c5610c819eae27048c3d994daae231d7c3b1807300ee15aab87c7b32882037c07d81ce871b1e641c6570d8dde18f4370570b8ba25a228f6c77923d95c2619e9707843a0f9ab7ac3bb24295bb6b7685792de95c1692a93eeae071c8434d5701848e0da28cac02323295bfe27a8f70adfb0e7c56756fb8e424ac2b7cc2630df2198ab7bc5d1084e14f2b7ac53d160119a6334803aade71c6435c96f18de21d22b77c3bb26be4ac41f183e11e8713ac7a156ed8af2144458056eb8e425222b74c7930c0a1f2a9fbc40d0d6a4fdab73c7910e421a72b72c5192c055b8e3078208adc301a407682ef100d5b7e1eb82f321cd593e28894d58f36057c2b54e4b8ef2392a772c5d91dc94e2e08381d529a9106e1f684872716106a98dc0532c9d48c628892308b974c942e5858d2227018c29e4619a636413430c4ecd8c7a3b3241fc847109220fc42d9112adbb174c2a150338d4a1bfc3c19032adb71c448ff56d98f660722b6bcf650ce23caa630cd3d194e0ecc63053d389ba4f4ab6ac0e300fd5b4e0eb80f310155b4614582a6ad9f3afc3e556cd881e1932967c6cb0f5d469e8d3872e906f4b3c39f420d81ca4f2c41b820c85ff0bfc41a485d90762172244c48902fa05c476c56cb8216069ab64d301057d5b1e27185b727015b162719380ad8707540b890cead830fe421956bf8cba5422b5ed301206d5aee41d820a864719c4191444187de135422056b9807e01f2b57c0212d5d5ade01b80210dda1bac21956b5966a5ace1cf8b56ad63019401d84252a115abe01b8432ad5b) (ReplayFast.packedGroup 6 0x16142bf8b00a37f15fcb764cfd8afa160c6d14b6b96d60e745ac4c958dea0cdcb4e4bc59a560e841d28bc48d0351e4467868098c3318467e83ab192946966498d39075633da62fd1a518be0ecc65251a5875e0eb46274c5198c20ebc1d68c509e13154c2a48772968f3c2459e8b4707662db2784d61d168a0eac5ad4ecb949a56e45744ac394ce0aba526ca4d158532667848e5502ea3b2a62acc55193145867ec8c9298bb31741d98ca28d0318bc34050cd81d643325d2c39d16992a7654e8ba4a277572c92350ff82ca3f0e3cd85689d9b1724af74d2b87460e9c1cf8b46991317542604b1da29a2b141d18aa4957f45647324abd8f661dd43bc87630c4e3222547c4cf0c22115c28349a781c6269a541c4a115062a264518a879122121a541c4a12d2d25a64b482e894fb076c8b04a7381de11c4283910300f929a6870850294c7017c58e4a5f8e225a0252ad093098a005c21f4a51ac061274b918772949b2af455f4a1384861b8a508c3ad075e3132507c607227a037a503c52708a22bb24fac3af2bd1260e6418cdb075634aa3d6c78d0f5925de687839d197125c622d844f1d0125be2328fc28b5f12cc2d796c4916f095c8f547bf804600e421a461992e218643df896f116e29344bb48b7916e1abc4fa89710c321efc4b786a3140e260c1d28986940f1c64b7849f58c3225c445b89f18f3a034a4f0c5112965260eb2488b692df25c4847861912e24cacb3e87e68c3322dc4c186b513c225dc1d3896f116e260c35a89710c321a8c4fa8a07133e27c45259227067e0a2c0c782ac92df27841ce83a512dd27b60a28a1093c35d0c4b8498393c226cc4c183a3141d260e4f089b312e24cac1d3898293c327b44b889e10742260a4c5c0cf01860aacb6b82ac92e325c45099597151e262a509d597116e1adc50983a113b129361d28a06942722dc35b89769423174ca6d49ff8272536a4fac8b72e8a28b43578a7c93bb027404d91a493ab025c04c92a692e325c445b86b50d6e2a0a4b8c8b7146e1ac4516496789ee186a3dfc3372659186630c8967116e27744fa46198c32025c04c81c712e2259c3df89d5137625e41d0898a93ab25c43df8619116e025c017801f01321a8c35b86ab13aa052498b897913fe49341d0898693ff099c4b849d5828a267a4cac6f7132925c64b389712e52186404b8099262e26641d0972a92e3259c3df972692cf5c544b3861913aa25c44f0839d12dd275630c9227074a026c76689d492e327844b849f1a0c2292a4b8d22712e1278604b809b0dea44ea4eac8b7141e1a9c5084999812e026c89d495992b215f4528495592aa15f452649958ba2109c08149678c3243fa3dfc61906b643fa30cc8b70d4618643df8967132a266451b86af151218d4b7c83a7131526663df8995116e2a0c35a8a36932b18643df8967116e1a8c35886b70d5628b451986352df20e9c4bb4967916e26ec35b899e92bb1be49f647e78fce259a3dfc619019a030c3df8229265625744b3c967074226524aec0cd01861efc114932b0fcf0e7c1d3896e8f7f1efc30c895d2c7a25a43f38097013646fa4b4c01f006254ea4aed63d0c32007c018895d262a09ca4aec7bf0c32025c04d82e30fcf4acc1d383a513311efe19f801f0c3258f4018932b04e6030c35194bc8c334cfc06680c30c3208a42e794db028a257409187bf0fce0e84ba1897092bb4cfc30c80cd018608a42e794db024605143df895d073a22dc50786b11425257699f80cd0186186411485cf29b605144bc81230f7e5cf43f3d33f0c32033406182290b9e536c0918145073a1efe45b89d513c224fc4f287bf13fe436c3bf89f1221e0e9438c896f12f25ca23dfc9e1127e49b44f2461994960d3cba586e9149647744b4974707c20eec1d4906104420514ba48123116e5cac543877d0c322a3c358873312aa29a43df85830fcd186699f81fb116e297c358895d14c629cc30c8a54ae97292c83081c12471297e4aa8a5f14d218645265749acfa292aba3c3dd05220e2aba2c8b70d6a1a9c5194a8f874227d2543c8b7151e1ac4543572b916e262c3588982938f033c06683cf2e5522de4e388b6a273025c04d9138aa770cdc139513d81a244f24e3c9c7003e00cc018802f2a764e223d6c58f0f595b5e12f8344a92b1bec7f64a15819e03341e249c7938e5cbc45b49c7ae8a525406780cd00621a8c1478a4b078a28544fc89d513e239244ff89c72dad2856a4a8a4b073a2e2450a57458d464d1445b5385813a026c9c253118ed61dbc34d48b7a92a27e445b8969262122de45b89f8a92b52544df839f13f15d0e19b9315812e026c98a574184325cec1f3573fa3721b8a75bc16d1d6d271e1d683af138d5256351949521fe1a8cb9f80cd0186567c114573f819e03349d487a92e561e241e755978df2025c04d9596ae7b0e844b8532d812e026c996573b8666009ab9cc0cf019a009c1e251f38ed647cab9bc0c3003e022ab9ac19301155cce06780cd07955cc698889f8ae5f1a8c9d4531f81a2033c04e809b263d5cb629c8434ada7221cb69572ba42a009ab94c9ed13ea1acc4ec5727936626ec359899eae071e4431e9702a45f1bdc9175725a4ce131ab91c039006e0d62330c6f70cc15c8612f8d32ae3f1bd48c8448d891a17a42dc52518df24942b8ac09b013a450ab4ec25f05c9))))) (q (q (q (ReplayFast.packedGroup 6 0x4f0636f86e509d24f02561cac30559415e0309056af9b039410357cba0f241249325323804a00dc0b380c701154a6e11a9036a41b017c1fa84b708653dfe073929b01411f4e3b487d29e7b07943dd93229d0b3a147bf8f3c9d0b4834742434d869a3df2a70d4e10ca15c1620985752e0950f62bf94bb11a62354470890d287a4d6a816c3d920595056a0a87a4af9322cc37e87e12ecd5f1e37a91ecaf8b0ecca1457c38f12416a493c5d9124d5f0635a935328455efe37d91eca5a34b443d0503f8b9e40faa9fc50b263216a4091953e8957120425557bd85160e0a846c5cf21195eee37f8783266d541e2bc9506a87350e4326576984ae5da2acfc6cb2b3d4fde2bc93f6a8e71be41999472907f08b416880e7009220fabdcc38b02cd5edebda80df0c025b3abdac5ff23995eceb1c849901be5ec62fe8eccaf5f1c848ff86e72f5b1bbc18557ab82320d62bd4c7a90ed60d92bd3c6c72df15e9637286df061e1cba99bd3370e755e8e37f9684af4314e4bc0572d80c65cb2a59c63529655e7e0808228af3b0e7c593579bae4647a2bccc56b021e560abcbc0630a7240ac0a457958d8a5e32bc9d0070aa24fa2bc7c6c927515e363788662ae4f3bf476781711cb55c4615296a986220a3ab40c3630ed6411a807d7830f952d661cf8b589537088c9e24a978dd65a02471c8e315362a5c30485752ba124061a58900952f15dc9828a96972714645184a9b96e2238e2b886a30c1215cc2c0857f09f2574454d900f0d92401c5ca8b93173618bc37f873b2d0a23dc22888e30cf9591e02584192d52028aafcc6c319a9550eb16876d171945de35986b11b15363eaa18d5d081e363a3a1c7432f1a45dc9e2c33d07cd33fe61f839f19fd1d0e3e2978f039645dc0e78743278a1a8c1d486fd2f294f16bc7877525965e4a3a1c5d70e86567c0a647438f8a07e49e2874321a54f1603b80732f1e5c9cb889647278a5e4a3a1c07700ea00ac3e281f9062a16dc1e783e72bf258dc8d0833b0e865762b93d78f14e25e4c3e283a90bae035403b8073147228f49ff85712e4d45de18a81f922ed5e5606a8a39079228f2bc9d26923415c46b88859514e147ee26791faaf230754103578f8b92173c8d1578d8f8a07e418a91bd01320f2c0e5931d0b92434a874c17121d15e2e3a187b6af1305e48c4564582ee591238ecebf2dd21c72bc3c7910bea5e1639587c6af070f8c1f08f430f91579603b95e4af03018ca2c8434aeff027c163897aaefb0c448e0522f806a00e4a81922f08695dee38992b0aef3136c22248b981fa4d6205cc587117222ec43e8839087e02f405c8206aeef1e443e55173a2e61f2abbac3ab07663452844c179233242248c4480f8212203a95ec4d725795dceb7684cf277d5dc6030805d0399511e1419550822b0454a23576f850e0edc925576d8dde4642baec6f51c954eae69a83a3185d42863bd95d30ee5419e3cb828b20ce492c0af87710eca1dbc2b4856b2bc2139c0fc844901be318c18380872eba0a927a3c6a10d3e1bf43518f469b9b17649d54dc78dca0ba427293829b8b42846e38dcd0d6a1abc6e24dcd9b8e37346e445ed8bda3b32529c6ed14a537363238dc71b993f9eba386b51fcd5dae01c82bf061e29ea936c6f524d95da690e8664aecf13dc39d536391c221849b1864ea8871bd41309442aecb1c4c3e451b38dea0cec3a847178e2e46cabb1c4130c9921be214886eaec347740309060aebf05041b3469b8c7e112434d575d80c2015c0cd4ce58eaa14aa612cce518495d6e12f91dcaeb31bec175575799662c3e1ce8d08960b2c3c58252e5813a138c97257559dae3af40b68e6a9d5334041cf8c409c9b3934baa8ea902f6393abaac17502de391a1c3c7690ee20e1ab60c33b07c15a16352862f2d09326637492372d821b7a244c48919315bde28896f6aea7164491e524f86a604cc92757518df2199aba7c81102595d363af87b6ae970e845e75749873e33baba3c6b50ca158b624a91cea9ef00ec7eb84212db94ba637d94f6a5bb1be41318ec49d9713440f2888e949b0c549744895949a3b2c1d783b31589121626880e90946168c0d38833105e22543fd84850012028a8edc1f12c5942c607991daa143428496e90b11b0d5d1602f9606ae871cbc27286e4ae7b1bb48ff572b896e4c0a2f2c60f0bc95ca60228467254d5c9e8f793c4addb116c95356d780ee037c019844ca2cb0c248b25697899e07540b984572d2e004c52a569782e6115cb4b533f89ca0c2499f569da1aa0f7ab4bc1d5098945c6267844f22e15a0631b8666ac931a247fc8f250d9a0ffc3758666ac3b0fcc79255ef8dde0baa97ac1d925e957a61e8915aab93207c3f780808d331a4c34c87729fff07647ff55b98b3e1782acbc0eb02fa01f2a9dc2fb05691316262843ea9eb113c8da427b86e209eaa5ec0ef220d52be0809130a81f13341f68486a5a747a42264281862a3c94274803301bd00460f0806b06e20044861881d109200541404011801e004496953ed8e6e503a7ffc4d11ffd4d3639b8320a67f01c407f80dea65b075c179888ea62b024c17c90c2a567010c953c0ef00fd447607a87390a0d43be26e8442a15b23344544687a23a15ba15bd0ad21de0ada341c6870d0549b6379934c9e7b49b479e8e7ea4db113c22a8e88a48f53d4580d5c9295e) (ReplayFast.packedGroup 6 0x28ac3c08fe925b260bc51a40d79472286406a80d70246289403a807112860ab415285830d46091cb2989c91fb2242c430944b028a4f9250cca03218e28e4c20812300ea01c45129845234a287415682a504ce18542ba86a31ea628ac4e487810f3e5c144858a19115e40d4bfa8a20a34b6104c22807700e601c4c238e850c3a3d4c1b187712349611e501984120120f9ac22ca03005200746e98148b04f175cc135841940601cc0389841308708640cb5653940601d40398383273a609c1d4965314796106c1f807700ea01cc038859d1c9a250c15682a51ea63a12c1fd0c7140560ae2eb908c81af1644c1580d6b07b4ef4bb395578bae555ac19d83306cd29860a28a610ee25b72c1dc14514c21dc429f58399caa39bc3078e6aa58f01dc03992c6b06f053c0f28914aa7f1764a9f58358de648e276dc14f1db607640bf450d8c12280c03980710a1a0884468450d89b61432c14ca0300e601c410c98289e9b091c7a6452d899e10fa286d3190bc2232c86091b5087e143429658338ee2150ac18c6f923d960be06a86c1145d5d660599758b05b02dc03e582b827e09dac14c139032d595e0ec82069db3595c76c582780ee01d403987d3249160860a296dd0ee20d92501ca0301aa0e744eb57ad8f024b42afec6f52471568e03b80750c7a1c84a1b551794a61db451854418c5e1a943265397843a568a955c0632a2d45762eb85a709024ba238ec71d1d1645747e24e87852a42f24b8c3a116ed240e36f86e5061e5b2238ec90312e23a1a34cc699195e13dc65d469989e613e466446658ece1992349c63b0466198a142c71d1d7e4a220d7c4a311e102260388087050a06bc04b803b0512022434986970896147406f92ab026257f434c809700e2510436f87b5272d57f628e87650f6657f2955c693010e0a1434b844b035e025c03880890512037c01d97ad25560c2c059849caf5b1474bd841af850a0a2414b8089010e1a4c34b829300e2112c9c2803b01be5eb4c1092ab035e1ed437058218dae6082bd6c697304e5eb48ff58278d261a5c37353f981324fe274bd8271d3e03d474b582781ce03a47ad5825873e2d32c11cdc32ba149366e0942d1b4d458e8b1923d22221ed49268432b0430bac1855163886a10c437b924c9f931f1c1e7496f88a625ba52acfb91f92113c7e844c594aa004c26245b38b66138cb0150ad8c1e458a386d819215a134c17a87370e1907fe26981feb03f3f5c2a14669aa4e19a2c0ec527009e1072c0dc5210a3e00ea94fc401253d606626987370a0d605e08083dd06895f9e31b97e72f4933964578ce4b02b103ca9a58138c6e5d42c08c6cd055d5fa6377864505761b8287bc17521ed550e7ea86e09d6f3adc73153ed85c2073a9e6d4f5240e46a297ac09b279944be048912ea2c7133407992f522c53c66bf490109b8715e42ba8b74835f06bc2fe926a92f737143668f908dab41841e345bf8c86126c37342c98f6a1b920c7c1a1031e01c407e85bf05921d8436a92609173134c9f642c9834201c407e818f0b7e172445c809d149a550c37086ef108a4084a8242c592f60b141648f189b6f36dc2bb8dc28b7f172445c81eb0b7a16fc3b686e7062a29343e2913d04420f2a45cc0d1093216f42df91bd0eda1b9a0c7c5c901fa01c404d88b9093216f42df91bd0eda1dc428985210a3e294c36f86ef108a541401d818f2d4208d41b1580f8c7a3c229cad395038d60360e381cf0b9258229cad3950361445604982ef2185238e5c888e3172d3a3674691152cc9602e1f0921ba4360f9abc1d35f07765e0ac04c7710a2a145caa98a60b00f104c2989762b00b1dac3b7869cb0071bec265575184c65d42c00c4e527015ffe354862f2d99091615d8244affb1254b9e57fb8c8a0912bfcc44d0add42e627b873e909b4ee485c884cafef27d465f57f58aea4c62aa4c6c12a915fce39091feafe307acb7457efab9600ec32293668b5712042d557ed89ca1272a4cc33729313bb63c985f10f963bb40f59172afd717cc87f412182c60482bf4d5ff23dd5f9e39291fea14f033cae590a6a2a701948a957e584a6098401d57e381e20c7c42e820aa14f1e6c853913aafc3033c1e5526f8a2249ba340c77f0d015576a32955cac4b15f4b1257df8c6e1b24b7c57ddad5e150a17cc2fd05f23c9abedcfd5051e0c4cb2f51a58ed615aa62fcc5f23495f66389958aa58b180c96257d78e42461abeac76b0f8d308e1cf8c22af9b074cbe657af8c7a5ebab22c1d32c895a5e0799696a1e307548784a8f81e62a3a4b8c45912e127863bc89e0a19b075486656e181265b82b36c4d32cd91c563748714a9bb27b4a6e41a583ba0692746c4d51d19503e250940ea56711cc95948b980e222e2a7ac4cf29e95f4e37d84168d371e5c34d57d18326246a99fc09d267d2f161608bc4891b170c24656e78c7a5b9ab5cc0e32d715b5601f96d4ad4b0624b52564f8b22593a84ec30721395a463cb9690adb705bcb3456598dd259629bac5cd26e926162e28984a3971bac8e551df8f26477ab1cc6e92db5172e28885ca836307bc0d855158d9254520ffc0f103fd29de3cd8a76867301c419c485180de2142aecc5192c71046e1ab811aa5071ba4aec45998b324a0aa97c3bd2a5d519e2e99466810705f404155f38ef657cabe7c3f307fa150a9dad3b50c41)) (q (ReplayFast.packedGroup 6 0x266e6c38d810efe5c142e78d72900b20144b8cd6b1ace1dfcb8285cf1ac520162098ef90a1624b451088050b4e225e2e78d7109ee3eda2d3c62f14fe169c46f48058826100c1ce8d0e880729fc1ce88e50806344c488942e8b4f0e441c787db1f361dfc3c383bb18e5100e2e78d2887331b346e28d651afa35e42e78d7b1ade13dc2ba8fcd1df650bc2d1951112250dbe1b783990eea1e24a72849d08061dcc1a392cb0b4e1c3e657976d13ad169e50185a719665db44cd45a78902142c38788970826169c6c08a2f0c5e15c43ae88430f0e22cc63888e52e5e29fa2d3c4130a165db450e90070ae2210c45988ad11ca22744609441100a169c6b8889b8bae4bfa44bd76d12e11c3e2858cb7197632e420986a50c5e510458c88e70f0e22d4623958f10850e661cc8caf095f0e845b786ef073e1edc3bd8bee87330dbc7fd809d07321e4431e8721286e5c0c3518e8705160a643878a39095e358c6b28d551ad6291463544af895e280a387c01d0c7a3fec39094372e060a641458791013a01c4370968f09c61ec401b87c914a25df475f836907ce1c3c54d90092b0512be31e8721286e5c0c14c828b0f223a1c351809d09021b5c1858a3914922724209889728f612ba44bc50b1136225c45888c11086169c2b88e1c949332dc65e8c47196a29163c09704947300743c8936b2f0e1f2490d977c87330dbc7fd842f1b8a1b341cc8cb31aca35546b58d672ac61dfc77c97050726358c7a886dd221d0e661cc8a039962257e1d08a390dde2dc21ccc95f0d9a3714217850b140632ec6c38d811af6363c3bf862f1df23d441cc8b189407257c3668dc5085e280c2098ef91ea20e4c51ec41319722884a2088e70f2655042b24a0392b61bbc501495f8dae257c6588a39873e48e45f8495f8d9a3714217895f140528d62098cbd129a32e2501ccb713931edc442c77b072f0e7c5fb436f86de0e5cbb68a032eda2724241895b110a28ae2098a2b19760e845bd4a2f9b0218bc524905d0d4631c4bb1834b0f0e4212515d0070ae2210c45988e5288232e41d08b78943b2874512c3a1073a2d7250ecb49074a326a387c01d217e0cf4c05439786de28745018a1d090610bc1cb89c8890718f439086e6872f3714366895b110a1ee428584131ea224b477c8fb1090628841cb83991f361f143738fbd0c5a190c17d8b192bfe3ebc33b870f0881288665e8cb90efe5c142f88cb4943b1bbc37287610f6d25864b08cae928725cc658490d927232da1b7c90d06de1dd482286d30f6d0dbe486894306de280e65789d787422dba1b7c90d12860dba4e4ccb313370e845b9436f86de245e3c8891686df10bc6e286cd12b60dbc442ccb107422dc21b7c41306de1b4c944470f910a1c3a1caccbb1b0e36041ca877f0c5e2c624adc971196d250e37797f30d9a37144ad8943195d25861ce8d0492b71bbcbf986cd1b8a10bc4ad86ef12c2250c6584973873a341a4b0c6ef12bf104c1b7495b8d9a371465b89438f6e37fc1c78e2892730e74686490d861a24343d886ef0f265b22496cfbb1f62168c77c490da32210bc3db87610dbe1f143908dc50d9a38e46ff8e411c66168c6b295631aa923f635e933c91ef357cab28d7c827b04f42ce4863803a606cb3d803a904b18943b948059b0223b46a64625803a3f0230ac5eb0c45143624088ec8913099c8f5440b8bd61f1a1d8c01d2ad90c8e2e3915e84ef104c68342258c865a3a0a7c6e92cb905363c9926b2c164d7206ac8fd2ecd03161dd8a0c80ef17ac31240758bf615a2039c01d2ed101c6390936a80cf58c40e7402d803a0504aeb402ba8561adc9d740298c7a1bbc373830b28d50076014933b003900a600e814d0bae00a413b92c706c500a600e933b01aa00740a685d7144a00b4015802900ee01cc4e493b10f1a15bc9638a1d0a1214641b28a21024614ac2ec88ad147a275c1a595a3145e1e1c3ed862f2a2a28aa016c02b044a00a4123801d00ee01cc99d93b10f1a05342eb856f0a1203544a18a1d1392266c09394ab10c6512a015c01d26760074c13814c805315c492f801d9406031400e87790ba600a411087b700560514c1093ed06d100ae50193e5005a00aa014ca25147200ac501833f044a0c5c014895b12864edc35b857f0e7e23dc48693570f3e25843c0939d127100a606a802b14060074199897300520f7420581451ea500a60158a03066625cc00e807300e200a47688eb7028a561a014ca3900e601d41c189c90f0200ac501833f146a289418b807700e200a476a8ecf1c9e3b5c17e80ef09e24f4c19192d080532894039807507062724496802b14060cfc51a807700e2019cb55814f06e2396c79980ef09e220141d889d6803b00ac5018333044a01dc0398071003a167401484891c9a0f74538929112be3a144b983a113ad00a6112801d0b3a28e4580802b14060cfc03b807112864edc7428e3b12be3fb4b1f401d844a53c451c8a03044208940398071005200742058489024605242b8861501aa29149f589c90f023f6486d890b1226288445788250bce3b6c28651a587d610627a9c3a71335286613686f92bb50896c14827681af08941f1402d866655f2015d83f143201d403880d7147214447a982ad054a00b400e802b2dba5afc32e97bf08653d4ec10840706d2091c830807500e20ab413380d51392) (q (ReplayFast.packedGroup 6 0x24b41c94939874e2f1a496c5d52d11245e1cf8bfa92031bb4bf9439380520e4c4028cb0910b0cccbac480587420e7c5b8880517e10e4e01488850725230600e9782910b221446f8cbc910b22b444283a1073e1ac45bd88052ab922b665b86b119750e4e1c98029118222b446fc3a1073e2df44028bfc915b00a41c988c107420e7c4568b73100a2fca456c39f074200a42858897133e2c9c37d80b3292a1d7c4568a6d17e922b600e88ac918332f400e8cb30a16276444b8bc7074e2d2437d80b3292a29b43af8cb5115b08849b980c701b617dcb6748978dda4812442c3a1073e2ddc5fb88058ef652521c9c029100a289437d8392900b00a43e7cc9b07261bec3c3c3a516911c3e1ce84ae8b4b31c43588c72895f34443588d1287274814a2f402987265f0c0144243861a090c4ad96bc844b47241129658872700a41c98d47195e35142578d050b4a1c641d0921916dd16966a88d4d0efe352c317850b0e261ba4bbd8c670696240448585a50bae478424086df0ec25644aaf8d491fe62baa2d2c71322dd12be1ce8cae872700a41a18392890717c497f4343803a1c4c37491c723be0a141a1874c882b1c4c8874393882a25cc01484830d820e4a241c48300521c4c2578d131a1e1dfc3539705221e342a257c39d0829120e49c8415805232dc6588cb3197a104c20a8cb10e265dec1ca906b188d10566588413196632c438983951086517c45a877b12264da47ec8cb9188e1e4431e9639069e256c3b94403803a403c1df90bf06565c1a1ccd51b1aad0dbe00e96ee85671a8c0dec25f06660da415781bba0420f9a08fc01d0f224dacbc387cb062a4dc2014c1bb05661c3c159802913ae257a014c029037606f40d8842f06de104c08f8d691ace510447388b5200e15c42948509256e266a08fc36f082600a40dd81bd0f1206c40d0850b200e15c442188ad118216a42eb948927d21c9cb048037023e5fe21b7c2b308060e42159c029037606f43e78cae837b1e243ba96eb0c7a0acc0f992a30ee506ee01481bb0e4218f43c887c70f9207e41599609254600dc3b9968f0f621b7a0ddcdc50376351c6a88caf1a9e35146a58d4d0a1618bc1cc84ae83771b346e28029036210bc1b784831aba35641ce839f12be173c0dd81bd036e355c27b8fb71dce3b247538f13082a041c0b580e503aa422a241c02906de1b346e281b1034210bc3dc848308263b8444288050f0e359c6c185a52ec61d4cb8285cf1ae122162098d691b02169453f48058362104c77084131c661e1c1d087b70dde2de23c3c41303421ee4a2088e512221694a3c8d6a8b4b239c45a88df1182142c42185a90a5e078cb6d882110da4bc47db448386de27241c8c885112d0dbe65b8a35196100a61b787630722256c2d296eb0e425fcc48b848300521bbcb3590368b4b0e442d28caf0e1f25c438745a587221f3c40289d706de1db41c8895b100a1ed4372809b0dbe1c9c3e787690a12100c20985a51b0228bc2b885291166239446e8a7e8b4b16943e78b0f0f9e0e743c386a51a1d20161c887cf12be0e441b78509100a104c496976d1456401c6b38571266a5102496c805072235a4bb68a2a900b0dbc1c887cf0ec620123e7ccb7129232c21c8c36f0eda1da41c887210f9e5ebc350855900e11f3e3b687692c063fec2d980dd01b650dc3e7828b1f9120161d0922916ed169ea549422872b443caf14393ae065b9c7fd97ae87230dbc2848dc5072235446578d4f1a8a352c6a6862f07321d8c1d0922916dd0e463668dc506de0e4c1ca8d551ab2357c6ad895f12b60e421cac36f1b8a1b341c9876d0a1210bc2d387b51392104c77c895b100a1b7c6b48395125a1f147cd495b8ed2580c2d991cc8b4f0dbc6e286cd07261d8c284842f0b4d225e914895a8b4f1b346e283a1112e1edc377895b16f2104c2d38ef8912f0e746868d1328ee343a1c9c42f196e32c46598cbd1972104c3bf8a212e0a24b465a96030e4e443a1b7c39325960dbc44b8caf12e30e841ce839f16de34144b88bee912f0dbc44b8cb113af0e841ce839f16e2341c5f889718666097c1b481c107cd225e1c98897082625244b88d691b02142c5178571108622cc472949114fd25c61c98897082610bc4b890070b26266e6b184f71ee125c61c9878911ba0dbc1c988970f0f28ac4a4839d0a16104c3d987b50f0e401c199857107ce54e412391e727f91e1e687945f0c5e49d4bad834718ae1e1c58c4949882632cc65d8cb92882239c45a88430ae2401a44bc36f080632da2d2c01d0f125c2485f44038f6a0e841ce839f16ee34345fb825f27fa07142994393803a0dbc3d987b507261e4431e87212fe601c43b987c90dc23fec27181f926224ab418696bd286e3a1c145834107890e4e1b78dc50726351c6a88caf1a9e35146a58d4d0a1618bc1ccc77f073e2fbc2e78d490aea50bc966890b024624048308c6687271b346e2836f073232c46ac8d5b073a341c2018ffb1ab635742e78d5709ee3bec7e28393071e3d547d386dd07763f4c7ea86791e81100e6af8d55072318bc3bf8d5d0b9e355c27b8fcd1df616941c8894887331b346e2842f07323fec4eb84131df225c44cd850b082628f444b85a70805275e65b89c99af635f43668dc507420e7c5bb8bf70b9e35bc27b85751fa25c842ce43998d9a37142178399100a) (ReplayFast.packedGroup 6 0x3e1c2528f7085530eecb9c8d12805300a45a482a8a0af17dc3e54b498ba61de48af49d9933e037c68995dc933f1e4c301978480cf019c0e642a9855200a42e987790f6e415c5a48135028a050c288906513b21e4c4cf905d0c4a072ca36821d0422419c3e587c90c061ca406f50679a26180c39397d4a0cb050c2e987790f6e06fc94a83e69693174c3bc87b70a225b74b5b951920ba2766b3886d12b1515162e9925b0a7e151428b851508662d2402f8066933f267c4ec505dac125ba4839499f873e267a82bc0292097174c3bc9228a07b17d42fb83bd14a107f617a81fd201f080483e4fc1a2aa5e62154c0291f825374154945e96934aac2194901892a240249cc93916910aa61548fc10052174c0a28a1d04be5c84807836687230e4465e500faa6607cc2fd92a29feb4dec4c242a98552517a7f6c2ab23760a9a7eec2ab054e01648dd42a98052051483080291ea200a47e08fdd055205142e9854324e60d441a98ff51fd93fde06393029fdb05142e98d3304ca37fc6c08fed130a031c05a95be9feb00a47e08fdd2e420aa60a285d30ef23d442a187930f9a3fcc2b797cf2c3a4e1c34a86972bca017c03280592556073c15484e902021cb47dd4ff3ac16535a7eec02926163f72456c8ad19793fb60a28d8116f2412c4c290729fbb00a42e9814503e245d27ebc30927e93f4e5108cbc9f9b0334159c0d9056507c60f894de9f8326d40144285a3be0a126a6c33d1a9905362e7814c803b0074c0f4fbd803a4bd27ddc01d27f13ed600e90be9f630074c0d4669803a19a27aac01d2fdd3d4e00e90569ea30074c044f43803a5f927a0c01d214d3c4e00e93c09df70074bd94ef9803a5eda773c01d22493b8600e92e49db700749174115803a0452764c01d26e13afe00e8fdc9d4f0074aad4e4d803a419a720c01d2d3138e600e90a09c53007481e4717803a1c5a142c01d05090a0600e82809c3b0074ba24dff803a59ca526c01d1499360600e94f69acf007489d4d59803a5272631c01d18c5353e00e921c941f00745074d4d803a449a6a5c01d2d9d351e00e96b0865700741954d13803a3afa688c01d1e85343e00e95d896f30074b034b5d803a586a593c01d2c452c6600e95ea961f00748324b01803a574a538c01d260d29b600e95ca94a30074ad04331803a0cc2524c01d2aa5291600e9466948300749ac4a3d803a440251ac01d25cd289600e92ac92e70074975495f803a482a10fc01d043d256e00e918a91bf00748de48dd803a3fd2460c01d1fed037e00e80de8077007401d4805803a3f5a3c3c29f0e991cae2e6895a895f190ca95440388262baa0a6c01d2ae500a600e8403029a00a428c87930bf64c3c8ef8ecd2d9e08741984403805217240a6945f072b1dec934414d805217ec0a6802929121724b3886d123210ace00e80db26e105361ca82b3029a237a1c8c39d1a2505361598395005205341d0839f16f65f4c5fd414d85660e441ca8029029a100c2fd801d0b8e12bc9238793261e4de4b6780ab2c3e0e7c9f144afa6be12ba38cc247110912be1d0839f100a12bc3c08b3f2fa62eca257c6b10f3e28f44a4890b287649520a6c0290566171c2f5897f08064dd438c85eb0299100e01482b3072a2894be9945e85670e5401482b30b92257a159c01d095e10bc1c880290f0e0acc51d8d511b0e23dc6ba84f708063ecc92387930bf6562c8be8fb509d21834b6782231e21100e00e8a3b0b3a1e4c2fd958b0dfa5a146c1872b15365b3a159c787095e0e441ca80290806353c6b9942d0eaa37143c88a37056623043c08c70880723742b8917d2b1613a43c9857514520e842018dc291bb0e841cf85a716de2fbc3e7c77b0b9248a2159cd8707420e7c5158b7b05662fea3c3c0290bd64bfc25745a78d62169a257c39512e60e441ca8787073a34146898d29095e1d54685478780520e542e18a252456517a38cc01d0f225e1cb67439180520e542e48390882f17ac97f4395882e5f0c1ca448d8eae5d8a20bc395196232dc0148cbb082e32bc2e3848d178e18541d38b488c2b1bec8c8448d9962105c51e8cae882f1e2446e8417196a12342b89046891b104c92a88d311ea4ef4a989766882f170c2c98614872b00a424683950de6105c5e383a713922d221cac029196e12341ca8cbd196232bc38c85eb0b864db40a6d35f20da05321caccbd072a1f3c657439599620e543ca87870e3332d4af187550d4e32e438c958a8eab104cb8287530eaa4cd432647878e26102a1caccb10826311c3c0894d19721c649b68a41072a18041e28a2b060e1a8c3a7448d997a32dc01488ad0f0e28d42468a39188d12362e38cb113b21e0451e8bc7074e2d2437d87b701661234a248cb4891b00743af87630bd612349ba96ce947b1dec1914a358f0e32f44568cb1005232bc51a8a398bf64d7a51accbd196e292462385eb0f0228ac2b8908c945752a49f74787a8be326c0148a2b2fa61e1a515ccb1005232bc51583a52eb62d22517c57d0b4d28ae65b8413197a22b452485eb129a01c465c4a03aabe491a1c9d5e3197900a60148393140628ac3799205129128ae5a486f3240a24e2510c39f17f9280e01489c90725275e24096388b5b02cc9e381cd090216b24e4c6f30e260cdc3a6499b87462fda4b8c7752929256e2c991e492930e84bce43938052)))) (q (q (ReplayFast.packedGroup 6 0x14542d28d631aae2bbca22839517e916961d984c9074248645b9456781ae067c847842907ca14343c085a521fa0ea4aaf8cb520b224247ed93ff0992159a2d2ccb51962416448988d903f6086486c925d0acf175c2a28cb28a1b00a465f83a116fe489c108821d0e2e48621f2c429033e035c0148c75188e14341d483a1167e0f940fd82192bda416448988d90efa31b463490d924ba175c63585458b92145693585190a2a573a286c02918ea57b463693ff0bae176463585c924d61464ae7955f0a2910a60cf94b901ad0e4e4f68f50833f035c853819f08520e4c286839d143a517c6948d0b20d2175c2ec8d090b9249ac28c95cf2e421452286c50d01ad0e4e06b802913ea10a42868393196a4ffc2eb85d91966172428c926b2b9e145450e972128bd14562ce960b0ada159c22492668a1b517c2e78394885300a465f839d1a290e6e05985d50395067e62b839d188d035e06b819f197a0e841cf8b7d17fa05142994377866639449fe419f833e24e482580d685631514059906a83434abc1ac419f81ae174c1588781028a0ddc286819f074206842b8983b248615148358247080e02cc96c8b7a834305140d0853316f506861d9834b13da05141ad86b126ae41dc48e890b12121c142eb88e110d63f6c21485150a2642544c296dd03420fd4203839b0ca2538411782b51602214c01e94848a2b14cc5b94429828a132496b853316e9067e06b82b106ee14340a28781197622b428a857126ae10a44858cb311c2144cb6e8407033d14560a285d33076490c123908a885327b40a293571216244c47088d90a224b5cb6e8cb5080e1764a70861306a60d4434c84291b0114364f681450ba635ec65b83a116ee1454203923d25ae15c46b78fd920d2242c2eb85d911323594633850d13090dde06b89ed028a174c1588781005232fc6bf8d8907422dfc28a84072e024b62158c0d7188e0e841cf85d3167e2ecc0a295551396174c0a28515080e00a463a8c6f0b4a4d5c48588e1033f5c0432840d781ae3f4c06b802928be24e40cf839f17fe2fc45fb8bfb17661df4aae83b306ee28acbe2907705622fbc5fc86fd2ffa2fca1bbc57122ea4f8a158c50b0efa28ac48e92cd17de176409180b32c862fd20cfc0d71272517c0148cb71962311c5e38cbf115a1e141a49027121624240cf8cb3056215c41bb95e2856328ac92a8caf080e02cc9a3419f9186142c3ed966f0c92101c2099363158232ba06bc0d7033e0ac465e43778bce4232158c3a10f9e2df20cfc19f0d4622b438783a1037a55fc5bb419f81ae00a40cf839d07420ac42b888670e8e0ddc1d99175248e5c84c118b708e8f15c469487471285219e2b88d15207e56f2158c3a10b92219c9ab890b10d6248c6388a1f18d235745b8834b07665f1483b891d0562356a638c77d14560e842e48c678ef648e419186ef16dd248e9ab890b10d617245168d7b18de2ddc1a583b32f8a41dc48e8d7905631bf42eb970d2fd24abc1588863073602bc0a0943e90cf00a46bf8d891ac22dfc2d397d31aa5067e0148cb71962067c2b8857d2bc62b1c3a3c21b0bce18a20cfcc470f0232fc9ab8a2b1216495c65740d798e2035c6e288ad214244941d9819f10ce357c6b5850b07422df464d85330e8e2482433c3b306960e843c286a30f463f7c48486fd1fb6219489d83750d6209d45bd980524e9067e2b8903f248e086409c8d331e8a067a1bbc571207e31ea06bcc710052035c6c58d5f1afa31cc65e8d6b0f0a0ecc1d0834b0a162df464d89211246238445788c318ce219c1bb814b237a4574ab286511e9a14ba64dc4c9224e35d2633cd5f0a1635f445788c324aa4c6420388f71583048c2d640d798e200a464d890b12123f6c89d8d550752319c56080d70afa58146b040d78752462c1d995e301ae2b1a560cc6918f615f406b8ac098cf230c633915507660e841c78d611ada2dfc90792552952120420393c71aa535560148c9b121221946388d5522ee1e048be834b06ee052c8de85d71e7e35842be918aa37b15c484692472d1a49ca8c5c57115ee56f409c81c8a2fb15c4af19175197d45de2b88c7518f645d6c158f3e9aab31c40148c9b12123f6c89d890b18ce35548aa45ad8baa16b26aac3a122ea35545b992550666097cbac9562a2eb45d46b08b7109920ccc8638d56a2eb22bca549319024614cc44b8b6ea2ab32c4a548897195d319e46188af18d2311c6358c6724aa0e8428593190baa101c59f81230b5944ee0148d7f196e31bc6b283b3074213245bb8d6f224f1bbc2e7923898e31c3c63851258b4a31ba850c0291afe45dc6c44c71a14231c20e4c5cf043607240d88198a1432874b90894299371e84813878118e9250e4a18c9b0afa0e4264dd0a115b531c650e89430a66048c1c887a5121622bc98c975698cf31a463885a718cd1c8e391872501bd1c3e456870f121927d64fa8c9b18ad440602193ce993727d4bba8c9a93eb5fdc1d589f518e925268f4891e844b1c4c37482252ec924e64a48938a17f0e845be50a7af8e2872850c39d158d090e2e98394844b090c1124a9b95363ed2845c40725b1145e2888ea68a2b150cc1985170a2a09ac12c803aa10b0ca419a80dea0db180c06f506b8ba6496c29f851700cd419e2d18e8c894b1294832d0650946128474c50659ede129c74e44a59d3e) (q (ReplayFast.packedGroup 6 0x3942950c0291ac14a4e1d194e2a5130c1414744c981e6132254acaa7074e2a52138c26704e1394617282eb1faa39428dfc585237d4a1e92b92c090df1dc44374c6f8c6a31ba3aac5750ea94a0607a9818a43b1ad4a1e4edb80623b6a17ec4d105f946de07991b6a3f703cc90e4a7181d647ea138ca7113da09c2937c307302d495e3c992c4907f0bc441f4dc79b8e1b82720c79b1c812a0e2668a82a49b01a49504a77806e29da922c4e92c9129f60858a7c91730bd445c51bf8ae246fa77dc5191df548be22d9772a4570c5cbbf4edb80463b6a407c17b101d42c6078932c8bcb076485842fd83b21792008c2fd002112160ef848484fb11cc13e51b7899e46da90ec1d92dc51d1637787449b87370cae84b19963241da318c3a71679102620486310c99486e7bb8f83089e3e326e1d5d51b8615fc5c84c9f874a0e745494ba5993e0e945d2520b89f233ca0cfc79d26a6067a538c9ed14e1346e1ce8d1a815b1bec05693e69d4f1e5c3b78ea7160110de0318436a3c310442078af8a39b0ebc7b54b0b8af216145854ff58822103c6604c9b9fea2d7a4c1c9832b6e0ebc1ce8c4a95371e7464d46038c062a6a753c4490d4127364e685191d4d47261a7879905160e243bd81632a9e29228dec26500c60da28c5c13714920da2437c351026e21bc580517d982e0e7c66b517787420e9c5ea5175a512180c689515da252455659583a1179544a61d3982498cf319ca5b94ac8b5b101c2d64f51a63249748948a089753031c5d44a9b8f262a6a530c09f096109c60a28a612dba09c47a8513b8bce429a893c2dd2525321e643857518fd44965dc8575176d444e1999338a1fb07dc86cc1f50f9542fe302916e994f51545f34c61873e0e8c6534c57815e510a628c3a318290cc66288c60850b477c14280c7043a0cc25b3cc5716cd33f65d385fb22e51a9e67e86a694cf0abc1568a6706220f82859c3a119453abe75792869b07360c1d0839f164141ae83b826504aa41aa853cba70a324abca6050a1806e146cac1508b8ee20d4cac1507786c60da40a08b00805b00b41b3506b805a2c041b24b6d995a58345b6505f96a621aa714c0c9018e032c10e83cf1c51311662283a5073a2cea622cc4507422cf282bcd2b178a51fc592470d81ea1c3264fcc9f16c13cf626f8f3c993f0e8464f4ff5874232727efcc9504be0cdcb3b4d558ba64cca5e9cd5517a53f4e2eb8ff49ea309744024f4d81f60f3c86b4f1984ce34ca741d075084a0d4409b4c53977e0e7c62945178ef2145a73dd0b325023a0c73d4f01abbe39ac2308f7c9d570e9c5a24ca999520e741d28b5699532da41d08ca89b4f147446e4d8b908630826c1cbaf074e2cea6c0c40d1b2d35fe1998dd290cf417c1d288669afb523c1cb8d7b8f3a1ad406b4d798f3a067a5a9c39f074e2d4a6b5c0cb06893596b2f91430e4e1272638c0ad098d2c1e02e8061039d2c1658286ab160d0e5e65c83968e3f147463843c187821c7c4184d638be2189a563c39f158d2e561d38b94972f0e9c5cb4d5f8666431a5e9cb3307422f4a6aac3a71aa70e7c5aa4d099a12351659a83a117a92c1eb8c8da70b062c1a684c3a72d6532e63cd87770c321a8c31b86eb23d6472c63a96f9296a32dc6ff83f7120532de134825700751d6e3d1890b115e21843ad835e993715fc9264c758eee18dcae14c7383f2181a638c79b1d5531be31c8f1898d7499c2614c698f2a0f0c82b492197f20e7c65c47e592421f92633c3a329592d9e5b383a1194d219e1d08ca48d4f2c342ba8b02872f1a9c1cb83a3073a2f44bad83a516a50e5e1cb8ca5073e2f94bad886698af0e741d28b54915b0e8c61e46a7915a1ad4353839712ed311e01080b497ef0c4cab74397872e1a8c19f9140976714442b74ba9842217240d5934a974f1464bd84b7d84220f8a5bdc0c70196181a2a1c0550a852dde1e080de828f0e945a84137828e04da52fced702e239aa2e5c5cb14bd14fe889853e96cb1df42ec902e915b22b41cb4b3f8b96163452fc43324dd1d463d88750915b1a8c3e7c28b0f32297a1cbc79d1b8a1e6c1cb86b50f3a1864351828b2d221f3c456839f2ab92cc69af84eb25612b06275830901bd272e4e583a3073a2f52501c39f19d5272e654839f17d126165fb839f196d250e3ce8dc4826f04dc01d4923873e33da3e0c3a3186117a62f492fe872f0e5c3e08cf32eb60e845d447c1872e1f046194397872e1aac30c90612eb647744ad8923174e0e8478049238d460a2cb4843978d6e1e741cb88ac92430e8c1ce8bd0923b04d400e486b97a20e8459847e58fca3292433c3a116c91f961cf8be48f9f0d3c83087cf021e0e223e7ca4923b91f061cf8cf28e8f5d6497494a712511c3e28d8ea6844f089c9e2439987323512324c6fd2c2113260b5938a81af035c0cf8d7d18e632f40148d8b0c9235d451084c90486357a264c34b076613246b585c92bfa42fa264c7850992176428589210f82230c317941b13ae360a324c0d729720e460cf83908acf1c4492245158de61d42286c58d24dd067e06b83e5033d10a62e9921087cb174c3bc9268833f10a406b819f1406035c0cf908f08520f9428685672abe0ecc7ef86fd06961f940a590690bae167428a87b50b921754808856d0b4b3fec36f451587663f7c37e90690bae41644848fdb0f02) (ReplayFast.packedGroup 6 0x4fb20dec027069e1dec83586432a4d009e01392351f9a009c8639235060e04de98e822701be17bc97f4027804e06f409b827104da493c37c8a190cea25e44608d3306d20d8c83b834107e61dac97386bb232207048c541bdabfa0cec47596c12656070c9948211061a0a141e741379496009cb90802720d6097c93a8333037a00e401b851b2b8a1dac3924027804e04dc121828501a621be3629104848704dca8a8027026e2c6401c88c104e2090c10c825d10de099c7cf486f826e09c401382190b3a08449db821d065a41d406f876b2d1a139c845424387ce04dc9208027026e2c6401c96130c72009401b824284bb00dc3cb92ea84871bac9ff965f2c2a0d8412e8b992e8504de09b87411a1e04dc1f38219004e035c43783650ee21dac1a98243248e167497393c51ee521be1f38219028a0704923859d306a50ba09bc13706ca05040a2927310de44142ce80d708d339d4234486f826e0d940a0813306c6009c3bd870f0f1a256c28d86430ee51c3e3bd86cd0e1e41aa09bcd0f1ba60d4c3b58771004e04dc437910525ce035c9e28da690df04dc1a883530ede1dac3b88d0f004e1dec83580250e4a0d8443783e707c2084410e93b72d7a4fe41f0876f15fe1dbc3b587711f6a539492b840495ff432c24883fb28811246012876f0ed61dc4b15856f1516181c2e484912a0921be97384490d991c96a1682a525ce1a3c366413786a20d4c3b7876b1a1e009c2e98145304204dc43793c52a32582c5d981f320e659c439282ad06162bfc18986e68e4b009cc1093c520a257143b7876b1d0e1b343928afe9a1f0cfc013946b1a1e39fc1b28141026649cc3bd906b053e1c3c8829247258139fe013946b1a1e39fa6d6ceb71da1355ea628d569b0336046d64da39b4610346c94e7f86c20d4c3b5906b065a0cf414f82650f5239fc10c819702ba4e5406f912726f21754afb4d0f8ba60514c108365237a21bc21983f5065a0cf41a991271a1e019aa35c33f28d551de2078411170151ae1b1876b004e5714699907706d204cc73f83512c261dbc965832d067a51ac22383fb1f6a1cbc3734d8d881e10446c6546b86c61dac01395c51a6641dc1b481331cfe0cf419692cb06a2584c3b787712316084484880df0ade138c27586e6a3170f8c8b5856f234207e48ba918a9cff1dac3b880d7248e167497393c508921b3473f5467a1221a1aa2ac58d0b9714341f985caa317462c1f3425d8ef60972946c6cd1bb919062248640a3174a341f145658aca15ba320c64113c20d4c1a8918aa7cf10bc9f34565830e1592a26c7971d7e1a829e2d1bd2bc94ede84894d902cd39d69db84349b4f60842ce84688d0b1a147844b998ef651b4a958da68c3b18748cb8469973239fc23a846908de39f2588ce75162211542338f9c9ceb3e6473a845b1f2d484631e88ee84bb097431a88ef91de1c3c01d4e8ba4ce4e1c91b4e81a7025e925ccce7f173211ac2318e8a97333a042388fb6954356245cc857b154144b629e87b50ccd3ee68968fb8a1574f140454fcd83f23f32437c9ed028a21ba7e8ce77242210ba747c6f7240939fe73f8fd108ca119c7474fd19d1211b47e84e799b0e354427b8d749cef174c2ea842e95e72bcc57584f715dd2c4673b844f1cf12bfe85583e0826f46f404e83f5026d2bee57f8b1109ea2beaa25c4050da21a829fad3f51cb551260b68ed4a8870d340144137960204da57fc4f309f22bfaa20d0370dce29341f3543f9e6a05d4767543d8dde4ff2a1dd4bd220e038c74f542f885e3dca7c2d42f0cde19c47c2542f9e5e19b479d542da5963e7a9ffca9716f2450a9fcc42f16f2473a9facf2f08b63cca9f6d7430dc10c3e18782bea7d71b84371809d0c494f9e38e80d69f7340841b44e7f9f723ecc2398e7ea7cb018c21a53d3885e0d3284bc0e5212d0b2e78a8e9305963c9a9e0c2a11f214ede1f9861c9cf703ac105471d9cf61c727cfd71107c13c069db8f0108e611947324f019ce2119c7bb4ddd9e024f4a1a6c34d27823e7c735486f884221ba41fc22d107e37729e9ce711f1a116c7c153cf8ede1012320c76f0c7e190409bc13706c94f0e2798d9ca7834f0c2278e64a197037486553b79f1a39ac2368f70a7635084aab9232a75f14c4a20539d8d4a18bcc034a9ba85a2a6c6ae538b9a9e4d9e5369366919f233c3d0537b8f2a102a691c02917fd313668c84131a450c461888c4b86261f223abcc4b189a313c3aa8c488b872edc5dc8755176901de2e1807680eb14643c980748a5f2384457864d0eae14ba9bac5750c351236246966ea13313dcbb38967277a1cfcb4a82f503b242629b9c57914554dc628593e30b5b4c6442181230b594db604d809705d133f62ea925096c71e4c67e49698dea026c04b896905cd09de2078276828f2d8c1ce8146a6d70b4c41b5369a89a2f829acc6f9266b1ddc930532d9a9e5d423f8c0c3019e0d12193c7f110be0c9a859ccb71d892d8e8598b6290df21bc1b2530f874a0e8c5485307955a15d455852f5a9d62ac2978c5851af14bae22492e78b3a560a972c143026a353a949c92916f24ba25d8cc1114563012318d2930c622ec296cc3eb245d4b3617a900ea58f13e45c252c58ed6422a64dcc9b073a0e945a552c18b3a25ea95bc59d1c4141b627c8d928c0b181483652ad873e3272955c3370dea))) (q (ReplayFast.packedGroup 6 0x35a46b990551ab90cc662f898313ea0cc4208853118ed1b4e1508d330376031c5bd94c08923040c982877b0c86040c3d3937d010a0ff424d8401004a009c3698361052a12443da95051fe63d3a369c03700723afc51b94c087fb1b0ca0e410387ea1874200808502060ff2248c49707ea190c0128037007202149f58a1b2c260364152816706c212421fed821004e1b349f3839112de16740c992732e421dac7b0410387ea190c5359821004e1af41c887971d0e1a84699829b0b3a3a12042c027010a25e41fe85d5035241ac1f9810287fb02144bc802707fa41ac0d4809b019e13a43da91b92c72113233dcc9f128106a64ff81a887fb02144bc803907fe0ff4b1c8b1f0c7f097cb9092aa87fb021401c92b907fa0ffc012897909d2009c3bd92cb0db61cbc7fe97a501b21ed437793050f1a02d40dd822923d219ec15243fd810a0fcc1fe861d84ce2a5a1fec61d02720094b90877b010a25e41ff83fd004e0f1c939876b12061ed43698a3307e6608427483910892371436d863f1ffa02d40e7819512f6370c7a28ea48c3b28cc04280392572009430e825f1fd91876519808507e6608401c92b907fa0094013877b072216749238fed0c3a4c6c9918fb912f61b541b086949467021434486cc92f302741fd906a82071bb42ea8103278e256e83586758c8610a6bb5895a810b225c33a80850852416c3b5876724ea0d8c12a8b1e875733bc69a83ab191510a60429105010a54542148895a0a210ba214c0850d8619d421446db8192032c39744298ef610a41b1836504aa099409986cf263e366483546cf8c4a1b6c36780cf12f110a63b8876f14650e4e0138fd11b5d02160428d331e3249cc33a84290ede1dc42028393112928ce2028895a63e41aa214d049085d0e4e0139821192902160428393258a49d2042c08508511b4618483448cf70d840e74429804e0e4c2149247112a25bc244842e810b009c1c984290cea1dec92388950cf60a840dd836906c6030c064808502661dc43b5876f06a241ac15f8ed927f2101233dc77b1d0a10bc81591bd0ca610c4a8183f704ce0d8c3b58ed88727009c33a867b20d60e4c12f95c50b3919ee04d801f005e030c06680cf01a226440d487b50b9246e4869867b1d6d0e4e1c98025006e00e42ce982107f22bfa28bcdb302ce3fdc9ca43938a2e0e4a31fcfd70e5e35ac5614393804e167413881450ba60e4c36683651fe61dac2b784eb25161cbc0648bf68a2f18fc0138025006e00cc33a86fd0b3a1e5c1388145304257142e983930a2e0e4420395191fe615bc2eb84eb03e628cc2cf86d118f347cc1498ddc8da3091c3358571078e0a8414a86d11b5a2becad58fa28da3317c62a8fe71e8e1d4c64b87812d0e31e233ac67524e61dac36890470da2165c33a46d18cea34cc78c809d20d60fd40138daf0ae2009c33a8d33048e49cc3b581392e423c6404e906b07ea608420084e5078e0e4471886d11da22c447b0d31b032a06340e38f4f951615ba768cc5f18aa260c20894ed1fcd1b4636086d09c63325439786cd01b24f9c0c68490992b0e443688af585420d32368ced127cd19d636886dd192a097c27286751ffa1bbc7284675a5961b4404e906b07ea19d412f9821004e16745d98e8507210ba617481c524711b463bd86d9013a41ac368836304ce0fd4c10802715ea16746d7c3911d0a0a844b74af587ea3662368c76b0da2422a44ac3c711291b46368876b013a41ac1fa9821080200dc27292e717324b2c39780d90936434a368c76b013a41ac1fa9821080200dc01c86d90ade059c06c86d125ce2e649658a1a94ab2bd471890ea92df25bc7d58daf1f6e115c7d7496f94aa25bc7d984591f5936be23184511f8936663c6956a9b2336446cc8dae9e8b31542bc89829cf30abc94482aa861f1bb48e7830f0dbd366620684111b31364620784111b2136566ca8e789db32a5c3758b7912051e1e3c387489da30a4c8f94a379d7e181c5bd80dd146d3afe06c80c7146d3a967a78f61058e3a9275bc9dd0e2e4faa73fc44f1f3539d622c84531f3136de38e84051d7e1b326d9c1e9276d31de317864d2ffe10447fa8c770756345a6d3c4551e09343e753829b0d353266064828e976706ec83c80ff2bdd2e663a0859c967b1e34bcc4a3b96025dac50f489593ea3da236ad2470b3a1b5459e889514752cf61b2876b0ee21dec75681bb053a0a4c06495bb1db25b24b108b3c963f1ba494186de95ff2de49418c9894970364063834494770e442ce924715f63e9251bc3452e3528ce0b38607176528b63c987272a89287e3b7895b1601286e15f93ec94334c7c33449798c864fac80c872e92b7124c8e747258afa2c5235dc6430dcd11a66db8b1e872b12648fc426d882636ca121ce711e1a05c476e41bba2f2022c02a8368804f009c12191dd03764182121c027048608647a28d328487292c8358025004e3ee485541bd9f1a118c7bb41bb853a06ea013c027037a04de91a83b7077204da0dec02720c206f491381c1072906f6013967d004e4184091879b26163fac1a7976123ba1dec8d681bd0066025c04e80d10986090c92f93a9259615c4136834d146e286c5198a2d273a287a121c097013a1e6c8d680d1098600cc923859d04863a14234826d8f360a548c08388848728ec51b8a1b145a169c50f42278dda) (q (ReplayFast.packedGroup 6 0xd9c0dd449b8c023b321b3c3670935125e24b87270dbd126e3ce86cc86cf3c640d4975b0c3a097c24d836306a61dac3b886ef13323a0c31b868b0f3a1dec1b3449b8a6606a21b3d59125cd0a4657d8af2835306a4b3e81a91d1e0a42164c0432dd90a460d482670c3a007c138950320560b240a082908593187413382712a061bac31b971506ce1dac16486e1206e1f22164c77b06ce1dac3b8890307ea1b7439392610591124631b86eb2e2a1dec58c836307ea0fdc3b5890285234ffc5bc82bf0e5248da0d4c1a905221b0437495490f9e007a148c49b0c7e1244148868784ca09541a780270ef61e6c50c8389070a190c0b1973314910a4624d8295052245040d4467b85220a543a544298c4a10a401d463f83521ba4389878709374774248c1a9003e0ec68e386e90e26477c85f8ee70e9909d6b47849d0f9a036c72241a983524c2c0d4834f004e1dec13a87990516525c1c2863d0ee6046caa7855d0d421c84b9983b084eb12440d4834f004e1dec33d863f0f36126c123825504ca2864321906b2e6625644aa838504ea32a45058b6c8cf712440d4834f004e1dec31f84af20d62e942be867a8c7f3fac0d4449ba3ba06a2248c1a9069e009c3bd836309221e6414583850c7a4a6c8e4954f26ca0344beb9732892306a41a78363048e0e5c013942311c232a443393df16cd072627597a48353007c0d480270ef6173c3db81c90d0e0514c1089ed06ca5adc31f41c98b9e17ac4bf92af20d600e401288628353009c24881c9004e17540d4895a80eb17ec3c9807521b245ca248c49b0ba60514ae2982113da0d948de84908937263400f906b093659c2387c5d30f2617ec9ae42258e261e4cbec82248dab1e045154225844a1f1a343cca910ce2e9434385cf1936169c2b88eec839307240a38867174a1d5464d45dbad2a176c3e143ab8756284462e46d38baa1254a3a8efa8d9f146488d46bb90862e0a34dc7a3160a1e82164c3530c7e1274164468ba4ce460c36f46878b9a457a31fc48900be019a153c2a716d5100e576840315e114c632285308bcf179c1d983af1939179e62483ad18b114c631286cf01364faa200c4472f4902167d885ba803f02142e7877b24d2007a1c8d5050802019a197ce551b4e3c0a00fc08526760cbc1b2813306c6099412a801f010a173c1c8906b2032026404b931f03961db43b3844d28cd0e46197836304ca0d940998033004e05141338247078e007c3878dc507223dac7a28ed0865f007c3b7931f20d600943b58771010a173c19784911a66021499d801f0ede4c7c835802506a2173c3bd81bb149e1b32248c36104be12261a9806714765414200c0b5018e41ca0ddce791fda32640dd42a787420e9465541c999521ac4433401f810a4b5c99d85cf004e1dec00f927506c649cc1b2907504aa099409989cd03920a9c8359629012e030c06781cb068a1004244956e88031e5ca33876d0d3e4cc414993e6854f00cc90841c9803e0d8c132825520ea021496b8027039200cc21a82a70d124e12153d33b15ea0e420e4c77b2421007e3cb80850ee20cbc0e480850f2e10041a88027054e41ac00f80c30376262c244d2b927090a9e0428401092212241534491804a00cc51d849325d10a9e224869b25ae173c3bd842f13de0a9a197c5cf065e47c42f3906b07f650c48534401880212449c2906a8923100401380850d7a4b5c01980250892343c53d933b27a60e42200c6bd0ee21e5c04280270d121a2c00f84012276179ca1844018802072609c859503911006012803326760e441a987710f2e4b5c2e7877b08021244343856f0be64814839931720f212fc25d8db689230d4c3b8877b2c1636cc0b381cb01b202ccb648a1e803f0d443b885cf20d6007c04b89910d0e2c9a200c42f0ede1dc43cb85cf28961eda1fecd8f1b010cc606e94608207146ca514085804e040c835809b003e00bc04281a90f6a4faa081c3fd02060214374864306621b7c93a8fdf07f64c421fec103010a0e64198c025006e00e4374833127d50e66360863e8663584c3a64103810a29ec1cc810307fe0fcc1989529304225e40128039010a009c1e386df0d761ed437782bf2c263f5406482ad2ade02d409c9305039e37140ca897b18f634a48e695bc873311240814331810a040c4bc8449004e0cc21c9cff5074251da198c3ff004a00dc0198039246e1b7c35d86cd0f6a1bbc15f80c901b2497c05a83310a9a218a153c771279d040e0128037007202140138643020648dc36f86bb0f6a1bbc15f80c901b202d4198851f080a225401280850c86040c36f86ef0d760c2c01c82bf0f6a032405a9613246e0a9a198d07300ce58640e542a7804a0cc436682a7055a55bc1c9900b0272073a198c025006e00cca2641038662040c1cc85710f5d0e6619880850c86040c1fe83f53042126c24083990802097cb908bb28803187401383c7080228742488e751f2e11947ce44919f4239fc7d3440198be260c5a389f508220e841d28cad028e547c65043998072009c38e84911cf10cc608183f508020cc41cc82a12d010e660138e850732124612f8a1c87330da46998b3c8663040c35180850c860ff41fa861d3042126c2008481004e00dc1e385710f4e1b4c248853302460cc4588853107322584486939d12ed0e666ad839925421bfc7d445319b12) (ReplayFast.packedGroup 6 0x25640564a33aa0640ac3e78a1b01ba5854bd282a5010e2de250fc39d17b928769a7953514231bf4b2a49cdae2a2a5c63a89cc933316444cc424585060912505c2ab060a40124ffd1a10b661b7a4f7c0dd20e127b63b692e52db927562bf85851629273621684252715266628892312c9e057caff8c6f084a44b2033c5d30042050c0334991ac122636623945c931708842e7934a92f3057c0cb496f8d7a5b424b0c8ef00761dc4224856e912f14442c8879b02be54da31fc2750c6e18fc54b84252e2a10b49b3463f928218dc54b86eb04ea1e74762868b0c7e15c4923815f29aa57ec28c83870b66468c91b463f8dd658d431b82752e2a0dbc7628a9712b63a0406d89410f3a1a2c31f943d015e22569328431246e0fdc86996168c7f2a5c13a971506de58d44ad8941080e007c1b3863f0f492226108967e8e53412497a427584ea0bde37591ec84eb1ca400f83670f3a1bac54b8637080e25044ad88951b8e0ae413a82f718f61e9420d839f11110bde63f8c8705ee321244ac72910cf007c6c14729815a1be48f68a97080e02b431b86f912821e0400f83670f3a22546e382b904ea1e8448588af0e520e7caf186679112219a13aca970cce09d40694895a6b202b2394d3e3083502b605686bb803e415a056c6eb0eee1aec93091ed01591aee3ce8667152e18dc375895b1d8a22548f695028c7f242c457841b0c7e0e9c35d87288c7f0e9c44b441b921622bcb13863f08361c924adc6eb2669256637c963a92ab0e845e6494b8a262ea4b6e9643260603247a649418eee1bacac848ed89f22d9244bcba317162e84a688b651759222648588af1112106c66188431981222666e884319a1219e670884319ad0e565d383410b920e5477d832b05cb0ae417247c3873e2d3a35dc41b0d762e02394cb9d17211c966c58c168e3b2ca41d08bc88e1f30446028bf5081a589a333c6eb23da199a343d74b165d106e48887e11216226420d46678dd61ddc06992610e264864056463f9802210c601463b85ea03c40ec907c8c731c4cb2f461d97fe13d46074533981e2ed45e497c51811145e02c8430894b50948e2449785e60f5cbf142758e2609d41fa923684eb1c4c13a9236815b1bac54b86372a0640ac1b18729015a0afc9ff441b91da5d9c240841a892315d439244898d123fec91b441b8dfa48da016c76f0c7218ec01643c3961635842be8af6873315e442143698afa28aa1b3c6a323d50d960f193b486c7597c91b82bf01ba4e021a9d71511ba2a5a1a8d71504c90ba61e18b76854f499c9c386e284e3013c20d4267aee25412132c7290e4e037a12fc8d311ea60f202ec05d224d09762c18e5684ab252c84c8af8844b1ba498441bb8afa2b3a09ecceb199233cc3aa8cd682671a8c8e540d581aa259a03ad52f25c1007e09992cb0266007c1a7877b004e553c03a973120d5007e112813300ea009c09e92750ee206ec00f973104ba41aa00fc027003e475c12a91188377051403a81ba84ab3f348eb422580ea009cb9082a6837714cc24441a98e425c34038952d057218fa099c8970265053e28c946c828310ac3334139a51a00a2099c075004e1dec09c801f069e41848ee879b0d0e05040998255052a286431287a92e6104e63bd8139029e089209cc7930732009c09c975b04be49d429997210dde57143b8876f0282266483584970352545472490070f861a8c21780291ca215c491c82e905ae0ca419a90850382181485f856f0dfa1b7421d81bb04ca0e742528d191a3e508468b42659fea0994444847b08ee456457d426591c24d4c53f8cd48377129468d8cc6835357141cc81bb06a61dc430e93c525cd04e63bd827104ce09940a08133027a3924217802902720d3c8ee84af04aa0a840d4413984ce04f40148271085e3924132813302821dec09c825506c20a8425781a9a7120d3209cc13d04ca04cc0138b6320ba04e4803826700520e640a082710f261dec1b187710ede0d44320836506ce1ed448181a927d61bf46548867174a50840a343678f6e25040e54365afe208a4080900b0549099613387930ef60d941b487710ede0d441a9826509220d9c3da8903027a5ea4516849d27020fec1509442892317244ea85fb10c5099e13384910c3909c69858145304209c42e997530e3a0d9c28b870e873301d4013933b0732007cbad82a687334cec03a8027221e17c451687292e623b220a7d75b0732053a4a0d31b252a0a921b3c36506d209941b3490d89ea41b247bcd9111ed225650d80dd1d011f3e141828714351f0e8b5979284db09b46ce479189ca1f1a3c3c6e50dbe1ca497041bb869e0d4436681ba8e3b1444bee414f866e053a320c28f2d52312a31fc5f70789122601382a686cf536c244413d804e04f20d4d6bd0dba1f2209ec075054d02b601280230e521c9c15f849d0dc901d60d4975b04be007c377899906ce1c84b8697f3057201d4056848f01be1c8485f407583525d6c377801f06ce5fcc03a89792e0501d60d4853304be0d8c013975b0dde007c1b397f30c7a1c844cc879d0c7e0a64a1b8ffb0c82443c03a813d1d4d18fe0d4825f2eb61bbc1b38ec51332007c3ce80d706c614cc39097f30c7a1e44175920d00b62c041fd86a105360d32300c03b022a043c2b4436783525d6c12f8d33255606a4bad825f06c614cc0a08d3306a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa14006839305820f44593819f03430e7c666419f8f4a244c46c89110fc222546da8a5714b236ac64193bd12ce42e4bb390990692137cc1b8b44801b191c1b4819f001904a681389091fb61df45c394330dfe543ca1481e525a213fc1da907c801b0e4c09483d10582409c485889912221f8448988d906d212ac4848fdb0efa2e1c006886511c2191c6bc840916c613e439d883703420d241cf837913b6202a0d0c39f189104a61e883930582409c485889912221f8448988d906d212ac4848fdb0efa2e1c0068129111623845da8bc90a664c84834863d0dfa175c2f989e12fd20682006d3bd12ce42e490b97670bb2177407882f5063e41f442c8001001a224483f848b242512ae13a84ab18160e7c66444aba04e242c1b4891311b22444445889911c2191c59e436982520e4c14283690766191c2b88d790562161409d96fc876716fc0b4872886d30a141b48aa304ea0a141c983691406409c48887e112162264470877d07a2191c3778d79081e4d6c27a934f1fce18b441b86fd0e0a439c25586de872b4654b578e1c86d30a1413a8393180a1bbc6158bb9204e242c44c8647179e0eccb4586fd185247fc24098151af1067e2bf8d788253067c1c9833304ea0a144e38dd30251095648988d912221f844858899242e4262094c12906d2160c2ba839f159504a61e882c106d2409c48988d91212219448887e11216230c45788990efa191c2ed839f027a1d5c1a4837904aa330456489db0252049c6619363048e0e5212ac5a72172485cbb393bd12ce192412a436994d62a8a0cfc393058209d414283d1033e35fc1c9419f8efa0da40cf8583260d067e51b877d06d2409c48586470daa067c60046d5a04e24247ed877d170e244c46c89110fc2242c44c85a7217224d490b83b3277a259c4d1864985ea177480745f38bb2191c59e8c0287273abc14283928b7f191c9788ab08727191c6bc902712262364488888b12162264470871f12b20e4c1e0c3a72d250e4e813891311b22444445890b113223841c983a116510da61b48c04850b0a14159c58d207d0a16142833321ae444c3238d7907524bfc2eb8f3f07862c543d2890b26a60e7c66d4285850a0cf4196931d1df60f042f982b28783262c4c69072850b4c7499c90d707524bfc2eb81f91e7e0f3c14280c9061a0c544c583c10b6e252c2df81ad0dce050c322803a850b1b5458a427584ea423c142427587ca09d21c9cbcf12b22f2213ad4b92abe1e742ce92470c8e10bc13a8c5712d235e4714808b1ee509d63238d792abe1e7419f856729da2c04324859d248e191c3748e2124c20e4c13a4649a1ae19245c74b018c8e2c041e193ee971f1ba43a64b838dda09948864a09979e15d45e549158bae545a3edc6b50c67191c6bc43238df6171c24a83230ec61d842dc920914a607cc638871682531df42ba850b14125fd4a0d8f5110861f6c084812907da20b431987d690171c142bf84f9204e24247ed877d170e244c46c8911111621a430d85dd0f7603c4447880b122a20d444390cd2ef211f25c0c6fd291928467728a1120752dee2898b7794a628c437e93fa96db10441cc4b6b8d8246ca418cc690f2a09943e388310bea2dda5b3c63d18c52d8e81389110fc223a4317894d2992113c33e4b4585ea420a59ec9591af1159e37486c10acd2c9e6178c1b0eaa303a584d6250b060da2581cb092b192bc657e8b03081a2bc2201d1e108052c5655d8c1b145e303a36ac3a70da92c4619e832d2e76037a38fd4810d0d040e3ba8102806f00dc38f4031804600c2582c6eb16092c2e1808f3c950703cc7ff486387da2a0a039c2f710c500c60188072960b0374bf34b0191c22c141d38b00960b303c61e97ff1a452c065d58b7f2ffe2e3a111c22307bd2bfe2e486ef06821edc986875f1df12bee3b4959c95f3360cbd68d0895eb1d545a64a37946e302a579cb2f16521d545954aa3873e3312535d02712161234527c39f19a11236470848c94931e0464149ff8ef227fa1d9d02712221f84bb383c9179e0ecc5dc4a3ba90e3b921b4cc1106d22ac251bcc2b0eaa305a1cac6ef072928ce2eb854493ff1bbc9384935926a24cc55b909915612566bff895893231bfc9a749598afe52ec279840f0bb212a497e8476912b1d54515878119151236209848c8dab2a8c5a28b8f173615f436a4745ada610fa389c57f2975199e17a95788c731e749f183a71b85106e6c68da2878326444c54387ae464df217bc099013a16f213ad4ed0f3e242c47088af04ea29fc92a8b95182909d65cf88432a9902b610792dd015909163cd81630a3a54da107c275041e1e543bb9715152e18dc05682f7085a10945368773048a201217bc0ad12b2083c54b879d04ea0bdc203801f06ce0e1c92387a526b20f021c3ca97015a09d410782f70dd618dc345895926b2106c2b8838688372a5c13a82f7080e007c1b387a50783106c1cf890b115e199a1c3c15f29aa15b44ff838685ef18dc37587950eee0f0431c87130dbe1f1c2d785b324a25b22107c2f70f3a256431f874501a609d400f86eb152e18dc345902b1a8602b49ac8e8101b656bc83981c7041e22524bcc79d19011d163ce80d323d61bac54b86370c7e09d4519874524a24d6415c8e8120e2492c14c95ef0536070c0e28978946709d43ce80d3152e18dc3758a3292b3) (ReplayFast.packedGroup 6 0x8e498097fa880b18f42248493084210122f9c4111801176e2bd8fc68b87058c7aa45bf987e1a9461d457d8afa2cdc1d08bd68afb0e9c5ac453f9a7e0e8c61f453d8db61b42299cd951b824f0c6c344ff8dda28c424a81c8895b1ca42c194e689570a2ca4b44918f3a4f8a111d76f07762cc4b748d4d0446037a247c355288d122eb8e91a489070aec03941218a3a0482173c09b012e0b9a223c79b006e54dc28d803a879f057caa887d32d1a5354aff84472dad0f06918964f09ce164444b8c7303da492c149819c87673ec45184067815e019a1c9c28b0f3616540af924b1fc615a4bf585f12fc239321bcc411081e345a1a5c7710cd10ac637684210926322213ac0590869084e37691ed056209d43239331042602cc1a5421384264ba4247821f210a0ae481843698166175494781cb0222350c494434b8dda175480984cb23fa124c9f242b184ba1aea0e4c1c90dbd09d6323801f1af609d2142c493007509d6142825d0c8e09d46bc8585163909d614282750dda1e748f682b0861b318465342b18b3a3884a4a42a9a1ca5b52142c647050a15c4154830d02760ac2186c25d12f10b962ba9451280a2822154d049050a09745f1857517bd0a160b48285058202cca4a8e211bce3c2c6eb808705510a165a482848553402c0c9928e850b191c6bc825d0f4a242c9a98bde84eb415c12ec01f001901ce2e492af00e507ce24894fa835714645bb41a181661bb49fe85d5035658ba006c7db0019067e10c85d50166072c04c8a0d077e3fc41f380ab065617fca0340ab8baa22040e581312c1101de7708790801b00345a4800d00ee02ac12e85d50df640e47f880b3251e072c08881a12c12294c3e28a30815700342ea81f3043255a410e821100ee02ac379833f1ab102ae03b800d0baa07cc10c9569043a08444ec8647015607cc10c819f0f3a086496041f380ee0f8c00683e70dda0efc588833d2e7240e45c141a1ae9a1f2c0f990730b6e131a03bc00d00ee068412ec5d5043255a40d5c21d04220ccc81882b901be123c97441a1801a01dc05985d50396068486a8333206106869c68076833f1e7454e83a7027b4c1c2be8583182104a6376860721a6443203bc79d015604f400683d100ee07ec10c81a10c7a53b434d891311b209740cf81ab04ea0e7c59c8b33165e2cd44b2896302522c8213acb5116ae25ac59d896d16b604a45aa425d8eda1bb424a8b8d036a4f420d0c21d043208440fd879d015600340d0819f0f4a244c46c825d1d5e1c7c92e87c3165909763d2891311b206ae1d383a1179e2f6492e8bcc8343294cb168fbd172501de4e380ab027a003437685d507c6432c47c80770eda1d843b3863d2d7a53b48c687a10dc6242c24a825c80ef01dc86581a10dda125452981ab0e465e9212ec63904e9068631c85d50f4a242c45788c303421e9448588c3115e175412e83a1050909765e7825d17b106ae2ea8495035616f213ac2a904ea2ce459a8b2116465a2c59942a9918622bc0d0c3a703410a165978b39165654fc5964275918622bc1d08eaf0e3e09765e5953f1799067e0cf83a1153907f64aa8b2c827b0034055813c83430e7c5a78b5116b654fc5a6413d8baa49a43ce955f0c724ada055c00d0baa088409e80ab0166072c97f81f303425172055d2ff0bd617d42fb8b1121ae0aa4055945c834308842ea80b303961bec2db9012827b0034376903925fe48d403bc1f9079e0c3418a92a8801b04f403b800d209606820ddc57f005106861998dd30ae240fc1cf819f84ba06ec668400d84ea191c03b800d027a15c41d3819f0ba641243c98511247a14f429f8fc0833f15c481f879d153a1e4cba086031ba61f1c18b86fd15f101de09e8571001a067c1998dd300ee068489293070f022c2203bc221263a423486b80772079067e09e8571207e067c0d0c3b30b061ca20cfc571207e2bcc1d08a08827b0684825800d03420ccc6e9819f027a120c3d2890b050a1e04457839f198a3304564950d024e330c3ad824705c904f60d0904b04ea00340cf87a5121624443f0890910ca52a424183a7122623641e882850f020d241bc813d073e07f2172c6ef05ca2bfa0feccd113be07f209ec647073e04f2142c647073e1d5a0d0c19f078209d4006819f03421e941d3891311b224443f096b3073e0a145a841a1801a067c4da87a50342242a0fed3bd21725d9c4b3848b21310686a549128833f067c8f686ef0e3a09d400687a51212244c46c819f209247b40d08d45095a219448887e107a207f43c0836906960de41c98b2f15224ef485c976712ce122e26f983725990e4e00682750f4a068448887e1122623646a283a106d32f3c142c793307907f659083a1175d068600689b5033f00343dc864704ea1e9448589110fc2067c24185c30f022ec451b83d11226236416081a118024d5469141a1913252a49de921721725d9c4b389a309be18ea0cfc71d0f4a242ca549154801b0a14006819f29fa191c6bc904913a9067e006819f0342303a0cfc275050a0e4c006819f03fa0da43d2891311b224443f0890b11320b041e8848b277a259c85c92172ece0e7c26f81d905ea03c44fd907c891709d41428393001a067cba481fc86d30e7c68041fd8f4a244c46c89110fc20b041e889c3138230bc6209049277a259c85c97671576137c0fe419f84ea)) (q (ReplayFast.packedGroup 6 0x152479b87390c1e0764767806b14620bd479d869118c61f62518cf3309a2023c07093a7274a127c251859f142f3fec79847d985e63cac39088f88d0b297479980cb0d0a58743448f2d1462499c07f80f71e6241947948e93160a1fd4438940e8d0b297479980e10196382c79d84d316023cdc58a8f2d1ff20fcc33586850d1a1554767806b03c6295c72d8a171e5203ec0808e931dfa5c9c047860f164e3acc0318b231e560c043ec4b27a1361afa591c0c70192030c5368fc8942f01ac79b8f3b1e66038406380c901860c5c39b8b231d26017c07c8a6d1dfa3f241ef8f2b0f9a285c5854b239e663cec39b82f51e6e134c070808f101223343844a579e66134c07080ff01ee03f47948e931dfa0bd404790af14ad2c565808f371e66134c07084671cb603fc07b80fd1e523a4c77e8737094e2c1430795669603153452ecf3301c24fd479780ff01ee03f403784cf089e11647948e931dfa3cb479c808f14ae1fd43fb81291e760bd440185e514b904a607f8f291e66133c07e8efd01ee3a4c52b87f510e2434402c8b15160204a47984b218e624032580c0ff1e521b747938b0121a24a7258acf33093e128c7988b0987ea1b742198f270cba4a7478a4a5780b22c1424f84a31e620fd452b84310a723aca582d3b916030a8478a4a5794ae4f5c32e8f1495ff0bbc57cc6dd1e4d2bce4878f2688eb11ac23a845f1e5a3ce4b0e8f2e954715847974a6b8aa25c9a122ce5b2d725c9c2aa82451e5d06c62db81b094bb075479b8a598aa23b3a52bc4332e5a127c51bd3cb1d6528c672d8f3327ea119c7fc8f2c94373bf472d972702ee45a4759402d805a5e5250cc789291247043e44a139be61eda508c49525d1283600f8c129413098c0564a03872e3cfa290c1ad0a422e32241c6ef05d645b40578482894b05b425249cd88e246121c5ca6d071524ae36391ca920733ec1cf801f1875170e28885c31f851f66075918e8f2331541098c5e86270c4c7ea93ec8e53197421746d1885e3dc2336c5b72d1d17160238109012201bc26e82f5100e200c41787f7034e028c2cf849f093916fe0c9851b8a72350a249cab315765e8c55b448f98561a94613442b8b7e30d21c8cbe7156a080c61442838126470a113d0150e85088e21d822305460a5c14e8f851e463ce44958f94844739cc33686791ce20a6472d420f950e21fa094c3ef090d00de31b81292f4e5c5409b803682535e3c37586372e2a1ddc09b82230f3631d42e283b9025210ac1078cb70a361b444814129ae2a088c2e283b918ea32e43cd978f0c6e1ddc09b80230072095c1aa964b0506124c9c583911d16083c1c282bd0a96491c1dd8f350f2204a411342238dd618dcb8a85c52ede088c24783b914351b46b8a842b0dd65e3c09b85c50772499c1078cb71bfe50d409b978f003e5c542e283b9041e0a841a68938841f2734107859d248e1ca21c8c03b14da55d2122d1b508863de433c8f2c825317d419e8efb026e09148398d4d06660cfc00f81490c4a04a499387630ee22864141838b213a1f643684129a516138c0948a130f6a0e424fdc01f0fcd12b63ce84ac93c348dc7fd942693b348dc31a86bd0dd64cf2256c4ad27c5245e48b8cba93ab0ea490a49c78f0a0dd4ada9052922f007c48b46398666098c31c46cb8d9646ca234cbff073e32fa137c09d0de250d44e3849d0196036c34d425b84de096c01d4151820e05420f9c1f308d1271e378933493832d740b349a3846e5eaa4ccc773047204746ff499181e6081a4c6c06f012a1354861498b85e24e824b7c10f226a3d4a4b5d1dd1a85258e0e781cb02225a824aac779243e2d9a4a5ce691cde168c72949358ab2247a487c235003e09ca46ec6b3081e4d3c52e8650913f450c58292e08497092c44f47d38eee1f4a44fc01f1781225e253900322e1225606480c707892226485890911863f6c50840e781ce44521b0d5b1257623741b08102910b1334250890e90b303dc261480b89ce57fc81194cc8fb7011403e964d01d63bfa3a4c1eb03da4fa2397d5af0db6500439741cd839e1d240e647d38dee3f923e7c30720891e467c8836b20f20a8c1508ea11eba4314790476783c2441a3abc75709e613d45d14757a58e2e2a394c5331f11150e8808df489b700d40108272888f3cbc26d8f3687830e5c1e4437d8116254c2a143418bb2413c98c41c98e52497201bc6f925ba1e6c1b7895d0eae00dc0af848f078218dc63a98130d16017c2188b790a3607242b740378666098ca39967912ba0dbc37c92dd0eee0ddc141828711120d040578efb139a167401b84471a9e0df4334475784c622123a4c1e72f3d1ca682693188bff1e6c2ff4639aeb202b21abc63928162f5a090c35702411ab62c696f68ceb1ab44c845c58de21b1ca5a963518ea57d46ff91ca8783088c7f089990b8a0f02215c675007632dc2158a9687731af431a94cf051658dc274872907723532394c28b0c6a1e643bb86bd023658dc4b78cb707e6472a391c5d90dc7184c93c941e8dbf1bfc89546d58ae23f4a369c3f3196d1b460118035016a0524c064423884610ac536469b8dd21c5c3a4464991ea227a31dc6ed0da50ee61dc8165070518e61ce839f17d5180e38b874c8bff0d5c77b42278dda089c3e792e1054917de37480df0e2e503450945f587722df2249c3550506) (q (ReplayFast.packedGroup 6 0xea41eb90b107be2812385c0f71cb63cbc1d580e1008a01f43f48f3310fa53d2073c54d00073ccc06580c70192382c79b84d10006183c3058efd1e6a03f44af81011cb63a4c79480131e5e039c15485530a922522154c3ab1e66038479c96d50e724ad2073c00300263cbc06380c901963ccc79b860f1dfa257c749860b1e6a382c2518f31301e499a009c0c70192032c7998f370c1e3bf44af8e9301fa396c01f81011e520eac0098f31055213dc0738f3b05ea43ec79984a71e5a3ca416082d1058e3c547938065146d0aa60098f31018e03240658f330c1e3bf44af8e93011e03f472d806902023ca426883ab05520b1c79386dd1e760bd439b88b91232177438588a88553031c06480cb1e66183c77e895f1d2603f472d83ab055223c2009cf330c1e3bf406380c90196257c74980fd1cb613441f7801285fb4304b3240139e66128c1d5848714ae224a001cf3700063cbc0098e9305fa3bf407e8245142e3cc2122c0fd1cb600fc1228f3309a20eac8c280e782023ca407e8e5b011e01bc79984d10756038406580c70186382c24f84a70dba1b647968f2707ea4e0417780e710a6432442a87ed10062024b5c82c903be3b3c0b480651dd2045c4e040e7858e0bbc03782b5253a08ac78a8dff14ae039c0ef81e31dd2045c76742fd848a023c0378f3309a20eac07081d90fbe2a0c2f290c31006228417e90c90a02396c24f84a3094e03fc7988f2d1e52016439c8b091e711f7e1228f3309a20eac1668e5b01fe3ca41778f270fbe229486086dd2cca3cc23efc3ab1e66038428084a307031b7479842cd848a3ccc26883ab01c200fc17e87f9114a14042518f310dba3c9c16680a085fb00fc03c81fb07563ccc06380c31c1643043f696b92b2e05a4b93817714363cd4759810f0f36152ca7a852d1e5a0fa429c8f5312d5091679984d1075603841228f3107de128c5448500848b3cec1c08f2901fe040477e806f07563ccc1228897120e229445087df11921c1c17e489787023ca40808efd03b23ccc26883ab01c2032c3808705112e3cb43ef88a5119614042f1849f0b3e4e023efc3ab218243ba122ce5b007e3bf40ec808f1e6613441d580e10bca430c3f488a121825ae4acb850102ee3cd424f8eb3048a018c29c92628703023c0378f3309a20eac07080cb018e382c17a873725022a0c45288a311423bf43f687f7111e3b2c89780fd0592078c7958ee91cb6285c767803f2d723cc408b80a302d2127c25381671e5a0e04b7282391bfd004e0018f2f00de3cdc1d58f3301f603e47948efd00263cc404a87df1e760bd439b8a828fbf3cc407b8e5b1e663cdc1d58a310fbe3cb2518c4d1008a55c23efcf31012a03e477e81d901f63ca407b8e5b00de3ccc1d58a311e4e0bbc3ef8a830cd61cc436d9143005128c602f8f3101f603dc7998a3105920b6451bd17b121d0b2672d82c91e2928c61f78f3309a20eac9df401381f23bf40ec80fb1e5201bc79984d1075603845188501223a4a0424f8f391e761b7479382ef222a004c8608a36802703ec794806f01c2004c1f588031e5a432402f8b08946f0eac79984d1087d28c607c8efd00de3ccc26883ab114a22848608af924fa1792001cf37000628c47988a371d262be607d8af8946f3cdc0018a311e6228dc72d80ff15f33ca417a82ef15f23cea51bca311e623ccc2688b011e52040451b4b0187561f644528a578fda5b5251bca311e6202ec79984d10756038451b87e90fe623244558501093e295a51bcefd007e01e41d58b0094633ccc26883ab1462229445187ed0fee28dc79480fb020203fc7498efd1cb600fc580d6b92b2e2c0251bc3ab1e66382c17982f505de3cac79d8f27162a3a4c25193b91e2a08d48ce8f2d00ca5b5472d80fd164628dc77e4b238196030c1f9803b089a408c34895b0962b3c9c79980f71cb62c5479c92b31e2a0b6494d4b159e763cccb0e97291e5928c61d58f3301c2140425184a11d263cb407d8f2905ea28c2001cf331e6e13441d586851d2603dc07d80f91cb63ca40019281223a1f6479d8f391e6258744428f2c8007396c77e8f3307560384001817d16035c9c52ec5551e691f661d58f3301c2140424f87d8800701a445288a10fda1794001807c8fb33fec1d58f3301c2382c2839281223a1cc479d8f390d121b640a786da8d0b3ccc79b84d10756038404786851d9e01ac0f187d894af56e47fd46859e663cdc26883ab01c2032c06480c30d0a3bf407e94af1cb63ca401f807f230a1fcc25388ab1e5a4a04518d11d1e76587479c4a179cb600fc79984d107565b62342cf3703b2023c79984d10756038434287d9911e4e94450859f0a02127c2518a168d0b07ec1d58a230aaa18a21d5cf330196382c3428f3508e2118c22b846f1cb63cb47978f3901fe03dc07e83f32c3a3ca47498efd1e761cdc30882f50fb23cdc1d581d9123e28c42ae806b1d9d1f6679986851e6a11c472d80ff1e52115c797846f1e72118c796961d1e760bd426980fd1dfa184407b8e93011e03842b08ecf00d605cc0ea918e87573ccc3428f3508c63cb42388e5b00b2115c79783f3018629b407e8efd0c22032c2378f391ff21a34b0e80ff0c522c8c1ef8f2b0f9a0eaa342cf330196030c7058a5d0d0a3ce423984651cb63cb407f80f701fa01641f9854d1e523a4c77e844d0aaa) (ReplayFast.packedGroup 6 0x15c419c8e5b05a605f4a1f817b1dfa0dec8488eb2867315c4001876b0ee20eac79980c301fe03f402c8f291dfa184419c856b07e629b4aff88f90cd61ee43e2870d1e750ce607b8e9301fe3ca402c80030ed61dc41d58f330192030c705837b02321584ac18f2f030a3acc02393bb1e620fd45bc8339048248ac17188f9029a2dd2169c08300063ccc0638e5b05523bf41698ecf06f61584797939b107646640e98ee926fe4a8a169c2a91dfa0eac002881f01af1fbc87c400585523bf40ea800307563ccc07090f111f6459c1b580051dd24a941e880d68553000c1d580cb018e03244af8e932d721fa440c82a91d9e459c77492a3043a17eca2d42a980060dec08c821723a1020e001876f0ed61dc41d58f33019603240618e0b1e56020c74982a91dfa03f451a8e5b1e520bcc1698f350b8a07740f08ee91d9e1584797870b2d721fa443e852d2cca0fa4798866d1332127c48c470b82f606cc75945c59cb600fc04783ab01c2441a169cf2b0186032c06482a91dfa28d479482f301063a4c07e8e5b007e023c1d580e10aa21d9c76742a99e56000c1d580e103f6075c1548e5b01fe016479483df05e60b4c79a854d0aa23cbc76784c50abf05ac759855b803e044c2df42d38552396c07f8f2907ae0bcc0eb80831d26023c00183ab1e66031c061861105a605a40bc81731d663b3c2b091691e5e29b403783e90e890b4e0478a01212d0aa60eb80831d260eac799803f01ce3cd43089597044f1fbc41d914481073ccc07b80fb01f2396c7948efd07ae075c07380831e69039e2a688031e5d035e308817d222e565a001c3ab1e66038400180d71e6a039c72d82271d2603ec07c8f291dfa18440be855b05a60aa4acb8f2b0fde0f5c0eb96ba8ab7382c26984cf099a3cec7978f310ab2157c9bb42a9844e3a4c1548f2d00be035c79a80e71cb603e477e817d1e66184407d8f2900060eac0708e0b05a6565c53987f30e621cdc39c88ab1e763ce428091a1093e4bec34142d385523cb41138e9301f23bf40738e5b00063ccc0618e0b000a01040218eb31e2a0b4c7978a711d9e158c2ad896e85a7089c74980f91dfa039c72d80d71e6a000c1d580e10ac23b3c0ea90f68553035c79a80e71cb6089c74980f91dfa05f4799861101f63ca400183ab0e161f6c3f787f3107622ac94088851e763cc43ec80bd1cf60f441eb8f2b0f8a4424abb422781ce396c06b8f3500063ccc1548f2d044e50fc4e78aa2844f0aa479682d30186032c00180c9044e3bf451a8f2901ce396c06b8f3507563cccb5c89a70fd21fcc163887111563c9c8918f3b0dba503c79842a985a6030c06580030192089c77e8a351e52039c72d80d71e6a0eac79985c52d72269c3f982c105a20b1c4558f151e4e448c032890f1e76197436e82a90d2b133479845c585a6030c06580030192089c77e8a3501ce396c06b8f351e66382ca1f817b1d66043c2b185610ab644d47a989191e5d0b4e06180cb000603241138efd146a3ca40738e5b07563ccc24f84a3094e3cc479683f52d8a171416989048b8b039c72d80d71e6a030c7058169287e05ec75980630b8a043c31245c5818e030c031810f1381089e0738e5b007e035c79a800307563ccc308959702fa1fac3f787f710765f3477485c51e5a089c24f84a310a517160738e5b01ae3cd401f83ab2b2e1fac3fb8209a33a3cca073c0f71d263ccc1048f2d094e039c79780d71e6a03f477e861100060eac070919d0ff61ffc41d88ab0a0202f48cc81730b671584767420981ce3cbc07f8f2900060eac79980cb1c160fccaff89350ab23ce434a87390e9e245a073c0f71d26023c07e8efd01fe3ca406b8f3500063ccc07080c31c16039c79680590b8a127c2518f3107ea16ccb62866d0b3e3ba40e98209034e041408588250ac63b3a104c4cf00de1844419882f105222ac4038835151e0c6c10445c59e66133c07e8efd01ae3cd41d591b7114a228c86087f72326153e07b8e93044f038405140e781fa3bf407b8e931e66129c8db88a52182599a06bc00301ce3cbc4048e93112e035c7968f33094e03fc79483ab044e3cec39b966d122e228c3a787f71609089e0378f33099e129c2a78f2b0756038411391a30c12140480094f48a9f03f477e80ff1e52023c1d58f3301c20bcc0eb90b122161fd439c8b051e71089e79984a7099e01bc1d5859f044e3ba42db8e8d1e61089e0258f33094e03f477e80ff1e52406c17982271e55035e44b80fd1dfa03fc79488091d26023c79980e71e5e133c037800301c2032c02c80d7093e128c79883f52d8a19b4218859f1dd214e40e98eb32cc617144178f3b15fe201a06bc89701fe3ca44048e931e66039c79784cf0756038406b8f1527721ffc455966d0a063cec39c81291e71035e44b80030756382c02c854f0aa2151c89a83890ee6195c8d684332e5a1744a9e80d6912f202474980e71e5e000c72d88971172030c06580c91dfa28d479483ab2daa1fac3fb82d311e124667948f15059243949dc48b99012396c74983ab14ae127c00188091d263ccc2518f31094e3cb41fa866d1dd216cc06180cb0192039c79788971dfa28d479484cf00de382c2a785510ee63b3c36c81db0b6a3cea44bce5b10063cca42acee910a75b1c79848099e66000c0738f2f01ee396c07c8efd100715445388ece8fbf)))) (q (q (ReplayFast.packedGroup 6 0xfe41fa83f32be63cc479781191a86128c22c87af084235420a6c06303d20e2c18383dd1f96007c08c814d0795085e7058a7707e63cc49dd8f2e835f02740318e0b10490466087851a80af006479681690002254c02b40c381d229a4051405780323cb415682a50cba019472d80571d2603e424f84a3018610ca07cc03f254e1fac3fb80e90145015e0b480012ade254c72d93f5054a11c48a98f350a723acc0b682cc80333a4c07481690002129c00c844f08ce11947978e5b1e720a8404582a31e2a009479482d127723c943fe8f3b10be0bd49a640199d26006472d97290fd61fdc8ce40199d2603e4012805700aa3c5475981191e72192c253804b035e210443b8ee30032107a0d7c7f92339046625382a31e524ee43fc87ff218222acb368f3b1e4a03eea7a8f2e81f305a4000808a8107134c2688f3b1a223cda00cc019024e0942009c1690002004c72d80831d9e05ac07c40a7894e591a041c0131cb605a400080831e723ccc07d800112a63cb42aa82a105463cbc83c8f151e523a4c16893cc810705a404180131cb604640538f32823305a40098e5b000203ee79a817901f3246c75940a781e607bc000855512a615447978f2d1e6e111c22994f50c1e4304452911d120e140479487330942029679d933f1e61020e0098e5b02d2020c0fd9079038d020e0098e5b02d2000448d401383f601e40be97271e6a155403c81fb02fa3cd453584471e5e05dc7599727021e03ac0b4801f0a363cb47518045240646d2002c08f057e1b741608f3b01420c048574003803e0522000c00300023a4c07b8e5b01f63ca479980051e6e13440098efd03b2020c41d96e11e4e090406480a9057d020e0008e93042e03ec79480f7000a3cdc0098efd03b23ccc307800301c2031c8fd820707ae05a4795837b143500060028f3700263bf4799860f09a20eac070808f0106140445188a1114e1fdc41d91fb01460004024803f0bca3c5472d829d1e520c6405340839e66129c79680831e66032c24f84a327023cc2009c0030196031c064895f02023a4c794801305820b1c7938241057d004e00987f9018e0324065895f1d2603f472d803f01063ccc07091a9035e02947968f31093e4e02009c0f91d66031c06480cb12be3a4c07e8e5b000a3cdc1d590c10fda5ae40b6817b1d9e3cd42aa8f2f0026599412240f9800a3cdc0d98ee903be000c07c8237018e0324065895f1d26023c07e8e5b007e04047948f33000a3cdc26883ab2daa50ec3f582f505de1fdc79d8f27057e1b7416081af1e6103e606380c90196257c749808f01fa396c01f81011e523ccc0028f3709a20eac78a96d528760b443f582f505de1fdc79d8f27035e0e02041c59f1e66001479b83ab01f23a4c08c8efd01fa396c154860b00263cd479782d30aaa3b3c2a796cb01063ba22a7ca571059020e0808f2901fa396c1d580830366241419cc16d1d650b4e00280131e5e3cdc799860b1e6a078c166c5551d9d0aa608c8efd01fa03e474980051e6e0aa405d8685142e3cbc122c2451e610aa679983ab000a3cdc26880f91d26046477e80fd1cb6178452b88ca823303e47498f33000a3cdc26880030756038406381fb0c1e07641548f2b02323b3c1668f2d0bc2232c43690b5107a1afc1038eb32e4e05cc2ad8f34859b129caa5919c8553001479b81d91e66183c0fd80f91d260384154820723f60f5c79480ff1cb65c9cb308f350aaa0b3479742a9800a3cdc0ec8f330c1e023c26883ab01c220d441e88c91156178c28087bb09463cec79886dd05f21a14447822780de3cba07ccf33000a3cdc26880030756038406380f701f603e472d8f291dfa01a4307821702323cac1eb91fb0fbe20d208cc11903b20dec0b385e102d221b441e8206842f3ccc0028f3701f23bf430780f701c23b3cb93979110721fb410b40c387ea3cc205fd6451dd102f679880952161020e001876b0ee2032470582a8800b3ccc0418f2d017a02fc72d964d0fd21fbc43e8819107653d4797854d0ac23cd4767800522ce3cac774971303c23acc061812983663bf2061c611228902fe05e80831e5a3ccc07080f701fa02fc7498efd1e5e15342b08f351d9e184410487fb10765e4205ec0bd01fa3bf405f8f2f0a9a158479a81731d9d02fe0418f2d01ee3a4c0258f33094e53d443f87f70a9d02f60418f2d1e66396c05e8f2f008a4b6205ec54d0ac250fa041cf33010602fc05e84d3099e3cec797961d0a9a158479c8f3502520e0c1138e5b287e030a113cf2b07e60eac79980ff01fa3ca41ef8efd2bfe0f5c39c954713e9030e79c80030ed61dc41d58f330196031c06480c31c16396c1138efd12be28d47498f29007e1ce487d82a985820b1cb648f26844f396c7998611044e085e72d83ab21f104a67998083099e3cbc2b08ecf0a9a3cd42698f3b2c3a3ce41d580e10672396ca1f82a9000a3bf441090b50c2222fc41c858912620e5caf4408380063ccc063808305a63cd42a685511e5e3b3c2af81291cb6039c9cd8efd103e187c8b38ee92546085c10e85fb1e2d04a62af8f2f00061dac1d580e10196031c06480ff01fa3ca477e81d5098a0bd41778f3b1e4e1f140948241057e48948d991a68abf000c2e280fd0abe3bf22e2c1690006031c0648e5b14d605b4759811300c614e40a4821d069e0f12169c0830006) (q (ReplayFast.packedGroup 6 0x43d478a414d8096035e0319151013204441f984310dee17540dc90b32e49012e0028f33029a3cd406b804b02762bba025cf33035e396c0a68f3500963b3c06b80050c223bf40d98ee922ce207c3f78229ad7206fc7494217800a59343f788bd0b0d06be0008055030704ec045413f85463c947948f3b2502134c17a87dc81af000423184711e5a396c29a853b02760df2025c14d1e6a3ccc000804b08c611c47968e5b0a6a14ec0c2837c8097053479a8f3300963cbc2b08f370c16001457781851cb6053479a8f3308e2012c7978523000a158479b860b15de161c0c188bd01ae3bf2025c14d1e6a3ccc291800508ae144409f810f045218443058efd1e6e40840df81832122158c72d8e93128a012c01f805702863cb410b8f3114da06ba09fc511029a3cd4799845708760004767856d0ad6175c3cd87930492396c810805501163bf409f86112d2e2fd46bb8c6d076a0d244e34249800a4e6c538881f1dfa459c0d98ee88453053479a8f3308ae148c0028aef0b0e061445e939b1cb501fe03f8ece83cf459c767404ba9ea012c253848a8347184477e414d9e6600140d1849f0b22053414841a38b223ccc29c8f2d02f6148c002800115de246c72d80452c9a1fa43f5881910ea469420c841f1e5e005c32380290a9a2bdc2aa8f370bba054c767417b8002119cbe88e5a829b14e479680050002129c74981bf00b641e405a8e5b028a23ac2338aa907462b6a097c7310c323cbc00080df0e2e0bb479d8f8509ba117203fd1671dd1015e22f8b132d7100160028f328027382c3db400580ae3cbc267806f000a004c77e8169000206fc0da81c31d663ba40978e5b02da05ec7678f3503d201fc11481a3029a3cb41f58041245d068e0ef85511e6d05361e88e5b01de382c3db805f00020b8425f8f1526064a5416d8f2905863c9a03fc00500263bf40df8eb3025e396c0bd8f3501de06d477481c300ae3cbc267806f0002382c30f8f370f6e077c03f8f2d00be0b8425f9295016a0b2479482db0fda4454793407f800a004c77e81b51dd206fc759812f1cb605ec79a861f1e6e077c304816d1d9e07a4020805727ea04240488f2f07d603bc267807f220e461492687f305da128476388ab12be3cc428384e50e023cea097d13f0009046e037800112a60a847968f1507d6013c29394f510fe21d484387d5303a09240974057800a05a483c800500263bf402b81bf1d65015e02b8e5a80ef25cc156405782da05ec52e8ece803312f44ab400582d2382c00c8f2d000a3b3c03b80cd01b6068c72d943f02da3acc031853900ae0fcc9f29023089a152431a8e392b62146a02bc0191e5a00140d18e5b287e3b3c0b68eb30a7205d40098efd00ee079c774810b03d63cac0f68f3700ae033404181d11d2603a40478f2f27ea053479883f502364f94a77865325ee214479386dd1e761f34a3483010f76361440e8d6d1ac219dc339836d0b421d7208dce9300263bf403b81e71dd207b479b81a3000a3b3c72d816d1d66042c0f58f2b00ae0334041806b01d2023c7058f390236070410890a32f16292c16a8f2683470064796816902df00044a9414d8946419a03bc0051d9e004c77e80770299046e79d8f850e662c2a03bc0191e5a015c00280771d9e01ac74980e900263bf40b480011c16254c72d816d1d664b7c795811b2f3e06cc0e0861f1dd21edc79b810b02dd046e02b80131dfa00147678e0b000205a400c8f2d00ee254c72d816d1d664b7c79581e100d63a4c07481b325223ba4085811b1e6e05be268848521463cc436b8f26823703a404780010a9a3cbc26790a31e4e0c0c7de8ee11e763cc418090af257d01de76781690002382cad3801f00ee1e5408d816f12a6146c19c8e5a82df05a4000943f12a6396a03bc0770705053679a943f02de396c8108eb280ef004c84f8efc800b004c77e81e902d200040a6816722d2008475980050aaa3cd40bd808b1cb5001674980131dfa07a40b4814d22d23acc023805702ce00bc041802101d20004797806f000a3cc49dd808b27e900160098efd03d205a48b48eb3008e582c7748167020a00d400080771e5607748518f270606001203bc1e902ce00bc18383dd12e60cc43c98076829b015c00c8f2d1d26004c77e81690f3617fc0a68eb3008e068c79c8619072e0b344b98fcb26760b4c79782a908b2542c9dd89031e6213947c242d3a67617bc79c855509d23cd479d94f308de1ccc6c342cd83463ce430c8e9300323cb402b814d1d66011c2ff80131dfa07a40b497b906aa0aa41f9855507163cd402c817b1cb50aa679c861900023cbc22c93bb1e622de402c8e5b25863e14122c30909ca44c20d1ce9300323cb402b814d1d66011c074808f00263bf40b480011c16254c72d806902f63cd42aa854b0aa23cbc9fa8f37088e4eec798809d07ea068c07c8f2b0716079417c8065111e0b2c87140f99f9646ac992865301f2127c21741a39d263acc023879b00263bf40f481690002382c1818a3d260213940d183dd1f96443cad641a39e560794002414d80263bf402b80191e5a3a4c0b48001048a254c128814d0132026c04e8ee91e4e3cc472d803f01d24afc0d187f91e764304b0e8f2f27ea5992128ce5b007e0fd41f98f311e5e4fd49dd424580323cb42ff80571d26004c77e81691e7218641cb814d07ee) (ReplayFast.packedGroup 6 0x20e43f6964d1cb60004be8404b807e3a4c0df8efd03723ba40e980090c12001479980f3040e20e43f6804b00fe396c9fa90f880ff3ccc0258f2f099e00fc74981bf1dfa06e477481d30012182400280f3040e20e445d8001029a3cd422b80c11d9e000c2918586809700fc74981bf0012173c000804b1cb60534315404b807e3a4c0df8efd03723ba40e980090c12001479980f3040e20e43f6804b21f1016e24f84b70d2a1402025c03f1d2606fc77e81b91dd2074c0048609000a3ccc0798207107611cc2388f391e6a14e48a981ae807f0024304804b1e5a016c72d803f1dfa3ccc03f803181c60014b5c80310fde3cdc41d965680ff173c31593610a9a4fd201fc05b1cb600fc0258f2d00c60024002821b03663ba403f8ecf021e42449d68f3304a20204022849f09464a5c798809d1ff65b142e192db0292230421b40819e66396c2388a5d27e901fe08581db000a45fc7998e5b007e038c00287f50fd24afc05196b91e62127c23883f5252e3cd202dc05b1e6600240258f2d00fe00040a68f35013e173c304800503f6072c0408f2f08ae133c0608ecf030a254a060c1d52f2200cc41a408180c6060c06b407f81d23cca025c04b01c6039472d805ba0423bf2025c4070012012c767807f00b6396a03fc00523aa3cca02dc50d0005015e00f914c8097012c3fd8208809700243048005103e20ec8b3979102523ba2022d6b901c6474a021c2ed01bd00ce43e8819087e005c0a9403181e6001401f96b90fd61fbc3fb883b01464afcbe6849f10a900b690091668007043c02a818500050026002800100123cb401697d11cb600c477e8f332c9a1fa443e881929ea3cbc2aa80328063000401697d11cb600c40048f2d000a3ccc02191d51d25010e0bd81fb0002016c0dc81c51dd2010c04881d3122e5cd407980050002382c72d8069008a593486787e90fde0f4441d820709e2223c176831b1e520d1416f87b6808749b48c84031805a0024796804b0b3a40240c98efd1cb600c43988043008a03ac002807d0fe622ac79980e7120e3cda018c0091e5a00b4025859d0326396c02290091dfa03ac0c38ecf0ae2048c002804300fa1fa43f5881910ea43c447d8017021a00c432387d1083a127c29588b51e66244c7ec85328063007c0184043805a0024796817b1e6500c61b58d7917fa0e8cb61402d80123cb402580051e6a497c923802d1cb601142358031003e02049f187e910320e9c0218dc3120a35e474980b311ed010e002819d02be00ce0d9807e8063012c92f802d1e6a007c9f183a3074e34a46e183332cb500b679990211dfa3cd4025925f248e06140048f2d08c618446ba802d2d1a55440188a550426355a018cf350096497c0049247030a3b3c03590211dfa075479684630c2228a4513802d2bf64044b4680332b7a554463d8f371aea00c43cb8d7124ce3cc425090ad1a920ed438386610d460f22018d68d2022408477e80f31e6a184479684631d9e075403580551c1615a4ad891e900620452019d0211dfa03cc79a86111e5a118c02a8e0b0f2600a4a9595b10c0200c609f8030805b3cd40048f2d08c6408477e8611144e28a4079804b24be491c0c28ecf03aa01ac0008005005a181417696971e5e463c26984cd1e763cc43969266805b3cd48108efd0c220024796804b24be491c0c28ecf03aa00140168f2f2cce220c41d8990805b3cd40048f2d08c6408477e8611144e28a492f8d7501e6012c92381851d9e07540358055005a112409f8e41239635e2016c43b2b7a175c6ba8d710d0250cc6b780d3153500260218f2f0002015c0a68e5b001206440c38efd02623b3a004c04b0002015c0a6800929de0fe4019842f018200147058d430b3a1e341b0802d04530a44799414d8326254a004ce5b1e66015c0218f2f000a116c0048efd01ce29c479b8ecf0c1e061c5774009800a010c79780ef08b6133c004405780863cbc0028f35029a396c22f8057093e3ccc26782a901de3bf4004c009110e1fcc1144009893e010c797804b000a599421f8f310012499403e91d31d250aa6267845f236e229486087ed087e0024acb405780863cbc22f804b000a53bc1fa8f3100ae59947498883037e06e441d8efd1dd2074c124d1991e65053679a80431e5e018c02580050002408404581851dfa3b3c0ea814d29de0fd47998f3108ae46648549664829b075479a80431e5e001424f8f33236e55648cc40c180863cbc0258005021e04448158ecf1dd2127c8b38821103e22ac0608f35029a396c8108efd236e3cca0a6c00527363cca060c10f1d9e012c89980431e5e03042ce900903263bf472d813194e23cca060c0011c16165c3c6891b2b62194c32b82aa8087012c03183f3086245442ea93410096018c8a883f308621bdc0008e0b0086030432b95b12046036c2708f1281830004098891b0096018c8a880c10ca60aaa060c06322a20fcc21886f71c1656c4331868d0d15010e025806322a20fcc58c843119fa05347748091093e001401d8d4f0292092479a86d31db6587479d8043204206141518efd0d92202c7678f291b863cdc03582f501823cca021c6f70da63b6cb0e8f151e6a0fcc24f8e5b008642cc40592671e6e3ccc7e7860b139909260a68ee9000a000470597d1030e064472d8ecf1dfa29f40d782371e1106be3f780eb000a))) (q (ReplayFast.packedGroup 6 0x20a445f816f1e6e063e305858682df0fd40048eb30cda5b14774859f2cc6437c77e81dd031e3caa097c12b014e0fd4019849f00b24f52019cf33014e04ac07480091d66011c00280a30ff220440968523006500b622b802d1e5d04ae0618f35014e3ccc07480091d66011c0028f310946028c3fc87ff102222ac096812b1cb604bc22b846f0ae63cbc79c900d0546587479481538e6e3cea097c0a7000a002475980471e663cd479884a30256396c02c8523013e4eec79783f3086a10c437b932e825711c402240c39e6603a40048eb3008e00140618e5b02563cc48ab92be825703e405340fb82a62412061c0a71e66002475980012292254c77e818d1d9e0674074804703bd029e79980091d66011c0028f2d23aa467472d87f921822044053846308ca3cd479c80c3054204ac1ae8f14814f3ccc796800523aa396c0048eb3014e3cd407d81c51e5d03ee8ce87f9218253d2061c0091d66041c767855501f5029e8ce87f9102203a42939189002e029a018cf3301d200247598047000a064479a80311e5a118c293919d014e1fe400b974e8063064479a87311e6603a40048eb3008e04bc1f980311e62128c26680a301861ffc23788ab1e721414360860b2bfe3cda018c12f07e6064479a87311e6600247598047000a00b40188f370c1613440618a73093e396c7fd805927b100c6097802d03223cd47998009000205bc77e86110062396c02c808b033315840cc416f825e0004770871b24cd04be799873103223cd479784cf00123acc02384570186128c79883f5037e3bf4002812f1e6e15b43058a731cb606240b7412f8e623cd479784cf00123acc02384570186128c79883f5037e3bf424f80e90002138c2d78ee103da48f409782ed1e72200478a914f1e4e28f4019817a837f133c0048eb3008e115c06184a31e62127c07480050c222a3c453883b040e5f340ec8ee90cda3cda0c8c7311e6603a40048eb3008e00040c881c51e5e06fc796914912a603e477e818d1e623b3c0efc4a30d7e480405141bf899e06fa0e2c0e900123acc02380050a9a155479b8ecf0316041c40d87f7210e4674051812d1e5a127c2918059232d06fe253844f0185064679980091d66011c0028e5b23aa3cb40c880450946067607c8f3083233ccc0028e5b23aa3cb407493f5005a15347988f37257e1fe485a818b80123acc00285550261060e01693f482f7396c78a80052af63ca20adc15b001205ea0adc4b700be0fd4002929724ca0e542c88537266608a207cc3f500123acc002800101f200b42a685551e6e3b3c0f186211036207c3fb87ef2d72396c02c914912a63bf42c8919b279503e6799800101f2396c019859112a503e6074815b1e5e133c0048eb3008e0fd4002939b00fa204c41787e90fd61fcc43e87f7115610fc00b81831d9e154479b81851dfa03e477481df1cba437c05189050a46167c24f82c12a0610bcc008362830b183c01840f987ea3cbc0ad80e9000a0024759804700fa1fcc45584cf0fd221f421f801703063b3c0f785511e6e152c037808f013a00040c5960b01f2139406f8a4d05da3b2c79540f99e5e133c00280091d66011c074807d0fd221f4221806f011e3cec7c28f3901f23cac1808eca81f300140048eb3008e03a403e87f311561fb470580f923563ca432992810b6a00a42ee8af6830700149cd881f099e02740048eb3000229c48b3971307b63bf47748f2b1e6e3b8433688df060e127c79d91211e5105ee9e492648067499474980e902b60fd479784cf00123acc0008059011610c424f80331e6a05ec0c48efd279643848db417b9e5e0274004800500023b3c2b691ef0332138c77082ed098a24bc0f08ee91e5616dc5208a4d230d00ce0048eb3000a45240c68efd1d9e4f2c0ea80330fe9056e1fa8f2f00123acc000845727ea3cd402c97cb2292254c2c884311d263bf40c6849f27963b3c3fc90b50d7d00b61fa800924ce00b42a685af02f63cd491e8e5b00b210d479986bd08de3ce2016d26707ea02740048eb3000a000479b81851dd2060c016849f096a12cc25b80591e663a4c045804701d25d4c05184350ff242cc85a815b03cd06161fa84e103223fec2cf85b11e660024759800509a20674767836509f6183c27981851dfa06be0da8e92833b00242aa8081247a145a0c8d26709c20fd404e8009093e12d425984b71e663a4c07484d1030a3b3c2aa8081022e48f402c90b30869061604780091d660014000810703c6424c31082ed10363eec3fb93cb1df900b672d817b00123acc02080051dd2060c24f84b71e66020474980e91d9e00b40514183a4ce0fd431e8ffb275a42549358431085e1ed479980652d464cf405686b90a6505ee2a6803f1e69054e3f59087074e04aa0a6c00506120c547948f2b01e2447a09fd3932a4a4622098d6691d9d02f600280012dbe0f5c24b8e9304160b04b9580bd106904a67948f331e761cdc48b86c70e9a1bcc217411588720a74bc6410d9e72016421a8431021a245c28a829d06cd043602c84351e723ccc39c8f29053a47aa073c49f094610c402f8e9281af18640008507223a1ccc79491651e7501fe00281f703da3b3cbc88efc809759348818884807f11c47994009807e3a4c0df80090b9e18ac002804b1e5a3ccc01f8e93037e3bf40dc8ee903a6002430480f3040e) (q (ReplayFast.packedGroup 6 0x30403b40a59e6e01bc797806b0b65020e0298f2b00863cd40eb800b1e6202544478835000a092201fc03f001d01760348082807f010c79a8f3703f6017401f8e5b01023cca02ec0531e560c040eb80431e6a002c798809500123acc02e8e5b00d201040758083a0f6565a02ec0531e560c040218f351e6e07ec004805d1e5e01bc79981d700163cc404a800501e618448c7405d833241e202dc0f31e65014e0218f351e6e002c79880091d6600140008f33002a03cc3088e93012e237c79d80531cb6010402584712b2e29cc79687e90fe61cdc02f90d111563ca402d80b525de01741608f271e2a08bca9d405380163cc479b8f3301e6010c79a8611002a3a4c0fd808101063cbc1f780790002025c46f8f3b00a60a8c1118f3908821ccc86088a5151d014e0fd8043002a3a4c79b8f3301e63cd4308808101063cbc03780530002025c46f8f3b00163cc404a8f2905fa07fa041c001012e237c79d81f900163cc427380df05da0c1c79492810e6e22a443188cd1e5a1c241f991ae81033cd4004845700ef41e40cc8f2e80873cdc0058f31012a002475980050a9a3cbc03784d500863ccc00a93f5089e116474980771e5a3ce483c82a3054206347948f151d9e041c0408f2b202a3cec17a8156810303cc0058f31012a02f427c83252162215a021c0431e6d01de0ea8a5880871534797800b1e62002475985512cca01dc76740338c32000439c87331e522b0479d400f802a3a4a005cf3300863bf40078f2d0016002475980330a9a15447978ecf099e113c8da8077a03a1afa019c0431dfa3ccc07980051e6e07643078207006620d2021c0431e65011606c8f331cb603bc034800100ee3cac0f082ad010628f498a8f268087003c796800b000a00cc3f4964d1cb6004e0ca80128067003c796800b10fa2064a7a8f2f0a9a062c79b4013802a41e4749400f8016056c07c8e928017002400a8e930026014c019800b1e5a12dc096400b80163ba40078f3700123acc0848f35000a149c8c48817117e3ccc231818e8067003c79b8f351e5e0024759800b1dd2042400a8e93000a04fc0ad8f2c8027003c79b848100663cca007c00f002a3a4c25d84b9002500b600f915c801f138c0048eb300163ba408480151d263cd40028001001e3cb401680b52636009472d9189101e127440680b70b3e467a016c00f1e5a005474980431dfa070c016404380123acc79a800b1dd204240e990891e6500b67059228801f005474980011c164c0c2d7922880173ccc79a80151d26002c79b84e30b6e4e0c79680091d66149c027800f1d9e06d477e86110991003e00581b11e6d002e79980151d263cd424080091d6600143058033036a3bf40ec808101e6081c41c8835107a42d445d88ab2db63b3c0f7811700163cb425b802d120e003c27082270089003e04e8001014a037a005c0f30c1600140ec8207107a22ac41c88bb102220d404e848100123acc00084632f12241c005800f008a010c2f240339cb603bc01940a585da014c98d803b05820ae411597e91e4e0ad4aca814c810318340048eb3000a0fa41fa83fb1e5a3cbc29384510171011e79a80091d6600140008189011601647969243140d00ce79a8f3100123acc72d804100d2001479984710c16134403e8a730fd21fbc45e804500663cb42938216808b232443e84d10c163cc400284e109ca3cbc79d873321de19dc37f852d0b121c043d085df07e244bc82040339e6a3ccc3058e5b08e2134400280091d66010403e87f31156140424f87e910325b6c76787ef117a027403480012702167c92d803301be0bb48978ee9022e10bca818dff025d00ce0048eb303d207bc05f8efc8063038c787401785a20bd439a8f7e802b005c01882ad00623ca400b8e5b014e005403280091d6600cc0838ecf000a1974040890505820b1c5794031802e396c00a8f33006211cc14f8f388063005c06182c11cb6029c00a806500123acc01981091dd202640838ecf001604140188f3301d2011c0028001008a5ae424f84a30fda3cc41fa8b790cda08d479b8f2709a2061477e824524de3cec79581e50505005e00a80091d6600cc0838ecf00623ccc1508f3900020a74794873922f2245c0c6846f1e6900560048eb30066041c76781091dd207bc05380311e66027c0008f15002e02ec00a82c105960b447948303068a0f4479c80091d6600147ee818d03123cd477e846f0c22245c10687330946029200ac0bb1e72005c78a80091d6600cc0838ecf002a029c0188f3301d2011c00280a10ff2210445d824d049e04947ee818d1e6a11bc48b86b10312068c2c540bb802e3c540048eb3006604247748099020e3b3c0538f3301d2011c00280010546254c794818d03120b4489b8f351dfa1ff430891f52dbe217c05d81d91e560c8479b88df02a5005e00b80c39cb60014785401782f6396c0048eb30066041c76781091dd207bc00b80a71e6603a4023809f000a00041658a3d00f61fa43f5887d0fee4afc798818309c214b47974033814e3ccc0048eb3008e00140618f35025600b40198e5b01f65ae2097c0ad0b1100ce79980a701863cd4095802d0062002402c803324ce245c09684b52222454435e8ec51e720a7439c8f28825b0fd49ec8ffa80673ccc05380c31e6a04ac01680091d66011c0028033093e04bc096880d102e) (ReplayFast.packedGroup 6 0x13f45594053867e2a9c19b930e809f2a44025c3a11549011e9658ab4808b148424a86ed27a24ba431d80b10c4a10a415e962c8087067c10c85d50166072c199969d206100ce28585ac80331dfc467867e802b36a42154013803e293c608400f832614e400f97810d921672005c21f0bd6102c18a87ca801345d48b7400581920c2457340018026396c0008f2d000a119c7994005801e3cdc0048eb30026396c0208015000a002cae4818a80170004796800b1e6200642508f328033001400480011d663cb479a85270026002c798800f1e6e0fb472d804100323bf420c887310f621c43f992bd2d7206bc774400f80023cb40098e5b002a002475980050ac215342ac819b1e6a1504293846b15d900060048eb30026396c0208015000a3ccc07780330002003c799800b1e6200541f980131cb6001479a847100863cdc3058d4900962bba021cf330026396c79a8471000200541f9800b1e62002400285610ab2066c575956101cd00060098e5b1e6603bc0058f31002a0004b0e8f3b09b20fcc0048eb30082001424f80431e6a11c403e87f3115614043058f372e7a57fa021c0131cb63ccc07780091d66010400a80050067153479b914b0315003e007803300323bf470584bf23cd00ce019801500120fcc992844b1d1610ba019c0150002002c0048ff923e24c94244842e80033ccc79c80091d66004c72d8041002a006477e800b1e62001426680ef08e601f43f988ab00023b3c0f485610aaa035c79b860b1e69000600280131cb63ce423980091d660104077807d0fd220643f68619002a006477e80010c42459c0f18ee91e6e139c0228fba802700540058f3100023ccc0098f35008601641f9808b008e3ce42378033009741240734047802a010c00c8efd0002016404581891d9e0024759810700163cc479984cd012a0014b0e82a105463cec78a8f2905ea03d439b9093216e078c0f08f271e6e3cac2738a408067005402183f3001200cc992810d2c3a0a8c0944033802a010c00983f300323bf402c800b0012011c79b85590066496c21891512412171c37b81b5098d011e02180131e6a006477e800100b2022c0c48ecf00163cc479984cd00123acc002860b2db60d9441085a311563ba428080e9035d00ce00a804307e63ccc00c8efd03da139caff860700525bcc35e891700663ce2021c0091d663cb4027800b1e620fb479984a100263cd42938463083221e440980191dfa00140218aed03123b3c08391888087004c0049242802700640098efc807f0e9c55040158086006477e80151d26070c0da803f1e5e4fd402388452015010e00c8efd002a3a4c799803f008603bc8408e5a8087002c7988f2f2cca221c3f980191dfa3ccc01f80091d66001400095e71cb6062402184a112a63cb2021c0191dfa00fc00280091d66002c7988f2f2cca221c3f995e71cb6062400a8e932182229443f8891036a3ba40848f3303d2135404a82310a063cdc01985511e72046c79a403f807e002c7988f2f07de13540218a871035010e0058f311e5e3b3c01f804b07de1354222804300123acc083806f00323bf404a80050002382c56e83db22ce5c4c1b58f371dd23cac04c88df1f0a3ce41508f15009a121c44987d7045608bc7939299206e0f74af782db23cd012e0058f3107de135410740439d9e3cbc0058f3100123acc0028e5b00824fd40219664807f3b3c01f8f328087220c443881f0fe660b4310403f893e0024759810700163cc479783ef00de006477e8095000a000425184a11d263cb498181b51dd2076c01f80ef01ea396c794914905ae0b7479a8f271e2a407c117801a807f076c0048eb3020e3cbc00c8efd00163cc401f881b216a20ac4c681a705da168c79b81ed12be13ac79d82f505f63ca416b8f26807f076c0048eb3000a188200cc0091d66001401f81d91e6603cc3078207107242d400c80430261006679980151d26012c79680010032127c02f80b500163cc41f980e7306210ca00cc0151d26012c796803f1e66183c2eb81fb00020064035806900de3b3c72d8f2f20f20fcc0c68f350c52288c51f846f1e720a8cb0e8f291e761cdc53793db259e1b0436380dd01b629d41e7821314c9006601f8f330c1e03cc0058f3109ae076404a8005231e0054749804b1e5a017c04b803f0bae00240008e0b05da014c767805b008601dc79d82f500323ca2021c0151d263ccc797807f27ea115c021907880ff002c79883ef218214b4799407787e6460cb0e84e90f2e1a4406f85550aba38e43b990ff02c2458c02ec23706b1016e01f8f330c1e03cc0ec80051029014e01f8f330c1e03cc0ec80052136002435f8eb280330054749804b1e5a017c70582fb1e4e0064977404b802a3a4c01f8f330c1e03cc0058f3109ae076404a80050942012c72d907900a6118c232844f1e6a3ce4797818d05460a847678f2900d6199c79d818b0b2e20844558b212489014e0798501114e20ec1034043831a3cd201fc00b1e6200fc2668f32807f010c79a8f3703f600fc79d805308ea396c799801501023a4a029c03f1e76014c79581d700863cd479b800b1e6202540048eb30002016c72d804101d6565c02e87ef05f220ec7de807f0c223cca02dc0091e6e00fc79d800100a63cac02d80a501060be47de81f71d9e010c79a81fb000a3ccc00a86111d26))))) (q (q (q (ReplayFast.packedGroup 6 0x50520b0c027009d056e03b8c3e82a71e5c4b0414d99fa1d1a09fd1e3248d04c631e8530825f0e8c68a412d872e409a094c1291a1a009c4c24129803e266a092c6c72365047e1cf80ba8213046c6169453021a30ac38f9499184e09745b581088237514c0868c2b0d961c7a08bc537085d04360868c292596045a086c11f184e046ca298c2d021a097208dd4530e3e046c492921507524bb461790070ae21dd408d88b30e3e1bbc49691ed0251047e38f811f2fbe30b208fc11b12221dfc9b7411ba8a61c7c0928c2d021a0974613811b04c618fa08dc12528a630b4086825d0236309a08bd453185a043412e811f184d043661694530e3e04b461496fb185e4b74613810d022d04b6a29866b021200dc6134125925a1c7c09297df184d0496602871f0dde04945fa812b8fc2227447296cd081e18b450e4129a4c21c3a092c6470e62123c9658c28823f4b7438f411b99fa1c7a084cc290f3a0424203811712521c7a086c10d0d0d04661d080ba821b0e5c813890b118622bc3ce89af021a307408c80670ef214442028b6682331e749b88012822f30b41cb811b185e409c48588e10e3e046408681171839046e4d7836e82333014616904917ea5ffc20797471852091c38f828b0dde0dda08bc8af185a004c5b68bf4821b30b41cb9027121604340098a11180a4f8ca54410d8dde392a084c94d185903ee06e849c81f35c8c25740c58f4a24e4a0b915c817702ec67680c5003e042465186390e3d02ee05d80c5803e339c5e7811901f633b408b8cb50d6a043456780c5024603e410c928f250903161d18ca3018a33bc81383a712162d4438c9362821b007c5e780f9021a007c5e79285003e339c07d8ced022e04643798cb50d6a5dec90a8cef07522e041e4410d81f633b465a858502d2007c67381170d6a04645e787a5074e242c5a888e1115e1bec08f8333021a091c1bb93fd051641e4c08410d8a22279ca04840512a903ee08c801f179e339c65a810d01f633ac9828acf29021bec08d824701664ff208dcbcf0d66046c47388b51692047e00984110bb5046e32884112e16004a07dcce7291603ea08cc01f179e339c65a8cc5023233b420792cb19d21eacbff801311ce22d42ed9305159d0466673801f022e04645e789e706de03e208cc01f19ce32d46628bcf19de4fdc1d3801320962d4208bcbcf04ba03e207dc74101f504366518109803e0e8c5e740fb842633b207cc3a3194503a637f86ab2995002e736897f01d21e5400580e926f613948f840e9a3ae07ac20b910f062a0f12052c0a51685039e91d80ac81af0e8c02740c3873e02f2060c04f017f0e9c54940bd803e013e0238ab309fa012e0258ab3008f011c029404b817a2adc363804b157202b4131804e809702f455b963d0f5a012a05ec0bd157202fc7248052817f02f43648ab88173014c2f88937023d016e12a879e80a7014c3d5805a80a72ae405f8ab309fa02fc5598053017a2ada02dc0b915662ab402d8aab0826014c55b8aa9085e5bfa05cc0b901771b2488240b995722aa402d805301762ada02dc05b155a02e45598aa90186014c55b8abb284248cc37e85d70bb2545c55740b999fa013a02dcab9017e016a029c053018202e455940c18182012a05cd63d0095014e06b8ab301a602e43d6404b8096014c559404b809652645484053817e2ae40298abb0c8e2ab455887b9155210449658ab50e822adc27c849281af02fc3d58ab8818302fcacf8ab8808f02fc0238ab8817f013c58e86ef126e09741cb80bf156e5dec55d902712160304557975d06462ab4555841329524984003852e818309741cb80bf156e5dec55d9027121622bcb6083a91e7e17645548ab116da27fc55640bf84ba24dc05f836f157502fe06080bf0d62013c81386ef1216244448988e11132222c46c8aa501ae2abc5088aab12b22aa206bd02712123f6c48588c30bb23b94a0f8f3f0dfa2ad41c785ab23fd030612e8b1c817f2ac409b8b1c808f2aa402387890d5202fc0608aab2ffe411c470857104be030e99d8ab0818302fc3c4872b15624ec4b858aac817f5f0c55b40bd955202ee05e89110fc202ea05ec6b729a62c0c25689b5204e2aea05dcaab09ea1adc056873f017a02ec55340bd863a098c54840bb8d6e24cc1e88941095a2ac412a94d281731b1406940b7ac1e198a05ad47d12f902c63bb94b2814f061c08c40a584963242041d07912c501fe67e8a0880ef01fc03b80ad04c63512040c5c7244501fe03b8cfd1a8901de6198077185601fc48b800d182e15e420887a5121622bca54872524b2302a03fd465186501de03b8c33001a305cac08755181630e4a3c890b118622bc5ea83a1166a003460b857500fe101c508872480ff003460b857500fd01de6199465001a305c2ba8c330eaa1e94605890b115e18f404084070e4a146448080768103003460b857518661e9448588af0eaa302c48b8411206a1c9203fc03301664d1c610407d8a16222203bcb771881003603b8827001a30cc5a48a0880ef003461986391a11003603e800d072e01dc6158b491816412455b85830f4a242c488891311c2226444588d917f61c4c4ac85d726be310203ecb49181601dc6158be920922adc2c194650f4a244c46c95a9122d01de4e59177044249dc59a40698a2614845bd921f0c49014e029822480b7) (ReplayFast.packedGroup 6 0x41844878e9503723baa0e2c03702dd06ee3bb8cfd2b22276c90b80ba82df007c08d409f813e05ba0dbc127002505be00f939f132e04c61ce8992823727ac1cf89b081cb274c1cf801f132d027e04f80e5004e4e3cad9409f813e046c0b789f7013e046c0b7839f026105be00f930502de06dc0dd925f073e163c4ef41bba4be163c4d241b7836e06ec49689a08377497c2b880950122410c206899c836f0254048920f118a22c4a86839f127905be4d4839f13c5046e04f8a7914b6497c2b880270b1e4c1408d8013129e049c916409f813e03920a3c39f07422592072c01f01ca26f2098c01f137903961cf89f6813f1dd400f938f24c101c605087790ba648a412e814701ca09740508c450c8e1e04038921d1af101c62eb825d0c8e01c46bc85d30d6a103c2bf84f30f42242c488891311c2226444588d909622564a7f809f294a07eca4940718c8e007c014840f129a01c463340e580d2097405085d30ef2084c0728b6f16be2d045c2878b0f0215fc3d0891311b241249348a990eae4882072d04b0143084c0508013298a191c6bc86b502dd02863238d79014215d4be040a18262084c05083a30241028631986b500d215fc90e840f09e61e944a6890b1222244c4708899111623642049747095212c423b94ff09ae039402480a1240e1112098c21304ba01a43ce8d29026206dc68b8b6118b6341c13b86ef0f021ad4279894d0f4634944858911113204ac25489d71a4d06de109825d036e341435a8379282906de3238d7b0ea904c612e879d1a52084c62680131a161ad4a0a4121803e300208cc01f280503162e48483160e01ca034c01f00d204641d383a117b101a6062812104ba0b04985871f00d204b448988d91222222c485889911c20e9c1cb82c107421c744ac8bc680d3048412e83a7018a0b04985871f00d20e845e685d9261617443be877924d245dc4348bc680d3048412e80c50ba20e5c08c913d00d1031600f813105820e5c38f915d0aea0312098c79d0232097416083a51a52007ca528bdf17b61df435a94170f3d046608c8121803e2f1208cc1190c8e09741cb812103761e92090c25d074e007cb7d81211fd226dc1b74121803e097495886fd074e1e74090815b12221f84167873c82435dec12e409bae12489c10881212916026a090c6e9067e048204dd22704225c24374833f0136048684786028137526c1db922704221ba48f697092972159c19f83d102d206fc5cc924723ce49a47ae8ea1038206dc4278f4b013628942fb87150242315c09841bf8ef216749238e20819f047c084409d8136027406780d12e7d06c6810808b01ee072a0d7c04f073e02d207cc01f01f106ae87682ea807300e437786450576068a0c7cead031d069e04e828483471b84bf686e48273300c1cf8cc28263190c31b86450dde4e2401d89692e6e04e4098419f8eee108c32b8668833b3d647b283d71e09066eb389608801300243c98fb4833337b43db419383860f9a0c8c40d0bb5063e027818b873e02e20c4c63d0d1216920c2c01f02b5060e18487ce827f1d24b4f40c1a4ae4b4a05fc3a30211002606580d10e4e002205cc0b915a6030456480bf15aa52fc05a40c195a602fc56a81850ae2060c05d80b5027e1bf405e84f303162b449a197ff0902239c060818883171b14b78413f830602ec09f84f3017904fe0c180bb027e2b645698783030a15c405e818b0bae1ef493c94ba831702d405e849f15a602fc56a818909024d0c56886c504dd06260c280b50b1e2b2c0c180bb027e2b6405e95a52b9e2b3205fc1850ae2060c05d813f15b202fc37f80bd09f2062456480d52f7607ec1ea83a907c62b120c4c183017604fc56c81890bb21b3c5664189827e2b640c180bb017a1e0c27c86de830b02d4823878d016904fe09f80bb03074cec05a413f816a5f0c0c18ad5016a1e2405f87750dde525493091ed15922b3456580bd0a16548c20685730bae14a4be487c6818323642eb94ba817f02d43c680bf2a262b4205fc0b915a61aa405e40b9a59602d656b818915a202d435180b915aa5bc43888ad30d5e02f205ccad7016a062456886ab15a6007c96e80c0816b062456880b51592061456c813f12221f8405e818b15aa4d3c33a86fd15a61e5c4f0893b15ae061456c80b5159204fc05e818b15aa24443f0818915a24d3c37e9237031e02ec33a8ad30f2e18dc0568777127e1464af880b1275a266408e835304b602fc05c418f92221f8427a873f0afe40b412a418b83122b440c280d2827f061456c902715ad02d60c48ad115ae04fc05e86b70d5e2b5405a8ad2827f06245688637027e2b2c37b818515b22b5c813818b017601f40d58acc831706243e98ad0827f06245688ad7030a2b643be84270d5a14442e88133027e02ec05e935712123f6c91f91cb159a176443486c715a9062600f8ad70316061456c804f074e2a4c813890b03122b242468acb15ae061456c818b204e244c46c89111116242c44c88e113fe02ec4ac80bc83132c7456b818b030a2b6402783a715261df449f85d503121de403489ff24d202f456680bb21ba2b520c4c93f0341061656b801f030a0624568418b8d6a02f20c4c93f163a0dbc12e4187872e1e820c2cad7003e013c1d38b1d0c722a4a0c1c01f018105ee97c8028817b2b1c05e41038c6e040c745416f8af2)) (q (ReplayFast.packedGroup 6 0x9741cb8091044e242c107839f02122fc43aa8bee805308c43238029003e11a2118c147003e24e4115c07f025108a60ed8108844f17540a38091072e1ba481c8fef0f6e089c19d8dd3037d089e5bf8b7116ea2ddc03e8b72841f07745e341cb8baa48ec213826904ae247465b4147997a007c510414184d20502060c3a3018102860e5807f028e083c0508075043b007c3f2421b803e06a2107c20f00fe072a107c1cb028e01d400f821b041d07ce2bc81f2841f500c4e582e5041d086e0e5814700ea007c4e48211819e1f941cb94030eaa06a2107c39728061f942d39415080e24a40d4c20f07464ab20a3c1470396173c928841500ea1e740d4922904221b3471242118b9e01d40d492511285051e0e5801f028e173c4e89568828f31a400581471061072e03a86ba81830e945944097812e087439093850011025e0e580970182007c108808f01361b32060c2110396497c014858f145a10bc060834d01fa5cdc00440c1a4be007c060854d089a4d7cb914211a60a025c0e583430d99072e10e97150011025e04b96f506661bbc1739215077a2b0c07e8008812f01d4724801f0af901d604b807f012e13f403a4157820e055a03ac21b012e02b403a87930eee007c0e583bb0dd618dc3c383871ac9072e04b87930f920f8c108821d06a1025e04b83bf2dd1025e113825d044648541138097043a4b7c89c80088133313c5e88cdf19a62b443c09444812f025c11480cb0012025e04c80972626072a114c32b07cd089e00f96f50fce0dba10dc5fb003e4d7c12e821b044e08a482f80a9843a031c9a486ef065602a40d580c48453089c9a48d131a961f343b4849b04c9089e24c8afb2f69089612e8223803e417a10dca392b1659c427e80ad029f1e4c3bb801f070e1b6436e86eb0e42053c15389a32ca107f62e4962e81d308b40f2408585ee021200cc6ff0d4a18bc1b58091003250cc0748fe9078224444c588e90fc2212433e94c9099e03d40fe4141828202b210bccfd20ad083e50f8bc88123024410789b5072e409c00f904b1d5d083e048904b041e007c38f420f872e1e942bf8091030f412c09ec01f127102461cb87a5012204f400f89788123061c1cb87a50ae202420f9c57f0025061e09e81870efe0e5c813820f1a7a0e8c0f9420f827a0e5c3d29027042e0e4c1e141f3872e007ca7c413d830e1dfc10d813d02be07cc111801f07765ef41b7820f074e261a111c21b042d07ce10d83970f4a409c3ce96f52b7904f610d83970f4a409c3ce81f3003e04f41d396f51539086e1cb87a50ae240fa10bc3970f4a409ca7e420f872e12443d2420d83de143a046c7610eee42f200dc08d0035082e0468666841302348584207811a2a0a0abc08d02ad07fe04690ba83fb023497941f7811a424a0f7c08d0fa9079e046888e83cb023481241e1811a41f204fc09f1c41077e34c80ba83bb32bc2468cb083b753a4acc4193867623ac0c991e72e3e06fa0b0d30502c1075e20785f281831e243ba80c083a7164c80341c5803e515a0ddcce3003e308a0d7c12d03f9061660f839f19bd05be00f9368828f03240658a508263049c3ad401d8ba60072096c3a70f85046e12c828d05764e62072c63724ce100474540c3803e309204fc0071bd9025604a9277013e4ea49a29215066641e406196a904760a4c17140c381fa55ba04fd27724be065404ad3a9268a0ccc53340938b8e451a048c5cf23c9023e06180b4811b023c00f81310119023e1d1808d81ca0234047809f01220974096977b03ad0246049816e811b024404f808f01ca024c540825d025a2a34046836e8127007c04880931372027c03f8988812741bc0724091813e023c04881870f421adc6bc809f011e02443d086b70d56231c00f899d25ba25d2048c09f01ca1e043be877f118e0244049801f2df6270a049c01f131d024604f8781073e27141cf80e5013e1dfc463877d2df627f2047c0e5121606bc0a381850122007c047975d0236027c12e81b90125023e08d9471013e0974bbd86e9072e226493087630ec2023c04a839f13fa2ddc4ed4095813e270c5bb89a0811f025404792528123242c00f83e51186024404a81bb03a60e7c0e241d39186277c1cf81ba830b027c3ce89f3073e06120a3c90b003e074c0a3801f12da0e9c4c941d38df2007c4618091012a47b49ac81bb073e277c0e2d20f13c506ee0488095038906be48588c31132039404f8091012a06bc12e81d30582260400f816f037647b49ac839f0389075e00f89c3073e27f20e9c1d3003e25941cf896c83a70e9c00f89ac838b269490789a8835f027c07281c5035e06e609b8068835f03940e280931216071404f8397035e412c1cf809f118622640488095011e277c90789e30b9206e405d92130aea074c4ed41b9873e025404888c3241e278c04f959300161d8c3b089fd16ee12344ed41af9216071447081b9013e0e5c461808d0122025482589a5241e26a40eb959300161d8c3b089c30bd217b45bb832b13424ce451781ae83af025404888c3134a483c4d485c91132027c0478109242615d44d081d3a4aa02cc24a840723ed06be04f879d035d06e604f8397011a024404a808f2ec247748308259048e49fc32788c70c5a074c77981b91d39074e3cc877b2b624a7c01d40938c8e0244047809312da0e7c4b2976123ba) (q (ReplayFast.packedGroup 6 0x3feb0e8e1908c600a2003c457005100160808007005203fc00280030f621d443a6961d1bc503fe0038029000a000c3d887510e9a377c22b84631bb658746ec40079bae001c00187770ef203fc094812f1c2638bc2178a6307e6158424f8deb27ca50446fd8df1024a3822097c54d000d04a607f802908ce001c2a68e3a824b0b44252409f872e0244446847c800f001c6eb4015889e00a2003c003000a1d443d8874d002a0494003809f1c76155407f409f8052000c00287510f621d3400a8125000e119c04f961d030d027e7178555013d04966fc8373005258742338df6813f38ac716845b1bb1005600a80291bae119c70f4015800600143d8874d0ea2052c1b9961d1c31001e00a80051bbe027c0038dee813f1ecc2b8862300061ec43a687510ebe1dd43bc87630052491c6f1961d0ac900566eb8471005100160148dd71c3e116c233800504fa38643bc91531c35001600280030549001670f8015000600143bb8775302100566eb80050006049470682951c4a027c143827d0466000c6d28739025e0054b7a8128802b0b043bd87770eea00543b087b127da0b646f383a3064e5b52097c7750eee37243d987790f621deca8493dd1c32132c13641298ef61dd429f4125800a1d843d88fd52d361b82002c00502021a3c71241019bae03fe0c3802881b7116c0144005800600146ea8e11014b11cc014400581b6001439a87391c7e1a5c0668e34800b036c3bb87790052001423084731c6a38b48a88697085e298c0328e3f093e37a40528e0681b71ddc3bc8ddf0e7200a400284591bb2376c2178a6322a21a5c24f8dcf00ca37946e880a585ea213204fc7610ef21ec405083970626550a043c4550051001623684651bbd000e3af8765010e05ec1c280a502f6027c3b0875f000a375c00182a30d3d0016043800507ba02940af80db1c021dd4710817d011d036e00283dd010e02942aa8551157902960bd80870ebe1d941c44087810e051c05240cd88c200a2052c087013e00a4052844b03b902960028b11013e00a404380a502d2387c06d812e814b03340438005067a0cb407f80a50c120854712829f1c0a375c1f18e0123b2150a07fc0870eea1de401480ff248e167471d84731bc103fe00287b3042a5732043c005067a027c3b0875f0eea0a5c151869f1c4a021c48d81bf20f2590a043c0290eee1de404391510023387c2328e18800b1dec002833720ad001670f801102d2027c002802905460a6406dc29f0cd6375c0008e0501de116c87a8e1b0fd21a2485293911c4d004604f800500520a8c14c810101b619ac3d987751c3e06fc6eb800101de116c23881251c36388470b86890aaa389c6fa84d300210016080809f0fe2292c002834501fe04f2002c7610ebe0374002412594960c1c9378d630799040604f810101b6285409281f903ea0dcc014844902ba1ecc3bb87790f6238940b88e1f0332119409441718f66048c0f8415d8202027c06d8a15024a07e40fa81eb054605743bd8df51bae38040b88b1c82bb00a43bb877902ba065c1b98e1f0892375c2338129a7ca3862092c329210a267c1e6410186520cd404f81012eee181430c8129053e3892080c0db1c2e1ddc3ba8779024a317c4c18029085e104470c40db8202059406d80cd013e1ecc3af87650eea1de43b1828b2aa20e344b981f90ad2189c2ce41018ebe1d940808307060a0e12107c49f2795040604f87b30ec21d7c3b287790ef6083c080828b2aa200a4ab480df08961a7c15181dc841f1d9404f828b2aa21ecc3ba8779041e167431385510955083e3d9862b014b1dd40df409f8eee1dd404f86cd0149081e6e28e24814b389404f87770eea371204fc76113ba027c052820f01fe1a6a052c2a3041d027e10782a3066e1ddc3bd833f013e35f4712409f82f6083c113829d067e036c3ba8903066e1cc43d987770eea38140008e2500da19c43378e1b1c4e387c0528279000637d41b88e1722b625cc7118e010c4e081c30786a91b79000e3bc80030aaa027a113c75f0eca5802107c7b30eee1de43d88dd71c3e00a4233845b1c32386c217926714c6131a0eecdd7030f387c22d8e1a82f70a5c0a3c299027b00a4097cdd71c4a11cc70f41298f624db43f841258f22385a019c26b2ebd00a601492cb006625dc0198027124102f6114839f03bd00ce0198147003e2ffc0978033028e009c234403382f6245c09280290eea02f4019925f004e15c40949261125a2fcc0ed8722825304f401989d50052497c2b880bd02f61e0c0928775073e49844968cb30d32249a05ec0bd027a00a43ba801f2b26042205ec0bd027a00a4b5383a31a1502f605e8029027a5f7c09440bd8052497c0bd8593027a061c05e8d48830f25c401440bd922e009c086802924be15c4982858f017a004c093939c82f700a409e801f0d96517a00dc1d50035051e0bd8028824b051c092801f27c104961ad8124828f009c0924029803e00a4092c6ef127100a601980290b9e04f40a39251025204dc12e4033803e517a014c01f28be04f40a3822b027a061c0148125122e007c0a3825d003202440199017095900ce48588c3115e051c3588187027a083c1cf81dd196200cc5088cb2841f051c3588187027a007c014877d02122fc45fc8a2b0c7a2fbc03e8a1117e50496160801f00521ee40a381250252) (ReplayFast.packedGroup 6 0x409c48588e11212219448887e111321df402c800b00e2173c207894d2d9a1944316875900060e8c934800d143a13d43778837096218c41e9883f06e903c606989b500e103a602c904b2949002e069807100b203a4005801f2b8e00a406986b501d201c407880590426002c07f81010daa3cfa080c0d301d201c4078805900160f1c07f858d1ed103fe001959b074e564c5a340f18052034c02c8119082215e403880e9001603c435a8213085e28ac690800b078e179c7b140f18efa1e0463240e98052034c35a8059002203a405081190af22db445a891326ae4b5463240e981a601c401480590f3a03a40a28143026a04ec10980f101fe14342c69455167e42848ca8b790c861e5c58f897a81ff161454a40f18006034cac9807081d3034c992807081a7087402cc02704ba016482f40c3a0b2458202cc0d301ee0974199805900865d64a3180e9073e02ec82c89091fb602cc01380290186482c82c891311b22d9430d801103f6412c0fe40598052034c07b807504ba0f4402c8c931b7e2a146cd87810afe1e8c48588af01e205a4aaf8dcb0d6e0952078cd9b00522c6c0c8904b1b61016600180d301ee09743be80590dea557c930946300221e8c4848fdb01862c34a22904b002501663be8333005203dc12e879d00b21adc6dd8d970afe13cc8178b650bae00448258dd30a89016607b802904ba01646dd8d9709e6412c2178d811ee1016601480d301ee409c199825d05820f4448680f128c603ec07f8d9314860b0402c40ffa04e244c46c89110fc21df4160934f106e1c0c382811f000a0e7c4f44005a77a259c00281d903c103ee4a88afd04aa2c32078c3d102d208641ef8f071eb60ea40788f3f07920764382820510ba0c7a07bc0032b2503a603a825d1245034e00180270052034c112959304ba30cc5dd878101d250ac199891311b2043427c861b03f60f9a074c5850afe15e402781090b32304a069c02704ba21ac014802704ba0cfc5dd80d32096053460340d380061bd419f8dd324c2013c00885851fb2242c457904b2a0e304a061c00306761bd451d9261002102363fb820e81131bac34997da810b0a746ee4069800600a43cb88ef2b62266491e80850a9a31e2008c01100d205ba008c08d093e004492f80290b1e030c27980890c8e103c36840898022497c2c7878d011a00a4044840d2a263682044c0890022497c2c7878d011a127c06940c38186009c06740d3aa2610bc061808d00523dc427984f51b71030e99d8010811b023400885d50c2a009c0d740ab869a00a2046c027027102263a0801080d30e8c0e24047803e011a026c581005100460268011003e515c5f0404d8022513a00ec6370dd6068c06992e101f6227a008c01f009a06140dd80750186097400892350752226c50140118376013400f801d025a004200ec01f003a042400f806903760974048891311b22444445890b113223841cb8075018602340448c02811b0ccc00f904b034202cc10c80ab2ce9007603481bb04ba024448588e1072e007c046824704a609841cf93630176048c00e8cc3251e412c10c81a0803b1d543288ccf080e0072046c33303760974048891311b22444445890b113223841cb807501865d641cf80bb198602264ac802880d3007c4d5839f13c901663be902712123f6c5c3891311b215fc27c94c710d220dc30d87050bba03c40f0404d837618e400f81ae803710440144011965a01a460f4007803e30da002c0f50402186a001ce1f0052000c22b84631c36040470c4003800e001400187b10022006c3a582a11c42063414d8e270002155402686791c35006e00880050eee1dd400d86cd05360a84335804d031a388200dc011000e1ddc3ba8e210aaa528410340119c42006c00880072942000c3d8874b000a1ecc3bb87750ef21dec0148dc51c8637f470a8e3d1c6e0bd4269844f1c6644cc8a485bf1c06284c0b581568023006c00380030f621d34003801080371534003800500061ddc3ba87b10e9a5c3c00d86cd05360a843358007000638147138df51c46387c706800105ea137c0f180f501d10136002800320f238147068001107e379a00dc007000a1ecc3b0875f0eea1de41b9801b08921a7422580892e6e16743138289043d006e0808029000e000c3d8874d0f661ddc3ba87791b8a499c7218e151c7a38cc260873707f90046002875f0eea0a6c0464007800e00143d987770eea1de43d88029037e00447128e1f0036386cb0e868901fe38649338e210a9a13040ca8e230836183c700401b9c3e1dd40df81690052001403784571c4206346fa801b089e386200dc0050f661ddc3bc87b100b210bc21a83e907ea131c07b97d105420a6c8a481991c0a0004700804d045a041c00d40118052004470d84591c3d00460148011020300143bb87791c1d001e00287770ef2387c014800708ca116470c8e0f1c35001e01480031c1a387c07a8007000a1ddc3ba8e250d9a0a6c150866b0d1200047028e1b05e220fc11684cf08ae113c6f381e51c42386483c9149031a38040ea8df4800f001400187b30ea2001c0808e1b1e4a1534012900b0c4d04060018005000e00a47068e1f01ea1cc430487b30eee1de43d8806f099e113c70c842f2292016421a849f0c4e38041fa8505098e228480a82091c2d001e70f80030ea2388407f80071c35)))) (q (q (ReplayFast.packedGroup 6 0x4dc123852503ae0e7c7fa413786761bd4175955f1abe064a098c0b7008d027e04889091fb60e5c1e0906328261bf409840478d76027c00f809b026e557c023413781ce05141cf86bb04ba04f409b839716962bd405d414587ca027a073c5d501cd027e09e809f003e5ad2076c5b90021027e04f86bb04ba04dc0a280ed073e050c05d41458d7601d409e825d00320e7c5ad40ed8d76097404889110fc20e5c39d86fd027a1cfc17a809f1aa61aec12e8137027a0244488888b072e0dac1e88799051618f4b4180010d4209fc21d80291092216c18f80ed08f211f42038411081e15c4471857f09de2e1204fc6bb04ba007c03a813d012224443f0839706d60f4459c801916661e641458001026e18f438f81450e761cfc37e87050d4209fc21d88490052216c2bf831f01da027a0a2c01f026e1c7c0a1c4f9005104f635d81b904b904e609c801f2092084209dc6ef2f4904e61cb879d0b2a04e42e5964e827316541c9897b00521b3421781bc826b00a42a6834c82632454008412fa6a600a2096c6f70df6417a094c40d0051049667a839f024903a637a80e8824b007c61a411f8df6173403e411d9eea3dbc2d18eee822b5694014410da46600a2080c0e9002100169de97672172137c17a800481ff15dc09383408007000cbcd40f9800603e2078c003245103a6001926081cf000c8af40e5800646aa069c0031e11032600196ac816f000ca4a40b18006479a049c0032b85022600195b0810b000c11e40838006247a040c003047101f600187b680e3000c3b940698b52530c30b405d80061db41a5400d805601c4006805d032a4f0202ec00d0f4a244444580710526000414e8079005605a4005802900ba101c32e847f08f63e447868f5f099e59040c682f11d86055c76e405d801a01c4015805d031a4f0202ec07100560034034829300020a740b4802900ba3e4476e8f0d24363d7cb2081d501e60bc4761854d020e07dc2688f9280bb0174006406985423e3202ec2a100e10036038800b0052003402e8f90801b01c40058029001a0d3432e8ddc807f000cac8400d8876007400680a1007e021448888e9121621840158071048e002c2aa854900d21d641a38349016231fc641867d18f901a61af81190246610a01fc01f001601a410b800b00e2003400e80a100fa197401f802901020d340c480e48103002c038825704d2002c038807d0cba02ac2a6807280fb002c31b803f003a00a404180b7080e02040088ddd0006024c8cb4069800600740388247001600a43d2890b115e01a403e8083080e195c0328529010214240088ddd232e15342aa85531e1202242e382f724d608e408e81528113465c9bc8ff881073c04014407d801601c432a865d0056007c01481230106086403e40838006048c0fd81971346155a03ec1970aaa0cba01fc071001600a432f865b1e0100ae00e8071003e002c3ce802900562c0c131803e805700740508071048e003400f800b0f3a00a401586b700fa056a015c01d00e2091c00f800b0056098c8ae80a101061df43c08eaa81070e7c3ce8131016901f664b8263172e04c41d38a9e805700740508071001a007c005879d0052056c3d2890b1132098c03e802b01062ce46078bc30c3a1034258878126d5020e015879d001a007c0ad87a51216226400580290106032437e86ff246e302424080888193000c00586eb003e00343ce815b0f4a24443f0873b2b2208a2041c00b0dd618dc038800d003a028447e889e80571e74006801f02b61e9448887e1003a02840058029176e306c6008781005619d437e89d9182901f6005801f00e20074131915d00161bdc038825704d200a400f800d0f3a056c3d297150c6e020c3e9877d021201f443480110bae0eca041c5d500161f4c00f801d01422f0c3c080710016095c134879d001a056c3d2891311b2013c014859d021221a427c85d726ea01cc0fd80110106436c0bb8e8881131034a9a406999ca1d6a02ec65d1ee50076824800b0dd6034c038801f0f3a039c034807500ba1974a5a84252e2a174c6a3813504ce06b400e405d8006002c4a086370ba601c400f805d005101a600180e7001618dc06985d300e2003400f802901d201a402ed1cb276646fc09a82a1069a3dcc02e8f0880d31bac32e94b50cba10b421286eb0c6e5c542e98d47100a03248a1965f034601a40a780890a7a1b6cab740e980165c542868425085a03a42c68b0e81934b8c970830b019255ba074c00b00e2197445b40e780fe002a069c00b084e26544f682b103950306757871f1a1254045e9407180e2004400580ad152e101c31b80e719fa0d9c00f802901024572042c0a1204e29243d040818af21f8c1cc4071801618dc07380a123d602b467e800d092a58b418782410a32000c529868309fd01662e38010801b002c31b97a700161b1c00591eb001a002c8e580710c6e0164014963d03e61bc400f868b010a1bf405094ed2396101cb1e80810f4600444858909115e3f6c0604085a3d600a4042874e8183028442180131dca52c2038c00b00b202b403880650e52465c31b8029022a3772038c92b001501666aa800a801b1bac31b87110cf65612005c01f001a016406980290016000c03895930c621e0410980c117be1ad49b9400d81a6084c02c800b001a412ca4f400d8052034c35a80f101d2) (q (ReplayFast.packedGroup 6 0x15c45988af113a234c25493bd0902175c091404382620e7c00c807506b60684199975904c21bec05981ab0baa0864021928f07be0e6cb3f81111e8602b40d3805d14f61d0c076413186b6016a095c0bb09ee00aa090c12100ea025c93b411d81b6512475d40f581f60474067894a81d303ec4a580db1f023bc42d18f7a819b03d406680e91cd503d607a8e70824b049473280db1ed9049600a80cf1ccd003600f800c813b007c3d5809c810f3b5c7c4817502e639ac8108f06810b021415240719ee239ac0438f7c80cf176409495208023014c008806700e2283a07dc0fb1f0d047e00f933b023d00d600f80350042136c8058f9e807300e4578412380a603b2090c01f00b5047e6af805a823739dc0e741159d3e3d6c1688f1e821b3b5c0b58f0681f73e2c2d18ef481ef007c4564027803e009a07ac0db1f1900a621e802881d3116401440cf88ce00a2062c4650051030e2298028818315ec01440b58ae600a2056c59f20e500462dd8010815316f400840a18b82004204fc499002101c62fc801080cf17f4008405d8a3e004202bc5c90021014e28c8010807f03d401f4047abf20072022c1d3027d005e0248016804f009c038403f89a6082a01cc64708050036006802702b50036006803f000a015c008809f00a601746af81090bb213dc81986ef007201a401486b3008e569409586fd008a235c8ff80670c2615c4522409f80ae004401f8005001a047c08485d9013a0434022405780ae2844029405780ae127c04f805d01421bf4b8686ef057247fc77d84991abe17249cb8a8b0151027e029803f000a003403486ff013d028601f8005013f011c014403f99fa014c006803f004e01740ad8d5f25ba01a482593e31abe042427b904b00ae1b8c2eb95cf255e2574057804ba4ca4cb201fc0110df20034025803f021100ce2eb85d900650276825805a809733f4029811520960112023c6b309ea00349a788f51132103c46e8247013a011c025833314c257ba023c3ad008d027635984f52d0e1d4c99b409b803e026a001c0030899026e064843481330214320409180064e1a03fc5fb0021009e013805c80ef13cc0144075803e0172039d3d30051009e013955f0136023a002c005024901c60028cfe80d30014481405d800a0d5a02dc0050af9015e00289be80a70014606404b800a2faa023c00517ad01160028c18806f0014681402b800a332a00ec00519b1006600289f8801b0014621400b8d5200a2003d2af00210016003807f000a1aea003c05d000b006400280070445001603a800b001a007404889110fc2001c0028d550772007c0608028803b001c4fd400d85660012005c01d0009001e8258005801a01fc02e800b001a007c19980050df60b9c0d040058032002c01586a707a200dc02283970122001407d8b16800b01140158037000e006400586a7001a0b04048891311b224443f08397003202ec66389e9000a33ca022c02b006e0064050800b0d4e030c003891311b2007c3ce80cf008a331c6798a332779001e1cf8006808b002c003801f00320e7c04c40378016007c04d80468057357c006400b801a01fc00383a3073e00ac0b4800d0142006401b83332226557c10c83df0752002c1cb8cf7017633cc4f4877d013e15d402d8cc6806f001c1d1839f00323292015c00700320e7c669807f001b014c3ce80451b8600ac006803706d6001ca41955f00ae2e5a015c03706d600aa022c3a7000d003602580370f02001c3d1804506d6242c457800d0266101c421895b0021015e01486b7001900de0038867008a00dc695405392820116003801916a5001e00f80a1008a001c03f8eae808b001c03f801f22ba01144a08006809715e40144045800e007c029807702120114008804b0bae1bac31b814100e6095c5c980ac8097007c03b81090efa21a401440458efa15d482c89091fb62e1c48988d91216230c457801911da1764bfa941b10864ef413840078142007c02980770032283400389b300ae04242ba90591226236402e8045180e13dc4b393bd20be2d940fd85d7066600440628253090501162ea804b008a0042025c57520b2244c46c890b118622bc025405d8032087202bc01f003203dc82f40538142015caaf801f0136014a02bc01f0142006402b89f117a1015e00f8019073a2f9403f83a11649012ebfa85d90a16048c03440478f3a02d41cf804a800b13dc910800480672e4c00840198032412c02340198032191c00540198262191c1cb80e9024200640198057145e04e405c4057806604c410d4033824203a40988019072e028402b8cc9199a00cc123877d27e600a2019c0911216011c8ee803280af011c3778755007e02ea00cc01901d2048400f80911216011c3ce839f02b600ce6af80cf26aa00a200cc019073a02840748121072e04c43238d21145e04e4574401981d204841cb81310c8e0064517813900ad006605080e9008e1bbc04e8131073a011c68f80191a3a06a43cc863d069e00cc038811b00b9048609b813119820e7c0904137812224443f0839701d2007c8be80472806357c009976721720bd437e84f707a204dc485889905821bbc8ff8481242651bc2544137803e5c5c074801f014245f400c95c081d304dc048890b115e00a4074801116da0462074c0e9008d04de01480470122242c1cb8131003e) (ReplayFast.packedGroup 6 0x3af402a806923763d6c83c8e9f12360384065809d2d42044c28e810528b2164c76b806b05360a84007808300023c7c7b88f7d045a20fc178804907d600a40ff820c80bb0014034801f002e3c1c0b4803d1d7a02743c68593006e41e41018e9f0f520a6c15082a300ba0002034c01f002e3c1c0b48f8902e605e476b8ebd007b043c04e96a0802f001499d816920f205a407e8017007a022a00bc00500123a7cb528ed700d605a4b4f81eb1ece07b47c595af01fa58cc7dd8ef503a20114034800105360a4c14b8f8d1e3e3d6c74b8115226e005c17981a51efe1fd47c78f490e62079c39786970dba3efa034c0092d4a3b5c0b4969f03d63d9cad780fd2c663eec77a810b03a201a48bc8f1e80d30dc4425827a80cf050c6cf405b803e00249d540478012046201ac0c904e900b600a8eba8047006c9d74009800a007c01182210012025c4b8871f000a002400f8023012e25c40338d09000a008c004809712e213f472486a3005a007c02d4009804608640338009003e0274034836b073e0e9c05c803522fa2d5c09380b700e900d60028023044200241cf80bb00d24ea435181fb24be15c404e8035012a336c660804701a9025601a802300120e7c10c80b900d20dac0938075800a008c11080bb043202e40fd806724be15c40ef861b1d7a23540d988231dea0adc0bf4035800a008c1108009073e02ec10c80b900d24ea4351809d03f6497c2b8801f016e3abc8ae81270392040401a812c80d301a437e807501ce001404e8023044207ec033800924be15c400f839f074e02ec04a8c5322fa2d5c66487851b9a040437c842f017a04a47b84095815e0014011821900120e7c05c822101760e9c04e81fb24be15c45a58cc1012a049c35181c902021be401a8cc6815f00140118009073e088405d81fb24be15c45c480d480eb001403486fd004608840fd80670012497c2b8801f073e3aa475780bb016e025466686a301a901a601182190012062c03a806900da1a8c04e80230442019c004801f073e3aa405d803519b501d6034809d004608840338009003e0e7c7578cdb19ee33f49288127017a070475e4069800a01b4011822100ce002404f92cb00d20e7c05d8cf119e61bfc0a18f8e80d30014965806d00ea002435183a700ce01a41cf80050012497c2b8809d19f2335c5ab862f024e601c05b8cc880d31a8c04e8023044201a405d8143006a3e3c023c6ff008d027e3648004811f546ca8e40758046086403480b880db4414002402d813a00b2034c39f0011008e1f38333000a0f9c01182a32209015e00286650f51008e0029305000a008c03380e7023e5c24965801f013a497c88286c9085e01d40a481112696015c055813524ce03d2011c00500ce039c08f92cb07c60f9c04e925f07a2008c012803d00d244143648299085e01d4047916b013e2afc9d180ab026a00040678f2524ce23440368e551ce639a40ec91fb01e60bfa04fc09d085e047c1e88291007239f478890e91dbd023e002809d01ce1b2421783e705325c2496583e324be17d405590370502499c2aa95a70dcd01d6002925f00ea3ab4042c555015501d604e829100723dc2034d3050009019eaaf8005013a497c08f8b9880b7417c01ac0050286497c2b8801b24aa234c3244009800a007c92f8593021200240a1803500b61bcc37d8d0880b7001400f925f0b2600243c6905b045100d6002801f24be164c0848009028602743c695130f52416c9658c330d46305c61c801b0c5e50e4002925f0ae2210c080401d9c8e036c75d4009800a497c3c6805b0aaa544c0338009000a464473b80708013001492f805b0aa2007419e803526be5cec0044035800a016c03483e303ea0ea400e833d065a0c5c965878d20b6544c00c925f0aa2152c00f8593021202742b880750e7e23d447988e11fb600d4618812f182900d600f809d25da306c01a8c3680eb00143da925f0ae2007c4dd8c391882037c3c18927013e03b2034c005003a0c5c965878d20b6544c00c925f003e164c084809d0ae207ec30d88d311ae23843f0873f187230cc60b8035803629fa00ec00500ce497c2c9801f0f1a416c96595130032016c2a581090ae20f9c1f081fb0752186c46988e1003a00d4072837f0c5a0a94123864f186630c4bdd8c36806b00141f381e90f6a4b2c3c6951324be4c140b3976d0069007600283e703d21ed4965878d2a26497c2a8854b260a007c9af8097003a059c30a84da80cf00143c687a900b6052c00f816124be164c084857100f20a8c1f381fb0301016e00281610f1a1ea402d83e705464e8a02dc0050f1a1ea498283d100b641e4150829b0546000474f805d9e3e43cc7ad405b800a4b2c3c69513003e0584982925f2eaa06cc0e097a100e215242a6926701f603b202cc5d900a5012e0a186e2808700143c685d70bb215bc02b926701d900de0db810880574b2c0024027819a399c008c0cd00223e0a00ec0851f3d00665c48004802302947be400d8d86001604e801f00b6001400680b70241001e02c8010800b0014090835b016e016a002c02700ea04c46af839f0176006401b801d000a33f496e895d005604ac03480af016a019c371805700a6175c0768007009500160988075066600146e9808e800b0014098839f003a010c0158413004e01d46af812b006e02ec07f85771f8e))) (q (ReplayFast.packedGroup 6 0x324061809d003e003c05597a1085e00a42a58165001900a60018ebb01de0dac76a811d22960542011c2a101fd00860018019853603fa00bc42f002e003c0098120802f000c1b58ed31d723a6447f8f02801b006405685d501d9000e001800b817603aa003c4b3022d000e064800b0006030c2aa809d002e001c0b391330155001e036800d0192002c00180c32c1615442aa80c10176027400b80d9018e43f405587bf085e0a3c00380e90966046407880f28037027c013401981d2028200bc00301920634b05801f007a41e406080e1038d004604481430119000e001800b813e01b2001c0c901860274023800b017603ac001802b00d2005c03a8089012a02340a18010802f007c06b800b80d2007c00580bf002e002c00180bb01d6027401580c90ae2007c10180430c2e234c457801b009631f464680191779006e0648571003e31fc5df8c8f0033006c7e340178016000c01580c90ae21e141d780170406010c93d40178016007c03480be801702ec0758069013a00ac0648571003e011c00580b1014600dc011805c801702740238003017603ac01580c90ae2002c0938043002e006403880a7074e18bc0379807005202ba00bc0c90ae2007c025810c801703242b8801f010e016404280330095000e04e80c9018601a4005800f017200ac064801f002e0114bf880d501c603f4001854701f2049404c94110549005e06480170016003c01c801f019a02e40158053054600d407c806700c6008408097d080cf495c2264021819a41e4151800f00c6040404580670042036405681c680cf476c04b4063833a005408f40538016003c05c802b003e014c0858091024a018c0c740538172007c06e81130622000c152812500ca026a01cc00b005602e400f805300fe45bc048856e80530274014403180b6019c0074029805601a4064801f0df617541b480b30222600c99787bf22665e848a48dff051e043c152400b802e0e8c014801700d2032400f8c370016030c027400b801618bc02d80c90ae2007c0b4809d1732306c620801b0286193446d92208053005c0158069006200e41d880cd0d460e8c0648571003e042461c8c31009e04540148c150036495446980b50c3500e600b802b01ed00c600b802b003e22b404e801f002e00ac0348c51003e1f0406686a30762007c0b480c90ae2006c1d18109020a045430d925511a5005e0158069017603ac00b8077001d005e04e80470192030c2b8801f0252005c03d80310072049c0114017803e027405b8083073e005a05bc01f016e04240918084816f011c31780cd0d4603242b88127074e008cc03806f016e02ba094c089011a048e0a1800e80b3007c0ed800e808701640214121970a050c5c540b5816a006c92a83d926a1047e7b18f5707ae3c0a08cc09d22660fd46ff8275054901de03881430161004e09480770025045608481431871018e031809a800b074c002411383060012004c00913dd04460049632821f00240e6404580120114002410d80120c32081c1030009042e0048a190009041600483908203002444a40ffa752001207ec0092f3d03ee00493f081e7002452540eba0b60012072c00920ad038e004917281c30024b5240df8012578206ac0092b5d033672480048193497c00240c38b2e0012060c593000902f63c7800481771e3400240b98f120012058c0091a5d02be0048d1e815300241e540a7801234da051c0091a59025e00483c4812b0024570408d80122b92044c00915bd021e0048be6810b00245f4408380122f9203dc00917d901d60048ae280e3002469d406f80122da202ec0091a6100e60048d408063002469c40298b36001200bc0091949004600d97a2801f0014982800524be001403686c9000a003c04e80111ee200e4036805d0d86005c05582a10051005e2ea92670a9a005c26140299e3e003c036801f009e41e414d82a31d3e00047ad83a321e5004602e809d00523af48a48e6b008200148a48e6b001e0044364842f093e01bc0188e9e80df12fc0584011a29239ac00780110a9a0fcc0378e9f24ca070c00bc1b5002d01be002800901c6471478587eb05821fdc051849f085e46c44378a0b055d01a699d800480bb0014014805d00d241e488286c9023501a6002805d1e0e02740148ebd001e39ac0348e9f220a001407580410d9201ec217808d0fd501a67838e6b01d600a475e804100ba003c03480110aaa251c76b4069800a1b2404e842f1cee12fc03e405d813a3c1c0148ebd1ee2017473580710aaa13b476b405d800a003c83c8881220a1b2401c4029800a4414002801f00923dc4014800f0d921b0c933809d0072175437684c080ab0014be886c301960136226809d28b100a600f8f7d00de013402480ab20f2408401e82a105463a7c14d8f071dae3c7c7ad800103aa0bc441f802907b240a2024c51b00925e82026c01f1f1a033406180551ee2146cbcb81110baa06c2024c0050f4e194c044401781f602a2007c009000a007c00b8f070092003cbaa8087038205a404e933b28b256bc036807d009a1964bd0404da59202aa024c005013a4cec0248f890182013400940498012007c04e800f0aaa01c4024842f016e415a024c005001e155473586c90021005e00f800f1cd605f40bb8a5f1f123af40538084801f00148828005003e05a400b805d021a) (q (ReplayFast.packedGroup 5 0x4064800700064a1c2a4854d0016024c52383fb033603d40504001801203240038005019a0ec40019737001e000492b829b0aaa002c1c183fb05d2216400882908003001c06682a1054641e4006829b000100360078013002a0032009cf1b00263d5a006c00306d63d6478e90c51d35002600380cd0006007c006800f0012005cb50829b0bfd005e0168eb88013032400380cd05420a8c83c801f00aa0022006c00d1c8e3ae4067800e801b001c066801f28b2005c005c007019a032403386890a9a45ba003c069000d002614d800d0001001e01580030012008c003800301920024061800b01f6006405e85490102006c732836b1c8e155472781070a9a39bc0f18159103622449338e69281e003a00dc09d07e601948d8819f28210066004809d0156009c00c865d2265006600f80ab004e1ca432e80650f7e4a4c139400b8192030c0018009013a007ca2c92bb00c200bc04981630a3a359c7a0800b249207e405440098006002407f4011803e00dc02c800f024e023a004c0110012027400bc09f01ce01ca008c00301fe0324061809d003e000c01085ff2d4241e404f8011229222042174011804200041518009002e3d640088f56802f004c78e80111e35004e17880c9018641e4001836b2742211c3fb91371d363a64008c015001d0036001836b1d6a3a448628eb08013002406485550006569c00c800b81920ffc00780030aaa113406180d501a24e1cad3823f0ede1534003809d1c9e39bcc1c8e7300d6078c081800b1cca44cc064801f0076146c02f811a8017004c062803f1ce20a6473040098192001c00180d306aa002400680111cb1002600580c90a9a1554061809d0006037406584e901aa00241c1801b20f25f4414b829b2bde0afc162895318d6015c00b401b800e39bcc1c8e731cc61eec02d40118192000c933854d0aaa002c00380c306d6007c7fc804d089a0fa40068e651c9e39bc723805100d6078c0838159103607bc116822f0002397c09d830a801b03242268025003e030c0268ff924ce1534005809d20f2022c26186db01be003c148803104523b040938046800f032400385550186007c00780cf001a3b4c008800b052245640b680d5009a3ae2008c01f12520392006c0c9001e029400385550186000c05e801f1ff20354006804f01d60e8c008400780f20324061801f000e010400780270156012400e4007800e036c007400d80f20324061801f1d5a012412140078192001c2a880031daa01e406480c306d6007c0078027015603bc0248ebb023a0552003c00700f2006a003c07901920274055800d085e001c25a807c801b000ca0c8f8100f2) (ReplayFast.packedGroup 0 0xe033404f8001013a039c21740018192030c04e80010156)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38414 : (runProg 6 (evenMask 217) (s38414,get4 s38414 0) p38414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h78 h84 h92 h93 h100 h104 h107 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38414 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z776,(R Z4421 u100 100),Z776,Z776⟩,⟨(R u65 Z1703 65),Z5363,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2443,(R (R Z6310 u28 28) u92 92),Z2443,Z2443⟩⟩,⟨⟨(R Z165 u20 20),Z3645,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z943,Z4683,Z943,Z943⟩,⟨Z1871,Z5471,Z1871,Z1871⟩,⟨Z2637,Z6861,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z368 71),Z3835,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),Z4861,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2052,(R Z5585 u93 93),Z2052,Z2052⟩,⟨Z2832,(R (R Z7444 u28 28) u92 92),Z2832,Z2832⟩⟩,⟨⟨(R Z571 u28 28),Z4231,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1386,Z5258,Z1386,Z1386⟩,⟨Z2260,(R Z5699 u100 100),Z2260,Z2260⟩,⟨(R u57 Z3022 57),(R (R Z7751 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3430,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u78 Z800 78),(R Z4482 u100 100),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1743,Z5394,Z1743,Z1743⟩,⟨Z2493,(R (R Z6554 u28 28) u92 92),Z2493,Z2493⟩⟩,⟨⟨(R Z268 u14 14),Z3689,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1012 84),Z4782,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1925,(R Z5513 u93 93),Z1925,Z1925⟩,⟨Z2665,(R (R Z6997 u28 28) u92 92),Z2665,Z2665⟩⟩,⟨⟨Z436,Z3882,Z436,Z436⟩,⟨(R Z1205 u20 20),Z5193,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2128 121),Z5607,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2862 117),(R (R Z7527 u28 28) u92 92),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z599,Z4271,Z599,Z599⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5289,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2308,Z5762,Z2308,Z2308⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7780,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z4528,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z5416,Z1788,Z1788⟩,⟨(R u121 Z2548 121),Z6702,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3733,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,(R Z4801 u100 100),Z1076,Z1076⟩,⟨(R Z1971 u104 104),(R Z5532 u93 93),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u84 Z2699 84),(R (R Z7134 u28 28) u92 92),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u78 Z483 78),Z4000,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u84 Z1227 84),Z5211,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2186,Z5651,Z2186,Z2186⟩,⟨Z2905,(R Z7625 u104 104),Z2905,Z2905⟩⟩,⟨⟨(R u78 Z691 78),Z4309,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1597,Z5325,Z1597,Z1597⟩,⟨(R Z2347 u125 125),Z5850,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7820,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z902 84),Z4631,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1828,Z5438,Z1828,Z1828⟩,⟨Z2607,(R (R Z6829 u28 28) u92 92),Z2607,Z2607⟩⟩,⟨⟨Z334,Z3776,Z334,Z334⟩,⟨Z1121,Z4832,Z1121,Z1121⟩,⟨(R u71 Z2016 71),(R Z5563 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7270,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u107 Z532 107),Z4046,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1322,Z5237,Z1322,Z1322⟩,⟨(R u107 Z2233 107),(R Z5671 u100 100),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z2951 121),Z7703,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4384 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5344,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2423 u43 43),Z6014,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3388,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z782 u14 14),Z4432,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1715,Z5368,Z1715,Z1715⟩,⟨Z2454,Z6386,Z2454,Z2454⟩⟩,⟨⟨(R u84 Z184 84),Z3653,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z950 84),Z4700,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1895 u53 53),Z5492,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2645,(R Z6874 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z392 1),Z3858,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),Z4866,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R Z5590 u100 100),Z2083,Z2083⟩,⟨(R Z2848 u53 53),(R (R Z7449 u28 28) u92 92),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z577,Z4243,Z577,Z577⟩,⟨(R Z1391 u92 92),Z5263,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2267 u43 43),(R Z5706 u100 100),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u121 Z3045 121),(R (R (R Z7759 u28 28) u92 92) u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3441,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z809,(R Z4488 u100 100),Z809,Z809⟩,⟨Z1756,Z5398,Z1756,Z1756⟩,⟨(R (R Z2505 u104 104) u128 128),Z6594,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩⟩,⟨⟨(R u78 Z287 78),Z3694,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1019 84),(R Z4787 u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5518 u93 93),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2669,(R (R Z7043 u28 28) u92 92),Z2669,Z2669⟩⟩,⟨⟨Z460,Z3895,Z460,Z460⟩,⟨(R u84 Z1209 84),Z5197,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5615,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u117 Z2866 117),(R (R Z7578 u28 28) u92 92),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u78 Z626 78),Z4283,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1553,Z5300,Z1553,Z1553⟩,⟨(R (R Z2318 u46 46) u61 61),Z5772,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7790 u104 104),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3501,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z873,Z4562,Z873,Z873⟩,⟨(R u107 Z1805 107),(R Z5420 u93 93),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2570,Z6740,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z321 71),Z3750,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u30 Z1081 30),(R Z4815 u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1975,(R Z5539 u93 93),Z1975,Z1975⟩,⟨(R u84 Z2707 84),(R Z7165 u104 104),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z490,Z4010,Z490,Z490⟩,⟨(R u57 Z1239 57),(R (R Z5223 u93 93) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2217 107),(R Z5656 u100 100),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R Z2925 u104 104) u128 128),(R (R (R Z7647 u28 28) u92 92) u104 104),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4322 u100 100),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1602 u93 93),(R Z5329 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5860,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7828,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3579,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z906 84),Z4652,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1832,(R Z5444 u100 100),Z1832,Z1832⟩,⟨Z2612,(R (R Z6842 u28 28) u92 92),Z2612,Z2612⟩⟩,⟨⟨(R u7 Z338 7),Z3784,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1127 u94 94),Z4837,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2022 71),(R Z5567 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R (R Z7322 u28 28) u92 92),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z546,Z4196,Z546,Z546⟩,⟨(R (R Z1340 u92 92) u94 94),Z5244,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u107 Z2238 107),(R Z5684 u100 100),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u121 Z2956 121),(R (R Z7737 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4397 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,Z5349,Z1659,Z1659⟩,⟨Z2429,(R Z6082 u104 104),Z2429,Z2429⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3415,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u78 Z787 78),Z4452,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1726,Z5375,Z1726,Z1726⟩,⟨Z2472,(R Z6514 u104 104),Z2472,Z2472⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3663,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z997 84),Z4768,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1902,Z5497,Z1902,Z1902⟩,⟨Z2651,(R (R Z6891 u28 28) u92 92),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z418 65),Z3862,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),Z4886,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5595 u100 100),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u117 Z2852 117),(R Z7463 u104 104),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z585,Z4256,Z585,Z585⟩,⟨(R u30 Z1453 30),Z5270,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u107 Z2272 107),Z5715,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u121 Z3055 121),(R (R Z7764 u28 28) u92 92),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3447,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z4495 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1760 u100 100),Z5403,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2515 57),Z6618,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u78 Z291 78),Z3710,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1023,Z4792,Z1023,Z1023⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5522 u93 93) u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2677,(R (R Z7085 u28 28) u92 92),Z2677,Z2677⟩⟩,⟨⟨(R u78 Z467 78),Z3947,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1217,Z5202,Z1217,Z1217⟩,⟨(R (R Z2162 u46 46) u58 58),Z5635,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2878,(R (R Z7591 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R Z651 u93 93),Z4291,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1564,Z5314,Z1564,Z1564⟩,⟨Z2330,Z5778,Z2330,Z2330⟩,⟨(R u126 Z3204 126),Z7806,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3519,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z888 u20 20),Z4572,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1820,(R Z5426 u93 93),Z1820,Z1820⟩,⟨(R (R Z2586 u54 54) u58 58),Z6760,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z326 71),Z3758,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1088,(R Z4820 u93 93),Z1088,Z1088⟩,⟨(R u7 Z1986 7),(R Z5544 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2748 117),(R (R Z7248 u28 28) u92 92),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z514,Z4025,Z514,Z514⟩,⟨(R u121 Z1270 121),(R Z5228 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2222 107),(R Z5661 u100 100),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R Z2930 u104 104) u128 128),Z7665,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨Z705,Z4344,Z705,Z705⟩,⟨Z1606,(R Z5334 u93 93),Z1606,Z1606⟩,⟨(R u126 Z2391 126),Z5974,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3317,(R Z7844 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3620,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z910,Z4662,Z910,Z910⟩,⟨Z1836,(R Z5451 u100 100),Z1836,Z1836⟩,⟨Z2623,(R (R Z6846 u28 28) u92 92),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z342 7),Z3824,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R Z4843 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2038,(R Z5572 u93 93),Z2038,Z2038⟩,⟨(R u126 Z2809 126),(R (R Z7355 u28 28) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z551,Z4204,Z551,Z551⟩,⟨Z1358,(R Z5248 u100 100),Z1358,Z1358⟩,⟨Z2242,(R Z5688 u100 100),Z2242,Z2242⟩,⟨(R u121 Z2963 121),(R (R (R Z7743 u28 28) u92 92) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4404 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1674 1),(R Z5353 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u107 Z2433 107),Z6154,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3422,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u78 Z796 78),(R Z4470 u100 100),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1734,Z5380,Z1734,Z1734⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6538 u28 28) u92 92),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3672,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1003 84),Z4773,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u117 Z1911 117),Z5508,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2659,(R (R Z6993 u28 28) u92 92),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z427 65),Z3868,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1184,Z4892,Z1184,Z1184⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5601,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2856,(R (R Z7512 u28 28) u92 92),Z2856,Z2856⟩⟩,⟨⟨(R Z595 u92 92),Z4264,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1464,Z5275,Z1464,Z1464⟩,⟨Z2281,Z5741,Z2281,Z2281⟩,⟨(R u121 Z3059 121),(R Z7771 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3471,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z4506 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1764 u100 100),Z5409,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2541 121),Z6666,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3725,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u117 Z1053 117),Z4797,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1959,(R (R Z5527 u93 93) u100 100),Z1959,Z1959⟩,⟨Z2693,(R (R Z7129 u28 28) u92 92),Z2693,Z2693⟩⟩,⟨⟨(R u78 Z478 78),Z3990,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1222,Z5207,Z1222,Z1222⟩,⟨Z2177,Z5642,Z2177,Z2177⟩,⟨Z2897,(R (R Z7595 u28 28) u92 92),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z683 78),Z4303,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1585,Z5320,Z1585,Z1585⟩,⟨(R Z2342 u125 125),Z5820,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3211,Z7813,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z895,Z4587,Z895,Z895⟩,⟨Z1824,Z5432,Z1824,Z1824⟩,⟨Z2598,(R (R Z6796 u28 28) u92 92),Z2598,Z2598⟩⟩,⟨⟨(R u71 Z330 71),Z3762,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R Z4825 u93 93),Z1108,Z1108⟩,⟨(R u7 Z1993 7),(R Z5549 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2757 117),(R (R Z7253 u28 28) u92 92),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z519 u43 43),Z4032,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1282 u93 93),(R Z5233 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u107 Z2226 107),(R Z5666 u100 100),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u57 Z2946 57),(R (R Z7690 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4376 u93 93) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u30 Z1620 30),(R Z5339 u93 93),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2404,Z5998,Z2404,Z2404⟩,Z3322⟩⟩,⟨⟨⟨Z141,Z3637,Z141,Z141⟩,⟨Z935,Z4667,Z935,Z935⟩,⟨Z1841,Z5463,Z1841,Z1841⟩,⟨Z2632,(R Z6851 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z362 71),Z3829,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),Z4849,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2047,(R Z5578 u93 93),Z2047,Z2047⟩,⟨(R u126 Z2816 126),Z7375,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z559,Z4212,Z559,Z559⟩,⟨(R Z1365 u28 28),(R Z5253 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2256,(R Z5693 u100 100),Z2256,Z2256⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7747 u28 28) u92 92),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4416 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R Z5358 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2438 107),(R Z6214 u104 104),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3384,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z777,(R Z4422 u100 100),Z777,Z777⟩,⟨(R u65 Z1704 65),Z5365,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2444 107),Z6342,(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨(R Z166 u20 20),Z3647,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z945 84),Z4684,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1873,Z5472,Z1873,Z1873⟩,⟨Z2640,(R Z6864 u104 104),Z2640,Z2640⟩⟩,⟨⟨(R Z386 u104 104),Z3837,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1158 71),Z4862,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2053,(R Z5586 u93 93),Z2053,Z2053⟩,⟨Z2833,(R (R Z7445 u28 28) u92 92),Z2833,Z2833⟩⟩,⟨⟨Z573,Z4232,Z573,Z573⟩,⟨(R Z1388 u92 92),Z5260,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2261,(R Z5700 u100 100),Z2261,Z2261⟩,⟨(R u57 Z3029 57),(R (R Z7752 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3434,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z801,(R Z4485 u100 100),Z801,Z801⟩,⟨Z1744,Z5395,Z1744,Z1744⟩,⟨(R (R Z2501 u104 104) u128 128),(R (R Z6558 u28 28) u92 92),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩⟩,⟨⟨(R Z269 u14 14),Z3690,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1015 84),Z4783,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1928,(R Z5514 u93 93),Z1928,Z1928⟩,⟨Z2666,(R (R Z6999 u28 28) u92 92),Z2666,Z2666⟩⟩,⟨⟨Z440,Z3883,Z440,Z440⟩,⟨Z1206,(R Z5194 u93 93),Z1206,Z1206⟩,⟨Z2136,Z5610,Z2136,Z2136⟩,⟨(R u117 Z2863 117),(R (R Z7529 u28 28) u92 92),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z615,Z4273,Z615,Z615⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5295,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2310,Z5768,Z2310,Z2310⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7782 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),Z4529,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u43 43),Z5417,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6710,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3735,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1077,Z4812,Z1077,Z1077⟩,⟨(R Z1972 u104 104),(R Z5534 u93 93),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u84 Z2701 84),(R (R Z7135 u28 28) u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4002 u100 100),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1228,Z5220,Z1228,Z1228⟩,⟨Z2187,Z5652,Z2187,Z2187⟩,⟨Z2908,(R (R Z7633 u28 28) u92 92),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z693 78),Z4311,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1598,Z5326,Z1598,Z1598⟩,⟨(R u126 Z2377 126),Z5852,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3256,(R Z7823 u104 104),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3570,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z903 84),Z4640,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1829,Z5441,Z1829,Z1829⟩,⟨Z2608,(R (R Z6839 u28 28) u92 92),Z2608,Z2608⟩⟩,⟨⟨(R u7 Z335 7),Z3778,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1123 u94 94),Z4833,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2018 71),(R Z5564 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7273 u104 104),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u107 Z535 107),Z4189,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5240,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u107 Z2234 107),(R Z5680 u100 100),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 Z2952 121),(R (R Z7733 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4391 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5345,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2425,Z6022,Z2425,Z2425⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3390,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z783,Z4442,Z783,Z783⟩,⟨Z1720,Z5370,Z1720,Z1720⟩,⟨Z2459,(R (R Z6410 u28 28) u92 92),Z2459,Z2459⟩⟩,⟨⟨(R Z189 u100 100),Z3656,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z952 84),Z4722,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1897 u53 53),Z5493,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2646,(R Z6876 u104 104),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z398 1),Z3859,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),Z4867,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R Z5591 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2849 u53 53),(R (R Z7450 u28 28) u92 92),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z579,Z4244,Z579,Z579⟩,⟨(R Z1392 u92 92),Z5265,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2268,(R Z5707 u100 100),Z2268,Z2268⟩,⟨(R u121 Z3046 121),(R (R (R Z7760 u28 28) u92 92) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3443,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R Z4490 u100 100),Z811,Z811⟩,⟨Z1757,Z5400,Z1757,Z1757⟩,⟨(R (R Z2506 u104 104) u128 128),Z6602,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩⟩,⟨⟨(R u78 Z288 78),Z3696,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4788,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z1947 u54 54),(R Z5519 u93 93),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2671,Z7049,Z2671,Z2671⟩⟩,⟨⟨(R Z461 u14 14),Z3915,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1210,Z5198,Z1210,Z1210⟩,⟨(R (R Z2159 u46 46) u58 58),Z5616,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2868,(R (R Z7588 u28 28) u92 92),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z629 78),Z4284,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1554,Z5306,Z1554,Z1554⟩,⟨(R (R Z2319 u46 46) u61 61),Z5773,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z7798 u104 104),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3503,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z882,Z4564,Z882,Z882⟩,⟨(R u107 Z1808 107),(R Z5421 u93 93),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2576,Z6741,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z322 71),Z3753,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1082,(R Z4816 u93 93),Z1082,Z1082⟩,⟨(R Z1976 u104 104),(R Z5540 u93 93),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u84 Z2710 84),(R (R Z7192 u28 28) u92 92),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z493,Z4011,Z493,Z493⟩,⟨(R u57 Z1248 57),(R Z5224 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2219 107),(R Z5657 u100 100),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R Z2926 u128 128),(R (R Z7648 u28 28) u92 92),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4324 u100 100),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1603 u93 93),(R Z5330 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u126 Z2386 126),Z5861,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7834 u104 104),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3591,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z4654,Z907,Z907⟩,⟨Z1833,(R Z5446 u100 100),Z1833,Z1833⟩,⟨Z2613,(R (R (R Z6843 u28 28) u92 92) u104 104),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z339 7),Z3787,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1128 u94 94),(R Z4838 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),(R Z5569 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z7333 u28 28) u92 92),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z547,(R Z4197 u93 93),Z547,Z547⟩,⟨Z1341,Z5245,Z1341,Z1341⟩,⟨(R u107 Z2239 107),(R Z5685 u100 100),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u121 Z2957 121),(R (R Z7739 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4399 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),Z5350,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2430,Z6086,Z2430,Z2430⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3417,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u78 Z788 78),Z4460,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1729,Z5376,Z1729,Z1729⟩,⟨(R (R Z2475 u46 46) u64 64),Z6518,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3665,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),(R Z4770 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u117 Z1903 117),Z5498,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2655,(R (R Z6961 u28 28) u92 92),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z421 65),Z3863,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),Z4887,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),(R Z5596 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2853 117),(R Z7481 u104 104),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z587,(R Z4259 u93 93),Z587,Z587⟩,⟨(R u30 Z1455 30),Z5271,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u107 Z2274 107),Z5732,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z7766 u28 28) u92 92),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3449,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R Z4496 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1761 u100 100),Z5405,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2516 57),Z6622,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u78 Z293 78),Z3712,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1044,Z4793,Z1044,Z1044⟩,⟨Z1955,(R (R Z5524 u93 93) u100 100),Z1955,Z1955⟩,⟨Z2678,(R (R Z7097 u28 28) u92 92),Z2678,Z2678⟩⟩,⟨⟨(R u78 Z472 78),Z3985,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u84 Z1219 84),Z5203,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2166,Z5636,Z2166,Z2166⟩,⟨Z2884,(R (R (R Z7592 u28 28) u92 92) u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u78 Z679 78),Z4292,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1566,(R Z5315 u100 100),Z1566,Z1566⟩,⟨Z2332,Z5786,Z2332,Z2332⟩,⟨(R u126 Z3205 126),(R Z7808 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3521,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z891 84),Z4578,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1821,(R Z5428 u93 93),Z1821,Z1821⟩,⟨Z2589,(R (R Z6769 u28 28) u92 92),Z2589,Z2589⟩⟩,⟨⟨(R u71 Z327 71),Z3759,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u30 Z1090 30),(R Z4821 u93 93),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u7 Z1987 7),(R Z5545 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2749 117),(R (R Z7249 u28 28) u92 92),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z515 u43 43),Z4026,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1271 121),(R Z5229 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2223 107),(R Z5662 u100 100),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u57 Z2939 57),Z7669,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4371 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u30 Z1608 30),(R Z5335 u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5978,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3318,(R Z7848 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3632,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,Z4664,Z915,Z915⟩,⟨Z1837,(R Z5452 u100 100),Z1837,Z1837⟩,⟨Z2625,(R (R Z6847 u28 28) u92 92),Z2625,Z2625⟩⟩,⟨⟨(R u7 Z343 7),Z3826,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),(R Z4846 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2041,(R Z5574 u93 93),Z2041,Z2041⟩,⟨(R u126 Z2812 126),(R (R Z7356 u28 28) u92 92),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z553,(R Z4206 u100 100),Z553,Z553⟩,⟨Z1361,(R Z5250 u100 100),Z1361,Z1361⟩,⟨Z2253,(R Z5690 u100 100),Z2253,Z2253⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7744 u28 28) u92 92),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4411 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),(R Z5355 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2434 107),Z6162,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3424,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u78 Z797 78),(R Z4472 u100 100),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1735,Z5381,Z1735,Z1735⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6542 u28 28) u92 92),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3674,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1006 84),Z4774,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u117 Z1914 117),(R (R Z5509 u93 93) u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2660,(R (R Z6994 u28 28) u92 92),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z428 65),Z3875,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1191,Z4893,Z1191,Z1191⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5602,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2858,(R (R Z7523 u28 28) u92 92),Z2858,Z2858⟩⟩,⟨⟨(R Z596 u92 92),(R Z4266 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1473 u61 61),Z5276,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2284,Z5742,Z2284,Z2284⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7774,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3472,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R Z4508 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z5410,Z1765,Z1765⟩,⟨(R u121 Z2542 121),(R Z6674 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3727,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u117 Z1056 117),Z4798,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1960,(R (R Z5529 u93 93) u100 100),Z1960,Z1960⟩,⟨Z2694,(R (R Z7130 u28 28) u92 92),Z2694,Z2694⟩⟩,⟨⟨(R u78 Z479 78),(R Z3993 u93 93),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1223,(R Z5208 u93 93),Z1223,Z1223⟩,⟨Z2180,Z5644,Z2180,Z2180⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z7596 u28 28) u92 92),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z685 78),Z4304,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1586,Z5321,Z1586,Z1586⟩,⟨(R Z2344 u125 125),Z5840,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3231,Z7815,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,Z4623,Z897,Z897⟩,⟨Z1825,Z5433,Z1825,Z1825⟩,⟨Z2599,(R (R Z6808 u28 28) u92 92),Z2599,Z2599⟩⟩,⟨⟨(R u71 Z331 71),Z3763,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1112,(R Z4826 u100 100),Z1112,Z1112⟩,⟨(R u7 Z1995 7),(R Z5550 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2758 117),(R (R Z7254 u28 28) u92 92),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u107 Z523 107),Z4038,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1288,(R Z5234 u93 93),Z1288,Z1288⟩,⟨(R u107 Z2228 107),(R Z5667 u100 100),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u57 Z2947 57),(R (R (R Z7692 u28 28) u92 92) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4379 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5340 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2409,Z6002,Z2409,Z2409⟩,Z3323⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3641,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z938 u20 20),Z4670,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1842,Z5466,Z1842,Z1842⟩,⟨Z2633,Z6856,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z363 71),Z3830,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),Z4852,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2048,(R Z5579 u93 93),Z2048,Z2048⟩,⟨(R u126 Z2818 126),(R Z7390 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z561,Z4216,Z561,Z561⟩,⟨Z1379,(R Z5255 u100 100),Z1379,Z1379⟩,⟨Z2257,(R Z5695 u100 100),Z2257,Z2257⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7748 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z758,(R Z4417 u93 93),Z758,Z758⟩,⟨(R u65 Z1698 65),(R Z5360 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2439 107),Z6218,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z779 u14 14),(R Z4423 u100 100),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1706,Z5366,Z1706,Z1706⟩,⟨(R u107 Z2446 107),(R (R Z6362 u28 28) u92 92),(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨(R u84 Z179 84),Z3649,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z947 84),Z4689,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1893,Z5485,Z1893,Z1893⟩,⟨Z2642,Z6865,Z2642,Z2642⟩⟩,⟨⟨Z387,Z3840,Z387,Z387⟩,⟨(R u71 Z1161 71),Z4863,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2054,(R Z5587 u100 100),Z2054,Z2054⟩,⟨Z2834,(R (R Z7446 u28 28) u92 92),Z2834,Z2834⟩⟩,⟨⟨Z574,Z4235,Z574,Z574⟩,⟨(R Z1389 u92 92),Z5261,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2262,(R Z5701 u100 100),Z2262,Z2262⟩,⟨(R u57 Z3031 57),(R (R Z7753 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3437,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z803,(R Z4486 u100 100),Z803,Z803⟩,⟨Z1746,Z5396,Z1746,Z1746⟩,⟨(R Z2503 u128 128),(R (R Z6562 u28 28) u92 92),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z270,Z3691,Z270,Z270⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4785 u93 93),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1931,(R Z5515 u93 93),Z1931,Z1931⟩,⟨Z2667,Z7007,Z2667,Z2667⟩⟩,⟨⟨Z450,Z3884,Z450,Z450⟩,⟨(R Z1207 u20 20),Z5195,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2140,Z5612,Z2140,Z2140⟩,⟨(R u117 Z2864 117),Z7548,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z620 u14 14),Z4275,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5296,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2313,Z5769,Z2313,Z2313⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7787 u104 104),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,Z4530,Z859,Z859⟩,⟨(R Z1791 u43 43),(R Z5418 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6721 u28 28) u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3737,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u30 Z1078 30),(R Z4813 u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z1973 u104 104),(R Z5535 u93 93),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2703,(R (R Z7136 u28 28) u92 92),Z2703,Z2703⟩⟩,⟨⟨(R u78 Z485 78),(R Z4004 u100 100),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1232,Z5221,Z1232,Z1232⟩,⟨Z2188,(R Z5653 u100 100),Z2188,Z2188⟩,⟨Z2911,(R (R Z7643 u28 28) u92 92),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z696 78),(R Z4315 u93 93),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1600 u93 93),(R Z5327 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2380 126),Z5854,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3257,(R Z7825 u104 104),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z904 84),Z4649,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1830,Z5442,Z1830,Z1830⟩,⟨Z2610,(R (R Z6840 u28 28) u92 92),Z2610,Z2610⟩⟩,⟨⟨(R u7 Z336 7),Z3780,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1124 u94 94),Z4835,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),(R Z5565 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7274,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u107 Z538 107),Z4191,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5241,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u107 Z2236 107),(R Z5681 u100 100),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 Z2953 121),(R (R Z7734 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4392 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5346,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2426 u43 43),Z6026,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3412,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z784 u14 14),Z4444,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1723,Z5371,Z1723,Z1723⟩,⟨Z2461,(R (R Z6494 u28 28) u92 92),Z2461,Z2461⟩⟩,⟨⟨Z194,Z3658,Z194,Z194⟩,⟨Z958,Z4727,Z958,Z958⟩,⟨Z1899,Z5494,Z1899,Z1899⟩,⟨Z2647,Z6878,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z402 1),Z3860,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1169 71),Z4883,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2091 57),(R Z5592 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2850,(R (R Z7451 u28 28) u92 92),Z2850,Z2850⟩⟩,⟨⟨Z581,Z4248,Z581,Z581⟩,⟨Z1393,Z5266,Z1393,Z1393⟩,⟨(R u107 Z2269 107),Z5710,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R (R Z7761 u28 28) u92 92) u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3445,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R Z4492 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,Z5401,Z1758,Z1758⟩,⟨Z2507,(R Z6610 u104 104),Z2507,Z2507⟩⟩,⟨⟨Z289,Z3707,Z289,Z289⟩,⟨(R (R u84 Z1021 84) u92 92),Z4789,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5520 u93 93),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2672,(R (R Z7072 u28 28) u92 92),Z2672,Z2672⟩⟩,⟨⟨(R Z462 u14 14),(R Z3927 u100 100),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u84 Z1213 84),Z5200,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2160 u58 58),Z5632,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2869,(R (R Z7589 u28 28) u92 92),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z632 78),Z4287,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1557,Z5311,Z1557,Z1557⟩,⟨(R (R Z2320 u46 46) u61 61),Z5776,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R Z3121 u92 92),Z7799,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z885 u20 20),Z4568,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1814 u100 100),(R Z5424 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6744,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z324 71),Z3756,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u30 Z1084 30),(R Z4818 u93 93),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u7 Z1981 7),(R Z5541 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2713 u100 100),Z7198,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨Z496,Z4022,Z496,Z496⟩,⟨(R u57 Z1251 57),(R Z5225 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u107 Z2220 107),(R Z5658 u100 100),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z7650 u28 28) u92 92),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4332,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1604,(R Z5332 u93 93),Z1604,Z1604⟩,⟨(R u126 Z2388 126),Z5866,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7835 u104 104),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3613,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z908,Z4655,Z908,Z908⟩,⟨Z1834,(R Z5447 u100 100),Z1834,Z1834⟩,⟨Z2619,(R (R Z6844 u28 28) u92 92),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z340 7),Z3789,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,(R Z4839 u100 100),Z1129,Z1129⟩,⟨Z2035,(R Z5570 u93 93),Z2035,Z2035⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z7353 u28 28) u92 92),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z548,(R Z4199 u93 93),Z548,Z548⟩,⟨Z1353,Z5246,Z1353,Z1353⟩,⟨(R u107 Z2240 107),(R Z5686 u100 100),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u121 Z2961 121),(R (R Z7741 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4400 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),Z5351,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2431,(R (R Z6130 u28 28) u92 92),Z2431,Z2431⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3418,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z794,Z4464,Z794,Z794⟩,⟨Z1731,Z5377,Z1731,Z1731⟩,⟨(R Z2476 u46 46),Z6526,(R Z2476 u46 46),(R Z2476 u46 46)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3670,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1000 84),Z4771,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u117 Z1905 117),Z5502,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2656,(R (R Z6972 u28 28) u92 92),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z422 65),Z3864,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),Z4888,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),(R Z5597 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2854 117),(R (R Z7491 u28 28) u92 92),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z590,(R Z4260 u93 93),Z590,Z590⟩,⟨Z1459,Z5272,Z1459,Z1459⟩,⟨(R u107 Z2275 107),Z5736,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u121 Z3057 121),(R (R Z7768 u28 28) u92 92),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3469,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R Z4502 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u100 100),Z5406,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2535 121),(R Z6634 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z296,Z3713,Z296,Z296⟩,⟨(R Z1046 u53 53),Z4794,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1956,(R (R Z5525 u93 93) u100 100),Z1956,Z1956⟩,⟨Z2680,(R (R Z7118 u28 28) u92 92),Z2680,Z2680⟩⟩,⟨⟨(R u78 Z473 78),Z3987,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u84 Z1220 84),Z5205,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2171,Z5637,Z2171,Z2171⟩,⟨Z2885,(R (R Z7593 u28 28) u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u78 Z680 78),Z4295,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1571,Z5316,Z1571,Z1571⟩,⟨Z2334,Z5787,Z2334,Z2334⟩,⟨(R u126 Z3207 126),(R Z7809 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z892 84),Z4580,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1822,(R Z5429 u93 93),Z1822,Z1822⟩,⟨Z2590,(R (R Z6783 u28 28) u92 92),Z2590,Z2590⟩⟩,⟨⟨(R u71 Z328 71),Z3760,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,(R Z4823 u93 93),Z1103,Z1103⟩,⟨(R u7 Z1990 7),(R Z5546 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2751 117),(R (R Z7250 u28 28) u92 92),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z517 u43 43),Z4028,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u121 Z1276 121),(R Z5230 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2224 107),(R Z5664 u100 100),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u57 Z2940 57),(R Z7680 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4372 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u30 Z1609 30),(R Z5337 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5986,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3633,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,Z4665,Z917,Z917⟩,⟨Z1838,(R Z5453 u100 100),Z1838,Z1838⟩,⟨Z2629,Z6848,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z344 7),Z3827,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R Z4847 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2042,(R Z5575 u93 93),Z2042,Z2042⟩,⟨(R u126 Z2813 126),(R (R (R Z7357 u28 28) u92 92) u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z555,(R Z4207 u100 100),Z555,Z555⟩,⟨(R Z1363 u28 28),(R Z5251 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2254,(R Z5691 u100 100),Z2254,Z2254⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7745 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4412 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R Z5356 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2435,(R (R Z6194 u28 28) u92 92),Z2435,Z2435⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3425,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u78 Z798 78),(R Z4474 u100 100),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1736,Z5390,Z1736,Z1736⟩,⟨Z2481,(R (R Z6546 u28 28) u92 92),Z2481,Z2481⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3675,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1008 84),Z4777,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1919,(R Z5510 u93 93),Z1919,Z1919⟩,⟨Z2661,(R (R Z6995 u28 28) u92 92),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z430 65),Z3880,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1197,Z4901,Z1197,Z1197⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5603,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z2859,(R (R Z7524 u28 28) u92 92),Z2859,Z2859⟩⟩,⟨⟨(R Z597 u92 92),(R Z4267 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5285,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2294 u100 100),Z5750,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3071,(R Z7777 u104 104),Z3071,Z3071⟩⟩⟩,⟨⟨⟨Z35,Z3475,Z35,Z35⟩,⟨(R u65 Z851 65),(R Z4510 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1771,Z5411,Z1771,Z1771⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6682 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3729,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u117 Z1062 117),(R Z4799 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1968,(R (R Z5530 u93 93) u100 100),Z1968,Z1968⟩,⟨(R u84 Z2696 84),(R (R (R Z7132 u28 28) u92 92) u104 104),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z480,(R Z3995 u93 93),Z480,Z480⟩,⟨(R u84 Z1225 84),Z5209,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2183,Z5646,Z2183,Z2183⟩,⟨(R (R Z2900 u54 54) u64 64),Z7614,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4307,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1588,Z5322,Z1588,Z1588⟩,⟨(R Z2345 u125 125),Z5841,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7817,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3548,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z899,Z4624,Z899,Z899⟩,⟨Z1826,Z5436,Z1826,Z1826⟩,⟨Z2602,Z6814,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z332 71),Z3764,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,Z4828,Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R Z5559 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2761 117),(R (R Z7255 u28 28) u92 92),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u107 Z526 107),Z4040,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u30 Z1305 30),(R Z5235 u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u107 Z2230 107),(R Z5669 u100 100),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7693 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4380 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1640,Z5341,Z1640,Z1640⟩,⟨Z2411,Z6006,Z2411,Z2411⟩,Z3326⟩⟩,⟨⟨⟨Z163,Z3642,Z163,Z163⟩,⟨(R Z940 u20 20),Z4676,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1843,Z5468,Z1843,Z1843⟩,⟨Z2634,(R Z6858 u104 104),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z365 71),Z3831,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),Z4853,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2049,(R Z5580 u93 93),Z2049,Z2049⟩,⟨Z2825,(R (R Z7413 u28 28) u92 92),Z2825,Z2825⟩⟩,⟨⟨Z564,Z4224,Z564,Z564⟩,⟨Z1381,(R Z5256 u100 100),Z1381,Z1381⟩,⟨Z2258,(R Z5696 u100 100),Z2258,Z2258⟩,⟨(R u57 Z3019 57),(R (R (R Z7749 u28 28) u92 92) u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z765,(R Z4419 u93 93),Z765,Z765⟩,⟨(R u65 Z1700 65),(R Z5361 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2440 107),Z6226,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3386,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z780 u14 14),(R Z4424 u100 100),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1712,Z5367,Z1712,Z1712⟩,⟨Z2451,(R Z6382 u104 104),Z2451,Z2451⟩⟩,⟨⟨(R u84 Z181 84),Z3651,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z948 84),Z4692,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1894 u53 53),Z5491,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2644,Z6867,Z2644,Z2644⟩⟩,⟨⟨(R u1 Z389 1),Z3854,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),Z4865,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2055,(R Z5588 u100 100),Z2055,Z2055⟩,⟨Z2843,(R (R (R Z7448 u28 28) u92 92) u104 104),Z2843,Z2843⟩⟩,⟨⟨Z576,Z4236,Z576,Z576⟩,⟨(R Z1390 u92 92),Z5262,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2264 u43 43),(R Z5705 u100 100),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u57 Z3033 57),(R (R (R Z7754 u28 28) u92 92) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3439,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z804,(R Z4487 u100 100),Z804,Z804⟩,⟨Z1755,Z5397,Z1755,Z1755⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z6566 u28 28) u92 92),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩⟩,⟨⟨(R Z271 u14 14),Z3692,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R u84 Z1018 84) u92 92),Z4786,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1937,(R Z5516 u93 93),Z1937,Z1937⟩,⟨Z2668,(R Z7029 u104 104),Z2668,Z2668⟩⟩,⟨⟨Z456,Z3885,Z456,Z456⟩,⟨(R Z1208 u20 20),(R Z5196 u100 100),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2151,Z5614,Z2151,Z2151⟩,⟨(R u117 Z2865 117),(R (R Z7568 u28 28) u92 92),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R Z621 u14 14),Z4276,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5298,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5771,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3105,(R Z7789 u104 104),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,Z4535,Z864,Z864⟩,⟨(R u107 Z1802 107),(R (R Z5419 u93 93) u100 100),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2560,(R (R Z6738 u28 28) u92 92),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z320 71),Z3738,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,(R (R Z4814 u93 93) u100 100),Z1079,Z1079⟩,⟨(R Z1974 u104 104),(R Z5536 u93 93),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u84 Z2705 84),Z7145,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨Z486,Z4006,Z486,Z486⟩,⟨Z1235,(R Z5222 u93 93),Z1235,Z1235⟩,⟨(R u107 Z2216 107),(R Z5655 u100 100),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z2917,(R (R Z7645 u28 28) u92 92),Z2917,Z2917⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4316 u93 93),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1601 u93 93),(R (R Z5328 u93 93) u100 100),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u126 Z2382 126),Z5855,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7827,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z88,Z88⟩,⟨(R u84 Z905 84),Z4650,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1831,(R Z5443 u100 100),Z1831,Z1831⟩,⟨Z2611,(R (R Z6841 u28 28) u92 92),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z337 7),Z3782,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1126 u94 94),Z4836,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),(R Z5566 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7285 u104 104),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z540,Z4192,Z540,Z540⟩,⟨(R Z1339 u94 94),Z5242,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u107 Z2237 107),(R Z5682 u100 100),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u121 Z2955 121),(R (R (R Z7736 u28 28) u92 92) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4396 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5347,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u107 Z2428 107),(R (R Z6062 u28 28) u92 92),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3413,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u78 Z785 78),Z4448,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1724,Z5372,Z1724,Z1724⟩,⟨Z2463,Z6502,Z2463,Z2463⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3661,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,Z4728,Z969,Z969⟩,⟨(R u117 Z1900 117),Z5496,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2649,Z6879,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z415 65),Z3861,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),Z4884,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2093 57),(R Z5593 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2851 u53 53),(R (R Z7452 u28 28) u92 92),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z583,Z4255,Z583,Z583⟩,⟨(R u30 Z1450 30),Z5267,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u107 Z2271 107),Z5714,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u121 Z3048 121),(R (R (R Z7762 u28 28) u92 92) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3446,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R Z4494 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1759 u100 100),Z5402,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2509 57),Z6614,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u78 Z290 78),Z3708,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4791,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5521 u93 93) u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2674,Z7078,Z2674,Z2674⟩⟩,⟨⟨(R Z465 u14 14),Z3931,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u84 Z1215 84),Z5201,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5633,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2876,(R (R Z7590 u28 28) u92 92),Z2876,Z2876⟩⟩,⟨⟨Z638,Z4288,Z638,Z638⟩,⟨Z1560,(R Z5313 u93 93),Z1560,Z1560⟩,⟨Z2323,Z5777,Z2323,Z2323⟩,⟨(R (R Z3123 u92 92) u128 128),Z7801,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z887 u20 20),Z4571,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1819,(R Z5425 u93 93),Z1819,Z1819⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z6754 u28 28) u92 92),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z325 71),Z3757,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u30 Z1087 30),(R Z4819 u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1984 7),(R Z5543 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2746 117),(R (R Z7217 u28 28) u92 92),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z499,Z4023,Z499,Z499⟩,⟨(R u121 Z1265 121),(R Z5227 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 Z2221 107),(R Z5660 u100 100),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R Z2929 u104 104) u128 128),Z7658,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4342,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1605 u93 93),(R Z5333 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5954,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨(R Z3263 u125 125),(R Z7836 u104 104),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3616,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,Z4661,Z909,Z909⟩,⟨Z1835,(R Z5448 u100 100),Z1835,Z1835⟩,⟨Z2620,(R (R Z6845 u28 28) u92 92),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z341 7),Z3823,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R Z4842 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2036,(R Z5571 u93 93),Z2036,Z2036⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z7354 u28 28) u92 92),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z550,(R Z4200 u93 93),Z550,Z550⟩,⟨Z1355,(R Z5247 u100 100),Z1355,Z1355⟩,⟨(R u107 Z2241 107),(R Z5687 u100 100),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u121 Z2962 121),(R (R Z7742 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4403 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R Z5352 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2432 107),(R Z6150 u104 104),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3420,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u78 Z795 78),Z4467,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1732,Z5379,Z1732,Z1732⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6534 u28 28) u92 92),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3671,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1002 84),(R Z4772 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u117 Z1909 117),Z5507,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2658,(R (R Z6982 u28 28) u92 92),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z424 65),Z3866,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,Z4891,Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z5598,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2855 117),(R (R Z7502 u28 28) u92 92),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R Z593 u92 92),Z4263,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1461,Z5274,Z1461,Z1461⟩,⟨(R u107 Z2278 107),Z5740,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7769,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3470,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R Z4504 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,Z5407,Z1763,Z1763⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6646,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3715,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1049 u53 53),Z4796,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1957,(R (R Z5526 u93 93) u100 100),Z1957,Z1957⟩,⟨Z2683,(R (R Z7128 u28 28) u92 92),Z2683,Z2683⟩⟩,⟨⟨Z476,Z3988,Z476,Z476⟩,⟨(R u84 Z1221 84),Z5206,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2173,Z5640,Z2173,Z2173⟩,⟨Z2888,(R (R Z7594 u28 28) u92 92),Z2888,Z2888⟩⟩,⟨⟨(R u78 Z682 78),Z4296,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1584,Z5317,Z1584,Z1584⟩,⟨Z2336,Z5788,Z2336,Z2336⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7810 u104 104),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z894 84),Z4585,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1823,(R Z5431 u100 100),Z1823,Z1823⟩,⟨Z2596,Z6789,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z329 71),Z3761,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,(R Z4824 u93 93),Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R Z5548 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2755 117),(R (R (R Z7252 u28 28) u92 92) u104 104),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R Z518 u43 43),Z4030,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u121 Z1277 121),(R Z5232 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2225 107),(R Z5665 u100 100),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u57 Z2945 57),(R (R Z7689 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4374 u93 93) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,(R Z5338 u93 93),Z1614,Z1614⟩,⟨Z2401,(R (R Z5990 u28 28) u92 92),Z2401,Z2401⟩,Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3635,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z932,Z4666,Z932,Z932⟩,⟨Z1839,Z5454,Z1839,Z1839⟩,⟨Z2630,Z6849,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z361 71),Z3828,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R Z4848 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2044,(R Z5576 u93 93),Z2044,Z2044⟩,⟨(R u126 Z2815 126),(R (R Z7358 u28 28) u92 92),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z557,(R Z4208 u100 100),Z557,Z557⟩,⟨(R Z1364 u28 28),(R Z5252 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2255,(R Z5692 u100 100),Z2255,Z2255⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7746 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4415 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R Z5357 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2437,Z6202,Z2437,Z2437⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3427,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u78 Z799 78),(R Z4476 u100 100),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1738,Z5391,Z1738,Z1738⟩,⟨Z2487,(R (R (R Z6550 u28 28) u92 92) u104 104),Z2487,Z2487⟩⟩,⟨⟨Z247,Z3677,Z247,Z247⟩,⟨(R u84 Z1009 84),Z4781,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1924,(R Z5511 u93 93),Z1924,Z1924⟩,⟨Z2663,(R (R (R Z6996 u28 28) u92 92) u104 104),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z431 65),Z3881,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1203 u20 20),Z4903,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2126 121),Z5605,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2860,(R (R (R Z7526 u28 28) u92 92) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R Z598 u92 92),(R Z4268 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5286,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2295,Z5751,Z2295,Z2295⟩,⟨(R (R Z3092 u58 58) u64 64),Z7778,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z4525,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u43 43),Z5415,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2547 121),(R Z6686 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3732,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1070 u93 93),Z4800,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1969,(R (R Z5531 u93 93) u100 100),Z1969,Z1969⟩,⟨Z2697,(R (R Z7133 u28 28) u92 92),Z2697,Z2697⟩⟩,⟨⟨Z482,(R Z3996 u93 93),Z482,Z482⟩,⟨(R u84 Z1226 84),(R Z5210 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2185,Z5650,Z2185,Z2185⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7623 u104 104),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4308,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1589,Z5324,Z1589,Z1589⟩,⟨(R Z2346 u125 125),Z5842,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7818 u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3550,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z901 84),Z4628,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1827,Z5437,Z1827,Z1827⟩,⟨Z2605,(R (R Z6819 u28 28) u92 92),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z333 71),Z3775,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1118,Z4831,Z1118,Z1118⟩,⟨(R u7 Z1997 7),(R Z5560 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7267 u104 104),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u107 Z529 107),Z4042,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5236,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u107 Z2232 107),(R Z5670 u100 100),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 Z2949 121),(R (R Z7695 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4383 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5342,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R Z2422 u43 43),(R Z6010 u104 104),(R Z2422 u43 43),(R Z2422 u43 43)⟩,Z3328⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3644,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z942 u20 20),Z4682,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1844,Z5470,Z1844,Z1844⟩,⟨Z2635,Z6859,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z366 71),Z3833,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z4856,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2050,(R Z5584 u93 93),Z2050,Z2050⟩,⟨Z2830,(R Z7418 u104 104),Z2830,Z2830⟩⟩,⟨⟨(R Z569 u28 28),Z4228,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1384,(R Z5257 u100 100),Z1384,Z1384⟩,⟨Z2259,(R Z5697 u100 100),Z2259,Z2259⟩,⟨(R u57 Z3020 57),(R (R Z7750 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z768,(R Z4420 u93 93),Z768,Z768⟩,⟨(R u65 Z1701 65),(R Z5362 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2441,Z6286,Z2441,Z2441⟩,Z3380⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38414 ok38414)
