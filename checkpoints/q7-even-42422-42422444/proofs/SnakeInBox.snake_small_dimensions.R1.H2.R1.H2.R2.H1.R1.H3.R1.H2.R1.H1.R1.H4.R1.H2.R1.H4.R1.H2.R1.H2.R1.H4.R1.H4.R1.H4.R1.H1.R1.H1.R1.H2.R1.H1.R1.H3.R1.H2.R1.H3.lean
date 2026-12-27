import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s27894 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1671244) (lf 127555697705040) (lf 57349)) (node (lf 35738356244511) (lf 119858981978166) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826911) (lf 136355548954736) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 104457765601292) (lf 3285391) (lf 3285391))) (node (node (lf 14429905047) (lf 8264961085922410414108) (lf 14429905047) (lf 14429905047)) (node (lf 44535120453701) (lf 7822338327135587500096) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777063) (lf 1130512368859136032) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359031) (lf 101165002522644) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293661) (lf 123155772080156) (lf 53330676293661) (lf 53330676293661)) (node (lf 5302214727) (lf 8486529204579442917448) (lf 5302214727) (lf 5302214727)) (node (lf 7315742797) (lf 138003608223824) (lf 7315742797) (lf 7315742797)) (node (lf 3285391) (lf 104458571202586) (lf 3285391) (lf 3285391))) (node (node (lf 132504104607917) (lf 8412679162496524402732) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882133) (lf 8855446078252865290324) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023635) (lf 999873890375516168) (lf 2023635) (lf 2023635)) (node (lf 1409068) (lf 882796791798988838) (lf 1409068) (lf 1409068)))) (node (node (node (lf 188423) (lf 125358956118106) (lf 8560181070686570725444) (lf 188423)) (node (lf 1441187619047702576) (lf 8043645209526441345082) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 53332690018385) (lf 1130534357481406472) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293453) (lf 855775192826560524) (lf 3293453) (lf 3293453))) (node (node (lf 14564139157) (lf 7822284264148849655836) (lf 14564139157) (lf 14564139157)) (node (lf 57730333810761) (lf 8043744292016778559552) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 138000520839210) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 7010510428015306260502) (lf 3195205) (lf 3195205))) (node (node (lf 1491111) (lf 8412535047308448284716) (lf 1491111) (lf 1491111)) (node (lf 101553901350691461298487312) (lf 8412670172889455689804) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 15906676909) (lf 74772159496200) (lf 15906676909) (lf 15906676909)) (node (lf 3506553) (lf 1044953867785797658) (lf 3506553) (lf 3506553))) (node (node (lf 34638307680295) (lf 8855491092258906521644) (lf 34638307680295) (lf 34638307680295)) (node (lf 136903762043081) (lf 119861129461846) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986798647) (lf 7231979435594699227144) (lf 7986798647) (lf 7986798647)) (node (lf 105565599039546) (lf 891820483057057834) (lf 105565599039546) (lf 105565599039546)))) (node (node (node (lf 385055) (lf 128658296356966) (lf 1071965570347958342) (lf 385055)) (node (lf 5033746499) (lf 7896161328929044070458) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564909216) (lf 138003608223756) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162395) (lf 122058139484172) (lf 3162395) (lf 3162395))) (node (node (lf 10404369013426501148690) (lf 109961632350236) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8560262138234951729288) (lf 8634112159970596012096) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584161865) (lf 138000521052208) (lf 7584161865) (lf 7584161865)) (node (lf 3178833) (lf 101165807435802) (lf 3178833) (lf 3178833))) (node (node (lf 10994736881380318609451) (lf 7527136367765052981292) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 102762974726248130400518164) (lf 8412724216084984234060) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16108085478) (lf 675614715862499336) (lf 16108085478) (lf 16108085478)) (node (lf 105563585773596) (lf 7305793446681575456800) (lf 105563585773596) (lf 105563585773596))) (node (node (lf 9076653869361651925158) (lf 7896071254737473241142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 125358956118106) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153058410315055288) (lf 8781541966586139164680) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 109964048269376) (lf 882802289357127728) (lf 109964048269376) (lf 109964048269376)))) (node (node (node (lf 1812127763) (lf 7895981168451274506268) (lf 1812127763) (lf 1812127763)) (node (lf 125358017413317) (lf 8634103149472806371386) (lf 125358017413317) (lf 125358017413317)) (node (lf 13134604255219359170628) (lf 16844668954) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3326247) (lf 891794094777647124) (lf 3326247) (lf 3326247))) (node (node (lf 10738704532) (lf 8855392004271011168284) (lf 10738704532) (lf 10738704532)) (node (lf 51132727140421) (lf 8855392028460266979400) (lf 51132727140421) (lf 51132727140421)) (node (lf 1925227) (lf 138001460576318) (lf 1925227) (lf 1925227)) (node (lf 3490139) (lf 104457765732378) (lf 3490139) (lf 3490139))) (node (node (lf 7449485359) (lf 7896125292435443646508) (lf 7449485359) (lf 7449485359)) (node (lf 119311441748167) (lf 8043744303011894837332) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919587504) (lf 747672307753074696) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 100067101294636) (lf 828759099599880230) (lf 100067101294636) (lf 100067101294636))) (node (node (lf 34638576050203) (lf 8486421108292781178934) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321741) (lf 131956428636256) (lf 6510321741) (lf 6510321741)) (node (lf 2105595) (lf 855765297221763084) (lf 2105595) (lf 2105595)) (node (lf 123158724870216) (lf 1044939579503476798) (lf 123158724870216) (lf 123158724870216))))) (node (node (node (node (lf 548871) (lf 125358553464916) (lf 1044957171689521246) (lf 548871)) (node (lf 96111964126363120197550110) (lf 9150593966940080570422) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690001999) (lf 1130491476527284232) (lf 53332690001999) (lf 53332690001999)) (node (lf 3482023) (lf 118753161592844) (lf 3482023) (lf 3482023))) (node (node (lf 12416376981) (lf 7084387479601361141788) (lf 12416376981) (lf 12416376981)) (node (lf 48933703852103) (lf 8486421113790339317824) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526567) (lf 1130531060557086752) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359035) (lf 747680004065935382) (lf 3359035) (lf 3359035))) (node (node (lf 10625756967207516225552) (lf 126454307012636) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7449731143) (lf 125357748158536) (lf 7449731143) (lf 7449731143)) (node (lf 7584194605) (lf 1130531064717836382) (lf 7584194605) (lf 7584194605)) (node (lf 3441009) (lf 891820483057057818) (lf 3441009) (lf 3441009))) (node (node (lf 16107700401) (lf 8634058105779951190060) (lf 16107700401) (lf 16107700401)) (node (lf 53332287332425) (lf 8855464092651374805076) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056371) (lf 7305703361494888349704) (lf 2056371) (lf 2056371)) (node (lf 112162400469046) (lf 1071947978161864742) (lf 112162400469046) (lf 112162400469046)))) (node (node (node (lf 4899086345) (lf 136354072559706) (lf 999906875724660804) (lf 4899086345)) (node (lf 106115691389105) (lf 8633941019886220738618) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332287299617) (lf 137999446966284) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244303) (lf 12348375052) (lf 3244303) (lf 3244303))) (node (node (lf 828750302433935496) (lf 8412580074508629049372) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 119310502125765) (lf 8855401031261475225664) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584161895) (lf 138001863180330) (lf 7584161895) (lf 7584161895)) (node (lf 3227975) (lf 972878684648833046) (lf 3227975) (lf 3227975))) (node (node (lf 15436529831) (lf 7084387488397454164012) (lf 15436529831) (lf 15436529831)) (node (lf 6107603027) (lf 9150539935839179931724) (lf 6107603027) (lf 6107603027)) (node (lf 62129856929871) (lf 666607513386516488) (lf 62129856929871) (lf 62129856929871)) (node (lf 3375485) (lf 101165807517728) (lf 3375485) (lf 3375485))) (node (node (lf 11437512784544503578662) (lf 7084387493895012302902) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930389) (lf 123159664394326) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712130743) (lf 8191210127429340741640) (lf 16712130743) (lf 16712130743)) (node (lf 117660227125306) (lf 1071965570347876394) (lf 117660227125306) (lf 117660227125306)))) (node (node (node (lf 1140957193) (lf 131957099724906) (lf 118753162035274) (lf 1140957193)) (node (lf 55530505183301) (lf 8855392020763685584954) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181475939) (lf 1130494776001740822) (lf 7181475939) (lf 7181475939)) (node (lf 3293467) (lf 108857020432396) (lf 3293467) (lf 3293467))) (node (node (lf 51129505521691) (lf 8265060165114212745244) (lf 51129505521691) (lf 51129505521691)) (node (lf 58829979623499) (lf 136352327729216) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608659657) (lf 138001461477438) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342673) (lf 87966299193370) (lf 3342673) (lf 3342673))) (node (node (lf 59926672416811) (lf 8265006130714777223212) (lf 59926672416811) (lf 59926672416811)) (node (lf 990910679573217428) (lf 8486529206778466173004) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129856913457) (lf 720650709317664776) (lf 62129856913457) (lf 62129856913457)) (node (lf 117658213859356) (lf 891800692116209696) (lf 117658213859356) (lf 117658213859356))) (node (node (lf 9076653868811560468630) (lf 7527172402059630149686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584816600607743361050) (lf 128657491050586) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007723) (lf 999873890375827464) (lf 1007723) (lf 1007723)) (node (lf 116561118134336) (lf 1044931877553127472) (lf 116561118134336) (lf 116561118134336)))) (node (node (node (lf 46731190509587) (lf 8486276978811053899804) (lf 46731190509587) (lf 46731190509587)) (node (lf 56630687899719) (lf 126456320278586) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906709733) (lf 138001460477978) (lf 15906709733) (lf 15906709733)) (node (lf 3162411) (lf 1071938082556821524) (lf 3162411) (lf 3162411))) (node (node (lf 120957017759892) (lf 8412679153700431380508) (lf 120957017759892) (lf 120957017759892)) (node (lf 100344827939107644646129676) (lf 8412679177889687191624) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 59930564976683) (lf 1130531062570352702) (lf 59930564976683) (lf 59930564976683)) (node (lf 3440993) (lf 118753161723930) (lf 3440993) (lf 3440993))) (node (node (lf 4228243495) (lf 8486421102795223040044) (lf 4228243495) (lf 4228243495)) (node (lf 119311441649815) (lf 8855401042256591503444) (lf 119311441649815) (lf 119311441649815)) (node (lf 974965) (lf 7305658325498614562824) (lf 974965) (lf 974965)) (node (lf 109962706092076) (lf 101166210433062) (lf 109962706092076) (lf 109962706092076))) (node (node (lf 137451705688242) (lf 8265096208204882935862) (lf 137451705688242) (lf 137451705688242)) (node (lf 6241755165) (lf 8855491123045232099428) (lf 6241755165) (lf 6241755165)) (node (lf 2105565) (lf 81369229328396) (lf 2105565) (lf 2105565)) (node (lf 131954818023496) (lf 107764488208452) (lf 131954818023496) (lf 131954818023496))))) (node (node (node (node (lf 9518817198302440767492) (lf 136353669906516) (lf 8560172060188781084734) (lf 9518817198302440767492)) (node (lf 105565935583414) (lf 126456051843126) (lf 105565935583414) (lf 105565935583414)) (node (lf 12913148743045081579550) (lf 138001058430984) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211529) (lf 882793492458504204) (lf 3211529) (lf 3211529))) (node (node (lf 14563942551) (lf 8043618171436002656284) (lf 14563942551) (lf 14563942551)) (node (lf 48933166964745) (lf 7896161332227578953792) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143297191) (lf 101166210834470) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277119) (lf 1044917583901573142) (lf 3277119) (lf 3277119))) (node (node (lf 15101075617) (lf 136349911810076) (lf 15101075617) (lf 15101075617)) (node (lf 62127843434569) (lf 9150639012831959007304) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177963) (lf 74768535617544) (lf 16175177963) (lf 16175177963)) (node (lf 3391859) (lf 108857020432410) (lf 3391859) (lf 3391859))) (node (node (lf 1499315) (lf 8855446056262632734764) (lf 1499315) (lf 1499315)) (node (lf 12691900407449987498056) (lf 126458065109076) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1126035161941164210) (lf 882806691161735176) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 123157516910646) (lf 96761989693482) (lf 123157516910646) (lf 123157516910646)))) (node (node (node (lf 42334217707533) (lf 128657893703776) (lf 8781623064364780814404) (lf 42334217707533)) (node (lf 106115288670369) (lf 109963645616186) (lf 106115288670369) (lf 106115288670369)) (node (lf 12986944727638820388896) (lf 16844668940) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3178773) (lf 5369053196) (lf 3178773) (lf 3178773))) (node (node (lf 972878685320413320) (lf 105563585773596) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 119310502125705) (lf 119859653066816) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642341) (lf 138003205521450) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162443) (lf 882787995705966614) (lf 3162443) (lf 3162443))) (node (node (lf 7046832137) (lf 8043618180232095678508) (lf 7046832137) (lf 7046832137)) (node (lf 14698586323) (lf 8412679180088710447180) (lf 14698586323) (lf 14698586323)) (node (lf 13503521126143666798638) (lf 666607516607741960) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3473789) (lf 8560081971703559094304) (lf 3473789) (lf 3473789))) (node (node (lf 105015777091751) (lf 8264979114614571089974) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930377) (lf 8855491115348650704982) (lf 136904298930377) (lf 136904298930377)) (node (lf 2039929) (lf 7969876220142187741192) (lf 2039929) (lf 2039929)) (node (lf 125356808634426) (lf 1044953867785797674) (lf 125356808634426) (lf 125356808634426)))) (node (node (node (lf 2214731785) (lf 1966192) (lf 1044953867785797706) (lf 2214731785)) (node (lf 97926681079912863791333380) (lf 117660227125306) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772475619) (lf 1130512368188047382) (lf 15772475619) (lf 15772475619)) (node (lf 3178785) (lf 118753162035212) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 9150503880653881835548) (lf 18143888187405) (lf 18143888187405)) (node (lf 12175328513094859710530) (lf 8265060189303468556360) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 136905372803301) (lf 12349038672) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473749) (lf 101166210138138) (lf 3473749) (lf 3473749))) (node (node (lf 90673421238059478307651596) (lf 8855301941074556616748) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1761367) (lf 8634112166567665778764) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510992432) (lf 855758700152045576) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 125354795368476) (lf 1071944679626981408) (lf 125354795368476) (lf 125354795368476))) (node (node (lf 12953526455) (lf 8265042165009354391606) (lf 12953526455) (lf 12953526455)) (node (lf 137453719216338) (lf 8634103170363527299168) (lf 137453719216338) (lf 137453719216338)) (node (lf 2056411) (lf 8781650052977196253192) (lf 2056411) (lf 2056411)) (node (lf 126456722931776) (lf 8560262124484747264048) (lf 126456722931776) (lf 126456722931776)))) (node (node (node (lf 14295474325) (lf 94568469331996) (lf 14295474325) (lf 14295474325)) (node (lf 98531217821735768159698950) (lf 136351925076026) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616135) (lf 138003205521434) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309867) (lf 720657309608706068) (lf 3309867) (lf 3309867))) (node (node (lf 6375612447) (lf 8265123215508996046876) (lf 6375612447) (lf 6375612447)) (node (lf 15839371460) (lf 117661166649416) (lf 15839371460) (lf 15839371460)) (node (lf 109412288176133265261609002) (lf 138001997496390) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424613) (lf 1044931877552914458) (lf 3424613) (lf 3424613))) (node (node (lf 4362477615) (lf 7896161321232462676012) (lf 4362477615) (lf 4362477615)) (node (lf 8191327264458147414166) (lf 8412697198885266473044) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007715) (lf 8191102041038283653128) (lf 1007715) (lf 1007715)) (node (lf 119858310889516) (lf 1044936279760633894) (lf 119858310889516) (lf 119858310889516))) (node (node (lf 4094124077) (lf 9150539923744552026166) (lf 4094124077) (lf 4094124077)) (node (lf 14832853149) (lf 131956697071716) (lf 14832853149) (lf 14832853149)) (node (lf 17249018081) (lf 1071938082556772364) (lf 17249018081) (lf 17249018081)) (node (lf 119860458373196) (lf 972886383511928902) (lf 119860458373196) (lf 119860458373196))))) (node (node (node (node (lf 1409392645) (lf 128657222615126) (lf 891820483325509700) (lf 1409392645)) (node (lf 12819316918) (lf 7379562422871689527354) (lf 12819316918) (lf 12819316918)) (node (lf 15034212570) (lf 137997836697608) (lf 15034212570) (lf 15034212570)) (node (lf 3178765) (lf 1071944679626637324) (lf 3178765) (lf 3178765))) (node (node (lf 10805747849) (lf 8855274910680699322396) (lf 10805747849) (lf 10805747849)) (node (lf 44535120437257) (lf 8486457142587358347328) (lf 44535120437257) (lf 44535120437257)) (node (lf 8781695141208057757862) (lf 137999849963558) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440961) (lf 8191075027137100775446) (lf 3440961) (lf 3440961))) (node (node (lf 1867948) (lf 7822239236948668891180) (lf 1867948) (lf 1867948)) (node (lf 62127843418129) (lf 136352864600136) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177957) (lf 855758700151930888) (lf 16175177957) (lf 16175177957)) (node (lf 3408249) (lf 118753161986074) (lf 3408249) (lf 3408249))) (node (node (lf 1466517) (lf 8855464070661142249516) (lf 1466517) (lf 1466517)) (node (lf 14564384981) (lf 136353669906516) (lf 14564384981) (lf 14564384981)) (node (lf 8121147495) (lf 972878683709308936) (lf 8121147495) (lf 8121147495)) (node (lf 131953610063926) (lf 118759604551722) (lf 131953610063926) (lf 131953610063926)))) (node (node (node (lf 9887797121270329483268) (lf 128658162139236) (lf 1071965570347909190) (lf 9887797121270329483268)) (node (lf 1153027620231053472) (lf 8412634134196832010298) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1153045214564942040) (lf 138001460477964) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211543) (lf 107764488110092) (lf 3211543) (lf 3211543))) (node (node (lf 50031738740763) (lf 8043681221830785957916) (lf 50031738740763) (lf 50031738740763)) (node (lf 128106595131529) (lf 9150593972437638709312) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121032805) (lf 101166881923120) (lf 8121032805) (lf 8121032805)) (node (lf 3293515) (lf 972859988790296598) (lf 3293515) (lf 3293515))) (node (node (lf 58827831894059) (lf 8633913990591875072044) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933972254741) (lf 117661435084876) (lf 48933972254741) (lf 48933972254741)) (node (lf 131957436268774) (lf 675614713715015688) (lf 131957436268774) (lf 131957436268774)) (node (lf 12482723847) (lf 972878685319921696) (lf 12482723847) (lf 12482723847))) (node (node (lf 105015642841239) (lf 102266795671606) (lf 105015642841239) (lf 105015642841239)) (node (lf 9150593986187843240136) (lf 8412724223781565628506) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 1693419988130267224) (lf 891787498379329544) (lf 1693419988130267224) (lf 1693419988130267224)) (node (lf 136351925076026) (lf 1044936280431722544) (lf 136351925076026) (lf 136351925076026)))) (node (node (node (lf 5436088337) (lf 7084324429206577840156) (lf 8560289168072744091736) (lf 5436088337)) (node (lf 125908377215173) (lf 8412724206189379584058) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930162520133) (lf 1130534358420930582) (lf 59930162520133) (lf 59930162520133)) (node (lf 3326241) (lf 1071975465952673804) (lf 3326241) (lf 3326241))) (node (node (lf 85837127663781805736280084) (lf 8265096193911231774748) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 44535388921925) (lf 7896161336625625464904) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117024664621465828) (lf 138004280049768) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178841) (lf 91264834125850) (lf 3178841) (lf 3178841))) (node (node (lf 15839133869) (lf 8265042159511796252716) (lf 15839133869) (lf 15839133869)) (node (lf 52232641372183) (lf 128656551526476) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192074417) (lf 74772159610888) (lf 132507192074417) (lf 132507192074417)) (node (lf 136349911810076) (lf 855775192826593318) (lf 136349911810076) (lf 136349911810076))) (node (node (lf 16711688377) (lf 7896125297933001785398) (lf 16711688377) (lf 16711688377)) (node (lf 6241869909) (lf 126458870415456) (lf 6241869909) (lf 6241869909)) (node (lf 893021) (lf 747678904554258444) (lf 893021) (lf 893021)) (node (lf 1572928) (lf 104465953275966) (lf 1572928) (lf 1572928)))) (node (node (node (lf 10256632915856606773254) (lf 7527091322972686172188) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 126458200129735) (lf 8265042170506912530496) (lf 126458200129735) (lf 126458200129735)) (node (lf 108203214782563847118798886) (lf 1130494776672829472) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440941) (lf 747678906970325012) (lf 3440941) (lf 3440941))) (node (node (lf 4228112407) (lf 8412724189696705167388) (lf 4228112407) (lf 4228112407)) (node (lf 5436465227) (lf 8634085142770878251080) (lf 5436465227) (lf 5436465227)) (node (lf 137454927306978) (lf 16844980298) (lf 137454927306978) (lf 137454927306978)) (node (lf 3539303) (lf 118759604551706) (lf 3539303) (lf 3539303))) (node (node (lf 62126769446957) (lf 8855392013067104190508) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798001593970114710) (lf 119860995244116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 679987) (lf 882780298319052808) (lf 679987) (lf 679987)) (node (lf 128654404042796) (lf 7969849215037097885734) (lf 128654404042796) (lf 128654404042796))) (node (node (lf 4094009373) (lf 8412679167994082541622) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 136354877866086) (lf 14832804045) (lf 14832804045)) (node (lf 17248821441) (lf 1044917583901540364) (lf 17248821441) (lf 17248821441)) (node (lf 128656551526476) (lf 118759604551754) (lf 128656551526476) (lf 128656551526476)))))) (node (node (node (node (node (lf 155653) (lf 117661971955796) (lf 130854232637520) (lf 155653)) (node (lf 35738356211743) (lf 8412724203990356328502) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690034775) (lf 16845283402) (lf 53332690034775) (lf 53332690034775)) (node (lf 3318163) (lf 108856348983308) (lf 3318163) (lf 3318163))) (node (node (lf 14362787991) (lf 8412535038512355262492) (lf 14362787991) (lf 14362787991)) (node (lf 48933166964805) (lf 7896125303430559924288) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805324288167) (lf 137999447310368) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408183) (lf 972878684514615316) (lf 3408183) (lf 3408183))) (node (node (lf 53330676293649) (lf 8634103132980131954716) (lf 53330676293649) (lf 53330676293649)) (node (lf 6375989323) (lf 8634103157169387765832) (lf 6375989323) (lf 6375989323)) (node (lf 7315742765) (lf 138004279394384) (lf 7315742765) (lf 7315742765)) (node (lf 3309935) (lf 972881979022753818) (lf 3309935) (lf 3309935))) (node (node (lf 12886352044) (lf 8855401020266358947884) (lf 12886352044) (lf 12886352044)) (node (lf 53332287348809) (lf 9150593983432754987092) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023603) (lf 1044909887320309768) (lf 2023603) (lf 2023603)) (node (lf 102266795671606) (lf 891803990651093030) (lf 102266795671606) (lf 102266795671606)))) (node (node (node (lf 319495) (lf 126458467762266) (lf 8781541999571487998020) (lf 319495)) (node (lf 1441187619047702560) (lf 8265006138411358617658) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 53332690018337) (lf 137998641561612) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326221) (lf 891803990382395404) (lf 3326221) (lf 3326221))) (node (node (lf 12416458889) (lf 7896071240443822080028) (lf 12416458889) (lf 12416458889)) (node (lf 48933703852041) (lf 8265105220901695832128) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500755045) (lf 12348989482) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227973) (lf 792716001010860054) (lf 3227973) (lf 3227973))) (node (node (lf 1884327) (lf 8633895976193365557292) (lf 1884327) (lf 1884327)) (node (lf 101553901350691461298454544) (lf 8486457149184428113996) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 15906480301) (lf 999873890375270408) (lf 15906480301) (lf 15906480301)) (node (lf 3539321) (lf 1071975465952673818) (lf 3539321) (lf 3539321))) (node (node (lf 30239992635415) (lf 128654404042796) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384969) (lf 8412724221582542372950) (lf 14564384969) (lf 14564384969)) (node (lf 7986667575) (lf 855758700957646856) (lf 7986667575) (lf 7986667575)) (node (lf 109963645616186) (lf 108857020432426) (lf 109963645616186) (lf 109963645616186)))) (node (node (node (lf 647199) (lf 131956831289446) (lf 8191327255104513048646) (lf 647199)) (node (lf 5570617411) (lf 8265096210403906191418) (lf 5570617411) (lf 5570617411)) (node (lf 1153045214430691488) (lf 137998641610772) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3195163) (lf 127555697704972) (lf 3195163) (lf 3195163))) (node (node (lf 1286173) (lf 7822338307344378200092) (lf 1286173) (lf 1286173)) (node (lf 1044953874296258696) (lf 126456722931776) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8121032777) (lf 138000521101360) (lf 8121032777) (lf 8121032777)) (node (lf 3211601) (lf 855771894291628058) (lf 3211601) (lf 3211601))) (node (node (lf 10994736881380318601250) (lf 7822284272944942678060) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 121510330785941) (lf 8634085144969901506636) (lf 121510330785941) (lf 121510330785941)) (node (lf 16040935654) (lf 675614716265152520) (lf 16040935654) (lf 16040935654)) (node (lf 109961632350236) (lf 882793492861452320) (lf 109961632350236) (lf 109961632350236))) (node (node (lf 9076653869361651925142) (lf 8265006136212335362102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961290) (lf 8634112174264247173210) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1121531562716496056) (lf 74772160004104) (lf 1121531562716496056) (lf 1121531562716496056)) (node (lf 918839882200645639) (lf 891809488611885104) (lf 918839882200645639) (lf 918839882200645639)))) (node (node (node (lf 5570224147) (lf 8043555121041219354652) (lf 5570224147) (lf 5570224147)) (node (lf 125358554284229) (lf 8855464078357723643962) (lf 125358554284229) (lf 125358554284229)) (node (lf 13134604257418382426180) (lf 138000520839194) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3408169) (lf 81368826724372) (lf 3408169) (lf 3408169))) (node (node (lf 120957017759892) (lf 9150539909450900865052) (lf 120957017759892) (lf 120957017759892)) (node (lf 44535388872717) (lf 9150539933640156676168) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030211084363) (lf 138001460625470) (lf 61030211084363) (lf 61030211084363)) (node (lf 3277151) (lf 108856349114394) (lf 3277151) (lf 3277151))) (node (node (lf 3154468903) (lf 8043699245025388494892) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881991) (lf 8265105231896812109908) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153054011731837104) (lf 828753600028393480) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 102266124582956) (lf 7305703377987562766374) (lf 102266124582956) (lf 102266124582956))) (node (node (lf 94905178124558541550665770) (lf 8855355989767643299894) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321693) (lf 136354475212896) (lf 6510321693) (lf 6510321693)) (node (lf 2056429) (lf 882786895388639244) (lf 2056429) (lf 2056429)) (node (lf 125357748158536) (lf 1071961177267748926) (lf 125357748158536) (lf 125357748158536))))) (node (node (node (node (lf 286739) (lf 126458065109076) (lf 1071978769453793374) (lf 286739)) (node (lf 11732417495893935505438) (lf 123157516910646) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690001951) (lf 1130494775062216712) (lf 53332690001951) (lf 53332690001951)) (node (lf 3514795) (lf 130849265893388) (lf 3514795) (lf 3514795))) (node (node (lf 14563860629) (lf 7527109337371195686940) (lf 14563860629) (lf 14563860629)) (node (lf 57729796874311) (lf 8633995066380284166208) (lf 57729796874311) (lf 57729796874311)) (node (lf 127008828350631) (lf 1130534359092019232) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391803) (lf 101165136298006) (lf 3391803) (lf 3391803))) (node (node (lf 12953329821) (lf 8855491083462813499420) (lf 12953329821) (lf 12953329821)) (node (lf 7449862223) (lf 9150620998433449492552) (lf 7449862223) (lf 7449862223)) (node (lf 7315693645) (lf 1130534363252768862) (lf 7315693645) (lf 7315693645)) (node (lf 3457393) (lf 107757508788250) (lf 3457393) (lf 3457393))) (node (node (lf 131954281685164) (lf 119858310889516) (lf 131954281685164) (lf 131954281685164)) (node (lf 66526963769429) (lf 125358553464916) (lf 66526963769429) (lf 66526963769429)) (node (lf 1859795) (lf 792708306576998408) (lf 1859795) (lf 1859795)) (node (lf 116560447045686) (lf 8560262118987189125158) (lf 116560447045686) (lf 116560447045686)))) (node (node (node (lf 9740205138888510980100) (lf 1785946) (lf 1044942872669454404) (lf 9740205138888510980100)) (node (lf 106115691389089) (lf 8855301948771138011194) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944728738600517712) (lf 91267317153804) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260687) (lf 107756703268876) (lf 3260687) (lf 3260687))) (node (node (lf 972878685320429716) (lf 8486367050803601473564) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 128106595147973) (lf 117660629778496) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500755017) (lf 138001997414442) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260743) (lf 1044936278686892054) (lf 3260743) (lf 3260743))) (node (node (lf 3288653833) (lf 7379535393577343860780) (lf 3288653833) (lf 3288653833)) (node (lf 6107619411) (lf 116561923440716) (lf 6107619411) (lf 6107619411)) (node (lf 62129856929839) (lf 5903624711100845686792) (lf 62129856929839) (lf 62129856929839)) (node (lf 3391869) (lf 891800691847544864) (lf 3391869) (lf 3391869))) (node (node (lf 11437512784544503578646) (lf 7527109351664846848054) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272277) (lf 8634103164865969160278) (lf 15101272277) (lf 15101272277)) (node (lf 16577781975) (lf 7305793433487435923464) (lf 16577781975) (lf 16577781975)) (node (lf 119859250413626) (lf 118753161986090) (lf 119859250413626) (lf 119859250413626)))) (node (node (node (lf 2214731789) (lf 136355146301546) (lf 122052099571786) (lf 2214731789)) (node (lf 55531042054213) (lf 116560715481146) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 137998775959574) (lf 7181492323) (lf 7181492323)) (node (lf 3391773) (lf 1044943972181000204) (lf 3391773) (lf 3391773))) (node (node (lf 15944730714125) (lf 8412634117704157593628) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829979639883) (lf 7822338331533634011208) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803303) (lf 138001998348358) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375445) (lf 972865486348091418) (lf 3375445) (lf 3375445))) (node (node (lf 59926403964941) (lf 8412580083304722071596) (lf 59926403964941) (lf 59926403964941)) (node (lf 972894631594852500) (lf 8634103159368411021388) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 62129856716849) (lf 747672307484540936) (lf 62129856716849) (lf 62129856716849)) (node (lf 119857237147676) (lf 891800692518862880) (lf 119857237147676) (lf 119857237147676))) (node (node (lf 12953526455) (lf 7822320307239519846454) (lf 12953526455) (lf 12953526455)) (node (lf 122610379350227) (lf 131956025983066) (lf 122610379350227) (lf 122610379350227)) (node (lf 1007707) (lf 1044909887320621064) (lf 1007707) (lf 1007707)) (node (lf 119859653066816) (lf 972874282441506864) (lf 119859653066816) (lf 119859653066816)))) (node (node (node (lf 46731190509573) (lf 8633850931400998748188) (lf 46731190509573) (lf 46731190509573)) (node (lf 98530627489893313900199942) (lf 8855491099955487916090) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241477) (lf 138001997414426) (lf 15638241477) (lf 15638241477)) (node (lf 3195179) (lf 828750302298767380) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 8634040082585348653084) (lf 2214846491) (lf 2214846491)) (node (lf 100344827939109294114897932) (lf 8634040106774604464200) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 61030076801067) (lf 1130534361105285182) (lf 61030076801067) (lf 61030076801067)) (node (lf 3490145) (lf 101166881308698) (lf 3490145) (lf 3490145))) (node (node (lf 7449468967) (lf 8633995055385167888428) (lf 7449468967) (lf 7449468967)) (node (lf 122609976631447) (lf 9150548947436481200212) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007735) (lf 747672309900558344) (lf 1007735) (lf 1007735)) (node (lf 112161729380396) (lf 101166210482214) (lf 112161729380396) (lf 112161729380396))) (node (node (lf 16778772667) (lf 8412670160794827784246) (lf 16778772667) (lf 16778772667)) (node (lf 15101305051) (lf 9150639028225121796196) (lf 15101305051) (lf 15101305051)) (node (lf 1941725) (lf 972858889278226444) (lf 1941725) (lf 1941725)) (node (lf 136352864600136) (lf 972885284000301124) (lf 136352864600136) (lf 136352864600136))))) (node (node (node (node (lf 872488965) (lf 1736788) (lf 8560181067388035842110) (lf 872488965)) (node (lf 105565935583414) (lf 128655075131446) (lf 105565935583414) (lf 105565935583414)) (node (lf 123710025195735) (lf 1130507969201946632) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227913) (lf 891800691847462924) (lf 3227913) (lf 3227913))) (node (node (lf 12416376969) (lf 8264979100320919928860) (lf 12416376969) (lf 12416376969)) (node (lf 57729259986953) (lf 8043735284817523802176) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805189808295) (lf 138001058676774) (lf 135805189808295) (lf 135805189808295)) (node (lf 3350935) (lf 1071939182068449302) (lf 3350935) (lf 3350935))) (node (node (lf 123158188531868) (lf 6863008545114027376684) (lf 123158188531868) (lf 123158188531868)) (node (lf 53331750395977) (lf 128656283091016) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906726117) (lf 720650709317550088) (lf 15906726117) (lf 15906726117)) (node (lf 3506547) (lf 1044943972181000218) (lf 3506547) (lf 3506547))) (node (node (lf 1532083) (lf 9150593961442522431532) (lf 1532083) (lf 1532083)) (node (lf 123709622509781) (lf 8855491114249139077204) (lf 123709622509781) (lf 123709622509781)) (node (lf 991349) (lf 891813890416492552) (lf 991349) (lf 991349)) (node (lf 125356540198966) (lf 96762392346666) (lf 125356540198966) (lf 125356540198966)))) (node (node (node (lf 42334217805837) (lf 136354475212896) (lf 108857020465222) (lf 42334217805837)) (node (lf 141300197630113) (lf 7822338323837052616762) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025212065) (lf 96765278027788) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195157) (lf 118753161723916) (lf 3195157) (lf 3195157))) (node (node (lf 32437673631771) (lf 7527172387765978988572) (lf 32437673631771) (lf 32437673631771)) (node (lf 128106595147913) (lf 8412724209487914467392) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129454227529) (lf 138003608223786) (lf 62129454227529) (lf 62129454227529)) (node (lf 3195211) (lf 7969876227838769135638) (lf 3195211) (lf 3195211))) (node (node (lf 162734700625958) (lf 8264979109117012951084) (lf 162734700625958) (lf 162734700625958)) (node (lf 14698602707) (lf 8634040108973627719756) (lf 14698602707) (lf 14698602707)) (node (lf 13503521126143398363182) (lf 8191020976244990836744) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 3506557) (lf 8781442900588476366880) (lf 3506557) (lf 3506557))) (node (node (lf 105015777091735) (lf 8412553067204515938358) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272265) (lf 128657222615126) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466164312) (lf 8191237149027105013768) (lf 13872496543863466164312) (lf 13872496543863466164312)) (node (lf 126456320278586) (lf 855785096081817648) (lf 126456320278586) (lf 126456320278586)))) (node (node (node (lf 3288473609) (lf 2031736) (lf 1071975465952673866) (lf 3288473609)) (node (lf 97926681115941660810297348) (lf 8265123232001670463546) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 137998776221718) (lf 1876069) (lf 1876069)) (node (lf 3211553) (lf 127550328799244) (lf 3211553) (lf 3211553))) (node (node (lf 33537319477261) (lf 112160655638556) (lf 33537319477261) (lf 33537319477261)) (node (lf 12175328519692063703115) (lf 8633995070778330677320) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 132506789388489) (lf 16845832272) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490133) (lf 855775192826560538) (lf 3490133) (lf 3490133))) (node (node (lf 11068532865973856059404) (lf 105564659515436) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 52232775721031) (lf 126457528238156) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312605488510795824) (lf 882780298318921736) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 126454307012636) (lf 1044923081460154400) (lf 126454307012636) (lf 126454307012636))) (node (node (lf 136902151184567) (lf 9150485880549023481910) (lf 136902151184567) (lf 136902151184567)) (node (lf 137453853434066) (lf 8855464099248444571744) (lf 137453853434066) (lf 137453853434066)) (node (lf 2056379) (lf 675621309442588684) (lf 2056379) (lf 2056379)) (node (lf 128655746220096) (lf 8781623053369664536624) (lf 128655746220096) (lf 128655746220096)))) (node (node (node (lf 1745045) (lf 6863008536317934354460) (lf 1745045) (lf 1745045)) (node (lf 127008023060679) (lf 7527172407557188288576) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029942616103) (lf 138003608223770) (lf 61029942616103) (lf 61029942616103)) (node (lf 3326251) (lf 747678904822841364) (lf 3326251) (lf 3326251))) (node (node (lf 2080595991) (lf 8412697168098940895260) (lf 2080595991) (lf 2080595991)) (node (lf 15839494349) (lf 8634058121173113978952) (lf 15839494349) (lf 15839494349)) (node (lf 1126030764565946594) (lf 1130525565549002822) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3457381) (lf 104465953177626) (lf 3457381) (lf 3457381))) (node (node (lf 62126769446959) (lf 8265096202707324796972) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002144061571222) (lf 8486484175180238897236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007699) (lf 8781397851398063046664) (lf 1007699) (lf 1007699)) (node (lf 123156845821996) (lf 1071957877524906022) (lf 123156845821996) (lf 123156845821996))) (node (node (lf 4094124061) (lf 116560447045686) (lf 4094124061) (lf 4094124061)) (node (lf 15101305045) (lf 136354743648356) (lf 15101305045) (lf 15101305045)) (node (lf 17249018049) (lf 882787994900283404) (lf 17249018049) (lf 17249018049)) (node (lf 123158993305676) (lf 1044943977549987910) (lf 123158993305676) (lf 123158993305676))))) (node (node (node (node (lf 4630618117) (lf 131955757547606) (lf 891820483728162884) (lf 4630618117)) (node (lf 1581121) (lf 7527136375461634375738) (lf 1581121) (lf 1581121)) (node (lf 15034212566) (lf 137997836746760) (lf 15034212566) (lf 15034212566)) (node (lf 3195149) (lf 91262283989004) (lf 3195149) (lf 3195149))) (node (node (lf 14563942549) (lf 102265050841116) (lf 14563942549) (lf 14563942549)) (node (lf 57730333745221) (lf 8855392024062220468288) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076843046387410583718) (lf 137999850012710) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522881) (lf 8560009908611962896406) (lf 3522881) (lf 3522881))) (node (node (lf 1368103) (lf 7896026213243641315372) (lf 1368103) (lf 1368103)) (node (lf 62128917192777) (lf 7896161338824648720460) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177933) (lf 882780298318807048) (lf 16175177933) (lf 16175177933)) (node (lf 3424633) (lf 118753162035226) (lf 3424633) (lf 3424633))) (node (node (lf 1515669) (lf 125355869110316) (lf 1515669) (lf 1515669)) (node (lf 123709622509769) (lf 8265123247394833252438) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147479) (lf 999900281473581064) (lf 8121147479) (lf 8121147479)) (node (lf 136351656640566) (lf 122058139484202) (lf 136351656640566) (lf 136351656640566)))) (node (node (node (lf 9887797121271134814221) (lf 131956697071716) (lf 972886377069412422) (lf 9887797121271134814221)) (node (lf 1153027619828400288) (lf 8486421110491804434490) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1013431976714764448) (lf 138001997414412) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227927) (lf 12348637196) (lf 3227927) (lf 3227927))) (node (node (lf 50031738707987) (lf 8265042150715703230492) (lf 50031738707987) (lf 50031738707987)) (node (lf 128107668906121) (lf 123158187999296) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047258185) (lf 138001058758704) (lf 7047258185) (lf 7047258185)) (node (lf 3391821) (lf 972859988790345750) (lf 3391821) (lf 3391821))) (node (node (lf 58827831861283) (lf 8855274919476792344620) (lf 58827831861283) (lf 58827831861283)) (node (lf 102762974726248130400632900) (lf 8412697194487219961932) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 131957436268774) (lf 7010438362724686807048) (lf 131957436268774) (lf 131957436268774)) (node (lf 94568469331996) (lf 999900283084193824) (lf 94568469331996) (lf 94568469331996))) (node (node (lf 105015642742935) (lf 7379562420672666271798) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 8634085152666482901082) (lf 1794139) (lf 1794139)) (node (lf 136905775456473) (lf 7969885227341442498568) (lf 136905775456473) (lf 136905775456473)) (node (lf 12482723847) (lf 1071957878195994672) (lf 12482723847) (lf 12482723847)))) (node (node (node (lf 5436219409) (lf 7379472334386467536924) (lf 8781695132953935151192) (lf 5436219409)) (node (lf 125908377247941) (lf 8634085135074296856634) (lf 125908377247941) (lf 125908377247941)) (node (lf 59930430971973) (lf 137999446966298) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162407) (lf 81366679240724) (lf 3162407) (lf 3162407))) (node (node (lf 85837127663781805736280076) (lf 8412670146501176623132) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535388921869) (lf 8043735289215570313288) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080992019110461640) (lf 138004682702958) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342681) (lf 1044926379994693658) (lf 3342681) (lf 3342681))) (node (node (lf 3288719403) (lf 8633977040986658373676) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 9150666036628746534988) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303419363505) (lf 999873890375385096) (lf 141303419363505) (lf 141303419363505)) (node (lf 10469212167) (lf 891803990382428198) (lf 10469212167) (lf 10469212167))) (node (node (lf 2039993) (lf 8043699250522946633782) (lf 2039993) (lf 2039993)) (node (lf 6241869901) (lf 8855491120846208843872) (lf 6241869901) (lf 6241869901)) (node (lf 892989) (lf 81366679191564) (lf 892989) (lf 892989)) (node (lf 112163608428616) (lf 104465953325118) (lf 112163608428616) (lf 112163608428616)))) (node (node (node (lf 10256777031044682629126) (lf 7822239228152575868956) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 126458200129735) (lf 8855337980866691924032) (lf 126458200129735) (lf 126458200129735)) (node (lf 108203214755541699262988326) (lf 137999447048224) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457325) (lf 792714901499232276) (lf 3457325) (lf 3457325))) (node (node (lf 6375596055) (lf 8486511165991677591580) (lf 6375596055) (lf 6375596055)) (node (lf 5436465223) (lf 8855446071655795523656) (lf 5436465223) (lf 5436465223)) (node (lf 1941613) (lf 138003608223818) (lf 1941613) (lf 1941613)) (node (lf 3359083) (lf 122058139484186) (lf 3359083) (lf 3359083))) (node (node (lf 4362477585) (lf 9150539918246993887276) (lf 4362477585) (lf 4362477585)) (node (lf 1777753) (lf 8412724220483030745172) (lf 1777753) (lf 1777753)) (node (lf 111830139851395718072385586) (lf 891787497708011528) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 131952938975276) (lf 8560145025396877279270) (lf 131952938975276) (lf 131952938975276))) (node (node (lf 1564735) (lf 117659958689846) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 9150666053121420951658) (lf 14832803997) (lf 14832803997)) (node (lf 1157561459784024256) (lf 91262015455244) (lf 1157561459784024256) (lf 1157561459784024256)) (node (lf 131955086458956) (lf 122058139484234) (lf 131955086458956) (lf 131955086458956)))))) (node (node (node (node (node (lf 286725) (lf 119860995244116) (lf 1044953873154637912) (lf 286725)) (node (lf 34638576148527) (lf 8486511180285328752694) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034767) (lf 137997836189704) (lf 53332690034767) (lf 53332690034767)) (node (lf 3350935) (lf 4966268940) (lf 3350935) (lf 3350935))) (node (node (lf 10805764245) (lf 8855256896282189807644) (lf 10805764245) (lf 10805764245)) (node (lf 57729259987013) (lf 8265060184905422045248) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608413863) (lf 137999447359520) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424567) (lf 882786896194338836) (lf 3424567) (lf 3424567))) (node (node (lf 10625612834976808796176) (lf 125354795368476) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7449731147) (lf 8855464086054305038408) (lf 7449731147) (lf 7449731147)) (node (lf 7584194661) (lf 138004682096720) (lf 7584194661) (lf 7584194661)) (node (lf 3342703) (lf 999903577189629978) (lf 3342703) (lf 3342703))) (node (node (lf 16107577516) (lf 9150548925446248644652) (lf 16107577516) (lf 16107577516)) (node (lf 66526963769431) (lf 123159530176596) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056419) (lf 828759097586614280) (lf 2056419) (lf 2056419)) (node (lf 105565330604086) (lf 891803991053746214) (lf 105565330604086) (lf 105565330604086)))) (node (node (node (lf 581639) (lf 128657491050586) (lf 972885277557735492) (lf 581639)) (node (lf 1441187619047604256) (lf 8412580091001303466042) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 137998775795724) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162383) (lf 91264431472652) (lf 3162383) (lf 3162383))) (node (node (lf 14563942537) (lf 8043645193033766928412) (lf 14563942537) (lf 14563942537)) (node (lf 57729796874249) (lf 8412679173491640680512) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274597) (lf 16845832234) (lf 7047274597) (lf 7047274597)) (node (lf 3162439) (lf 101165136429078) (lf 3162439) (lf 3162439))) (node (node (lf 15436529831) (lf 8855256905078282829868) (lf 15436529831) (lf 15436529831)) (node (lf 1728595) (lf 8634031101774372962380) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 1044909887320064008) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 828753601639006240) (lf 3187075) (lf 3187075))) (node (node (lf 34638307581975) (lf 131952938975276) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885015) (lf 8634085150467459645526) (lf 16711885015) (lf 16711885015)) (node (lf 16712130791) (lf 855758701360300040) (lf 16712130791) (lf 16712130791)) (node (lf 112162668904506) (lf 972886377069330474) (lf 112162668904506) (lf 112162668904506)))) (node (node (node (lf 647215) (lf 136354877866086) (lf 8560262136579375169606) (lf 647215)) (node (lf 1613893) (lf 8412670162993851039802) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 137998775828502) (lf 1859683) (lf 1859683)) (node (lf 3244315) (lf 107757508788236) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236565) (lf 7896125283639350624284) (lf 18143888236565) (lf 18143888236565)) (node (lf 1044953874296242312) (lf 128655746220096) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789404901) (lf 1130525564072607792) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244369) (lf 891800691847462938) (lf 3244369) (lf 3244369))) (node (node (lf 1417261) (lf 7896071249239915102252) (lf 1417261) (lf 1417261)) (node (lf 119311307415701) (lf 9150593979034708475980) (lf 119311307415701) (lf 119311307415701)) (node (lf 1974385) (lf 7969669054559328321544) (lf 1974385) (lf 1974385)) (node (lf 112160655638556) (lf 882793493264105504) (lf 112160655638556) (lf 112160655638556))) (node (node (lf 9076626847213796245654) (lf 8412580088802280210486) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357961242) (lf 126458467762266) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058409375531192) (lf 999873890375778312) (lf 1153058409375531192) (lf 1153058409375531192)) (node (lf 112163071557696) (lf 8560181059691454447664) (lf 112163071557696) (lf 112163071557696)))) (node (node (node (lf 5570256915) (lf 8264916049926136627228) (lf 5570256915) (lf 5570256915)) (node (lf 125358554316997) (lf 125356808634426) (lf 125358554316997) (lf 125358554316997)) (node (lf 13134604257418583777348) (lf 12348989466) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3457321) (lf 81369229377556) (lf 3457321) (lf 3457321))) (node (node (lf 14765260957) (lf 116558702215196) (lf 14765260957) (lf 14765260957)) (node (lf 51132727140365) (lf 116561655005256) (lf 51132727140365) (lf 51132727140365)) (node (lf 61030211084331) (lf 1130522266477199422) (lf 61030211084331) (lf 61030211084331)) (node (lf 3318163) (lf 4966400026) (lf 3318163) (lf 3318163))) (node (node (lf 4228243499) (lf 8265060173910305767468) (lf 4228243499) (lf 4228243499)) (node (lf 122610110881943) (lf 8412679184486756958292) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153054011731804336) (lf 7010510420318724866056) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 864785690750451719) (lf 882806693175001126) (lf 864785690750451719) (lf 864785690750451719))) (node (node (lf 94905178124558541550665754) (lf 112162400469046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820749) (lf 9150621013826612281444) (lf 6241820749) (lf 6241820749)) (node (lf 2056413) (lf 891794094777597964) (lf 2056413) (lf 2056413)) (node (lf 126457259802696) (lf 891820490707484740) (lf 126457259802696) (lf 126457259802696))))) (node (node (node (node (lf 548883) (lf 128657088397396) (lf 1071984267011932264) (lf 548883)) (node (lf 11732412989545260630046) (lf 8634103147273783115830) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913153249393756454942) (lf 137997836435464) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3547567) (lf 101165807435788) (lf 3547567) (lf 3547567))) (node (node (lf 10805764233) (lf 7822257242551085383708) (lf 10805764233) (lf 10805764233)) (node (lf 44535120453641) (lf 8855355995265201438784) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941383) (lf 137999849701414) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440955) (lf 855766396733440022) (lf 3440955) (lf 3440955))) (node (node (lf 15100813469) (lf 128653330300956) (lf 15100813469) (lf 15100813469)) (node (lf 53331750412365) (lf 126457259802696) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315693613) (lf 666607512983797768) (lf 7315693613) (lf 7315693613)) (node (lf 3482023) (lf 1071964470836232218) (lf 3482023) (lf 3482023))) (node (node (lf 1466419) (lf 8412724198492798189612) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 8634112170965712289876) (lf 66526426865737) (lf 66526426865737)) (node (lf 1859763) (lf 8560081958509419560968) (lf 1859763) (lf 1859763)) (node (lf 117659958689846) (lf 101166881308714) (lf 117659958689846) (lf 117659958689846)))) (node (node (node (lf 1638537) (lf 125359358771296) (lf 1071964470836330564) (lf 1638537)) (node (lf 106115691323553) (lf 105565599039546) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600517664) (lf 137999849668620) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293455) (lf 108856349114380) (lf 3293455) (lf 3293455))) (node (node (lf 972878684649324680) (lf 8633941003393546321948) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 110514274869385) (lf 8265123235300205346880) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121032807) (lf 16844931114) (lf 8121032807) (lf 8121032807)) (node (lf 3293511) (lf 8191210135125922136086) (lf 3293511) (lf 3293511))) (node (node (lf 7046832167) (lf 7527109346167288709164) (lf 7046832167) (lf 7046832167)) (node (lf 5839151123) (lf 8043744298613848326220) (lf 5839151123) (lf 5839151123)) (node (lf 61030076833839) (lf 6124985639985762959368) (lf 61030076833839) (lf 61030076833839)) (node (lf 3416479) (lf 7305703374689027883040) (lf 3416479) (lf 3416479))) (node (node (lf 11437512780695877238806) (lf 7822257256844736544822) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564368585) (lf 125358687682646) (lf 14564368585) (lf 14564368585)) (node (lf 16577781943) (lf 882780298721918984) (lf 16577781943) (lf 16577781943)) (node (lf 1008908577555300359) (lf 118753162035242) (lf 1008908577555300359) (lf 1008908577555300359)))) (node (node (node (lf 3288473613) (lf 1917034) (lf 127550328799306) (lf 3288473613)) (node (lf 55531042086981) (lf 8265105217603160948794) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 1130500273559961622) (lf 15504023779) (lf 15504023779)) (node (lf 3490077) (lf 1071965570347876364) (lf 3490077) (lf 3490077))) (node (node (lf 33537051025429) (lf 8486421093999130017820) (lf 33537051025429) (lf 33537051025429)) (node (lf 58829979607107) (lf 7896125307828606435400) (lf 58829979607107) (lf 58829979607107)) (node (lf 132506789404873) (lf 16845832266) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391829) (lf 1071944679626637338) (lf 3391829) (lf 3391829))) (node (node (lf 33538393350157) (lf 8486367059599694495788) (lf 33538393350157) (lf 33538393350157)) (node (lf 990909030104334484) (lf 8855464088253328293964) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 62129454063665) (lf 74769609474056) (lf 62129454063665) (lf 62129454063665)) (node (lf 1008892084880637959) (lf 8781541979780278698016) (lf 1008892084880637959) (lf 1008892084880637959))) (node (node (lf 1515703) (lf 7896107283534492270646) (lf 1515703) (lf 1515703)) (node (lf 1126021967399051474) (lf 136354072559706) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1007675) (lf 8191327221019652587528) (lf 1007675) (lf 1007675)) (node (lf 123158187999296) (lf 1044931877553176624) (lf 123158187999296) (lf 123158187999296)))) (node (node (node (lf 1243008891726479364) (lf 8855211860285916020764) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 98531217785703672605851654) (lf 128655343566906) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1062977070778040516) (lf 16844931098) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3244331) (lf 7010483405318030360596) (lf 3244331) (lf 3244331))) (node (node (lf 2214846487) (lf 8855401011470265925660) (lf 2214846487) (lf 2214846487)) (node (lf 129757137707204) (lf 8855401035659521736776) (lf 129757137707204) (lf 129757137707204)) (node (lf 61030076604459) (lf 107760394567748) (lf 61030076604459) (lf 61030076604459)) (node (lf 3514795) (lf 891809487940616218) (lf 3514795) (lf 3514795))) (node (node (lf 7449600047) (lf 8855355984270085161004) (lf 7449600047) (lf 7449600047)) (node (lf 122609976533143) (lf 117661971955796) (lf 122609976533143) (lf 122609976533143)) (node (lf 974947) (lf 747672310303211528) (lf 974947) (lf 974947)) (node (lf 116559775957036) (lf 972878685722574886) (lf 116559775957036) (lf 116559775957036))) (node (node (lf 16778748082) (lf 8486457137089800208438) (lf 16778748082) (lf 16778748082)) (node (lf 14832853205) (lf 128658162139236) (lf 14832853205) (lf 14832853205)) (node (lf 140754267504860) (lf 999880487445102604) (lf 140754267504860) (lf 140754267504860)) (node (lf 1638472) (lf 1044942878038360132) (lf 1638472) (lf 1638472))))) (node (node (node (node (lf 1409359877) (lf 123159664394326) (lf 972881979022852158) (lf 1409359877)) (node (lf 12886466746) (lf 131953610063926) (lf 12886466746) (lf 12886466746)) (node (lf 123160269373654) (lf 1130511267736879112) (lf 123160269373654) (lf 123160269373654)) (node (lf 3260681) (lf 87965896540172) (lf 3260681) (lf 3260681))) (node (node (lf 14563860617) (lf 8412553052910864777244) (lf 14563860617) (lf 14563860617)) (node (lf 48933703852101) (lf 8265096213702441074752) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266394310) (lf 1130507971215212582) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375425) (lf 720658409120333846) (lf 3375425) (lf 3375425))) (node (node (lf 2886000675) (lf 7084369473998944649260) (lf 2886000675) (lf 2886000675)) (node (lf 62127843418185) (lf 9150666034429723279432) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906726093) (lf 747672307484426248) (lf 15906726093) (lf 15906726093)) (node (lf 3252619) (lf 1071965570347876378) (lf 3252619) (lf 3252619))) (node (node (lf 12550856883) (lf 123156845821996) (lf 12550856883) (lf 12550856883)) (node (lf 119311441764553) (lf 128657088397396) (lf 119311441764553) (lf 119311441764553)) (node (lf 958565) (lf 101164197167112) (lf 958565) (lf 958565)) (node (lf 126456051843126) (lf 12348637226) (lf 126456051843126) (lf 126456051843126)))) (node (node (node (lf 9887652997286160605188) (lf 1835104) (lf 999907975236239430) (lf 9887652997286160605188)) (node (lf 1153027620231119024) (lf 8043699252721969889338) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025179297) (lf 138000520839180) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227925) (lf 1044931877552914444) (lf 3227925) (lf 3227925))) (node (node (lf 32437539397651) (lf 7822320292945868685340) (lf 32437539397651) (lf 32437539397651)) (node (lf 128107668906181) (lf 8486511185782886891584) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584161893) (lf 138004279394346) (lf 7584161893) (lf 7584161893)) (node (lf 3244363) (lf 7969885235038023893014) (lf 3244363) (lf 3244363))) (node (node (lf 162734700625928) (lf 8412553061706957799468) (lf 162734700625928) (lf 162734700625928)) (node (lf 119861130461395) (lf 8855401037858544992332) (lf 119861130461395) (lf 119861130461395)) (node (lf 13503516619794991923246) (lf 675614712641273864) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3539325) (lf 855785095008075808) (lf 3539325) (lf 3539325))) (node (node (lf 101717107859607) (lf 8486340043499488362550) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950553) (lf 131955757547606) (lf 16711950553) (lf 16711950553)) (node (lf 1693419988264583272) (lf 8560172030501967134728) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 128655343566906) (lf 101166881570864) (lf 128655343566906) (lf 128655343566906)))) (node (node (node (lf 5435957257) (lf 6715389547731715719196) (lf 1044953867785797712) (lf 5435957257)) (node (lf 117111747322053) (lf 8634058113476532584506) (lf 117111747322053) (lf 117111747322053)) (node (lf 59930430972003) (lf 137998776270870) (lf 59930430972003) (lf 59930430972003)) (node (lf 3244321) (lf 130849266335756) (lf 3244321) (lf 3244321))) (node (node (lf 51129505521677) (lf 7896161312436369653788) (lf 51129505521677) (lf 51129505521677)) (node (lf 12175328519692063694914) (lf 9150503904843137646664) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136904835899593) (lf 138003206307928) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359063) (lf 891803990382395418) (lf 3359063) (lf 3359063))) (node (node (lf 11068532865974057410572) (lf 7527172396562072010796) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 52232775720983) (lf 8855491109851092566092) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312604388730732592) (lf 891787497707880456) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 128653330300956) (lf 1071944679627030560) (lf 128653330300956) (lf 128653330300956))) (node (node (lf 16711622839) (lf 109963377180726) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 125359358771296) (lf 1810525) (lf 1810525)) (node (lf 1007725) (lf 81365605449740) (lf 1007725) (lf 1007725)) (node (lf 131954281152576) (lf 882809992917844030) (lf 131954281152576) (lf 131954281152576)))) (node (node (node (lf 14295474325) (lf 7084369465202851627036) (lf 14295474325) (lf 14295474325)) (node (lf 14362935495) (lf 7822320312737077985344) (lf 14362935495) (lf 14362935495)) (node (lf 57731273252903) (lf 138004279394330) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375405) (lf 828753600833699860) (lf 3375405) (lf 3375405))) (node (node (lf 4228112411) (lf 8634058096983858167836) (lf 4228112411) (lf 4228112411)) (node (lf 129757137707204) (lf 9150566955237920948296) (lf 129757137707204) (lf 129757137707204)) (node (lf 137454927315179) (lf 1130531063107223622) (lf 137454927315179) (lf 137454927315179)) (node (lf 3506533) (lf 12348637210) (lf 3506533) (lf 3506533))) (node (node (lf 4362477613) (lf 8412670155297269645356) (lf 4362477613) (lf 4362477613)) (node (lf 9076770979996205891734) (lf 8634058127770183745620) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 811091) (lf 792708304429465608) (lf 811091) (lf 811091)) (node (lf 125355869110316) (lf 7305766428382346068006) (lf 125355869110316) (lf 125355869110316))) (node (node (lf 4362575917) (lf 8043744286519220420662) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 128658296356966) (lf 15101305037) (lf 15101305037)) (node (lf 17248952545) (lf 82468338319372) (lf 17248952545) (lf 17248952545)) (node (lf 125358016593996) (lf 1071965575314260038) (lf 125358016593996) (lf 125358016593996))))) (node (node (node (node (lf 4630683653) (lf 1753174) (lf 7969885260326791331908) (lf 4630683653)) (node (lf 35738356162593) (lf 7822284280641524072506) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967062742) (lf 1130525561388253192) (lf 14967062742) (lf 14967062742)) (node (lf 3244301) (lf 792724797103849484) (lf 3244301) (lf 3244301))) (node (node (lf 12416360585) (lf 7379562406379015110684) (lf 12416360585) (lf 12416360585)) (node (lf 48933166948361) (lf 9150539929242110165056) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 1130525563401519142) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 8781370837496880168982) (lf 3547567) (lf 3547567))) (node (node (lf 6912663591) (lf 8043600165833586163756) (lf 6912663591) (lf 6912663591)) (node (lf 101553310987325458780586000) (lf 8043735291414593568844) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175177901) (lf 891787497707765768) (lf 16175177901) (lf 16175177901)) (node (lf 3449251) (lf 127550328799258) (lf 3449251) (lf 3449251))) (node (node (lf 12349489300) (lf 8634112148975479734316) (lf 12349489300) (lf 12349489300)) (node (lf 136904298930391) (lf 8412697199984778100822) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147447) (lf 1044936277747367944) (lf 8121147447) (lf 8121147447)) (node (lf 12214255623) (lf 127555697705002) (lf 12214255623) (lf 12214255623)))) (node (node (node (lf 253969) (lf 136354743648356) (lf 999907975236288582) (lf 253969)) (node (lf 4765294659) (lf 8633995063081749282874) (lf 4765294659) (lf 4765294659)) (node (lf 9445746397716005191840) (lf 16844980236) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3277079) (lf 12348686348) (lf 3277079) (lf 3277079))) (node (node (lf 10404224882845128286226) (lf 8633977032190565351452) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1044953874296258756) (lf 8855464081656258527296) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 66528037642313) (lf 1130507971886301232) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457357) (lf 87963749056538) (lf 3457357) (lf 3457357))) (node (node (lf 10994520702001000833058) (lf 102266124582956) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 102762974726248130400632852) (lf 8634058123372137234508) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 131957436268774) (lf 7231799291609604079624) (lf 131957436268774) (lf 131957436268774)) (node (lf 100066027552796) (lf 1044936279357980704) (lf 100066027552796) (lf 100066027552796))) (node (node (lf 135802505322663) (lf 7527136373262611120182) (lf 135802505322663) (lf 135802505322663)) (node (lf 52233044189211) (lf 123159932829786) (lf 52233044189211) (lf 52233044189211)) (node (lf 1153058410315186392) (lf 8191246156226359771144) (lf 1153058410315186392) (lf 1153058410315186392)) (node (lf 1523770) (lf 7969849220534656024624) (lf 1523770) (lf 1523770)))) (node (node (node (lf 1543675923) (lf 7527046286976412385308) (lf 1543675923) (lf 1543675923)) (node (lf 1026937276964864197) (lf 8855446063959214129210) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 107598678076773038304280644) (lf 137999849668634) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227943) (lf 101165002080276) (lf 3227943) (lf 3227943))) (node (node (lf 85837127663780156267462668) (lf 8486457122796149047324) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 42336231399437) (lf 8265096218100487585864) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117020816129425608) (lf 1130511271360757822) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359067) (lf 96760244813850) (lf 3359067) (lf 3359067))) (node (node (lf 3288719399) (lf 9150485875051465343020) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151126) (lf 131955086458956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153054011731837160) (lf 1071931485487054856) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 1277980) (lf 1044926379994726438) (lf 1277980) (lf 1277980))) (node (node (lf 16711688377) (lf 8265060179407863906358) (lf 16711688377) (lf 16711688377)) (node (lf 6241869853) (lf 128657893703776) (lf 6241869853) (lf 6241869853)) (node (lf 761917) (lf 792714901499052044) (lf 761917) (lf 761917)) (node (lf 116561655005256) (lf 972881985465417790) (lf 116561655005256) (lf 116561655005256)))) (node (node (node (lf 10256777044239291965446) (lf 7896026204447548293148) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 15436792007) (lf 9150485886046581620800) (lf 15436792007) (lf 15436792007)) (node (lf 128108608643239) (lf 138001058627616) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522861) (lf 972858889278406676) (lf 3522861) (lf 3522861))) (node (node (lf 6375858207) (lf 8634085118581622439964) (lf 6375858207) (lf 6375858207)) (node (lf 6376005711) (lf 9150593976835685220424) (lf 6376005711) (lf 6376005711)) (node (lf 7584194667) (lf 138004279394378) (lf 7584194667) (lf 7584194667)) (node (lf 3391851) (lf 127555697704986) (lf 3391851) (lf 3391851))) (node (node (lf 7583834161) (lf 116559775957036) (lf 7583834161) (lf 7583834161)) (node (lf 53332287348821) (lf 8486511196778003169364) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056439) (lf 74771757088776) (lf 2056439) (lf 2056439)) (node (lf 136350985551916) (lf 8781505954281794551846) (lf 136350985551916) (lf 136350985551916))) (node (node (lf 35738356244535) (lf 8265123229802647207990) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832738461) (lf 131957099724906) (lf 14832738461) (lf 14832738461)) (node (lf 3195139) (lf 2818785292) (lf 3195139) (lf 3195139)) (node (lf 136353133035596) (lf 127555697705034) (lf 136353133035596) (lf 136353133035596)))))) (node (node (node (node (node (lf 548869) (lf 123159530176596) (lf 1071975470918910040) (lf 548869)) (node (lf 34638576148511) (lf 8855446061760190873654) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690034719) (lf 137997836304392) (lf 53332690034719) (lf 53332690034719)) (node (lf 3449251) (lf 5368922124) (lf 3449251) (lf 3449251))) (node (node (lf 10134659209) (lf 100066027552796) (lf 10134659209) (lf 10134659209)) (node (lf 40136939708425) (lf 8412634137495366893632) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526599) (lf 1130525562998865952) (lf 131407143526599) (lf 131407143526599)) (node (lf 3522871) (lf 81369229770772) (lf 3522871) (lf 3522871))) (node (node (lf 10625756950164884652048) (lf 8634112140179386712092) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6375989319) (lf 9150611991234194735176) (lf 6375989319) (lf 6375989319)) (node (lf 7584194637) (lf 1130534362850115672) (lf 7584194637) (lf 7584194637)) (node (lf 3408241) (lf 1071961172301299738) (lf 3408241) (lf 3408241))) (node (node (lf 131954281685164) (lf 117659287601196) (lf 131954281685164) (lf 131954281685164)) (node (lf 66526426882121) (lf 8634103163766457532500) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056403) (lf 7231916385199915925512) (lf 2056403) (lf 2056403)) (node (lf 109963377180726) (lf 8781541983078813581350) (lf 109963377180726) (lf 109963377180726)))) (node (node (node (lf 1122313) (lf 131956025983066) (lf 972885277557784644) (lf 1122313)) (node (lf 1441187618913386528) (lf 8486367067296275890234) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332555800609) (lf 16844537868) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211535) (lf 96760244813836) (lf 3211535) (lf 3211535))) (node (node (lf 14564139145) (lf 8265006121918684200988) (lf 14564139145) (lf 14564139145)) (node (lf 57730333745161) (lf 8486466149786613104704) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642343) (lf 138001460477994) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211591) (lf 101165136740374) (lf 3211591) (lf 3211591))) (node (node (lf 15436529831) (lf 100067101294636) (lf 15436529831) (lf 15436529831)) (node (lf 5839167571) (lf 8855392030659290234956) (lf 5839167571) (lf 5839167571)) (node (lf 62129856929895) (lf 5534689829625983565832) (lf 62129856929895) (lf 62129856929895)) (node (lf 3219847) (lf 792721498568998944) (lf 3219847) (lf 3219847))) (node (node (lf 65425170161703) (lf 136350985551916) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709622493385) (lf 9150593984532266614870) (lf 123709622493385) (lf 123709622493385)) (node (lf 16712130775) (lf 7969849198544423469064) (lf 16712130775) (lf 16712130775)) (node (lf 116560715481146) (lf 1044943972181000234) (lf 116560715481146) (lf 116560715481146)))) (node (node (node (lf 9961593105864873607174) (lf 1884262) (lf 8781623065464292442182) (lf 9961593105864873607174)) (node (lf 46734412161093) (lf 8634031091878768312378) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 1130491477466808342) (lf 6913040483) (lf 6913040483)) (node (lf 3277083) (lf 972885277557686284) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236557) (lf 8043699236229295472668) (lf 18143888236557) (lf 18143888236557)) (node (lf 58829174317131) (lf 131954281152576) (lf 58829174317131) (lf 58829174317131)) (node (lf 136904835916005) (lf 1130531061630828592) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260753) (lf 87965896540186) (lf 3260753) (lf 3260753))) (node (node (lf 26941055131661) (lf 8043645201829859950636) (lf 26941055131661) (lf 26941055131661)) (node (lf 990910679573217476) (lf 123158993305676) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 62129856913489) (lf 8191029983444245594120) (lf 62129856913489) (lf 62129856913489)) (node (lf 116558702215196) (lf 8781532972581023940640) (lf 116558702215196) (lf 116558702215196))) (node (node (lf 9076653869361651826838) (lf 105565330604086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 8855491117547673960538) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 972852292208951304) (lf 2056315) (lf 2056315)) (node (lf 954868679756480519) (lf 8781541988576371720240) (lf 954868679756480519) (lf 954868679756480519)))) (node (node (node (lf 1220629) (lf 8412490002516081475612) (lf 1220629) (lf 1220629)) (node (lf 1630279) (lf 8634112156672061128762) (lf 1630279) (lf 1630279)) (node (lf 15638241507) (lf 16845832218) (lf 15638241507) (lf 15638241507)) (node (lf 3522857) (lf 972858889278275604) (lf 3522857) (lf 3522857))) (node (node (lf 14765236372) (lf 8043744272225569259548) (lf 14765236372) (lf 14765236372)) (node (lf 100344827939109294114947140) (lf 8265105225299742343240) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 59930565173291) (lf 1130525565012131902) (lf 59930565173291) (lf 59930565173291)) (node (lf 3408225) (lf 5369053210) (lf 3408225) (lf 3408225))) (node (node (lf 7449468971) (lf 8412634126500250615852) (lf 7449468971) (lf 7449468971)) (node (lf 135804250415303) (lf 8634040113371674230868) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153054011597586608) (lf 7231871349203642138632) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 105564659515436) (lf 891813892429758502) (lf 105564659515436) (lf 105564659515436))) (node (node (lf 94905178115550791936065562) (lf 7896161326730020814902) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241820701) (lf 126459138850916) (lf 6241820701) (lf 6241820701)) (node (lf 2105581) (lf 81368826675212) (lf 2105581) (lf 2105581)) (node (lf 128656283091016) (lf 107764488159300) (lf 128656283091016) (lf 128656283091016))))) (node (node (node (node (lf 548899) (lf 131955623329876) (lf 882809985938522174) (lf 548899)) (node (lf 106115691405495) (lf 125356540198966) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913153249393488019486) (lf 1130500272620437512) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178761) (lf 855771894291628044) (lf 3178761) (lf 3178761))) (node (node (lf 12416458903) (lf 7896044218846057807900) (lf 12416458903) (lf 12416458903)) (node (lf 57730333745223) (lf 112163071557696) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805726941351) (lf 1130500274633703462) (lf 135805726941351) (lf 135805726941351)) (node (lf 3522875) (lf 999881586956779542) (lf 3522875) (lf 3522875))) (node (node (lf 123708011454621) (lf 131951865233436) (lf 123708011454621) (lf 123708011454621)) (node (lf 62127843434573) (lf 8855491107652069310536) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315497005) (lf 675614712372756488) (lf 7315497005) (lf 7315497005)) (node (lf 3359091) (lf 108856617779226) (lf 3359091) (lf 3359091))) (node (node (lf 3959873587) (lf 8634085127377715462188) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 8855473099850629562452) (lf 66526963769417) (lf 66526963769417)) (node (lf 1728691) (lf 855785093397463048) (lf 1728691) (lf 1728691)) (node (lf 119858981978166) (lf 855780690384781354) (lf 119858981978166) (lf 119858981978166)))) (node (node (node (lf 24740957921293) (lf 126458870415456) (lf 8560262135479863541828) (lf 24740957921293)) (node (lf 141300197744817) (lf 8265042167208377647162) (lf 141300197744817) (lf 141300197744817)) (node (lf 12986944728738600452128) (lf 7852081164) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326223) (lf 4966400012) (lf 3326223) (lf 3326223))) (node (node (lf 972878685320429704) (lf 8855301932278463594524) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 128107668906183) (lf 8412697187890150195264) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274569) (lf 16844980266) (lf 7047274569) (lf 7047274569)) (node (lf 3342663) (lf 882787995303313430) (lf 3342663) (lf 3342663))) (node (node (lf 7046750217) (lf 7822257251347178405932) (lf 7046750217) (lf 7046750217)) (node (lf 14430150867) (lf 8265105227498765598796) (lf 14430150867) (lf 14430150867)) (node (lf 110620845065368920025317422) (lf 7305577260705321746440) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3441021) (lf 792721500716531744) (lf 3441021) (lf 3441021))) (node (node (lf 101717107957927) (lf 8043618185729653817398) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885013) (lf 126458199326806) (lf 16711885013) (lf 16711885013)) (node (lf 16577650871) (lf 882780299124572168) (lf 16577650871) (lf 16577650871)) (node (lf 123157785346106) (lf 127550328799274) (lf 123157785346106) (lf 123157785346106)))) (node (node (node (lf 5435957261) (lf 136355548954736) (lf 130849266335818) (lf 5435957261)) (node (lf 97926090784102505085681668) (lf 8412679170193105797178) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772459235) (lf 1130507970141470742) (lf 15772459235) (lf 15772459235)) (node (lf 3522845) (lf 127550328750092) (lf 3522845) (lf 3522845))) (node (node (lf 33537051025421) (lf 8633995046589074866204) (lf 33537051025421) (lf 33537051025421)) (node (lf 12175256455500821782594) (lf 8043699260418551283784) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 136904835915977) (lf 12348989520) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424597) (lf 91262283989018) (lf 3424597) (lf 3424597))) (node (node (lf 11068532865974057410602) (lf 8633941012189639344172) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 990910679573102740) (lf 125358016593996) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 13577312605488510992464) (lf 101164196773896) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 123155772080156) (lf 87966299537440) (lf 123155772080156) (lf 123155772080156))) (node (node (lf 16711622839) (lf 8043681236124437119030) (lf 16711622839) (lf 16711622839)) (node (lf 137453853442267) (lf 8486529217773582450784) (lf 137453853442267) (lf 137453853442267)) (node (lf 2056427) (lf 8560262102494514708488) (lf 2056427) (lf 2056427)) (node (lf 125357211287616) (lf 1071953475720052784) (lf 125357211287616) (lf 125357211287616)))) (node (node (node (lf 1286293) (lf 9150359765465805717532) (lf 1286293) (lf 1286293)) (node (lf 98531217821735768226848774) (lf 131953878499386) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 16844980250) (lf 1892455) (lf 1892455)) (node (lf 3260715) (lf 7305631310497920057364) (lf 3260715) (lf 3260715))) (node (node (lf 4228128799) (lf 117658213859356) (lf 4228128799) (lf 4228128799)) (node (lf 14765629636) (lf 9150548940839411433544) (lf 14765629636) (lf 14765629636)) (node (lf 109412288176133265261609034) (lf 138001997447238) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391845) (lf 972874282441244698) (lf 3391845) (lf 3391845))) (node (node (lf 1450033) (lf 112161729380396) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571270) (lf 8265123246295321624660) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974931) (lf 7969741112153366380552) (lf 974931) (lf 974931)) (node (lf 117659287601196) (lf 999900283486847014) (lf 117659287601196) (lf 117659287601196))) (node (node (lf 4362575931) (lf 8634031089679745056822) (lf 4362575931) (lf 4362575931)) (node (lf 14832853197) (lf 9150666049822886068324) (lf 14832853197) (lf 14832853197)) (node (lf 17249018097) (lf 1044916484389896204) (lf 17249018097) (lf 17249018097)) (node (lf 116561923440716) (lf 108863999836230) (lf 116561923440716) (lf 116561923440716))))) (node (node (node (node (lf 4630585349) (lf 125358687682646) (lf 8560262132181328658494) (lf 4630585349)) (node (lf 12886466742) (lf 136351656640566) (lf 12886466742) (lf 12886466742)) (node (lf 123160269373654) (lf 1130512367248523272) (lf 123160269373654) (lf 123160269373654)) (node (lf 3326217) (lf 87966299193356) (lf 3326217) (lf 3326217))) (node (node (lf 14564139159) (lf 8633913981795782049820) (lf 14564139159) (lf 14564139159)) (node (lf 57729796874309) (lf 8412670166292385923136) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266394278) (lf 1130512369261789222) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408193) (lf 7969714098252183502870) (lf 3408193) (lf 3408193))) (node (node (lf 1876141) (lf 7527091331768779194412) (lf 1876141) (lf 1876141)) (node (lf 62128917192781) (lf 131954818023496) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726061) (lf 74769609359368) (lf 15906726061) (lf 15906726061)) (node (lf 3375481) (lf 5369315354) (lf 3375481) (lf 3375481))) (node (node (lf 1515699) (lf 8634103141776224976940) (lf 1515699) (lf 1515699)) (node (lf 136903762043093) (lf 131955623329876) (lf 136903762043093) (lf 136903762043093)) (node (lf 958549) (lf 101164197216264) (lf 958549) (lf 958549)) (node (lf 128655075131446) (lf 12348686378) (lf 128655075131446) (lf 128655075131446)))) (node (node (node (lf 9887797112474236461060) (lf 126459138850916) (lf 1044943972181033030) (lf 9887797112474236461060)) (node (lf 1153027620231119008) (lf 8265060181606887161914) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123709890961569) (lf 16845832204) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162391) (lf 104465953177612) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 7896107269240841109532) (lf 50031738724379) (lf 50031738724379)) (node (lf 119310502109321) (lf 8855446067257749012544) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500738633) (lf 138004682096682) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260747) (lf 82468741398550) (lf 3260747) (lf 3260747))) (node (node (lf 58827831877675) (lf 8486340038001930223660) (lf 58827831877675) (lf 58827831877675)) (node (lf 51133264076869) (lf 9150548943038434689100) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507192090855) (lf 6124994647185017716744) (lf 132507192090855) (lf 132507192090855)) (node (lf 3383707) (lf 101165807829024) (lf 3383707) (lf 3383707))) (node (node (lf 105015642841255) (lf 8633913996089433210934) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885001) (lf 136353804124246) (lf 16711885001) (lf 16711885001)) (node (lf 1693419988264583256) (lf 891787497976676360) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 131953878499386) (lf 972878686393663536) (lf 131953878499386) (lf 131953878499386)))) (node (node (node (lf 3288604689) (lf 6862963500321660567580) (lf 1071975465952673872) (lf 3288604689)) (node (lf 125907840344261) (lf 119859250413626) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139264581) (lf 1130525562327777302) (lf 57731139264581) (lf 57731139264581)) (node (lf 3277089) (lf 1044953867785797644) (lf 3277089) (lf 3277089))) (node (node (lf 33537050976269) (lf 8043735265026314502172) (lf 33537050976269) (lf 33537050976269)) (node (lf 1679437) (lf 112163608428616) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 138003608961118) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408215) (lf 91264431472666) (lf 3408215) (lf 3408215))) (node (node (lf 15906250925) (lf 7822320301741961707564) (lf 15906250925) (lf 15906250925)) (node (lf 48934106488855) (lf 9150639015030982262860) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107185) (lf 74771756957704) (lf 132507192107185) (lf 132507192107185)) (node (lf 131951865233436) (lf 101166210170918) (lf 131951865233436) (lf 131951865233436))) (node (node (lf 1581241) (lf 7822338321638029361206) (lf 1581241) (lf 1581241)) (node (lf 6510321755) (lf 8855473106447699329120) (lf 6510321755) (lf 6510321755)) (node (lf 1007709) (lf 720657306387382284) (lf 1007709) (lf 1007709)) (node (lf 136352327729216) (lf 891817192172601406) (lf 136352327729216) (lf 136352327729216)))) (node (node (node (lf 1237015) (lf 7379517370382741323804) (lf 1237015) (lf 1237015)) (node (lf 15436677319) (lf 7896107289032050409536) (lf 15436677319) (lf 15436677319)) (node (lf 61029808136231) (lf 138004682096666) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391789) (lf 7305658332095684329492) (lf 3391789) (lf 3391789))) (node (node (lf 6375596059) (lf 119857237147676) (lf 6375596059) (lf 6375596059)) (node (lf 129757137707204) (lf 119860189937736) (lf 129757137707204) (lf 129757137707204)) (node (lf 137454793089250) (lf 1130534361642156102) (lf 137454793089250) (lf 137454793089250)) (node (lf 3457383) (lf 12348686362) (lf 3457383) (lf 3457383))) (node (node (lf 7583703085) (lf 8634031084182186917932) (lf 7583703085) (lf 7583703085)) (node (lf 9076798002144061472918) (lf 8855419056655101018196) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 811059) (lf 101164196904968) (lf 811059) (lf 811059)) (node (lf 126455380754476) (lf 855775193632063526) (lf 126455380754476) (lf 126455380754476))) (node (node (lf 4362575901) (lf 8265105215404137693238) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 131956831289446) (lf 15101304989) (lf 15101304989)) (node (lf 17248952513) (lf 82468740972556) (lf 17248952513) (lf 17248952513)) (node (lf 126457528238156) (lf 12348686410) (lf 126457528238156) (lf 126457528238156))))) (node (node (node (node (lf 73735) (lf 123159932829786) (lf 8191246189211708604484) (lf 73735)) (node (lf 35738221944865) (lf 7896071256936496496698) (lf 35738221944865) (lf 35738221944865)) (node (lf 1843297) (lf 1130531058946473992) (lf 1843297) (lf 1843297)) (node (lf 3260685) (lf 101166210138124) (lf 3260685) (lf 3260685))) (node (node (lf 14563844233) (lf 7527136358968959959068) (lf 14563844233) (lf 14563844233)) (node (lf 57729259970569) (lf 116561118134336) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870067985174806694) (lf 1130534359494672422) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178821) (lf 828753600967917590) (lf 3178821) (lf 3178821))) (node (node (lf 88859811120685952352403462) (lf 8264961094718503436332) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 101553901283135817486237712) (lf 8265096220299510841420) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 15906676941) (lf 74771756843016) (lf 15906676941) (lf 15906676941)) (node (lf 3473785) (lf 130849266335770) (lf 3473785) (lf 3473785))) (node (node (lf 1499191) (lf 126455380754476) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 8634058128869695373398) (lf 15101272279) (lf 15101272279)) (node (lf 7986798679) (lf 1071957875511640072) (lf 7986798679) (lf 7986798679)) (node (lf 1490998) (lf 104458571202602) (lf 1490998) (lf 1490998)))) (node (node (node (lf 385041) (lf 1867876) (lf 1044943972181082182) (lf 385041)) (node (lf 5033730115) (lf 112162668904506) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564941984) (lf 138003205521420) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326231) (lf 118759604551692) (lf 3326231) (lf 3326231))) (node (node (lf 10404368998033204142098) (lf 9150485866255372320796) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1044945627757707400) (lf 125357211287616) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8121098345) (lf 1130512369932877872) (lf 8121098345) (lf 8121098345)) (node (lf 3490125) (lf 792721498568917018) (lf 3490125) (lf 3490125))) (node (node (lf 10994736874783114616866) (lf 7379562415175108132908) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 102762974726246480931749908) (lf 119860458373196) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16108085482) (lf 7305586267904576503816) (lf 16108085482) (lf 16108085482)) (node (lf 102265050841116) (lf 1071957877122252832) (lf 102265050841116) (lf 102265050841116))) (node (node (lf 7010591510958326464662) (lf 7822284278442500816950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905947) (lf 8634103167064992415834) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153058410315186360) (lf 8560181037701221892104) (lf 1153058410315186360) (lf 1153058410315186360)) (node (lf 900825483422728199) (lf 7305793455477668479024) (lf 900825483422728199) (lf 900825483422728199)))) (node (node (node (lf 1812111379) (lf 7822194192156302082076) (lf 1812111379) (lf 1812111379)) (node (lf 116561924391109) (lf 123157785346106) (lf 116561924391109) (lf 116561924391109)) (node (lf 13134604257418583777378) (lf 7852081178) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3309863) (lf 855765297221812244) (lf 3309863) (lf 3309863))) (node (node (lf 85837127663781805736230924) (lf 8634031075386093895708) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 59928551710733) (lf 8634031099575349706824) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117024664621449416) (lf 1130512370872401982) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3391835) (lf 12348375066) (lf 3391835) (lf 3391835))) (node (node (lf 4228259887) (lf 7822338316140471222316) (lf 4228259887) (lf 4228259887)) (node (lf 103367511405016791359471638) (lf 136353133035596) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9445818464107210014896) (lf 7305631303900850290696) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 819749693805658119) (lf 1071947978161602598) (lf 819749693805658119) (lf 819749693805658119))) (node (node (lf 1531963) (lf 8412634131997808754742) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 9150666047623862812768) (lf 6510321749) (lf 6510321749)) (node (lf 14020074998952721350716) (lf 101165002031116) (lf 14020074998952721350716) (lf 14020074998952721350716)) (node (lf 119860189937736) (lf 999903583229689918) (lf 119860189937736) (lf 119860189937736)))) (node (node (node (lf 84023517546408279781031942) (lf 8043600157037493141532) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1646665) (lf 109964048269376) (lf 1646665) (lf 1646665)) (node (lf 131407277777095) (lf 1130507970812559392) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309873) (lf 855785094202769428) (lf 3309873) (lf 3309873))) (node (node (lf 1318945) (lf 8855446047466539712540) (lf 1318945) (lf 1318945)) (node (lf 7449747535) (lf 123158724870216) (lf 7449747535) (lf 7449747535)) (node (lf 7315742821) (lf 138004682096714) (lf 7315742821) (lf 7315742821)) (node (lf 3244399) (lf 130854232637466) (lf 3244399) (lf 3244399))) (node (node (lf 91882494649641645491191824) (lf 8265105209906579554348) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48934106603593) (lf 8634085149367948017748) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023651) (lf 74772159741960) (lf 2023651) (lf 2023651)) (node (lf 11543085063) (lf 7305793449980110340134) (lf 11543085063) (lf 11543085063))) (node (node (lf 35738356244527) (lf 8412697182392592056374) (lf 35738356244527) (lf 35738356244527)) (node (lf 8265136760400524181660) (lf 136355146301546) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3252619) (lf 12348243980) (lf 3252619) (lf 3252619)) (node (lf 13690830855) (lf 118759604551760) (lf 13690830855) (lf 13690830855)))))))
set_option maxRecDepth 524288 in
private def p27894 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8ac6665137a35a46bc673913719ad46be0f08cb2a35b0f048d58ce1226e33328d5c1e1232146a61e08caca34f45c467851a598a232ac66f806103c203028d1c62b0e021b8c63d8cb3081a109465751a18ba2174c8cfc1e114ad46763178046a33707842e785d32305466662b83c118a5465e68583c119fd45be8b7816502ce337c8b88ceaa2df329c655917122dd46568b88cf305fa33c28c9cce7078233828c8ccad078232ca8c7c01f00f546362128a5ea22745348898c7685ab13b416a4411878210428b7c16522dd462e1a8918980c201ea8c3d10d19ad461630986c4a30713b453651718b9e45c2166c16503c2003400780c1059a050a8c0c1e1145945fe3128046998f331c23f8cbea2fb0a34191517ba2f605ac0b68c94a2f7327c0b48cea834f11dc64d41a1834e0684843517989da2f22388c72d0e2215ea8b6c5d10ba645b40fe8a56a2ef1744558420983c208228bac351083e105a8b9c1cd038545c62488542a2df05b465b50ed884a0c8a645c30b21d932266448559191545b62e88a00a20305140c145fd8cfe1912008c011008e44042fe46718dca19c229dc5590a7545ae354826a8d471c5435146af8d261aba8b4c559031144968928046a207078402391030179459e8a98226a2cb184c30e516380c201e28b0c1e102790cae1eb832b08060f128afc1330cca1c7a8aec1f502ea089a345c72d0d15456e00f805101da041403c91598cfe19528abc5e50ba2178422184168c471b2434986228c4319c43728620a2ab044422151538e361a62302c6050d9145462da914f8bbe1c64396872a8ccb1c34332514d8b9e21328a5c089010a08da305c60b0da54526374842c8dbf1cb436f514782fa08828a2c67f0cd91c6e38e871a8c5b18b4023514380ce0672366c72d0d994506037819ca27f33841828cea9887310c622513d89464212889cc6109da31b287bd13d19b643dc0b79112a27b43dc0b785890afa17842e98219042a08ec89e81c5192604ac0468c10a11f423c603513d8b9e150c0b7913b890217842f185cf0ace14fa89cc061226144de2e981b3043144be8978c4501d6311a621c07900c201746215135827e011c880866a8cd31c9433450f78ba6073487b465d8e2a1972899c6550c271c5430951318042011c301807e8d131cdc344512f81da03cc62d512d8ba616242be822b038a0862895cc9908ee33ba30dc7270c35421e2bd85df210e1c3a894ccf1222a340261dcc3b222a3102893c7270cd5449631287250c31448e2e98a68a243021c071511f8d5e181602386050c5d44763148046a237011c136862922331c54354511784820d6413851158ba20db420e4c37a22230dc6524cbb80c2180261bccbb19b644448839115186d05fe0bf8046a22b051c889c5e30bc2158c669854b134932ee65d911183620482300c601008d19fe38a863a8c0718ec38a86288c031804315417f8c5a05fc301867ea21f03cc07b8c568c6f1c9431b46478e02191a886c5d3045206c410946018c0218f403c510b81e601e232dc7250cb544263938642a20f178c0ac51058e4a1a92881c64322031c9c31350ff8ba643f61168214a1f7194408350f980ae43be082804721de1942115c5d30456085287bc1d7042543d6082806d0ca618ce393863299b743d40eb8cdaa1eb174c10981cd19b543ce063873a8cbf180c32f46fd8e5a1bf2878c61d0bff17fc31a806ca1df1c9431250ed860633fa875c1cf0b7d1c2e2a886098c121c2a85dc38f063612f485d468784aa0fe41a3460d8c1a1a1a874c4cf0b79182e3058720a1cf02040e244ab8b3212ac2d950e5816e0362863d0c70d11167e2cf826906b5438e0c8819ca1c316a40e785c0a1bf16a42f981d30b8143162f790c4a1bb05f44cc4695844606ac34a86818e6e1a0286dc19321b3076c0ce50d78202088a86ac32f07320fec0388348a1a3075c86850d383264346039819c8b6f164c2db50cf87de17b2866c5a7074a432e2f990c983b21702367c71d0d9d1b7639b86dca18f1cdc38b50c5899616f2861c4d70b79181e303868503551b5639b86d4a183177c39786070de2117a85fc3f90a3e42f612d82ec87530ea42f885bca17716cc85cc42b0dd31c6c38e86e8a16f165c1bf8327067542ce8598dc7051636ea85ac5f10b8942ce8578dcb051e36e2858c5f10bea137a0f6c5d303d942be15082891b7d0006003800300020bec144835704d601ec856c6ab21571c0431e50a98b2a1194853c5df0de21c7439750a587ea0bca851c57f0b160dca850c5f30b89427e2d285c2a13b0be4190509b87ea0bda84ccb5f20f6269a84bc5cf0ba629b284ac2b90059424e18e83778d4a1c94360437186ee16041b850918bc21794221508f98320f0460e508d8bbe0884395872d0d2d422e1ed85cb05921404844c3c30bbe1b74843c7370e5142162c985b508be420e38c86ef8e5a1bba840c14f20ff177c33d870d0e6141f62c3907b8a4641e61fa85eca0ef172c1ed82c9079141d61eb83c4a0e717c40ea9071876a1702837c58b0b0241b6090849aa0d7164c2ce85b6a0d307dc0fc8950a0cf22bc0fa886ca0cb14240bc8554a0c717340c781fd03de078a830c3d70b96100c19583c2a0bf417c1c2838714f1417e53b838f1545417682e89cd071e27da82ec385070e27422d9c5930b652d1618a831b1689) (q (ReplayFast.packedGroup 6 0xc8c36486930c5e011c05c8c9c99170a3417d81a70ba202ec20c841f083a0d44121801f1916315c6828d070172011c64791289a0f15f41338585093e341a645c28d003e0dda0d3c243034e322c88650978ba603ac8978c7f03760862645c1a70ba202ec20c841f083a0d44121801f0ba60bec146837718ae322c6708cad21fe08640b38c83033e06ec075913918a5322e121801f0176174420e83510832107c146837718ae0bec2e785d3048209ac35286a90e4a1c543608629063a0b6c1648c8b008e33ae05c87b49917059c618437785f6173c29f85430a8a11bc1bb41a784ce090c05d801f19ee315c1848c8b212e069c35487150c52011c075908919d631fa844d0ff19c5069e18482670ba210741a8801f034e0904895908904dd425e0b58c9a834f0c242e8841d06a2007c0d382709917090c1338cf718ae425c899801f0176174420e83510486099c67b8c57051a425c89483090afa161424f8c8b224544ce133912a86ef09bc1bb8322a2530c2413386290e2a1aa4895826ea12f0a34121826719ee315c18485d10176106420f841d06a2007c120826b0d4a1aa439287150d8218a418e82c9212e322e05c804702d6322a647c6290e2a1aa431287250d820a3400f85d1048246a4135847706a2323c20b854b236d341e8918477193a323a682c16102d6323a121c2430092015461e4cf78b0a15f42e78d0499eb0a6418e4243a35a078405d8243236633d4677911519ee45c467f82ff19f133de62981fb0b1215f42e98c990392340a67ad1ad0486078416590969893087451442cda2660422121d1ad02ca03d405d801f0ba2011c31487150c76090c166919b19de44548c58c52859b090c8d6816501ea007c02386290e2a18ec31287250d8202ec2e8841d06a233dc67a8c49059a300c677911518a533d62e88419083e173c2a18cf5227533de2e8841d06a2007c8c48cf699eb173c8d391710a7e15142ac8323054a33d2166c5d10176106420f841d06a246b40b280f5003e011c31487150c76189c393866b0c4a1c9436081e10802173c624811502860b246018cf7059a341c29c8545213a44a462a4d07825604bc6634cf799ee445462c4c0381ea456a166c01f008e189439286c103f616242be85d3059a300c67b911503923164681c1a50f05300e2e7853f0ab204bc68142cd8ba2106420f841d0b9e427418e8545054614fc683836319ed090e8d6816501ea007c02386290e2a1aa4313872703c202ec20085d10b8e0b348cd8c03083a0d44844824304d542261468cf8848719ac321800d001e090c05e8143027a0f740fc84e5211146de20f8322a2fb14fc2a184810acd0b368d6816501ea007c02386250e4a1b0405d85d10b9e0b3467f853f0832151467c841f22f9341629f85430ab2126a166d1ad02ca03d400f80470c521c5435486270e4e19ac32180bb059a341400f85d1051a09ac1a8841c9a0b007c2e885cf083a0d44138846f0a8634128d6d1ad236e0bfc1828cf8a36f46b40b680f50176007c2e880470c521c54354863b195a46dc65591152316312a8dbc241003e174420e835104d60a346574c49803e174464b91151892462e8c5841ca35b02ec65b85d10b9e106420f91b922e214fc2a18cab236e151424091ad196a1a9414987250d820c8c65751b9a30e32340958ca0a36f46cc67791b585f233c28d9c30105f633e28d8c15f02d2323a8d7c5d1083a0d4407a9115191a456c62551ad8ba210741a8801f0b9e32b41208271231b11bc2a151878ba210741a880f50b0a15f42e7853f0a86156424d9115195a32346578c4b02d20be48adc061034a44c264ec5e10bc6174c2a5856314dd068623b8a66817702ec0d08cfb22b6339c8c68c9d230e30da8c6c1a1231a04ac662518d8ba6463410a515b81760684685919b19654436671910d19a5443e028805300aa338c6618ceba1fe3212665c2291995322e2e98c95042a08a46494c5799b633aa31ec01300710efe2938908877b33fc2c2857d0ba6127c8958a6883430f0467c8055017633fc1de83bf191603dc00f85d3195a059c02386270c5218ac39387150e0219ac31d8691034213ac6708219033e315a275c5d3041b07843de420b99f217942f085d322b506862e98c990342338431e82148343326408a8167180603dc2e381e1027a050c105820d0a0607d427581a08c7b04ac6668229198102ee05d8d010ba632cc31e80f5221e03ac6738c87043243fc0dd8cc50256327231ec5cf0a8611bc05d8cfb0ba646bc67382190c7a46b48d4c2f9003e09048d451af8b9e150c23782f900aa007c0b280470c4e18a439387150c8619ac35482cd235646b6679917108fe32740978d08a357007c8d4c28d04d946361148cd68c7b067c67d82f900aa007c35486ab0e2a1c04314863d008e058c64e8c578376458c8cc422b8d820c7a05dc5cf0a8614fc05d822b078217942f085d319c233e462b90ff22b710fc89bd18d1905315e2f085e30ace3304240812b193108ae8d48165078203dc00f85cf19f2015417e80470c4a18a439287150d821aa429f85430a8a11bc1158cef22e211fc64c812f19f908ae17e8055003e0a34191840304dd02ee05b80bb226e46ac62b85d3235e339c10c8215033e086c8ad8c870456335a8d5d1ab078244dc05d80b70ba646646708219042a067c10d915b1906) (ReplayFast.packedGroup 6 0x30a24dac5e10bca10fc6508c3118f632cc65782db043a109454249afa36203d405d8c0b18363034607802300b60be40f08115008e189c393866b027a051c602490799c633842f285e30b9e30e417980e505b6031c467488b8176304c0518cc88b0b02ec84791a118190ef61d98442848717942f185d305e603942c281e10486222c0d28c9b18f20ef4616488b8ba6311c62a83bd184916166578c7b191a30c462582db018e069443c44eb8ba631046438d01077b031c16d888a848717442e785d3136e26bc16489aa84170acc01641a1a24a00e20b4c5850afa173c2e981690342444c07a80f3192e338464a8ca718ae313c88a84ed093e337c5e184770172299a0d0c20b18d203e468381a11889082e07a80f3192e313c0d0d11519ed05a605d85e50ba217840d0820b222605a427582431826338462b84ed1992028c1de841918a210721ded1930779090e2c4857d0392174c0f082431932340c62942438b1215f40e48907048606948cd8c58920f07842e9878289d705a410591130afa068405d858709d6304c6708c5709da2f0c1e08ce71992029c051837522ad13ae2be820b0b0a127c0b491130b1206840e485d303c213ac64c8c5319fe44ac0d289b489d705a41059113034231cc2e8857d0b0e443a121d19b193d05a610591130b1215f40d081c902d217446538cad191a312c65b81a5060a090c20e8351180632bc0278c30848717448c88a00841716242be81a1039217942f18243229a31a46368c5d188a31bc0d2820b2219090e0d085e50ba2178c2e7824319ee150c23f8907083a0d8c13982f309d633846718ce91872339416d82a10fb5241e2c4857d039217942e885e305e6241c670919319c632fc61c49078ba2173c2e981e10f061eac3da87a523320b240d28c98848716242be81c90bca17442f185cf194e32b46468c4b034a1e5c3c7820b85e60b243c441a1a12e307488981a1011a425c60e9113048644541058ce12326315c27683bd99ce31fc2f285d10bc2173c21f8ce3084a2eea105d115222607841de919b041633ea1ded115232e4682121c1a1011a15f42c2849f034217942e785d3077a338464a8cdf18ae090c23b84ed14ce02dc8908906877b07841de85e50ba217846398419083a0d942214c7383c2173c2e991832276342a52ac1e10415068605d85d10b0a15f42e785d31816304c60c8c2103c213b452a908f222a127c0d08c16983b425c05d8c1d19ee44540468c07017617442e9908f233e304a60ec5e50bc2178c60e914d18da31bc62d8cf7222a443421f8c7305e60b2421287f2983b425c67b9115226e02ec60e809319ad44de2f085e5222a10fc2e9915923260f040f0913719f145662f085e5222a10fc2e88c9d03c2338c3598c7ea27f33e402c8c82a27707841e08c9ca273338c02c8c7ea26702ec60480591835425e05d8c0d011a32b48998cb7060a32340118c6102d231ec89c8cb7060a323401185d10c521c54354913b222a107465583510482425c138513b996e0c1465983c1234544e60238059195d44ce05d8c0d011a32bc6308cad194e17942e885e118f601648c3843f19660f04359416982d205940b18c9482d305a4653512f851643b2896c30122e2337a894c54b063d448e0ac8118a21f107420c839f06e9425e65b8477191902ee05d8c6f212e02ec886c5e50ba2178c61382f3197e31b20b4c1691919425e05d914d0bca178c63682f305922002844d1050c1d341e07e8c729a0b007c88f91a89787325462b85d10b0a15f42e7849f19be11dc5e14ccba2da45da663c21d22ed32fe16d87f0997b456408442d584820b5264ec5d10ba6295a5cdc5870afa099c1bc85e10bca10fc2e88c7b189610941ac8b9a992f03d407b8ce6978b17942f080ff084a10fc5e24c8b98fe059463d4bc58ba22ef2359c4251779090e62b8c950ba216142be8267048518be35383778e4e1aca05dc0bb0ba220aa121c49f08ee2f120d3c01f193902ee121910f0b9e18bc05d8cbd186e44ec2a140bb86ee069c2e880bb0832107412190890bca17846288cf08c5f0ddc3178c8b0ba2341405d4c8b99161494121913f2219322e1bb81a70ba202ec20c841d0486315c64b8c8a997b090c1bb8ce2992f17942f08cf7211231461b1844286ef069c1218377192e315c17f8c51186e32f40b08cc698a3090c05d85d1083a10640d38377192e315c17f83510bca17842e98cbf043243fc0cf81bb212e110c1b18cab18a2059c89c4cbf8486069c1bb8c9718ae0bfc8b78cc6992f17842f185cf0ba645c429f854319be120410a8ccb0acd0dde0d385d10176106420e82430bca17841bb8c5705fe44346838c97222a0d8c8968442992f325c0958cbea21b45ec6634d078ba2341620c841d0bca16242be85e10ba643fc10a8219088608a41b281c4998f069c05d85d1083a0d44121801f19be4454627806101e6180e023860300f50dde05d824306ee069c645c5e10bc6173c29f85430ace128423f8cc70256325a1bbc5d1083210742f285e10bc6173c67b83630a7e150c221855904e643fc61c82f319d2338416d82a50fb5069e12181a706ee322c6478c3719c53276015800704d5323e2f085e30b9e45f2645c377034e18be64d812b19850dde0d385d10176106420f841d06a2090c00f82fb051a322c1bb8c57186e329c65e81670a96))) (q (q (ReplayFast.packedGroup 6 0x1c4e39785de8af71c4c2bd470f8e1e15ea51ac0610042442a195c5cb065526de2f790c289ef173c27b43cf8ba20f3a1e8c5d107a10f362e883cc89eb173c27a44f98b9e13e2279c5cf09e507ae2e981ea83d3174c0f443d38ba20f4a4dac5a5218926be05d8c1a920f02ec60b488b817630523d6c0bb181d1ce605d8c0c8d5302ec60446a581763012348c0bb180d19ee05d8c128cd702ec60f46438caa0412320cd310196347a31dc70d0cf518a62fc90788c4b0e842c2c5a70b7914ee33687150c7613ae07a8023034a458a165c19b1cf1090e20c841b06660f4210ec51702b108262f4823482ff05fc02385d3043105fe104857d0b1205fc0e28589010e0672104c17f01290726392864082ff011c2e98229042905a60e68120812b02ec608404782d20824636911322e231ac1808241039205fc6348c5b01de45c4635802518c205946318057008e18a438a863b0d5218943928651043a02ec60385890afa090c0908123038611bc084809504da09c41c18c70848745c463580250176301c090809d0126067c62141c9841231b40b4911322e231ac120830118d231840b280bb180e13ac6378c750516090c0e48c5a848700942e780ef00b2011c31487150d5246341364209848633241218a670411090e10480bb135e05a410482430596028c2c4857d024202340e142cb83c20b2a275c5cf090214ea165c0bb183617942f185d3180a0bcc16d87a48487082405d8c0d01463292104c4eb0bc2082411c85d3048633046418cad043a4602121c1690412178411c82cb0b0a090c2f285d1005a190c22184188c8717441d983a3082d090e121913b03c23314643821d146916160b48209191d0b2e05d8c0f191e26d2104c2cb19c2329c1048c5709da241c63f42cb8b0a05a410485e10bc60b2c2ae80bb136e30622c2c1690412294c2c242cb8bc20b2c0c4462b84e60dd2313c4850245161605d8c2123363032104c1690176173c8b8853f0a8615142ac846f0412304c6708c7f225a338c89c8cdf19d20094120828b04da1a9439286c106460c7c21482d919ca222c66e420982d2173c2c2854308de14fc2ac854522e2174407a8209195a33e489f8cef19fa059401282fb0516011c31286290e4a1c5436086a9064645d4137420981ea05a42e7854308de14fc2ac854522e214943d6869103062e6c0f087390412189c642804f1851189e02c804b187908260f08165028a18ac07a8545008e189431387250e4e1b04321866b02824584005800501820b240d08c3d04120c7c640828b19111ce62e98738841307840b2862b01ea151410480470c4a189c39287270d82190c335814122c2002c06080bd0592040484e4b9b8c5631ec6578cb5195601641458025048209b435287250d820c8c18f842905b232c4654888b856e00b2348c88b02d118ae18091b48413059407a80470c561c04348820914ab067c09047ad817630348998c1b182e307c0b282f9004a0904359c28b223516162c286b319c116162c28cfb14aa32b22c2c1690f5a1614529c88b031217842f1855d136f24c409147ad992e05a48b887ad14a62f0c4458183031205142a28559136e334c5cd805918f92e6e02386270e4e19ac32186250e4a1b0466b83c1178a31ec655912f196926de0c48545030605145e187ad192e26dc02386250c4e1c9439386c10c8619ac5cd8d01195e0f045e2c1e122c2002c0604b9b992e2e6c6598d0919e607848b0828b0282002c18f82c901812e6e64b83c1199606d48d28c9d03c22e6a5e1c165191632cc65783c11789294e1809194936f26dc680913b195d26de02c8c7b2276321a3d6c5e10bca10fc2e98025195633cc6788c8103c210943d6488b8bc20b2e11b81d1024107260518c6682d305a40e4817f98ce02ec0518c0682d30724636816918d246c463185e10472316c10e817f18ee318c2f085e30ac626dc637417f98d231748a6817f0596331a0bfc88b00ae03bc011821d02fe31840a38c269117173c2a2853e839307244458a5294cf02ec0518c1294a70724275cce10d6617942e885e109d51ace63f8ce7078217842f285d119c610fc3594a358ba2173c2e98a2114520f042768d0a936f152c56349b58176173c2e98c21181a302427681e1189126be4d78c189263133401641c982d202ec0e48c19126226be0518ccc926332b40f08cc10bc208e4641821d0ba628b2448c62b008d07260b489af112207240518c92912305a44d781c91122174420e8351083210d42008023236217942f185cf0ba6056417989b703c226d46618c3d028e24e449882c9125926d601180f505f228d461a8c3f00b6011c6018629184a1c544da8c3a946b0be40f085d3009e0b6c601892d028e023462649b78ba210741a891b101ea32846188caf1962013417c8047235e18a46558715136b0904144916a912317942e885e30ba60564179889103c226dc4da8cc31a02051c1e08930936f31041e080a30b1215f42f081c1046a332a4dac5d10ba60b6c4968a35028e0f0466248918ba230c46598caf078232fa275c419083a0e7c22142438bc2179421f85d1194231ec6598caf043a0f042128aac839317840b482390bca17442c4857d0bc60bcc07284eb0832107422183650392090a275c5e302b217942e885e10ba610fc4da81e109d60f044488a3514a6288449880330202) (ReplayFast.packedGroup 6 0xe2c7658101202a1e123e6cfab0f9a20aa7d5c33307a11f3620f8fab0eba02dc80a87cd1d1d40562fb8813182e0e2c27a8f231e323ba4276884c9f5733fc3a3838b1d1d39e60098a538056459431e42df8f7a020c03b8e7914a60b7c82590971f5617a480a509784223a0e0858e82a11f30343c95075900a0e2c40f5069901a0e2c4184fab9f56419e0858236a09717ac80ac0e5010a039a7d5c04721aa01bc0ce85ed1e8603842c683fd07e203fc27b90151d1a1f343e287cb1f561f4a746c1ef1d1940563c587910f121e3c3cb838b1f570b247d5901503c23c627ccc78b07161e423e6c7c907161f327a1c3f71d5b04340724e8f9df23e640f08fdc9d1b16740c781fd0d29294e047808901c10b7e73c808321aa1ef42e68e8301fe042c042808f0422039c2f483d507fa39fc3fe879b10221f5c2cb81ef03fa38dc7ec822305be294a741c06f01c139fe2d385c09cf3022c04880e0831b06340ce4e1581a203147034c7398e61c4a698cc970675342e2c985b30e32033e37786ed0ae2117a066c0cf1bbe03346ff40cf81ae033c72e4d098b4e0e942f985c09a0f397c0688e009a0b03140638de09a033bcc71b80cb1cfd33fe6808cff1a0738dc0638f349a033bcc67fc1fd0f7933f67418ef9019638fa67dc123024216b40c1822d0322067404281c299f3140c09b87290d12078a67ac435083533ce0308602879b0fbc1e64cf186061ac2677cfeb05323ffa674c505196d339e224908499c712c42328ce1a10616d2231c44908c5337e16d82d91bc533762c98cd7a0d607d48a74cd38aa23336304871e9897312c13546db87221b6c30b4c5b802619ce16d80368c430f04167413d828e04f20a1c6930ce504f601a8621027902e627682d0801f03cc03080bc80130c142768167009e0b6c01b86190cd21a7416882d30012003c62d80b90285332e3758730998f0fc407346038042180a662c5ad0b21330e107819503d103a61fe80e899830ed485a4cbf911a07dc50e4cb7888e117a65ac32706fa0cf2659c1db046d32c62f985ec995f0fcc2f64cad87e63172655c3f3068d32a62d484d1194f17bc2df43cd86660f32652c58321b132860fd8236993f0cc41a34c9d8a2217b264dc5ef0bd9326628c8566992f1b4c3984c958b4e4322649c3d70859323e1f683310691323636686ef08ba15d419d4c8b86620d32644c4d308d9321e1f780e6990b16bc0e14c8384b23206197834a98ff09641a74c7d8bea110a63dc32f069131e62d78081038531de22784f28dcf1b9c2154c758da61c842db4c738d9e0cf2638c2510d421b0a637c5f70bd931b638d833d0ade16da635c38b0676091417b43c987b20f22634d1530445319e8a785b298c707dc08080da98c31c6c2db4c5d8bf217b21e4c3290791316e18286b098b30fbc1e84c57855209d262acc5701e6315262bcc571d1a03ec7824c5781f203d407e8e8e98ab03dc07a8eac98a7186c3534c5180420d6439290ad00fd313e22884f2989b013416e801b0341312e844802a989338541718f4285eb148c17a4c4788a214fa220c3b3087711042f4843a988b03e40d2807898870ccc1f5841307993106027801b05c600e2606c51318190aee15d802c891b123417e83072065123682582fb2069121e243848d0b2130fe1fd85ec987b05948814233846617b261dc22d030530e62018106986b11fc618c2ab04ed30b617e86b09853004c14c82e30056459401b4c278c2e1b241914c258a2a13da610c4f70ea9307e0b3911c983b146c2f64c1b842a085c322c19503d917fe05e85ff0c8930660ab84f70b1a067260bc5410a7e305622884f698270e541978686982310a418e4c0f847a09aa329c107006e186c3294c0d889e13da605c4510935302628884f6980f151426d4c0585c600da601c6890e512f1635890fa84571ac411545fd80f617f405f4bc38c5a1b942984b9b832607b2533c23d04d9294e34d85de83930aac131410580c203ac30e86190c3e19fc0e4865700f202f4082819f03be086c1084737a1e200d239ac5df0d36088a399c7310dd610aa320c329048e0cea0e3c19b0c8106fe0df8583038d1cb61808d048e57015467a472785fa43b2392c303222d1c7625090b28e2b03b48c7470f85f646aa386c2a3215d00ae00f802a89e3172427844ef8b9213ba1e3c5cb078d0f0e2e583c288c3165423044638b2a118a136c02504d909ae012826a84e30094138426f804a09ba08fc023023d01fe010807e80f7008403d407d804201f203cc02100f10d062cb8340867f165c19f433d8b2e0cf22dac5930b69078e2e681e28793172c1e443c58b960f12382c5cb20e9079e2e681e683cb17340f245b98b2616e219dc59706751c0e834906688cb1654232445d8b2a117222fc59508bd1a1638e86848de31c7437846ed8e5a1caa35dc72d0d7519de39686768c971cb432546358e2a18d2358c72522fd1a7639286b08d371a7434d468f8d3a1a3a33ec69d0cf9199e34e86668c9f1a7432746eb8dda1baa370c6ed0dc11b4e37686d28d7f1bb435f464d8dda193237bc70d0ded1af638686bc8de71c3437947018e6e1c3a37dc7370df51a4e34987048db71a4c36d46c98d261b22372c6e50e051b8e38086e28caf1c0432b46a18e4e1a822efc7350bbd1cc639985de8e571cac2ef47298e52177a397c7310bbd)) (q (ReplayFast.packedGroup 6 0x1c2c38c80670b6e16e467e859b096e1e341d187869e0714dc2af4eff981a0e2c1f180c303e2164c2e68eff1e0641ac38c86ed09f6140c70785f70bda397c76f814b1bfd3c0e60681f10b2617343e687970bbe04dc33e8f9d097e130c25687990f0e1e5428c844d08da095c0a980330f113bfe3cf8121181a07c42c985cd20d61c6437684fb0a06383c2fb84c50bda210472f811d1da139ae03380c5033a10b42c7840107a539767358e5d018e377a77acdff1dea0b6c77b4ee58a360bca770c50b0a021dd460687789d970fa41ee87f09d8f16748424ec3830210f275ec5eb02b13a3e1fd807501cd18ae2d5862a9cf70fcc1c98c7a9cdb00cc3fc4e69895a12e441b4e638b3a16643ca4e5f87aa07c42e685930f2e043c2ce83ed07d60fbc83487f90a1e318663087129cb7389c0658e7a9c0b1d1405b87f09c033eac20d83ce9a9f04dc0f34c958b263252681c44908bd328610c8046992b453c636c4bf0b69043e72f875481cb0fdc08780e48e170f7c2c9838b0e621c4c3698c6c8c0f140c2868e6c85bf0ca419e418d87da063211cc10b01c1063619883d0811308e4303818d05be1ef404182110e1602240ed87588e17214c1d28e7f0bce17a42f885ef1f5610640898c1709ea1c2c62fc75d180702dc415470b9dc23c047818f051d863c1c21184ed1061022604780891941181e3de84e504730634041860704720e9442946078be6214a11cc083031a08e20f3c5cd03ce317c601443d8a3a05621e3c70b0e5d08e664a8852831b0b7c3de843d0c0e1d741e38239031a07ec2728d031c0106363ae81f303191b8639786f308b906360fd83d50bd6164c2e68c1709ca13d46818e0f109a06342ef868f03ce04dc3c04239878e1ef416f843d0c0e1d740fd83d50bd61b84681818d047238043c08d4f026e213427a85591c09380604180b71c01381609081f31cb61e0470288470a6e213409b8d4f9a9e023c76f4e5b8b2617343b087cd0e5e177c379868f03ce04dc4268c0d09ee11443c98795094632da11cc5e90412023c11c4e05895a047476d4d4f9bfa3af40688e5a8dc31ef42728606878f181c21e87bd078e3404272cd4f0f3d138e0fe8788878f10f42f587bd05be1d740f983d50b26173460b84f51d963a3c415884d1c0a398c2718ee509ca1cc437083c70792204c1f9883508423c5a731ce631cd2022477f4e639c160344766808f1dfd38160f98e05202a3c8c705808b012239a40688ecc9c0b3c64702808b0122398c0688ec6a02b164c271c5cd09c613b42ef868f03ce063c3cf4e8f8bd6305c27a808306660fbc1e98e8f06ca3c647048ee91e463c6c27682db0ff13b2e04187bd05be10f4303875d03f602dc7658d031c0320ac7478e0106660d941e94e8f98860fb474788349d9710f42f58e8d83120562303c2df0c0e1d7273ecc1709e934062f5818102b133e62e681f119f1181e303843d04323402736c7f9181a1fd272fc0b7104906360eb818c9c1f383c42485090ef1383e27e8d058a061dea680cd011a0717a48a54d019942023c6804c218b9a33e2342c6850a0a13fc424468590721a0e27e883a8c0f10f416f87bd0422181c39e878503e60f542c985cd0d061bb434b822301fe340a341c5eb0f9a1d840ac816f04421a6438d81170f26142c25c87890b720fd41fc8f988c0f10f41ea85eb0b260b7c3de85cd00ee063c2ce86070e8207bc0d586830d0a1a2c376869920c608840b7814902b21cea303c21105be1ef404186071842310c0898d03994202246818ef2994334146504c21a0963082303c1f30b3a063c03b8606887b0b7c3ae87bd087a022c04b8e0f0122423a21ec43d1c1d38ce2ce90969c1f020c7d5882a9c03078471980cb1cf934166828e6d0196383a610c7bd05be1d2c0f9878f0b3a063c03b82110f9607f474681ab1a0a0794346c68b0d0510f6041843d18f60b7c3de868d04221e7c6108d4f83fa1f62610c077184202dc72f8e0101a23a343ec4c218b3a063c2c985cd0e8e1d0419483d903de07f40d586830d161c443769063088a13ec2738c208d1b1a34683c5f922a932866838ec28d1b020c21e8c7b05be1ef403b868d011e32846a78f9919f9353e0468077010631ec0478ca1016e1a44765880719fa0e343f08d4f02423b44097811d02563bf44178eeb099a08cc0ab81849d97023c0418c7b19fa3a3e1c5881299431cf43a7874707163284733c1fb1d1d32862ce818f212d1a36041843d18f60b7c3de8ca10d1a1d7405b88350bce4052650c73d1f3202dc650468d810631ec03b81d70d1932867658e668d1b3284346508f816e3b046ff80d11cb91a362ce818f211e1a343a7508f831e423c2ce87470716425e0d585b70c1b1834391508f8b3a063c346c1f30c0f02dc0f286070d193b2e76580d11c1110f610c843c99ff1b4c390906a8f9b140c286908f0f2d10f621e85e70f9910f60238085011217b411b84fb00e6020c7d5904b010a0224033859305be1ef42e68cff0e7a1e2c3c281f307ba02dc19487310c9a1b8406c83c50202100421e879099ff164c2e68077031e167467f87470e820f640f781fd0c0e1c4a67fccff0fb1412e042808905be1e3c84b874a8f9b1f34825509799fe1f2a825c08501120b7c3cf875d19fe1f642fc88348f9b021404480831f560b7c3de80730f9a1cf43c5878f016e) (ReplayFast.packedGroup 6 0x92c3d987a30b4a133c2df40d7822e1ec43d384b10a0a16743f18445210903360178ec30f6e1dd43c181d7033a08e42c1858d022e1cfc3d8850501ae06343d585cb100a1ee42ce80cd192920162f983af0b81035e0178ec30f6e1ec425a850504721cfc3ba878303ae1e9c3f187b90be6079c2e087af076e1e8c131831b04963a146768e3901ae42a23f1c4b50a0a16746719085049a11243d287b50a4613da3bac7e30f5e039439f83dd07ce1dd23f1c3df07ae1dd63d3818d0f551c067ce8e43028e3ee2017c02f0f79079e0eb85f30e0100be0f3802f0f0203943ae81d70bf21dd405b83b50b821f3476f87dd826e21323bac1d70ee91f362bf85a5040d1dd62fc882b07d60f442c090708ee7132423641e783ce00be017885283cf079c0eb8d0910391cce18a854e8daf0e8473f468f8d1e37dc16c8df28d1f0b6c16e8eb083cf079c0eb85f30432419a2efc5a50b7d079e1a881d703ce10541028c5f1df5167e1208010840b20d4201882a83cf0d442f9879f0b9a075c0c6878d0b7e17041bd81e7079e0f4420083250b1e1b5c10287730e761db43b585df07be07cc2cb8ee1062e1cca102c5f30b7e170436b877504be167c3a388070fde1f7401983131c62391409b82490409167e36b80ab03e217342cf83df0d1d1b5e36b82b505dd1b5e3e686878a3e0bca2cfc59706f6168c0c785cd0e9e0edc3f086870fc620bc2cf86d70e22111c225882d181a20c23f1c4c70f9b098c17746878fc20f9c2cb81f10b9a02ac3f982471a61079e0eb85f306a21e342e0837b031a1e7c2d1818f0b9a17ac1ea83ef0eea097c0f387e10ee61d3c40387f3048e00cc2cb83270d0e38ac09b88308eeb17cc1db85c08bbf0d443b6876b0ef6134426584d70eea0994090877704fa1da4126811d04d23dfa0f3c3ef07aa075c2f983510f1a17041bd818d0f3e17340f3873b0eda1dac0f98597064e3b8439886d30676091c1db876883cf0fbc1ea85eb03ae17cc1a8878d0b820dec0c685a3031e17340f880ab03ce177c2c5858f09ee1a3c3a3880d006604dc714468f8b2e325c34741e787de02ac0f883d50bd606342e687ef0b2e0c9c39890870da6111465a84f703cd177e1e9840107de02ac0f883d503ae17cc2e0818d0b9a177c3a380330f9a16546178809026e303440647cd86f61cc4375842b06260edc3ee45df87de02ac1ea81d70be617041bd8597064e1cc43698cb50676019c2ef478d8b021e1e20d83d28bbf0f541f780ab0e621bac397863b033a163c1e984010bbe10ac07f82e3047605bc0aa41e78b9a07c41ea859707de02ac39886eb0e8a1fe409b8e6b03cd1a3e8a18cb48bbf332c216414b873a39fa017c02f0f3d043e1fa8ee4805f022465081d70f0200bc741810f031a1d743c3814b195a207a0a5c59307ba02dc0c781f10b9a3b7c6ff8e8b0296177c34781e5034a048476847878f0202240eb8e830eba063c0f885930b9a13ec2f3878707ba02dc2ef81e71bfe3a2c347814703ca3bac0fd81a5046e33ec7684787805e043c0c6881f022217ac2f383ab08851c2e088823a821f1e0401781d71d061d740878813026e140c0c781f107ce079c41a8e29018e0444794410f8f0200bc65081d71d06043c3ae878710621c2c3f9851509ea13dc2f684510bee1502385c8071062303441682d700661c2a3c3c5f903ae1c0610c867d822208da0a8c51505e5043e0eb8781005e3a0c3c383eb07ea043c09b81510e961c043a24151831e164c09b850307aa07c42e68cf90bbe079c0fd867d02a23812087c781005e075c741878707ea0fac3c587f9021e3bd23c5cc0d02311e1e1ea85eb031e16740f885930b9a1d3c403878707de207c19480b70f1620c460684f7105a111428690868f17063c0f885031a9d1e1e0eb874f0fe600cc4038e291bfe04dc72f8c0d105a1c2e132824d1c711c061648f948d0f303427b882d088a09342bdc57b0c9f1b4c19d460787ca3182104c5190bd900be0178208885f0b2483042099d061d72102c80d181a202206ec3fd05e502ae2878606805f1e040f885930b9a075c650808907c61c2c01787cd0f16177c394818d0c9e1b743c780b706561e3419780ab0732037477481370f2d037619783991c123ba401981470f123bbc1fc86870a2a08cc01680ae81570f8c1bd838f0f0e1a1c3c4803301ba036c03380ff015500be3858813031a300c0c6882b0112075c3c0870b040a0f8c0f885930b9a00bc28687290dba0cac40e818d083e0224197841907320dcc85185ab040f13dc27c85110a8108162c983e303e21734017850d0e521b742ef868f031e1674061841f040a06341038825021e0cac0f288190732399c1c78e6c840f07c4286818f026e300c0f3420583e2173428685df0cfa1ca44068137089233e40f3870103f602dc192880518b20f443f78151841200cc0b78150805f16741f1841f03e2164c2e68cfd0e621bb437587190b6e0dec1c78385005e39b460688090fc6205c0c6832f10421a1c05b87f5006637fa017c18f07c604dc67c8edf1d4a38a47ca8207040a00bc0638cf305f20c0c2174e6d86f6030c83488190fce0634197810f0d0e39b46ff4cfd89f6143c2818607107e303440683f921791c2e1f1878103e2164c2e681d719420e2c77f870b0b3a16dc38c86ed0a1a20fa385c38b07c6164c3e687930dda)))) (q (q (ReplayFast.packedGroup 6 0xc6c260854e85eb095c17a5167a2ce16da8bfc081222d45f612282f498d70ff438c86cd18d545be2e4844b0b321c448b7517b8b4e0dba8bbc6d30de9068600c81a0a2eb095c3b95171870231828b7c7190b6945b637687190b7145ae369833e95b3048424c471d870a0e3c56c470d8e3a1c328b2cc8d0e31458e02d822a99df33bc6cc51618bea10fa1a0cc750681456e1c58340a2b3020c057515789fe339a374c4310dd216e28aac5271721454e12590b6a29b0e241be8aeaa29731a483551438e3216ca06cc10101b144fe1c18b6695df0e241c5837d15dd44ee27e84ff17a542be1c28c608017057c00547e587d21f9261ec0f5187932b62518cac834f01540d3461f847e187a628c0fb18a11cb602a872c88c713fc231435f8b360d7a76dc1f3215d39ae1498e6a9d633ac476d40c181ee0302617c4ff185d30160278c04a27317d42b34c29809e30a289bc16522c11c9e02c872685ab0c0416a4725804a1c9284ec2f921393c1e00c8f0685eb0ff417a4e098bee3822899c3f502a11e362d3878c900b077440244ef89fa13ba65ac3df196918f6024863c98ef144c63b512f88fa048a0a5c5f102953b862878ee0a25b01bc41a512b8b9a1ef2892c36318ad448618b842a99570e9c1988caaa22f0e8c1b85115894a143465b51138b1a126a887c555199a16e2886c58f0389442e307802a823f045408f4cbf997e07bc0f988a0918f0f6446351039ffa40342768f9c88c7093423150fba1f6440c28385051695440e87d8be90a162d5287dc4fd0a0213fc5a650ed92ee14245c9435f87020c9c1af48c787ce0f9446350e587e60d22862c5af0b5a09e2861c28d1eb93a965868527162539b62d6844d09291c76736871c8e1b39b46e5870d1b9d39b67528e6ca17b130425f8b06a16b2174433824d10bd42ce02782ff034142be1ee90e4a15317dc2b1509d847e0b64167509783da086223fc47f04ed423e2f781db0b7d41a61fb90678bea3a22830c06101e60042825c50b08b932b62cc8447195a16d2822c50b210940861408dc8a02b0f64194833aa0171c641ec83290d9a0cea7fdc3350b213f9633f807a9f37402c7fd84ed1f353df607d835900f53dee0bc81f5044d3d767ae8299053e40fa7aed01b054a4082791c3ef05e53c660b581631f513c1e068804b006d3c1614b8db89cd70a2c7354d83828e360a6b6cd691ace0a046b64eff8e3e16e2302c60506413bd609b90629dd7182c2dc4ee58b3616da76dcedb203a0a9c8104edb853a0a7c8224eb1850e0a4c148902e9d4b0a44146829320a93a2e16e82ce9d1314742f64dc381da0422690cdc305ba348216fc3d905bd3a167a0828d1e8939b673682a3054a4112736d03b054e40fa735c2851b5d127622484ff08bd126624e857f0931399e1fc8c7a9a930a1c7f44d2b9a563b140658e129a5703440628e028c5f18bc1674d2984820b3a679c0f319e5344e6898d2b1a1a031c6944d139cce344c0658d489ccf03440628d109cbf38146c94e458a3211b2718c0170056094435086109c5714342324e09830208ea702c28d05323f920e9c5a903a6035a6fbc327067537ce350824e9a9f126c623849c9a130fc40714cfd87e217b2351c44d0935069e30a86ab051a069a34ac0f301ea1a52324c8e9070a23e230fc2f905b20b3c127813d8d461ad205ec05f019602fa005c1e1028e187c05e8003001604f230fc6490c8e19c430f9161000a00d2060c3c1018104f60ad813c99db03cc030807e823f058c08f456584c209941a282c28ac315842f3856499d303cc03080c50bf9332e63485b8995b1c64377845c994316642d94c97865e317e2d78590985f092c601c44908b920d60e690e2901314141ef83890966092c64647e583f21f923b9c44d0ee51f9628780330e5e1af417544ef8a4e112c27747978a1a07d40ba81548e130eac6474667805e1ebc3f286670f2a1be43c98ce9005e1ebc38487e50cce1be43c985050f2a1e5c2f986ef0e0e075c10c823502de154237cc117005d199e423802f022e04740eb802f0f5e1c2433386f9005e3b0c29e81d7019a1ebc38487e5024202242d3827d043220242dd8c03109a20d42938f5e98073a847be8f751ef2149c1ab8818906b07847b6881d1d120d5c76a48099eba3b6c0f08f7a8df33b0c2f980d70b820edc26d4667823a168428b84f702b213d4222816f0a4a11e437c866702651f9676188508e1300bc7618709022e1362384c7af024200bc76181d70e121e6440488428e1320d473187af005e3b0c0eb87091f3a3ff42da87190dde1f9429e884109da40323f2cc0d0a2e13dc41b84450a0a117a384c7af024200bc76181d710121f9429e8c0d0e1214143c947e5824220243cb900c8e131e5c60685170f2605640b7855119d21bc438447978a4a149c3f28796906b1ebc09081d7108a1e6c404c11d1ee11f9628b84f48fc712a442247af8f5e12840178ec303ae1f9442184ad095e213c3f187e88fcb12fc3d784a103ae130425488450fca1f8e1db90a08f5f00bc76187af0b4a214425f88528f5f12840178ec303ae035c3d7884f0972045c41d47af897e075c25080d7005e1dd625a81171079079e2d280d78be616fa066c02f1d861edc3ba878303ae033403380730f4e045c3d8850501ae12d43dc85f303ce34243d787a9196a1b44379846519d2) (q (ReplayFast.packedGroup 6 0x4ac7b6525d8b160f428c6c123153929c68c689a6942f29c40fe8a16a4b70dec1b8871ca4b3164c8b65257889e146427b4ab98322317a255cab909553f066c58fc1050e3f0a4e9c2851b7527464e589d10716274a8dbc1f50a1e46da92ac1f103ea28b2929c1fd14d9487e2878154a367487c8d9518d97fe04dc538499385160a946c9497b927a269c4d1897d1316267c493818f0b2646324abc9590716255a4aec95d13260e244bd516f8b2645ba80bcfb1202e07847904f3fa006109479f525187c2494279acfdb08523cd2928c3130861493e2808a84a2970f7c1f08b2a8d7b140435e50e783fa07bc8a5500b9f7204ac7b84b6ba49e402c5b54ae79632091c5cc4ab994fe2a3c1238a9e953b16bc8734a09810206fa4f8ca0913e129f65738a7d153a0e2455c4ae795ce0e341c58a78a49f2c645cc838917c5402e1c6838b15fd12ae5648ac314fe2a7c558900b095536167ef83c11de504b60968f61025e3612924c313249149362cd8599175d04b609681311ac5181e2c983810c0d492e2838c94a493091c1c49026a3870fdc62e51b9a372470a394c3f70e51491e8e9834ea48b49141c6838115d5491656f838716cd490e53a8387152149062ce8a14a47f179c17b523d87b20f9459e523b8b922e5291cc59b1dfd31f61d98c7c8e53043422143c5878a1ca291bc3770d8543a62d290e8a46b092c2598c2ea1d317c41d890e8a4672afc0fa899aa463140c4cd4b65870a2d92857c593215d48ae1ed8b42a3db17241ed91ec85db146c12a82ec9dff112427f922a88bf3bfc22f4971870a0e2c4b8522f89fe488a763c4ff089212e4763522d872a31ea915c4b9210948a628d82f68d2f19dc34b46238c460c7277fc6f31dfd489e2248ec6a2ef45dc2dc52258a1a13fc4bb52238b6645de38c8d038dde340a231d17708c54886126824b15a146ce8d98b84936f0edc4db51ffa3fe2f8290fc3df07ae2de28d2c5ef0b52073c8d2521d8b4e0e844db521b8742170a814d02909fa140c27f8998a14f17248538c02a433112c2d0852708f3047423c51bb84aa47a2173c42105cd46661c491baa32f465c8cc518b8b2a462a90bc24d202a48568bb8464a427019c1bd833c86e710641b94e47848e409c81282db1c8d48460fd81eaa41f07d4376520d832645060eb9140a417095c28f82eca41305dc2a8510f862e12fc0bb910e878f05e41e35207839e438a1e2c6dd078907761db81dd2141481618b831314f5154e18b8552a40707542e1520182f215428ffc52717b147f612390b6a3f711348c74c898a3232228fac5ab23e947e613982c2a3ef074463c518f84e6463a8b8c59b22e147d6139849a8d7b0ca41648389048e0c4c19d82e70d7a1b4285cd0b90b6d456e8ad850f0a0225da8adcb250a06257a382c3290e0941de1949076a1db15bc6984cc5889a33125e4c5c917912e9e5d385010a0625925d3cb430a1e263a5c1d0ed09fa140c4bc4b6b970a0e3c5724a0994120e244e94ae795ce2a52577c17504412b9e1c78a7495c727a41c689d08e3b2b9c577871d15c52d8e1ef915a95cf2d8c5738b6a96c72d8c5c1838715b92b9e1c0838d15cd2dae57e837f174d2b8e5b5838315c547ce2c98c60a3e316742cd89c0a3df0f841eb89daa3db1ca436e9076a3d747ac280850312dd47ae4d1850f16b12c0e58185010a0613f44b64cbb804232ea587c31706262c3a492c50309fa24928f4c3fb00e20eb41a74c9b8a32326a8f3c44d04ed45d628f9174a3cb27f41ed89dc9793172c5e451e3876e427a8dbc5cb236d47863768697044d2c0e5818b550a1e26828efc3e307c2233a581c5070a1225aa1cbc32f072d12f68ef84b1097a2c0a8efcbe9096e2c3a814d0290a1214144cb502997d214344d04dc9a05240f41438dc8a3bb0f841eb8b3ca3b70f8c1eb88f481b30f8c06c51d9870a0e3c575517b920614344354397872e45ea1b7c39906dd2ee65a083db1771475e45283d7114d319e2c98c66a3ab45242db434d848a0d328e9c24519c1420e84185b2a3a3146422684c508d9473e2d58590a39b13fc2818866a3970eb41a451c7a38e0f841f188caa393472454283e9114d47261f083e3113d471e5a083e911f147168e28b4707d224028e2c3e107c6234a8d0c5192341470e5bc83db1655470628084ff16412dbe5b783d707ba23625b7cb6f07c6235a670c4ff19c2300a8dfc50d0dd946ee1258c2f8c9e300a37ac24b185e193e32786f4a10f0f9c8dd445788ae421a8dec38904960cea8ddc3d907be23c28dcc3d907ca2cfa8dbc3291a6146d61268c8ca3670f641ef8bbc81bf00cc06f51b18716280a8d7c3f5087115860b785250ac1135e26b83b70b8946b61ef8880a27b111c2cc913ca35716b40e24585874a1612698c5971a61469e2d7808106e5469626585bea34716ac139836ea32716648c951a18bde13442ae519f87020e2c5d1519789fe465a8cdc16f0acd46668cc850d0a1625aa8ccc9970a1e2d2a8cbc5030a02259a174c0330e621afc1744b299652465c46183e111b1465e1f183e9163d2ca61f283df07ce2322471c8e307d22ca239ac1010e69465628084ff1195464e25185b4a3230e8c1b7518f8b5612528c6c32922dd462e2e4844909fe43028c4c5a5093d461e25884b31621460e1c78387174942be2cd90ae98d70e2c63585b8a303) (ReplayFast.packedGroup 6 0x39ac3d141c7831a43a41f5826307a2163c73581e90f45030620c839d0839003e8918ad91a320ea423780c11a46356c6c081e1038e1a9c884800f0196066c69941c79b8a090418084a104e209b41ab827f050a37346d983af04c50306237830706b203046ab8d7d03c2071c138826f047a09fc6d68263072e20720e3cd570d4e44240e3800e818311bc39286a72212104469d8d1103c2018406044118e4a1aac3718359060e03e42088d4c9a7711bc3929119060e03e4012816524e644740278d58875311bc6d18d51075234ec9398da89a3307ac04443a99b4634642d284a11b4a43a41d482631cd6368417792b385ba1f6a6d2cda31a32011c25082430832106c2f483ef031a18941328da5256339ac16d87daa4e703cc030835924e61c9256cc5a5094216fc2f385ef182e2b62891c5a50942074c0e785bf0bce17bc0c49122a55f07ac94d52ad9d860462954c5e702b14a16942883c98a301846288d80a54f1dec42481370f6d4a1625a884ea2f3204441e87fd04ca09341648dac920f06341f78265057d1e4e3c9890710a535560d89096920f35546bd8db7120e12842d281db0b7e179c2f485f10bde305460b82431b824a141e791788f27211c95484a5254e048c6b4811d039e1e4a955c4a5095220ea954c4a510793cbe08782c31e5e0afa953cd551af636dc48384a1254e16fc2f385e90be217bc60b8243079e370427a928522f14a9e3e685a90a8604a46e084731ad14a9629f89b50a854a8e2e4850107d21bb2915c4b70b36420a446d22b11260f7c446522b87c60f9c52151dd952a0f8c4505083a106300a8ebc3e307be236a5dec8f707c62ef2556d1d707c60f745564bbba3ba48ac5dd51dba3b623f41ee8bbaa543172427e91f2a53f07e41f186eca53b0934601529b9d8600ba94cc05d01f601ea671c50519c5499e2929266a113422493b529780aa4992853c4ff214d31a62ce8c6888f3168423c4ca9839e32a294acf711d5606947f052938b9a07bc846414f83e2053a646cc8d2285127e2c8849f252306dc0904f87822e062a7b1c3f904b60d1a0d4c11d035100167c28f871ec600147114f2f84ca0e9c1304ec180aa0144797425181a2006402580350a1e3c1a09ec23f05a204f41284c6d8b3a31b2573c45115cd37fe9488ec11bfd4a460688dfea51f168408e9268a51b0fe41a74f898492412a737c59707ce1bb2730ce611f0611c47c44e6188ea11cc81c4e0d9c1a3792605c53f18161502706ce6f018e39826ffce0d018a37fa760c0cb1d813336666855497df12ec5f7528b89da1f9a944c19b04754a1e030807aa50b36f41e08db6a50716c426f528184820c04136527f802600aa0f2c18f03c949f617f83091c9132f60768cbd00f10b96172815498230a24608430b86160bfc21541ad8042008c0d6527b894611ea93cc081015d324e2018c92a437182c772518d85f20c7a1cec5f1073945b62d3921aa253073c653414183220502685c4b10a0a1654685856d0ad64302867c073075a0d2a805c075191d3f167e28e4b028e3e9a35cc1cb21c519c60f986ec8cd3174486742d38b260fa40fb916c828307348c6412d804e04b4805400980b644a2002c4ed02c20c1416d8009028e001c00282d1027e19c435c400985b6051c276816100b60c1400480390c3219a434e8141016e0b4a93bc301048209aa93ac45124cd49ce35590ab00f50cb602e832d06b949c67f184771fad44861f09120865702dc19551cb87f601c48e5526f875a323a0d4c18f03510d6e193835aa4db0a1c81551d587be0e2c8ea4ccd999a16d2935c359189549a60c781fd0351157e28e85f70302157a623c5a5188e126a933c51709e5447e28c82590ee5421e248812281b307dc06c41a785f6069a1cec5a7073931862008c6095cf144457342ed87f20bb25b7d08716dd300e27f8c02993f0fb464f50738b5241ca300c0210c011a56075869485e3008488f42ef85e217ac17752658532005c0154c4b834e0a348558715001a000c62551bf8b2a46fa067c595019d47f61ed8712873b0e742de51a78dde119282cc3e523f9410e1d590e498d331a42da442d82020f8c2164eb18a8615724e9ceb11b62274c6e74dcda0b2410c1498dcc990b02048d3858f1909498e60d81ea801701340055257a1fe011a247c48f0b2127c62d6849a93a327444f843f1822e0fc2564c50107c242ba50bca171591490e541824714ed053e09b814ea1ef490c1c0838d14ed1eb63d690f70d49452e1348bb69e0717342e48a6c98bf172c2e68a56979b143c2818a3c95cf14dc2794a8b8a1e140c54543f187e201bc073497ba2962e141f28b468c830f7c21844ab8666317a1f8c3fb07ee2dac3208e8307ee0ff41fd83f107aa17a45e6897b1e0612aa320c5e90a322f3457385190bd20ff45e692570ace12841ea83f107f62e6c3204bcd9d06060a320d12d0c812b9e2628566895712ac5738bcc9e0714642628f02a36f07bc49e4bcd934e2d7c5cc91b7179943de87b81470e71301600d8c04a4c3064c0ce5081826e4202320c5930c8125ee5cc897b17c5497e02e807a8b1316248a04ae795ce2d7a630c303091925ee5ff8b1916be1af45e64641a3d62f2473185b30e321b34320897b03e23182571c4ed027d19065258a571462190451f49d195c60e3c4e84aef83ea2bba6cccd991f6e))) (q (q (ReplayFast.packedGroup 6 0x1f4441787f702fa0c5c6c54005800a0dac6b943798fba1ef2002c36f1cc211cc23880051da90dbe1b7847308e23d6a1b7cfa908ea3d7a1b5c4751b810d0e05e81c709420d0c42985a922510d0e250818903a60d4a05ec1c7001e12842268e6d13e20dbc106800f038e1284736844d13e20dbc0b780bd181a14648e8855b048a0dac0c181d31986072c0c8884b0efa1ee40ce8503026e053c03387390cf217b466286cf07aa0d0c192833f10210dbe05e836f022e30346548b9b10961ee43be81371aea05d43eb81cb1aed0dbe606853e817b3034250836f017a14fa060c177026e389c7c882db1f2502f610385ad193217dc3eb80c101790dbe60684a1040e212c106855b06de06c406087d719863b0c11687b90efa44b409b87591dbe38a40638f2886df045c0c181d1068f33ec11b420d822e06120e3c00f0942071c1a3836f041a07aa1b7cc0d06de00bc76181210a7e12621b7c11703050d1e0e3834706d7045c00743538fc6213a1a3c18305832e6c33342859a5638320e3c1c7050a2e6c3338210850b071c250820d8242083484b420597361ee20e3c00f038e08143cf8285051f045c3c0428583fa3034426813702ea3e3a102c1eb0f79071e3ec81eb005e14840ac400f801e071c102885284e300bc108420d8b06444a102c4a1040a17bc01683b703b61712102c121041a12846a78204848716043c683eb07a108362d28204838f003c25081c7040f16a401683b7240508169558846838f003c41e84a5096a211442785ad017a03040d9d2ad0fad030610d8c1a817b20d40e68191010e070a007c0bd001e030441b8845025212d442141298b52128489440c1894a20fa05ec00f0f2602f40d981291ac2352c0608543040e163484b8d6503d20832060c1291ad60c0468a8d4b1ac2009425080c11ae611c4422884109ea13e42f385170a2a16342de87770fee425c0e38033006230f46b241c79a96017c0308d2d011634da05ec57f0b06425c0f480bd040e213205ec089025213842a180bd018206ce23a8846818335842768d72817b04a46d18d411ad639840d28794801f003c05e85830b5a425a05ec1b3018202f403b800f08de1e4c2508205038e12542c5858d08a20de484b819f048609c46e28359103612d440b427184e213b46e892731ab909c66288d4c848720e425a8848838f12841028d4f001e4a446aa81c6840b003c25082050b1a425c8948852840b003c250849b2522128424d800f1aaa329c42941b3801e12840d983cf07a617ac2c0858b0b1e12540f68c17255a08520d9c00f040a12840d9818d0ba21e4c121841b0bd617a41e583ef0b5630541388907182e39ac24c84950fd616346aa85be84e309c42c6909703da08540e98ec3107a20443fe884b0f721df412681371af109c624d92910b21081625083eb07a216042c5858f092a126c6aa81c71e5e17d42df883d09761faa0e3c4a1182e179c2df928483670634131826518b20fbc2c0858b06660f3c24a8c2508363cbc29f40bd88de1e4c25080bd0366343c6a080c1077606340e3841b07d60f442c0858b092a081469e826304ca3cbc899853e840b0904180828505ba18bc13641c7831a0eec6a082410602343c1a8833304e23164353826506ee3a2c69e40c183661e4c2508419083a03042d581c7040a0e6c1318e6b0fd5081641e82c1051d071e197839306e906ce00784a1036616ac1b58365038e1064060883d10520814160828f068e159463d42c3818e041a160c4a1021e213c25982c30fd50a3e408883d0f26128413287fd058209343f5828f1b6108162f583f507e630548bc884a838f06347d58c4318b217a413285bd0582204441987fd24921faa0d9c083083610740dd83eb24ba27c205ec00f094202f46a68d7d1a7236041e08352817b02f400781c70366085c04190cd10a506ce0d98d94838f128400783530f26071c1648205010616b40d981bb093227c46058451194e212a102c20506a70d4c10b9097010643342c783d310510d4e2d681b3037612644f88c0b0b160f4c6538828838f1e4c1208301001e11bc0e38353059e1ad488c865d04e209b41a882850106067c0dd811f1acd0d4e120830108de1284102808306a61984357826d050a354c1e08db2840b0904180846f06a216ac13886ad0cbe0d4c84b858d20d9071e3c982410602003c23781c7040a09fc13686ad0cbe0d4c84b80830b1e160c8c842058776003c237879304c2098c10286ad0cbe0d4c84b80830b1e160c1b7420584820c0423784a104e20d4404185ad036606ec24c8c0b021e08146cd4353833e06ec08f8d4b078235c20e3c24106020b3c35a91190cba09c4136835104fe0a3c0418263033e06ec0c6811f1ade0ebc41440bd88de1e4c69a8d0f1a8e35041e0830701ee09040e382cf0d6a1adc88c864704e209b405e835304fe0a146938d451a7a0d1413141c79a82343c16d8d42801f11bc3c98853224634641d481c718aa003c6878d391a8e35040b283070482350c012804f0d65071e25091231a320ea402380c1031a071c1cb8d171afa1044121841b0bd20fbc3128265256235fa208cd7d1a2e43a413184111af10e5e25080c1031a16940f08d111aae0e5c87482631aa610461778e6b25650e5e060824308360f2c1d28374838f1284060818d008e071c121841b0bd20fbc31281eb04ca) (ReplayFast.packedGroup 6 0x3b6a163c32f239d090e1bd8419190a13a211cc7a10b261e140c784e519f108661fb810d18f9054e1dd83d907ae0d1c1a1815305da01c4102810d01c1054e1b591b88063001409d80df000a3034018811702a60b5c2cf8b9b07261d5c2c9806f225a08e430341538b3e1fec10c917502a50866165800483c71e8c8ba87b283671d0c8ba8744830f25bc8ba876882a7001425f84ad108500c685f8c0d01be0eec5cd811700e60f2c2e28187042202240a984110366071c018896f0ec21cec16481fd016e3c020e3c3a90ecd06ce1fd80e682a7303400284bf109100c609b80310ff61e6416481fd1f3d037e06f818d0486037c0c680050972130c25688210fbe447c41140df81be045c09cc005097220fa06fc0df000a04e45cd912b015606cc0a781528367164c037912d1e86331c3c782050ee241d466b87ca82a71e043ae81c706a604e40558b9b225600142c9872f0c7606cc400803306f2054a0d9cc0d03c5037e09c80ab1736071c89580050942075c0d983cb0bee44b4033814f043208ec07f8111058e0d4c2c987310c9a1d7406f8800858f1dc470085eb0acd08660d9912d029e071c1a983cb00ce04e40558b9b225600140b78119058e12cc10c87710eda154c2bb876e896744b45cd87a70f56154c2bb87a8858f30348968825101a154c2bb8818843300142c99080838f04e40028219173600142c981c7181a045c25985c5097e181a018c13702f200c42718f8e806304dc7c88edd1d46389c7c782c701e6018401881ff03fa1802303c80f0ff61f543db879910921dec1f281ef031e07f461045c5822e30345cd81cd225a167c3fd8757254e1dec0198e288b3f12fc00244b3838e045c6068b0317363c0c00281b3079644b403385530966053c2bb84bf101d15de2c98327070231cc1f3856587ca1d120a7cb9b029e1cfc0f8873a8aa706442e88333198a0502259c005097e206a09cc139048612cc0e3413982720012259c51f1e4504e625981388a7b166c30345218a16140441c44f18b922132274c4e907020e2c40a44e990060e1440344b387de043c70041398272208409484c30fbd126618b8430892b0014256875288eb2034573880a88e30c9c1c0833c882300145cd84bf0f6d0e4e3bd92a707261fea1e8d06b218e418a1e5c6b903650ea63a087d30f961f143d08397826e0e4a0f1cae703c50e4e0198e2f1bfa0b2405b87b486df17d4657414f973607dc0fc81f30f42053c3b1434386861d2c1a983db05da1d121a9c35307ce0fa41f187ef06d7043c40343538e8e0f941ef8745021e1d3a1a3c3db07ae1f6c08787e086870f8c1ee8ecb021e207a165c4c30fd1090e0028219897e209a103c3f3074e31fa102c2050fe60f5c3f8420587b60f8440f41e39cd20012055c0ab1dc225ba0e3c13b0009053e0a7800483672e6c3d7414f9d86045c09dc139097e20ea09cc4b9000904c61cc80731ccd04a612b82ee800b214c00284a1025209dc13e812d83b645b2094c005094216940968275074a04a2096c3b7025904be2728782825b1694250812983b6170a05ec5d107d617b2059c517182900465cd8218801f12841498f5c800b0014250800f002202cc05e85a92252073c0c492a90b7d02f605985a9002212840c19129039e16fc09481190bce048c60b8e6c8167076c0908011094202cc05e85bf0b4e1f341218083083a150c0978f6f1d3e3da47688f671ee611c49394129894204b205ec4a10bde062409640b38b4a329c6a740118942074c5cd81d703ce199a007c2050166003c7618775109d003e09c8123000a04bc008884b016604a400780e5106604c4250877d0a0604dc0f881cb0d72046465180751cda20441ef80bc827300140978011109602cc09481391d861df409b81cb1ead04e62508353109e16b425a86a3107904a60ef801f024202240eb8f691c3e3b447b38f5702523a7a059c01110960014097801f0fae02cc090879b17361ee4044821103fa3d647698e211eee3a847ba8129827604e4024801301e60184180859e816744b4007c2050eb200444258005026204bc25081f3001e048c09080b31cda149409481b30bf2071c3be8503026e053c33a86890df613c42bb81cb03c63e340fd8346838f3b0c29f41b3822e060c3be81371f1a3b740cd8e5a82531d64008884b106604a43eb81130202045c0c1877d026e3c9a094c3e303e600444258129017a13f4281884f1d861df2094c597102206340e58829016e319205ec5250b9a004442580bd109e13043f5872f22ea18242a987fc817b173476190810ef902ce008884b000a04c401384a1107a165425d84b509fe1fac4278f2f106606cc1f181f30b9a04048f04011981a20f425284b5108a2b9c427400f8eb2001400780b3017a00447678e1b0196066c73940bd9c4a3b5c06582ca8167388c76a80cb033639da008c4e9000a003c14980111c3a37ec61581e1016e38844148229031a1f5c40883e7252500461208301027604dc09c801f0092004c0088a5305b63b62008c0b3016a0042007c01f1ed2387c7688f671eae012400980b3016a0c04120813902760042002c00f181a071c05e8123000a1914094884b108a1ee408b877d026e150c1b74005817a0d0c0e3800f09420d4c2d480050be243aa002c4a1040e16a40e98c0d0a7a001434385e921d5001609180051086)) (q (ReplayFast.packedGroup 6 0x8fc05c409380a249aa047c425081d010e1c2838b1521000e00180431bb2024c0958d0c808737a43a38003012634343138de505f6048c23784811be205842a5852f0a65000e0498d0d1bba00146f780f9008637642428002808737a43228ddf1bba00146f780431be2075c8b440439bce37740478ddb02c637a439280931a1a007c021919d0d2614d2021cddb022a377c6ee808f000a37bc02180ef045245a40c481831be215140a28de709da050a07ccddb1bca023c0498d0d1bd2379c09e81b51bb2058c07c872d0c8e374a0dac13d1bca023c0498d0d1bd2379c8d486a706ee00146f7912f0242123c27c8cc31be2059c27682d51baa33ac396413d9bce37940498d0d1bd20a340028def027a37648978123091e13e40c484cd251637c209ec08f012634348d486a7224e00146f7811522d237c4880875281f30bec0498d0d0e4a007c6ef82291bc203bc0d2864d0cba047a047cde90e4a00146f7808f22d237c40da8dd908ee379423780f91bce024c6868ddb027a30c46f1413d89da0c1400b8299082208fc09e834708a6301a07cc0051bde023c8b48df10556378c6ed8de905fe1c940498d0d1bce104411f84ed05a21ce435a408f836a376423780051bde024c686808f0ab237c46f4816b08ee379413b827f055e0aac6f58de3002e376c11880f9045a10a46eb42318126343413f8de90e4a0bfc31787610461023e0da8dd908de00146f780931a1a007c6f4872509261d3c6f282ab1bc6005c6ed8163022a023c6f68dd504fa379c1b682f9047e41846e9408f8556378c0498d0d011e0d0a249c1b51bb211bc249874b1bc9124e2378276836b11bc04980031a1906c617d80ed05120a3a049c6750126375a0d7c2fb0502299a001c1271bd2377c0cf81b5036206bc6e980031bc1123e2408122846308c46eb448b81e233c2244c48b0926164203fc07f215a49da1b3c489091d023e07d80f11ba6023c6eb4343803e0bf4392874081f30bfc6f384110eda13b411f8342800703e4010872500060d9c309876f1be2421c6f282fb0c9a376a1b3c725184600ac13f828d054a0a8c6f28def1bd644bc242836704f1000e07c80210e4a001c00180790c7e19fc09186af08de1c3c6f284911be21dbe17f816d223918be011860f0d62377c077cde101f2374c077862e8edb1c946f3841105f20c723b0c051005514d627685348ea7059c571474f88de1d3c0918dd88e9f11bc3a5c4770a8237c2178c2f104d50a3e1ab828e8e8f00146f74741a23a1ce630992648e4b015402c87248e5f0a0460747259bae19d468646ff8c7e1abc13746fba15a01f2367c35904dd1b0e41a81208d6f01641d483930d9218fa359c24104d91ab61b18cf48d13016c67946878a96458a32fc2b3090a09da049c0051bce37bc0168de90566024c6f2464d82ca4472047c08f1bbd191617c8de681271a1c32280931bb91916322909519be378c02c8241004a0be4326826d0d4e44641bb86c5223a0b4417684e10a8a14ac29f8df08c9b425466f865f00b2090401282f90852304436186c10d8e0ddc358865705a20424296821b22d237c2049c64d01da024c6e9464d8d12009417c80590d621b04326805905f237ac608909519bd1a260ad8dda8d0f0a2432f42318462377a330c05b0a9a0c8a297c6611bb21bfc88c852f08de048a297d1a91bcd050e0b3813f028614ba33cc2ad005919d60518dde8cc311dc184805b0a9604ac6868ddf014e028c6f58dd707260a24362911904da09046f3465f9bd619360538dde8c8f377c317864581d63752317c08f1bad024e0498dde8c4b18946d8828d204d189614082871b8d181e286850b12dd180e559838b152d17161c589188b7b37fc72e459f958629a40fe8a108aef283c55f81fd14c90d9e1b383610b21154e49381fd1279139674a84211d31138e8358a0e8967111c93d4495934e26541c5897c8823104474382dd1bd1104617182d91bcd0f2e16c813c875303b41ab807c87270bec214828906450de617190b286d701743004353809239e21a3c2d905da13b41a1c6c306ee0b42176c2d9231902fe07990ab0c8e195c03d8c39017d0a3e30182f10487003413542399c0210620f1c9f3149607f454f41b394a227ec0fe8aaa829f17bc2e785110bda053c2de85a703660fac20e41b38bde053c2de85a70835061e2d490ea82a707d40fb885a829f0ed41d2841a82730a341408db481bf0ed41d2841680630f9c1f48b22800b00145cd87bc800b053c0d9814503061284002803102720bb428c8c0d01be172c1dd81df03e2078c3e987d10a0647442618245042a054c3e08187047244e412c83291a62073412141e3836600140188139181a037c2c984c302ea054c42681f10b96140c84041b3851e04e20c3c7d10f82447c3e4414f85da00c409c8c0d01be00142c98ec3173600bc1e5912d00e6053c0d987790eee1cec3b1876d0986061c05b83290a0247b20d9c0311d8604e45cd802f225a0f2c0398353029e0bb406f85cb000a164c26183430a0606cc3d981e30e7e47443d2824505920ba21a1c0311d8604e45cd802f225a0f2c0398353029e019c1768c0d01be172c00285930fce11d44208129065247440558731048a45aa0d9c005098604dc0188ec302722e6c017912d03a2037c7ca8edf059202dc0d9849485db12b400242cb8202) (ReplayFast.packedGroup 6 0x3ada01dc2b9000a00ea15bc8c311a2231446387fa807f00fc03c416585f60bfc17c9038820b06c47e3407d86121bfc03e407f8032032c339403f86ae1bfa01dc121106a18d4090819f0c660adc156827f024611bc03f803b207e41341808104807700ec04e86350242067c31982b7055a01643438ff28077048c23786350242067c31982b7055a09fc01f8045020a40fc01d81450d6d041608286ab21560ea451a8f20820b09bc359835720a100ee01f8fa71c9640dc789816505b6031c809810500751ade09186350242067c31982b7055a04640c1818522ea01bc10d85450ed61adc2148f1300c232f23b5ce5720a23c8416d8655818e1d1203fc12102460274319863501da067c15b82ad04fe01bc0398655023245d439b876b00b21a1c7ce815b1fa23f24778835700c201fa3b5cfc51c9640dc16d876a8e6f017472990f31e391a1e07682fb036218040308f208cab045c0ac852304c918d6043819b1d5518ce04c809d1e7905a60b4900c88ef048c04384768c631bcc230461d822a058c09f453b83623bba275c4eb1d3a03ac74944eb81e603b476642518b264542108c72f0417314c620414786aa1fa2083c841113503be2018af081c30e341c5895881a3238c1f383e511a101b617f868680bb3ebc72981471f99013682b85491f9500d6930803521c6022201ace811c7a0064753805d00da051477b80cb006a3ed40268736806b00d4930806d1dee438c0a28ea702423e5c7b590fd0a763f6a036ce811c7a006401a8ea700ba49840688fb501de3dac87e8fdb188a18e431980e100d9034671e8e811f2e0344070c0cb1ded03460a3804d1d020064753805d0e6d00d67408ea71e6e038493090e31c7a03b402e8ccf19a20064068804b00da43d410586350436187432a8035006e0944083877107c22a74846420b80ba01b43188637188a04847b540e181c2084474080c3011a3a9c052805d1ffe38f456c8019028a01b431886350c6e187401a803d24be0d5c7f7820b000a4002108cae31d02365c00a90e301864984753805d021601b477b86310c6e04847b584eb04223f6a571d0e324c2022256cce3d1d0203840468ea70186042c54e81831f692a7602e804d003201b431a861d006a051c7cb4a9780a201247094a67875a0952173d08b05920b9a529c5950a0a19c2346c1e50d1a4a3a51bc595214d28461c582de920f166425685b491132e4c2808b26851712dc775828a90b707f4634484f91ca0e34460484788d60722420c8411161211618291308e6b0f8c39a41e583fa0792421c3e3170921060fe8886907b47741f383df114d20ee519838b146d20e659284fd164d20de5bd84ff16fd20ce5fe84ff17e120be28284fd17d90dd62c18374904f0e641d68274904716744fd481f87f23072161c0eb0585206e28492008f73142c3dc46cf860e1b3a0d8c05903612066076807c872701641c9428b87be46f209cc28b027112ce2cc84b280130bfc004481587c6318a005c0f500151ede1808d288ceb17cc3db41d583aa19d2397c2fb0e5d204629186688f5b441c3d6480f8a36426a405c0531d81201e024927e90070e5464147fb8b2e45c22bdc5970af51fde27f92348fe70f7c8cc47f18a1e443a3f7c4ff185d1fae28592168957174425543bd87ea0ef235ec3d90d790b0e02582c28fd303cc94347e386060b64212909d246e1caa312c22f0bd910462c0910c85071044312829105120a0c6d7441188221f8c14e82951b711f8e80d82a31b551046208901c8fc3397c7f747dd87ea482a3ecc5f5235d1ba61f0824d071632321a1c0730685087e10f86e88faf45942dc449987c212623e9c4bb0b4609a4223811d08f516862d081a88c874524772435d8b4a0484351432d864e166c1c583df0b6e475438c87170e421b3436a86eb08e237dc1ae832d08560074076806d00b218d432147d1899e079a3e5c33123951c9628387248f93165c63943c587ba02dc1e247c199a616d23dcc3e523691ede2d290c888f3111c23c47b3873e0dc23d7c24523a11046208903a8f57133c8f141d3898e074a3d4c1f900660fa483f81548f4f3cd47ee47a1889a473a254c4a924311e6609181c48f2b17bc3c74793816e07920cac20f032a31e2058c06f01611c462e6818f0e211e3e1d28e7e8f1b0e1491146938bee1a4a3c2c2fb18951e0e07681068ab7156c2ab85ec8ef30cc462c47778be632ca3bac77110b207bc42b477183ea07c4444476f83f207dc4a440b9860a02e23b6cdaf05b636b23a9c68f1d5d19c62e686708e9f07f453f46218606188229dc1150a7644da3a5c7130ae211723a3cf4f05ba385a3a0c5f50d251ce61c58c668e5b17340f991f28e4b0c5c2a7470f8a3617d483c46938b9e327233ac3b70b52170a32ec53724e9191e2fb851d0302159a322c24d209518be2b890848aff06440e68c788abf15bc2b583e718e514d60c881cd153907867f08f9d03c23bf2299c2730d4514be0c881cb046a08dc67d81c089f30f9c45c449388062ed223bc5ad0385104631282991b75103e1978f6286870e6463d42e983f2143c174425584aa4a3216ac2590696162c64442d1899a157a118c381046109f6122846484630c9c12683e5067508a625b8464836b145c27b41438bd248fa06ec52301b904f62c6857f038103e602c8c2c81df048435c81828173))))) (q (q (q (ReplayFast.packedGroup 6 0x15362fa855c8a931db468d4287850e3e0211ec23d049d14ee19387c88a27075c2fc867c89d7147c31443758b1e0dd2272c3eb041112f61938710896b146c63744af83e6342a253c1f31cdd127e1438f4a89370c9c3fb44838066055223bc3ed1915115e253859909fa149c3e043c58b9647f201ec03d00550ea61c58cff16c50cd628586e886230e0490d822f87ce08ba178c4571a6107960f781e485ab07f411142bb8b4a1702147c3f3087109be27f8d0284db0f74338422f870237da108c0730e11082e1058be509762c2a105c4af094a2c1a09cc1391b9649b481f41c38b1a160c83641bd83620eb48688583100a163403981d721c6434c01788270242199c08b8ec309be126a0d8d0d10b1a160c2c7807303ae438c869834b0112048433380ad212a19e424d4139a18604e46df41a9922607e443941058a520c442a740cb87f60d3a05cc5070e65024e1d682d480fb07f40d4860d120d01e64b8897f070225ca03bc2db0c7901168048ff3060e3fcc79e90011d56024c6ce40038006032c0638e708007000c0628e168083151c2a68fd2807f12f45f5918717f5002e063800a80771c748024021804212e485e84c3160900860108bef1629008625a90bc801300b4060865f0012048c090848109920aec13f8673004204640a2819f08de0114020803b00f200fc82390311cb2082c03b403f80fa018451a803f0c72408c726861b188101f678a8f0d0422382a03cc0450082059c03c80b91dc60d5c03e40b980c228d401f86390c3638b46208fa080f33ba451a863f0d5e3e9403bc1af25024092010c19f08de0114020802102ce01da010cf1f20ae008482040779f5a3b9c7d1802180c200fa004c27f05760024090819f024611bc08286c30182132403c811902ae0264200844101f6197c03b803b18c20bbc0e180b90042013c02c8e12820b03ec1ac86fb0d9d02e6724903305ba406a03cc6c3018201e409184c900e60464240847d024206f400484010cbe0aec03b9117186e127c19a8ebd079d01e615d80770caa048a004c123001201e413f803b05761b0c04c86730182197c23780b905fe0414076805914aa00860108cbb233a1804357800d04da3c3c16d8e02820b312416d82d91c2102e605c87471e8902e607680b91c9249f472883570a76018470340b981da012c05c902720360c2414740b985ba0ea481940798012030432f86730d86026415d803b0246120403c902d1caa0b74827407980f202e40d8903105c6396205cd02305c6393203ccf4705c63862004c0c10cbe1b0c3398099057600ec0048079024202e4091827f0902415c8208f551f9e40b41ab80ed00ae08f4827830105e102e600480790182197c361867301320aec091819f00ee09fc237848102ca13ac082805b0172414c81c81b11ea104160828fd2817300848ce86010d5e01849408f1480f30304361809d057601dc01d8123024244bc3d58483099213342408185031205140ab8cc300de0664272927519b608bc2c88625064a0bbc87d81c321320fac1e240098182197c361809d0ce6026415d803b0a4a048c26484cd023201cc037819900f249d40048121031211dc1078548801309fc09082ff08de067c00480b904de4a040d78357204902e605c8f0f1e1208fc17f85131dc63c3c784854b00b60d1a05cc2ff004203cc030806d0c02016479640098d56446485586c5146a002428940798182048c32f8673057600ec13f846f017203cc03c40b99e363b9c7888f0b06ae0c2413786a70d0e3c5a03cc0610dfe3e8c80d903301721ad433f8a5500f11bfe184853b06ae409c7d6823d04da4124353868786ee02e229dc6ff00f5144e776853b1d7d030609180c102321b0c0378073057601dc09084e50a26083c05985498eba001441f8813109a1ef41f386868a270aec03b8121057b306c27241699e7639040638efa818300ec8e88117030a1b0c04e80990ee6179c11d806f22ea144c33982bd210e00145cd816901821cec2a487378faa05d43bd4549800a152c39b85488e773cc471a80c71de1030639d87550eae1cfc06087448a9315242a58f528ea7166c41146b787e60d3a31acbb502fa2aaa1d4c23d075104160828f3284230d5c10842bb8c6a048c15d865589ca04821d4c0250612446a15dc03b0576444409081b7033a44b404c800505de0ea46fc8e9b0caa3a42339c09f0d8513962d6842485770aec0914425832245ca15dc2bb0cbe00ec13f846f099e18d40908835013201cc3398401222e110421284e51d763ad475982fd035e3ae488c82d90d8a0c7402c8e9689cb13a45f144258802109421184e4884b109475d468f8b361e32339c03b09420aec2418931099e132423e8481023218d40908835013201cc339912d039a1a3c2f381570a2e148c11d8b2907521f143a287f50ff21ace0fb918a8d1f00ec177803b0576120c49884cf099211f424081190c6a048441a80990ce6048431a803b0752070e2408c4f099244b441a80731652073424181910386046449884a11d1a083c3474673839a06440e1912d028a42442c883250ce6055c0c481ed24ea426c312822f21f60fac1d49099078b234c7818a3f0b2607cc1e28b3e8d1f1d143fa87f90f4a1a1e0f9918a8ce73af40ac85e7088510962128e968c6b021c361437186e218ce199841887531a3c3a98df505c6) (q (ReplayFast.packedGroup 6 0x23e17e808e92bb01644ae478580a21e12608c4c923f514ce2648532837306e4041474b87be31aa2b4c5950e950d1e17c8346843f177410f42e987d20ba22afc5690abd1ce61ef8738817f018405f406d82c201b21aec4c706b918be2ea862e81f303c407c408f81e2023a4fbc3872455257617d8c1081c303844ae47f389fe1fca4abc9d907c227da070c95701c20e3c4b94c2f985e07e40f88896986f07cc42a4c2f927207cc4354a1d985e250c0f88a1c985f07d40f7892e90eb21d40fc8914914f1dbc4534c2d928a07e44514a298ce6253c0f88a288ce707d40f789388c7b227c31e91f10ce630ae4a181f9114118f622985dd03ea07dc43090b50c7a217a44fcc23113e07e44a04c2383ea07dc42e4c21924622c460ec1f912a522b660e894f03f222b260ec1f503ee21aa60bc1f703de225a607c90503ee2afa605cc670c7e4172603c9e507d2221a5fdc8b107d22a3a1a6c34d15e20e045724bef920a0f745e04beb96fe0f8c46f4be587ce24121a6c387071a2db20cdc19b069a11925decbbd07ae0f744804b6191aa0f745b048a991520f8c5594bb591060f744ff4b7d93d60f7c5014b6593be0f845014b6382f2494c1104b51972a39bc4864b3d952239bc4514ab98d162214737889a91eb2ae447a83db119d2ae61ee83e9167927e68ef8ab907d22d0a3c8c75304a111762c9871304a21bc42b6859b0b3a11744fc473d8e7a0f8c3c8404d993e0812020c04100990d062ee834094b312e4531489594b222540fc893494b307c40f98866944b296444a81f714492cfe5cd86b491f323e40fb8ab294b307bc0f988a880eb0fec03a48af912a0f8c52c489987ca24c2442cb9514962a7c77a897c90db2214485886d115e3bd444c4b21824214ca585c3b31a0d2ade55b8a9d87d22a724f6cb5d07d2243a1dec5f902220ef215bc8c7056e0fa447dc3dd1639227644e83df07ce23ea44ecb7d07c62372018c9ed00622272402c80511be0f94467480587ce0fa459242b78bae17744638805056d23fe47f88e107c62e0247fc3df07ce23fa583cb350a022ec2553c21703d5281622584bc90ef21dc0fa81ef126d232e1c58a449083232c42047efa33e1fba03ac0752459210642088da93db00c446e494d916e2a9c45448ab97220e2c5ec4869929a21a40fa88aa929b07dc0fc894c93c328141c589ec933b26744f04b0583f224f2580c1f114452b8e54781fd147d2b6e5a783e5171527a656d89dd07ca27a256dc3e107be275a56cd25512a52b0692a91b712a526a64d481f503de244a4d4c9a903e22452520cac107c60fa44ee4565948215944724a4187ce0fa45954a0d948227a41f1887a91970f9c1f288ca924707dc0fa88709243283449084ff12452836281850d14192b4e039926e959f47348bd4ac190f20f844404ab9a3be23f2544c24d151d25d691289750a062e1a2d5c5ab13ae0fa443d45ab87ce0f9443c45338b5614ca3b6d1d70eda2dea51dc10122b926762878501133927865a889e112d22a2409b8a3a93272b04281894c92b70fcc1a1495593262554280895a9327140c2878ad2801f003c7358f051b550a4e4c98d9705263fba4edc3e907ba276a55bc8f307b6232a553c1f912952a761ee8b3a94bb259c1f0898c945729641f08a388d6b1ad40f781f512751ad64a881f11455182e2ce85b70c161ad2503cb9b17b62adc5038991026e297235ac6b50ae715cc19d4a5587ce0f7c4804a4187ce46b209bc13707a1289e04d80a1046d22262e685c9127120e641c850711112866197844d157125c62e685c914511ece04087b292b317245fe439b873647e2119c233087d24c61c58381165d24ae12c91e8813b028404e82c491c7173452548d194820e1452146a3855a0024351404380862a8c1c08a94919b2e9c1c5915a917f06f41dc440f8732103a45bc1f503ee219a45ac5d30e1d22761f288cc90ef25340f88a268f8b2ad41c28aa68eeb1dd43e281f303f224a2420c3e916411d1604281be898712e42618744904724144cd8033169d20161ed88d6857f1744198859082ff05fc3d640c181820afa3f7cb6516f51f560fa89328f8b07dc3ba47b9a5460f1446b47a987b62cba319c63322fd14f61eb853c8f4b17243fd478d8a1e1ea23bdc20f046d110e1f584428ee70f9c1ec88f28ee317245f6476da3ae0f9c47c476b83ee39ba39dc73f0e7622e23abc24d08c91956194865488b31164388470b8bf21c2a27cc4f90eae22d2361c6c311691d5e1f383dd15b51d3e3ab89bb0eae1d3c50c4757946207f44ea474787c6094229ec3850a791cce0e687328e8b12b4580473f87ba0fa4567473b87b622ca399c07321c51bfe43b83dd139d0b7616e86fb8df60b6c16c8e388df73f9c1718e3a8a931524374cd2105b20b8c68f42dd9c7a3fdc16e8fe88c7318e450c81f512551b3e1fd8071021a038a361c8bf070222da321c59b04a115ee0808c928a7b100c321445b82a622740fc893e88ab140429e42f18b360c9c0c786c305e2115422d857a8d87166c1938c670b661c64366871108b237da35acd310ade47ca343c06f01d119f62918cb08c9f0f9412683350ada15bc327904a8ce71ee48a144f987b213e232fd0e12426481a32ac71108b2405231fc59d04a118f619387ee8c7307c40f7893e8c530e646474625849a29d2306c073191d) (ReplayFast.packedGroup 6 0xfcc1a7824519c209c43d8807304e20fcc1d5834f04b600142ce824519c2410c2c385c90e1e40a436788b705ea09423d8c07307e60eac1a78a6704b6410c83e90b117361ec460d901684e300142ce807307e60eac1a7824519c21d4408b83f3069e11ac5cd8271202e1ef23a8c211000a16d438c85931d1e1d423fac005232e22dc128475190421d445cd87f50a4209b43d8434b869642fc43348a583fa451a433c0430b3a00141a58e8f0e6a045c2e48b9b040a09442818501174e21741fc892c840b06341024735822e248a1fcc10121cd0d2e00288a514f60fe4918800500863a3c452834b14f60fe42e4863f0e6a2e6c45747358b92164c09b81fd131a1cd443343f98a460fe417948a59d1e228e02180050696167400285c914f6471c12888598a022d3a1a5c1f706962412361c5b111aa0e1c36147c7800a17242b2863e8f8b2c7c1c28b1a8f8716742da871b0e3217242c9850125460f1431f83e111e11d9e3b3838f070e2cba3b3cacd070a2b423b2cb69070e2b82384c05918f11af628082d28af30f945ae447b80aa00aa10fc317043d0bd63848bee843f087c666422f845e2e8c1c78ae8845f0e1c58441c796820e14598409d945604dc52e40438b3a010c04e82f5045e071c2e480050b6a1c6408b895111622a7c60e8e6e885f0f6445241c7875608441f98073022e0d3c12d81c6845f167423d809d05ea102487b80050b661c64021842f23a2091454f8aab0d9a08bc458442f8b3a43dc00285b30e3217244588117085e25142818b3c885f167400285b30e2e1b5438f86f70b9210bc1f3857918ce116c0d188688af300142818993034624fa204c117081111ee17a8519013a0eac22ac07321ca161c1b744098a32134c0c19138838f2e6c0e3409d813a417c02185c90b3a00142c985b30e321c7c38b86f70daa0bd4204883d0896228c61082510a06254442c8943127e0c440d1824523a2264a225c11705e910be53a847b15311026039844b085e172400284091815112e55691c904b611da217c1170817140c3b34409822e30821a0c00500e6102c82f84090681102e5568477048a33844544341800a17241a08c0a8813303c1a5c5db22ed027617a8043013a20f42ce80050b92045c1a583ad984209421a5c1291281027617a80430b9216740028073075a09645698117013a0d2c55689510b1e09440f68774868313fc55f430b8b6a1c6436f86ef00e62b4c533849d085d027626983ad04b2024c88f809d024a40147b8811d0f89010e7a1804285eb167400285b50e3209bc55f41058b3a455a021cabb05ea2a1c002859d1d1e010c2e485b1020a0c2c1ef873925420d0420483f11551102627d83270e950d062ce85c90e7216c41f88c4e8617010c002859d0b661c7c30485b114ea0fc454d84fd063615540bb81171285041617a8a87000a167474780430b661c8437587170d021c7c30480c30b62176c205830b0a3e0fc43a58579064e06b453b8aa9020a112a196c5db000a16cc39086eb0e3e18240618b9b140e18e4082831b0a9e1554320852b00ae05dc3b28c72861700142ce8e8f008616cc38f86090e421bac54382f5081617742ed87190d9a0d04033830b14ee2a0c92886bd01fe3424550430b8b661c84375871f0c121c6436680c30b620cb420483f1061641643e18a8d0897460418d85550a56190402b8c72868332d49218340881717742ed80c30b622a443e38a7507e2102c54d42f5950e00142ce8e8f008616cc38c859305ea2a54551832708aa2a148ba8ab508961c445cd8a2288ab251c2e48454928f045c5cd89299602252217aca87000a167474780430b661c642e48593128e45d450f8a9f0e720bd42818993173625145028928943f2a1c4a382f517362b624a3ca87000a167474785c9128e287c39c81171281287e2e48a9115922a024a3ca871d1e01bc55281171736287c08b8b9b01860cb42018cc7144207c44a34aa5822e2e6c50e4a1f943e07c44a24a87800a3a3c0218abf14f7167491747bfa28647a412287cb0dde1b7c60191bb125610be5438ab3154a10bc557443199262afa205c105063642ec2a785550862102c64e430b8f7e29ec539920509321c94890855501e20c2c64ec52b21f1324e2ce8c8d800a48ba645ca37141d32265cd8a42990b140431f4c838ba20fac8334c7f92ee2bbc0fe8a4698fb11341634c7b84420164295852918f3080c5e24c7387be190485c80f121dd31ae0ba8982964313245904c6582ee2512503ca9b167e281a26cc4d9200911ee225811d04d211ea631c4d307e1316628e85ed042615dc6644c558b92470452281ef0c7d314e0958fb28d1b1a340f24b25964a0f845bf49518a0613f44a84c5187ba0f6c46949418a0614044a04a078b9200144a88a070a061ce2627c4fd0a022a32625c00524660942624c1ef03ea24b250dc94103e2286a5bacb25078a2dd20d1c3270b3a068a4f1c50113c516ae2e485ab0dda245e2818501122d31161f0863e987b07dc0fa885e967b30b459e41a3889645bc134847b03460d7a61cc9db10f20f1443f487383ee07bc4394bcd83ee07d442a48a3928a228c5518503253d25a65e68938913f227c45a8774926f25a445a8936911f231445a888e8d1b0314873464f83de1a32261c38b0c9d082e261820a80ff013c03f407d8b3201f2317c56b0c5d))) (q (q (ReplayFast.packedGroup 6 0x2d3a12dc1df012600140fb8a7b1209087e2ed821e83bf045c002804321aa077c12d859d191a2d3a12dc5c90b3a14040a6863f07c248bc5bd41df8086024c2ce8c8d03de17740ef8b4f018641ac38c86df0d9a096c0378cc71781096e19482df202a41dc16483c3003a017c07b85fe83bf43545c5414d8b9214041f2863e812717242ce8005012625040a691c91842319a0a6c0931282010c2e4859d000a43542d98719029a319c03c8a8107c22a520a6c0050b3a024c5cd804321aa250421885b30e3e1bdc38c86bb0b62177450e8a1b014e2cfc2548877164218e41968247062a2524175814d1999029e1f883a31642134c43b811d024a3e2a049c117086101e62c986ed0e720f94542404d8b922a54540850107c20942021c043014e013403c8093217e1f741a6409380860014053804d00f2024c0ef422f92fa0e044c341df83be13fc15b41df834616742da87190b92077c128822f07021dac19b8ce111d108be9138b8a83bf07dc472838111dd068e086868681270dec2ce800500e64a341228ce106f609543f68387102d01e62ce80050b6a1c8c34d87190d1617240498117217e01e40fa85031dea18fc8ae8427173632241c08a4c8127167404991570fdd024e1bd859d00e6095494691d3045d0136053804303be068c0268f430126096c281850122b60e044b0425b8086029c0ef804d1e86068c04987c7038f07dc0fa8c3d07022182049c37b000a01cc6478207038e024c281850112aa0e1c4b041c783ee07d40a9838710c1024e2ce85b50e3217242c9863f0e760e1c3a492a307ba2cb2026c1df014e167402180050b6a1c6434585c9009a01e446681f51dea18fc44c8b9b11a101360d181df014e0dec2ce8043000a17240398c8f1d1e1cd43e1876704b2024c0268b0304a1068e0ef80a706f6167402180050b6a1c642e491970346071c7a1825b07f23b1c420425b8dde17243b58270838f0014039875107e6491a0d1d1970b3a00142da87190346339c0e341df822e029c2ce8043000a16d438c86ef04b643ec0ef84bd0a3a1f1c0fb863d04e30e0413888c48a3b00146738750897b3a3c053859d000a16d438c86ef093a0ade5c583811759096e053837b008600142d8851d03be320c7a1845504b6176415b425b8b3a16d438c868b0b92096c0f781e50c7e13fc2809195016e2cea12dc59d0b6a1c6437785c90b26096c1c084bd03ee4a8c3b584ff166112f64478271a53a23a212dc59d0b92470412881f719ce236a0d1c59d000a339c0d141df814e167402180050b6a1c640ef9157038f164c32481f72546071a0efc0a70b3a00148ab81a39d1e1fba053c043000a09c43d880a70346077c12d83e70bba107c2ce85b50e461a6c38f860910e2243c0be8f7b103641943ad8c7a84b7029c3d881df0346096c2ce8043000a16d4391869b0e3219dc17ac8e512fa2e5c2ec85dd1ef605e406a815483bf068c2ec85dd05ea029c3d8827104b6167402180050b6a1c642e485f503be22d425e83e710e204dc55c44bd8b3a00142da87190d1622120efc3d50bb216c415b85d10411068e05387b1008600140d18e0f0b9216741288cdd03ee21c20d1c2f5014e1ec4138825b0b3a010c00285b50e321b3434585c90812068c16b88b5113e18fc2818885104224f433d89868347167400285b50e2e1b5438f86f70e321b342e483f90d1a140c28084bd12aa25840ef90b7034609148e889368d1b16742da87190d9a094466e876b1846054c82c886087f300148ad8c3d04a10bd605387b10b3a010c00282f520521a341fc8c8d17c90fe6002825b07f11a362e4859d04a2041445b42f584e2043c17a4683848a203a17ac7b104b60bd42ce8005245e210217ac0a70f6209c412d859d008600142da87190d9a1a2c2e482f505ae22d444f863f09fe140c4ba91cd130224d433dc68d08e10bd62e48005232e0bd2053c1170f62096c2ce8005014e0fe41f3922f12090fe62ce922f1715029e3d88271000a0fe4053867b09fe1a0a33dc59d0b6a1c642e48836814f0fd42fa870f116a04142bb821318b23394053867a87f31ec4138859d008600142da87190b920fe487d883784a209bc60743f98b3a00142da87190d1617246418b9b020a289431f8501232a0fe459d80b703c91fd627f8b4e8f633d0c13843f989fe140451c427184b6167402180050b6a1c6434582710f62045c5cd87750fea223409b81e521ce0fe406483df10c91fd62ce85b50e321724128850307f2208441b850312fe1fd449948378202439c49e48218a06215c43087f5864e0f421fcc92f10be0fe44b947b1800a2e6c3fa859d0f611fd62ce80050b6a1c642e48105144a09443fa8821149e23a41fc8ba290430c9c53283d18b3a164c1e847f5948a20dc1fc88da8f6348bc3b6463d83ee2392138c2710b0f01bc1a5c3fd01cd09c612d8043000a17241388b9b069612f4273c97b0c7d12f62ce80050b6a1c642c985030a02456c4b0892d064e0f461e884e70e210d2e138804303ea07bc5cd893c84e3045c13842f58fea18f4128409da32e17242ce8005173629ec04e8c4a84e3228c12d859d008600142da87190b92164c03782711736324c17a90e707a203fc07183d50c7e315428084e7097a2cc217ac5c91456321451c42719736010c0f7859d191a299212dc0430b3a0014039834b0756) (ReplayFast.packedGroup 6 0x29820c9c6ef119e240c46f81538a161d5a032c59d000a16d438d8593022e1d540fb806504221fe441285210789019608b80650a422d62032c1f70b3a00142da871900ca2d0c5a583e3019d01960fb80730b3a00142da87210dd61c64377871b0b260fa41e2819308ee2b4c12280650c52054a0c9c0cf177d054e08091d924a21fb2035c06f069601aa075c38b0c8101ae7a1811700862d6403590d50086167400285b50e321bbc0758bd116fe142c126806481d701ac021859d000a03ac86a880c80d7045c0218b590b3a00142da87190d9a01ac0218153174a08c45e841538b3a0014075c33517d901ae0218e8f101901962328bd0809b2b14021c59d000a1724021804d04b616d438c87230d360194138806b081e087c075839f02a6064c27e876b124621c431f8f7b07b203fc21d841311ed064e021825b00ca09c4035804d081e087c0a9859d000a16d438c85c9121e383c3b541538b3a00142da87230d361c6433b85c9187a2e0c17a863e81d7087c021804d00d6103c13880650b3a096c00285b50e461a6c38c868b0b92054c3ba80eb05be064c27e876b0e7221920c9c77510da24ec16a899082a7103c2ce80050b6a1c8c34d87190b92174c0c9832d05d613f43b5817d0f82115c66685290a56054c39c822704421d34384415383ea21a443291750636054a175c59d000a172468282ea865b167400285b50e3e1bdc2e48c3d17060bac31f84a916de227419987a085d723fc381825084e3045c035414d83ee07bc44d410583ca0324138406b843e01942ce825b000a16d438c81051dfe01ac27e883280d717243b58904807301ac01c4105809a010c2ce80050b6a1c643778131043101962ce825b000a16d4391869b009a010c1a88105081e2e6c0a6821f0eea043c07582df0aa631a44ca859d0b6a1c5c34087190b920e2c39c810100ca215a16fc85f12e624bc16ac10105a903ae2ce85b50e321a2c2e485031dea223431f40658d1607f40f290e701d61a2c2ce818f03ca0f440d58065065217f2138c1e30445053608b8105809a043c08280050086013412d85870b3a16d438c86ef026209c416f814d0bb613fc2bb8c69120a04045ea414d8b3a16d438c86ef026209c40a642df800a172465f82df04a109c624e876c829b16742da87190b921dac31f81ef144a05344494105809a043c0028043009a096c2c3859d0b6a1c8c34d81050bb613fc4828bd502024844111410584e2167400285b50e3217243b581050e722402082c105181d09c6098800504e20b7e27f8b8a84e304c42e4827103ee210c31f42718262239212dc04d008604c4225821f1736096c4a887750b9216740028251153e0f9c458425b800a1674021804d0262112c10f8b9b021e20f43ba85c90816094210fc5870099077e1f3842e829b0e2c91740a7a2fa338203cc3290e950136021804d00f23d0c053821f160617242ce80050759029e026804312b601e40538c43184246e400285c923d618fa053c5f5073e1ca203cc11700f1027628087b880f3167403c80050b6a1c643778043009a17244ad814d21f6027410f863f03ee029c0ef421f92b6159210cc49d1715053603c8005009a17246418f430432231c10f863f029a1fd210fc59d0b6a1c6437781f7014f029c4694219808601347a18c8312b601e400285c92382077c8dc863e83bf07dc08288da826f08641f84079822e01e42ce80050b6a2a3c38c86ef153e4a743e740a7a53a303a04ecf430099024e124862480f301344ad8042809b010c2e48005012602740268079014e2334594863e814f0014053838f174e18fc1ea8342814f0014039834307aa18fc8cb880312a901e62ce807903ee07d42da88650e320e3c1c586ef02a630f40398803093a22da03cc8a7071e0e2c22d8c2b065e01cc8678803048a33844a6404d813a024c021859d000a2e6c86a80a7009a16d438c868b00f2077c0a6813712c9077e4b98ef5191101e62ce85b50e321a2c1c5807912be04de77a883a809b02745cd80050126010c86a80a70b3a0132053ca1d071624a40f787d4813b024c02185c9000a02740538137165218fc27f850103be045c5a041df8716045c8e04137800a0dec0398117068618a464083d50f86091451b8b4e814f027404980430b3a001405381f70b6a1c64377813703be2364464929d022e23e20efc1f70716041408b88da826f00141bd8073022e32041228ce1181d029e2ce80a7020a045c30140a786f601cc6408245022e338455f409d822e167400285b50e321bbc021809d014e04dc24e8b40826f4a7441640a7a1aa3bfc5bd409d81260e2c2ce804321aa3bfc5c540798b921404622404d8b9216d402687190716493c03c4093808617242ce80050126077c04e8c21014e2ca48f58c66814f17242ce8005073201cc1a18629190217ac2f483d50f8609c46338503174e2c0c42e810122ce11ac8cd409d83be024c02185c9000a2e6c86a809d014e139c002809303be2e6c02190d5013a029c09b906b0e2e1a041a88503174e456c581892d031e4a3c12d899d0f5e0ea209bc5c90a02053431f83e112e604dc52140a78b3a16c40f781f5189224cc10f80a70d69096e83587190d16140c8ad892d03fa079487383d11c660ca467441df822e077c02185c90b3a001412d82711652319c27f885884e301cc53d86290f86)) (q (ReplayFast.packedGroup 6 0x283202dc0050086013401c805b1f3204c40398a6720b9016e02d8e8f0e79016e2ec917716f900e602680430b9200142d8806b217e045c064803913a245d44f0859904a2140c082403980860014026806b022e032485f82d70b9216e492c87190e2e1c84391850309fa192c36686d50dd61a6c48c89150ebe247c2c38855020210b432082270446100417e80fd00b605c40fd86b1045618640348039123607ac1e68913016e2472035c0cb00f2010c2e48005014e02fc27f806a814f01e402185c9000a029a01cc10101b200e406d406988e237dc03482810c020d7a065c079009a010c2e48005026201cc533905d014f496427f8a0e80f3013402180050192032c7cc85b90e321bbc03c849d140501e62dc87190dde04fc03c89c703ee09bc44140798a4601bc3a580790ade029c64389fe827f12744f540cb809a04c42ed8e8f019501c64928250809b010c026820513d1013609f804d00863e62026c0050086013403885c924b2045c48b413f80e2013402185c9000a04fc0398117122e094492c856f06f6323c3c88803190209140a489c9071e27720a4c5c90b260524440891f13fa0b2417441498b92164c28087310d7e0e3c17389ce827f172449590d520ba4964280878880e301c40264115822e040a038c043022e0322026c043000a01344f48a4121aa01c44ab859b022a323c23b837b048a420c5b24115a3de4792082c5c5123d01362e4804300ca001402692591f320014021804d0b92019492c837b00e61e4464082451915040e5e68874809b013402180e7938e2e6c43940cb8086001406581f710fa22043478882819700148f8830b068101360268005008601bc03285c924b23e6492c837b21aa032c122845c81932e6c4d4404d800a010c02681ef1d1e2e6c4d689b11366130c4d540bfa36227aa026c9bd009a2712035cf9924b1019627f850113bd01364e184c3137e43544e091f1070a1efc84182491375010e021806b009a0194064859d000a16d438c90bf0bae17642ee8b5080cb013405f80430b3a00142c985b50e360194402821111e90196037810d0d9e34242ec85dd247a2dd2026c06500861674002804d0b6a1c8c34d810301ce22b44d1810516c62ff2082c59d000a16d4391869b05e9039e07381a3017d040e073810f017d039e2ce804d000a16d4391869b0e3601940218593019222b40738b030e2617344d18a6d17fa05e4908822081cf01948f580bf0bea019402180c9115a167400285b50e3601ac2c987130b8e13945e440c99e8602fe0358043017e03244fc90bf01c72fac1ef83e711f903260328043017e22b42ce8005009a16d438c87230d161a6c5cd80c90c7e038c52d898f03fa09c483140e38b3a00142da87230d36038c51d890c81c724e416a886a8193167400285b50e461a6c2e68889112e28ec52d40bf80de02fc1ea80e6817f01940218b9b145201bc06485870b3a00142da87230d361c8437587170d021c643458b9b018613c431f8969174e063c0fe81e520c649a40d68223044206ac34a815b022a03fc0818149027e038c89a896b0cde0fec18680bf119a10aa064c06500862e6c514859d000a253c4b882510b0e2a2a035c065008616740028593009a16d438c87230d161a6c0648105115a01ac4818997043e066c53081fd20c619c4138c1490441087e1f383dd170e08445df419b833600143b8863e80d7019402181050192167402680050b6a1c64377806b05d609c41ea827d043e0f9c16f427180860194082827080d722b42ce80050b6a1c8c34d819b00d60bc417ad21115dd09f603983ab04fa0d3a178c86b07ce0f744bb82111311066e8cb88b5205104167a180c98b3a013400285b50e461a6c0328043020a0324481899714762f42064c8ad0b3a00142da87230d361c64345819b05e209c417a81fd03ca088c0648aef10d50bd644b83e314b50bc6002850d159e263c49c810110b509c6456806b8b3a01aa0cdc8ad0b3a00142da87190dde0bac13885d707aa476c0cd8beb0ed60f7c47e419ba1a60cc40cd42eb8a1a268a138c005019d04160328043020a013210fc59d000a16d4391869b18fd01ae002806a820b01bc1a58b9b0ce6167400285b50e321bbc8cb8e8f020a094459283e507be2d0a082c5710b9a087c51e40b58b6a1c6438d86ef0ad101ae317825080cb045c032806b0086167400280b5009a16d438c87230d161a6c12d8271182e0b7c17583e7020a291a175c04300d6019405a804d04b609c40028c171e0618fc4178bfd00ca043c05a42df80862432138c90d172a2fb41f381f7116a167400285b50e322ff428280ce84b7148c1d584551d1902d6032806b028a010c026825b182e0b7c17582710b3a00142da87230d361c5c34087190d9a1a2c1788b7f14b6063c0fe81e520c649a40d582230d2a02d430e80c50cda11c47f242f1800a04049298c6885d7305c2ce80050b6a1c5c34087190d16164c48188df11fa225c1c583df0b9a063c0fe81e520c649a417881ab0d2a018430e914500f50b7e039813114ce1fb48c1890d106204048738a6c84b70134021806b04b62432138c3e707c62dfa12dcbdd03ee0014080921118d1064e366865480cb045c032804316b10196290804316b20134002804300d616742da871900ca064c0fb88050c7e15c43778bed0c8a2e5210fca470c8a) (ReplayFast.packedGroup 6 0x1c2c0b781110b9216f4033809f012a13ac0688b990b2e045c08a8b37027e261208ac327067a1b4431d84fd16be269c0fc848281cf2e6448883e701ce1fdc5f940e7864e2eda071cc0101af41cc1da802d026d00d60eb803516322f8c60083b90e3a0c6c7ff404586262d6a01ac1d7006a19d429c802d008a47fc8038d9f15fe0a4413c8ff4808b075c01a80450fda0c6c7ff838907062db2022c1d7005a19d48508b1703ae0114677846b09b501161c4838316d100d62f981d706f600d435c81910b52061c033809b013e022c250823b0ef602540e2816f0236048c23e81d30b22098c08c832502ae32c41ea80452276035c0738add145e038c45d40d795f62e0437a8bd2808b0f5402280d706360c5c17787da81af13f42aa87070dde1b3424e865f1715011609986630dde1b3424e865f171100d60eb8035008a079c26384a11202230447288ef120a0c9c3f94045806a240429c803503ae243c1df90030636230201ac5f303ae01140f380d70022289c3bb819d0b1e163409080350a7e131c1bd91890d5a0f4c5b78be103920bbc37d8ad101cf2ea45ea849b1709035e0eb85f30022289c3bb819d0b1e163409080350a7e462435683d31f36035c18d80ef15ed035e2498bca808b011429c81d723fe09ec7fa8aff03ae035c2de809f20060a346cf40d783ae026c0528d9f051a00d2022c5f303ae05240228a27046a06742c185bf041a136a022c41b0a72075c13d80e701ae160c0ce809b013e022c022816905263a9479f40e784f6075c29c84db01ce0454052822d1d4a04846cf8fbb02563dca0a4c41b03ae05242c185bb033a026c04f808b04f601141498b16829317cc0eb85bf09b6039c58b827b0229039e2f981d701cd04560eb809b014a00d423587e1020738141408d90804f2b14081802717fe0dec08a90cb0b06437c84b8512822b2f740de90cd172a0df45d94027804e2ffa071c3e70b9a07cc3e4402783ae17cc86681dd076e1eac87084a10a7204948038f6d02d6008c01381110e1604dc79c80830572061471f8ea91fd63ffc0a2801b01da0de2013c1d70be617042c1819d21c204947b690cd037a009c0eb85f30b82160c0ce90e1046e3f740428ea9034a284a013c0e3024a3db408a8067004e0cf41938bb2804f009c11d80991b31009e368866502de08b48ac8027026904564f7811d1719040e5628103022a2ffa09fc315048e1f9208ac37b037a433486f802d026e04545758adf06fa2be209bc1d70222456208ac115229a0dfc5d24115a27e2dfa081cbff0197032c1d781b0819717cc0eb81032142035c2c1819d013608ec5fe8b13041a13042f981d70206428406b8583033a026c11d816f00ce0ed4071857d0195040e0eb81030cea136c235802d19de2c4a081cb1302060ed407184a1219a17cc0eb811521b600d409b8bdb12162ec45f48b9314d62c3c125915316aa1b4436586f30dba38ac19589a110222f1a09bc31b026d04561da85f303ae019c04d809f047602540b78bfd01c6032e06590cd022a04de5d28b7f17a21414125921522a5045686685f30636045428290fb170e2eac3348cb5177e1b3420186e6819743340eb84fb0bd604545d28b7f17a2092c8a980cb0da219f43798e2b131d045618d85550e0e1b3408a8cb5172904565b388091755040e2dd84c70206075c35c81058322022c3cc4103898e040c86d8666820717cc0eb809b01cf083411d40d9a002365c14f8fe8819709747f4831b062a2d0a064cb2d07ba231204ec5dd013a23ec46140a791ca0f745bc407980f20fa41ed886280f321741ee896280e322841ee8a9280d71dcc5b883dd11b501a62cd87a91055016e2af8c6680872a141268a94807300e40218a128073010c02d803900f20192026c257213500e6021803900b601342e4800500f201a408b8103124a0322034c069009a01e402180390b9200148ba8e63022e040c038406980d6010c01c806900f2016c2e48005014e040c064406b808600e4034807900d601342e480050b26029c08182512482398c4e38927182214941e340c9a4b227cc1c689d4807316c401c804d00d604dc02d8043000a164c053810f020616ac62187190b92164c2da8e631056249c4f2888723a20b2412282e8814f045c026406b814e016c021806500d5029e03583d51d5a00e2035c079009a17240218005022e040c03589250f2101ae00280430072013402d8079022e102405388b5019201ac281885512361a0c188406b82061724065806b1399032e08187a48193279c48c887b135a272c2cd8503070e1cb2053c1030b92245c05387fb138221f44ec89cd071a0b4a053c5c9137e279c4eb887b13960e1c35e40799e8600e2035c38d24b1016e02680390b92010c00286cf022a42fc08b821112b6245c02d879080d313f44f1405b93b621e41ed887e809b010c01c804d00b601941ea8eac80cb27cc1f3888680b70f542ec85dd000a164c1d5821112b601cc1a782451d1e2ed460186f11872299c37f89f713ea0f7443e404d8086013450780052315013600280430072013402d81a301cd016e032805b13e501967a180e680b7322c507824d13c9013601c83ab07e601cc1a7824512b617240218005009a096c49086cf02061172026c3ab07e601cc1a7824512b61724032845d1d1e039a01cc05b0072013402190bf0b0e)))) (q (q (q (ReplayFast.packedGroup 6 0x15320f2c1890439077e28c84d32271074e28481d2835306a40f88c3683bb02dc32741d382ee1f020c7c3ef0969040e7e0818f020502768a58b18806302742cc8030813b164c63385b3100a231c38c871b013906ae30381aa8393497460441c797660e045ca41c58eca0e041c68aec827316c40548139070230b20dfcaab07022a7a0c3c56d00b9029e05383e7030d06e651681f3116106c629b81ad88a2463a0d5cb4f0a1e266a0d2ce850532127a0d1cb1115aa0b2457a419b8b6a1c6412891bf0a0a26920c3c3d911ed06161ec83e711cd06062e88cfc82f3297c55d81fd141505c66248a1a82932e5c8aa8b948273071c0fa81f710dd046e2e58a0080e3077c03841098c7e283a071c4b1098503865a2817881b30ebc1a480b18bd21702054cc3d185501762ca90c080b70fbc7004041972e0e2c5f0402f8b9a2992013c0270a12141c2828966804f009c4cc850f1699009e285850d12d9003e0168027225a003a013c00f0b12056c0178117004d00be2fb8d011d11009e01390cd001e075c013810b037a01bc05880a901d2137c1b48148801f075c013800f029600bc02d811700820604883405b83ae016c017c00f022200bc00781d7004e0e7c93c400f83ae0254007405b8bc2038c02390ff0d52046402d846b000a19aa02dc6a50d22031c2f285e3111626bc17b82e311a5010626f819a801f009c8668041022e003c0de826305dd0106013802f028200bc35c8067004e16bc00780410bee146c25a881f0a5e19a41ea820f18be2b9c08c84c50aba106429a80810922496c4268853000a204c3c0875d0f7a140c0f9805a808300bc0c886b9001e075c01381190a3e31f41798c15000a06142f4853f04760bbc04d81090fda0104070805d054636346c18d2480830014020811b109100be0de800f173600bc177811704c500ee23584dc801f009c866802701b2050401381d703460364007803b032214d424483610fda121408a403b83220cbc64b91e704ee001413084df030e122424391ab06d200ec0b8400f81b2009c0a081bd04be003c06c8191004e075c0d185350afe083c0de825f09be11f408b8c0d0956035c09c40d9804e433406c414984ba003a06cc1d7034606f40a484df04ba03620d1c5f7004e068c0c081ab035a097c0d241ad8322325c08c851908ce31f42278eb08357068c0c0815a8347009c0de81a304be10f40d2c14123a204620d1c5f703ae004411a419b804219aa08dd05102363ec20ccc1f90066487a08ac25f0077045401d82a705360a846d7418f85320a347df41878b9e114416341158076045414e82951b9504566da82a32055009e0168027030e17cc08a4187830e009c45f85f90229061e01380b183ae042c0584179962a2b5418b8afc822b042c0378114804f06f4013416982d2358a06cc0d90fd905c688187e6826717cc15d403595ce31dc26e4027826600d401386470f1500d60138133006a05c40bc8c0d09b905e62888537215105c62888170806b075c2fb803502f2026c3e685c082f31ae486d929a806b144401a81718ab213d20b4cf67051a3daa09fcdb3204236f2099c027181a0464041c5170166150427a400f801e1fb201ac1d90be608ea013c02d004e04cc04181d70bee06742c1908f022a04441dc8034822b075c08a8236810704cc0eb80270bee020c0428647027e08d467d81bf255d04fe01381330106191c11685f719320462041c1330106009c09981d71c1217dc944816902e206640bc855703da09d467b81870e1e04fc62e418783ae04cc06841798aba146408c41718246046428c91d1214a097a0b4c3b90fda009c0eb813303ce09ec2a1800f2342098a099c02d026500d68718034826704cc3f6413f87d604e63f387db0f461da43a183970fbd04ce13a8132826f0a647b541338212075c06b410988d6098a013c02d004d032e0848d6c807f075c0994027807e009c041c7ed04ea1c3201dc005007500d604180ac804f00fc01384df08d600d413a82831625009e01a821b0b62009a01fc1d7007e032c09b403f827e04e401a811704ba032c1dc803f0bf219ac83d40cb86f600d4065413f827200d410d846b2506009a09cc139006a2c4c0eb80d88273075c09c85b125060ee408b8132827300d410d8026823713b482d403ba05e373c14c9054806b00b401a811b027204fc08b81d70266075c01d415b973600ba0a4cb9b0df104fe09c811b08d609d414187ec8273046c08b81d7006a16c409bc3b902670614385411b806a04cc09b82630232075c38585f9000a4a0c335907b02ae09d462e83eb069a274c08d413783ae04cc01a9283007700142d8803a826700d408c81d70b620ee42fc8005250619ac0a2907b04ba36747f68e432002036417183528237001408d412195ee03bc57f411b95ca2c2456b87eb15ed04560ce81b9015104260848299051a3dfa084c2871f09040e6c382811b11039e0288108801f003c09c40e38f5a08d206cc0d901c60a9414b8d9081c7367414c8fec81a30a4c06840d78fc2040c6a48d968083010482d8fd10a964152068cd9d20020a347f94035806a035c08d8b1901ae03440908b9881a3075c088870b01ae038c073816f19aa13ac0688b9912222edc2de8067022e0452073cb9901ce04861bf8bb6823700d406b8b19006a038c1bd80d701ce24441bd80d703ae) (ReplayFast.packedGroup 6 0x16d42cc8b0c843f0b64176823f18e1082e7de8f790256369a103c06d0071080e0028186840307b42c681b483ff0e9c12a41af85c6424c0d741fd8b4e170a0eac2f905b21caa0e4c637220a0d6418382431ef906e60dc817d02ee250a0dcc97902ea2a6a0abc157031506a60d48c65155106a60be8c6a8007344c001828d0509068600f80251b25066e039820681d703ac29a418fa206212a0bdc4c70b7d05b60ba90dc82a30ff425a4105820a438a0a6c1010c81000e0018ec900063854732413f9b9204fc1468299203d04c626a81d4820b16a42f791a5020a170208dd0df021f0edc00740e188c60bc2022c0e117be011458a409d813a2fe2083c9310f8903ae004927881b72b9c10540cf8b0e0172036ce8300b901961758b5280bb114c036813b00ba06e401c8065019b1144612406580ba2a9c075805d00da398c2da87170d021c640dc814d00ca033462f8bbd019e094428280da819b06e41f780cc81d706e41fa80cc81b72fdc9478a6e819f2b1c4588ab10a0a0f7464a40658b2a285444389b90a0a294c13680650ef22802066c05d007205440dc406d897206e402e80390a2a305402e8e630b6a1c64377806d0bb632dc168406d9cc616d438c805d0072173c0dc80cf0e1e063c06d810f02622e6c391869b0e2e1a0402e811b00da167c86b890880db1c8c34d87170d0205b413f87230d361c84375871f0dee1c64345805d03720b5c083820303fa040452b87bb044e14f416a80cd00da304c07581e28237046c5ec41318e461a6c38c86df0d9a192c0a28a0b14021e7444381010446089c29e81fb02be27ec0f58c131372078c7cc80b704021c141e49015102a1014626410f837201742ca8ac311622ac455d84471736271c36f8e63145a0cac3888aab0652304c11d40db831e16c402e80390b9e06e4067870f1cc616d4391869b0e3e1bdc38c86cd028a0b5c22984dd154e1fb408780db0262167c48490d717b104c60dc805d00722a9c391869b0e2e1a042e7870f023604c40b6c2230202168444d41318e461a6c38f86f7020e0404113856105a9046e0bc85a114bd036e5de87230d361c8437587190c96282c500879d110e26e41c78101059602dc2168ccb044e036c202840703fe05ec0d0410f9586271c55887d3043e2aac098823a819f017401c8ae700ba398c2da87190dde033c2ed8cb710d1033e0878e630b6a1c8c34d871f0dee1c64377818f0a8a017401c84e1177a046c0cd80cf132a267c438877f023a0b5408084b318d2089c184820302da05ec5e1419b958644544a940cf8a1a033a08dc11b237e249a087c10f0371063e02e803903720fbc0e440cd836629443c988ee80bb00140dc800f00ba03342b7859d1cc61d4c4438c1300ca27cc1de8f990b721c64366833d00ce075c93082f7137212bc92040cd837a2e6c0c785db0bba16d438c85950eba19c4066418f846a063c0cd850510a1063e761805d846a063c2b6856b0b3a249c5058887035214341f1805c831f06f40c781939736083a0c7c235031e064c0cdc62f04a2295447287471709064e2ea85d90335063e11a81b9031e2dbc5cd85b50e3216c42ca8c5f04a246fc4be8495124e24f40c9898a846b06e41de800e83e7149493a41b9900212e411a81f3054e2e6c0a6c14d03710b4656181f712110a9e28591c5030d07ce11a81f305c206f428582d1088a15b422485b5054e1c6438f86ef0c1211941268b9705ea2e12170c50b046a47140c381a90b3a16d438c86ef08ca09340de831083e70b840f982f305ee003a179c50b227a398c1798bf485a3142c822845f0b3a3e620f9c00f0d260f54168850b227a061c48481f3173629a2175cbd909862e42168c53705a10b862858235238a2e6c1078186843f092c10f4235900212e411a803905c20bac0f242e1846a0bac2858c21030e27b46038bfb0b3a05f417042eb846a00e42e785f50a220bac744836f07aa142c0c38315061a16d218ac0390cba398a186c7190dde2e6c232824d197d0bae11a80390a22173c1b782350aca30841754235897206f4285879f061a16742da87190dde11941268b9b04690c4647281f912f90c363cf859d001e142c82285b508921c643778465048a09341868311030e3b0c5cd8c2e8623201465588f4861b44f400785cf0a22079c1b78b9083532e6c0d4430b849a469a17bc4cd0c8d0bd6933872485e7112482242f1849a0cfa170c50b199a0b8467142eb8a16061a174c3e9030d0b9e285824d016b164c05a856d0ad61b8216fc0330592393a16ac4a508f1063e2e8818e836313340d842338bf208ca169c23f068d0b1e15c86a285170e2c14542bb82ee1e32153cbdd09862e52150c50b0a0a2d7211ac235053f16744f9429b83ae1c2a0c3c62f030d0a4e1498381107102e605c852509e50a5e2e48bb284af164c12b87190b6615ac87642578d9a095a149c29309fa141c599429390720e04583427d84fa0e141c78af084fb09f457f42878af22e5a13ec387175109c6088844084df405447b426183661d3c134859e84b7040453942578ae61bb211dca4b153e2e4403e89f2846f05f422b42358aca292c59588e5172e17340f9924a817b17d405e422b842a15fa10fc38d2029056e606815b0071083e1078b051135061e0c38250841f07c40f98870841b003c1ea8b0b1651079e2888537099a)) (q (ReplayFast.packedGroup 6 0x26c16b831d01a61b1204dc06304be3d92047c3b30001018e000841f04c9004e16d8f68801b03b43c18357001a1942003d0ab054d00067b5809b1eda00042148f25010a023c7b2809b1eda001c13f8e9f000a387c7b48f7105720aac6b182351ecd00067b58063010a3a7c0b980131ede00041a8841a8003030c7b3800101e63b4206ac2db1c3d030e0478f65000e01ee15580de8003026c7b68f6b000e09fc000800d0c1e01ec23d8d6280f70264031c08f1eca026c7b68f6b000e09fc792805901860ab415c80871ece3dc474f835705f603b400686510d82370c1c9866104361514031400da20a18dc135800d00f5030e792800704fe358c70f88070c2a195c14240139ed6026c7b6808f1eca001c0098f25010a3a7c07c825306aa09fc06180d51ece0aac7b840f98c6e051c76840d580aa0bf421086c10db20c8c25f83908187015407d80010392442a009cf6b0136023c7b2800700263db474f835501fe108413f80af055a0ae47b38f7103921b641c886c1097e1c9a009c0f11ed6016404d8f6d000e09fc0438d63003e030c39385451c3e004c40380d50c1e086c0a780f88187030c362408f81363db47b5800704fe077c7b7842105fa096c792808f1d3e021c6b18265a52e185c36480450e55023e17e842106aa023c02c86e30d8e011418e425b9da2077c7b7809b1eda3dac0428e9f028e42ac30a929704a702646b141df83be3c9404c81df1e4a021474f8f6b1ac64a5c30786371da21fa41a8828283bf3b440ef8f6b01363db421482c31c3d077e7b58045000e026c7b6842900b209fc32c86c9034f0c740b9c2f91ed1026e003809b1ece048615780de8137001c04d82b501bf00147b840d39ac6030e30988071c3d026e04d8f251ed6027c6b18059000e0dec13f8c911eca4a5c30886170c361b240698e1e808b0b8c70f40078242069c00382650089001e0038f651c3e0b8c7b540458242030c007808b1d3e01141d28af101be2b4412d88b281bf001c7b2827100e6048404f8d63000e3d9400b805100561844350860f06f60254033824f064e0cf436586d501be3da4768869d0c6e28d431085a306b5037e090809f1ac6001c7b2801700a200ac307804503923dbc02d80de8187048404f8d63000e3d940618f6b1852387a0a7c17300c706247b040458242001c7b280730772026c04f8f251ac601142a28265002e014401586170d923dac0ef87271edd01160038f65024201cc04f8d63002e026c792805101163a7c1dc835106f6025403382650056183c30886370d42206438a800d00c6053c2298e3104a60b5c19e86d31ed61c84835804484cb04840038f6504ca3daa0a7c4df00423dc2090c07302422dac7b64121800e3d94090814f1ed600b4141c4170776358c94b860f0d3a42747b4414f8242001c7b283511ed600b46b192970c1e441431b872f1ece0db41538e9e824316c47b78121029e00b46b1414f9ede3db40a784211ed5053e7b68f6f06a2001c7b28017053a053c7928391010a1b6474f8637054d053e21186db0ec104867b680071eca053c0908f24829f02640428d631d3e0a741aa8af08243001c7b28f69029e358c14e812107761f8c7b5414f800e3d940438e9f1ed60d5414a8af0800f053c0038f6d058a3d9c7b5828915e20d5c74f80851e4a10a457f414f80e6001c04d8f2501163a7c04f8d63058a3d9c7b581690f0a0d647b782631ed60ee40a78b1708d63dc42a38f73188e15020a7c51909a2053c2f7817b1d61001e1628f6706a2001c04f8d630136022c7928e9f0f0a3daa0d3c09b1e49001e1a882c51ece3db40168d6305960b5c0d390ab1ed6001c1418f24800f0bec148895d0d8a4464309800704d50b2e039825e834f069c7b542c580e609de1318005181a09dc7ab82751ee2131c0078117173614d401c8a70854f1fa4768428f884210547b7428585863b42141ced1010a1fa474f4271847e3da2132c299013e358a11ed29705b208fc6f98610846b0d5c8448806843b0b8c3118c0483bf0d8c0ef8f6681ab10a4166876081a7201c30886a10c1e441400982fb05c630a4620872f1e0e0c7c11e80d301aa142429d41df86a20d943c28e9e83bb183c4034007800e1d820bfc5ef0bbd05660ec87d1001d02568d983d51c01011e023817f2222025209ec051178904562fa8439022a056409e89b521c2003c53f83f711820fac5cd89d515ee2c340ee8a30827b056408a813d163105660ac81df050505660ac85f5051e1f642ac8271058a060c08b826482b304f421d8099005a0024051808d21c6067493081110b06084c4db8159000a4a543cd41598ab2134c141411584fe17d414787d9022904f62fa828f0fb204f413f8115805a045209ec13d04e2003a09ec5f508720a143ec821d032207b43ec85f508720fdc14285eb0ace08740ac848f07d60f5462f8775027a0a0c10ac4a10b26134c262823512aa453a09ec215039a04f4604421d8bea17ac2b384a107ee0fac1ea80390a6e398c10e8aa718be1dd43f681df03560942142c7ed0ab210ec3ec85f5051e09c40c1811704ca0b1405180991832438c01c4283887a046208ac11504be11fc141426d8776105a11dc5dd05c907f61d281fc81b301cc11d80d884ab17c483842438a1248220bdc5a502f5074e25f81d28477163c86c416d82da2af40bb894a846b) (ReplayFast.packedGroup 6 0x7a014d041053211ac811401f89a2068c014801f0a5a2ffa00fc01f0a8a18b444886e50dc6103429882c916bd014e0298d5f00ae3622029c05300a23cb2022c04901e203dc762400380c601fc2358007009214642fa8545083e026c0018563091e01147df812b1efd01164058c61008a02440958fc281234a5c14c8c26808b3e0c0228f848007018c03f846b098a107c2ac812300063c647c18f85008a3dfa001c545009201fc23580630ab22a5c048841f000e026c07880028137407c81a8045207902460d28f491e823cac7a682d31e95000e003807f0ab202440248063152e007c2358545083e1ac43608003034a0c8c7a5400380c6007c20f807b181a001c03f8559012204f40248a970d62194407381f7087617d421f83d508d6012c01581171792085404f80a1000502460b28c612079018e024804b1abe001c6de80f100fe11ac6d584c50a8a107c031809b0ab2048c6dc8dc11af634743748d69009e059c048409b800e012c0318db700fe11ac6d58dbd0092357c28c85f50a8a107c6c480571b72158c16c848f064235a4360802302ba122a047c00700920fcc8b040878056003a03fc02b001e14642fa81170306159a025c02d0057001c0248440800f045c606807b083a012c003800f07e214642fa81830056150c2b1402b898a4744015808f04be286401c4007981a1464269854d000e0e6c2a1407b8a324292024c08700f60fd4024407b80f6021c28c846b0bea026c21b8433022a158c60683f309a601fc052802d022e065c61d81e9039a00e450b8b5f16322e642a48e47048e0a8c80740a580f6021c28c84c508d617d404d8437086604542b18123181a01fc08b8c3b014a00e43a290e2814b0b745af407b80f6021a04fc2dd01ae2b5a04dc087013613142fa85190ac630342a1409b8bea495c104409180461812043c5f50a32021c2b38437086a045c0c192570465021e28c85f5010e10cc2b3855d24ae156a043c519010d023e002877d0eb2212c3fe82df1051021e2fa81150ab901fe28c84d1181a17d48d0856724ae4a9421b8c9a80f7134c007400380062f12031cdbd060636da030cc531b1d017e1cf843a809713441ce400b9fc23bf479e8f9d1f72002c721404988d648a2023c00519c100f662b835c805747442be8047058e00b200ec1fb03d615da00dc125000100660028642802b0bec0d74013802600040cf800706a200147218d9d1f3a3ff477e804902c6020400a8eab201a03cc0308844802b303400985330a85004e003835104fe048c23782731642067c0d080051c8636747ce8ffd1fe63bf4024928106021aac88c90ab19da3aac0dd8fe1001b03d43264007801204b408b853502b6214a000c0070026000403d8f64800300647b6801304fe000473a800d1ac600547b48339047a3daa00cc0130242001a009c00d1ac600647b28137003a3dbc00d80191eca00346b180070056021c8558615002500ae00c8f651ed2030c00080191cea3d947b68339001a3da400e8f6f047e358c00a824f0d3e1a743108ed0803b006c006800700020db41b180ac80373dac7b480191eca00346b18299252e01143078611083e1a7402f909d01de3dba00cc00700320d4413a4019801a358c00f80071ed2037c61a8f73060a3dac02a801900363dac7b4800701be30d47b98305001a358c7b682a3003a3dbc210804a803b003400c800700020db4056401ba24a0da47b78e9f010e03ec33f8c1f1ead006600c8f6b000e037c0068d6315e20a8c7b6808f075e211a00cc00701be000400c8063000d006673d8846801b001c33c8007001a000473a8f651ed23dac16c80191eda0ce414a801b1eca3da47b580191eda0a540008e75003a0ce430f83bb05b2320494686b7051e2b4200cc019013d001e7b58f67007a3db400380191e4a02346b18291000239d400a80550056184430d8e1f1ed2000473a807f1da1012e7b480011cea005402a802b0c2e1b2404d403d80323c9404880079ece00647928e9f007a001c1ab80a51ed9001e01e8e9f1ed23d9c003927700323c94052804a800f001c355403d9d3e3d9c7b480011cea358c00a80c502d200f493b40c59ac6031474f8f6706a20d641ab8f6f1eda05a400c8f25086a000473a80151ed23d9c7b580550056183c34e826d0f6d03160628f6a807b1aac35790ab0c2e00f492f40c581aa3da2061c2d91ed5017e1bb826d2139006676880011cea031400c8e1e806f132c0bf4019800239d400c805f1da100667b580011cea3da4027801905b643c401b409f814a3c92047c8270771021e0008e7506a20da494c8e9e80c701ec13a4045a52e46140ea401b85de2b2a006c2b301bd00060068f6500023a7c7b58045010e018a000ced101e6023c792800d1eca000420f8f6b008a016470f801b018e194a047c00d1eca3dac022809900c7358c0478e1e80274a5c7b5400d80263d9c031800d1ed1018e0098f6700c6012e7b682891ed5003670f800100c63db420f8301013e358c0438e9f01323c94025800d018e3b4204fc3011c3e201c30b86c91ed6000420f80550137035418e4013802619e46b140139ed6387c009808f80c63db415188070c2e1b240248001083e069a031c09b011e018c7b2834504ed018e7b5809f1ac605cc031409b8002027c6b1841f1ece023c7b5816905f601540318f65068a))) (q (q (ReplayFast.packedGroup 6 0x16dc54c871f00462b9c54d4075819e01b454784c3096e1fb2021c06500da16c453e8095019e2a140218b8514f2142c25b87d680cb019404b809d019e01b4547806d00ea2a7a04ec06d00820194067805d15063a3c5518a91013712e4261406580ca025e747805c811f07bc45240658972019203ac59b04620e0463a40658082019404a80cf0b261d4c2da87190d9a01d4083808f0b9a49644f28b2b167237dc1938458811f033c036808e81232a9c519407580da142c05a8251049a0282032c0cf00da07bc3a985b50e320244031809c8083081c04b809b00ea027c03281b10082282c4f980e314290106285806d08a6167409d85b50e3201040f7830b01390106229806d0276167404a850b00820944050caa711c5010604a850b049a02d425880410c15027e285913c813b2a9c525406580ea033c2298e6900c901d603a805c8137017486a8097040e01b455d8a9f0986128c2588ac303622b1a04bc06d019e2a3c02e807500da033c04b89e516a6464c38b8681251e023a04bc0cf011225bc10381b1019e0a8404b85b100da081c0d885fb012a081c28b805d019e01b455381810972317c31f89e4812f01b4067809183de023e5538a3e811302240478e8f0111023e399805c8113023c0368cc3028a0224896820e811f02240a28b9b1581022600280950a1a061a043c453023101c6038850b000a021c04481f905d1022603889010a160f846108202810f01c4438805d000a142c1f482030ede130c39980a880e3266c5ea8abf120a04040ba915d0d2e0662008c73300220d0c1f983ed010e1064038408784020222038c3950022145c85184f6802300443998395065e06340f580890c56021c03886670071021e197895b06e501c62d3885280231ccc008406b800a07843808762808f076486f8133058100d626f84dd0a6e00d200cc071038e006491c8bb3003201ac01c912d008e00140df86b311dd006600c82b680d7006415b8087001e0ef41bd81110bf2011c10386b900ce2ecc5b68b3901c2110c1948ba0803300640478091010e000c1498047000a164c08b8297007e04e403588ef167218d43c64019810e000c0488293011e011c1c0923b00320e0447281f9022e08ba048c1c7012e021c3ee809109fa17242cd8381011e026c3614097812e2db204dc00f008e001487b81f704a1025e043838d0fba2bc2048c087000607143ee8087000625640478047052602441c088e1022e25e40fc80188123000c4768b350006164c08b89830f1a05bc14d81a8811f3d0c043c4e900e301cc0de8835007101ae128859b130d01a68968038808f011c7a18068808f021c053806b010e01a41bd80710b360e1c048808f008e091403986b6811f23d404788bc81230e1c1ee923911ea2bcc047c07303fd01c604388ef07ba20aa035c08700d601c404788e711d20f6c85f80c8811f01c41f483dd165a42fc5ce4071830a2d82035c08f010e01a41c08387012e0fa41ee809109f201ac58e83bd22ea000c0388b73046e2dda048c0910e7e066c54e4097812e22e4479819b11ad025e1ed809709f201ac46183bd22ea000c03888dd046e238204bc0910e76066c55b4091a17e2fba047c08711ea023c1c0882507ba240c85f88de811f23ac1ee8b9e810f023c043834c811f01a4108808f0b360e0403480050aca2e542da87190dde1f7410c408f831a23bc1f38b6c80d301a45de8095010f0dec3064069812a0dec805827d012a021c04a91bb125647a45dd8069048a011c5dc408787c20f5c1c7838515e246ec3e58b2c80ff05647c3407b823a2d22031c50b0615017e00285b480b30e343eb403d807a474202bc04f18b5014e0cf80ce80a307440ca404b822e056a024c205012901161d8800e80630744802402b874a3f72010c0db004100a60e78104804718243798f89088a02e200fc1db01b1001e26a812c8007146405e807b181a00ac03f84a1011e007c014800311ea001c5e48117004649148f592588047303403f84c5003e021c0a08038800f003c08b88ac800701242e4802900fe01ec00f808f098a12840158c0d001e045c5cd8775000617640184003981a00ac00f800f0072000c13380070f6601ec606801f0056003c08b85c900fe00a425084c500922e6c3ba82150046164c001924d0b72011438c91f304d24a8c28189608093001c024837b0875011600f85c900fe1314250807b04a214045a9402980fe13446314023811e01fc2688c6311ca01fc2688c6300f6007c04784c5094200ac01186d30e4224244278ca08047008c46982471181008e427826e803f01fc2688003098a00ac003804900be0272001c049000e01fc001843b098a00ac1cf827a8007001c001848d18c20be481e400380fe1344262800317f2012c015800700f60124606801f0ab2014c21d8023034611ac081848f027e035c0658045012e0284095815d023a34fc1b58d2e80470124025807f003e15640298545083e36dc819809108d6406200fc07f0092151400f802308d6107c0148f4b1e820154048402980a2107c80c80912065008e00f804b1b6d007e03f84c502460124003804b0a8a107c00f8d5f1b7a37046dc8d69008a0164011816b0c0a0b6c68e401f981a01ec03f84d1000600ac0d1804b000e007c235813e803f01fc03d84c5181a00ac2688003034600a45fc841f008a) (ReplayFast.packedGroup 6 0x16744dc405b80c61c62029c05300b6020c043405b802e1c643778005093a016c02f850b196e11d202fc05b00862caa02dd12d000a005c38c86ef093a016c0218153015a09fc2a280170e321b3454787ff16b21594469805f168e079c41a814100ce11c459c405f83ee1c8c34d87210dd60e2c080842d029a088c11382fd01fa01da02dcec3010d010e02180ad00e6033c029c0170e321bbc0028453225a18bc24e8b9b0eaa20343da80a5094d010e17780ad00a6033c02181b10281010e05685cf00a61c3c03984e900b620ac056824500e6033c00b87190d9a1bbc0028087202a017c54f804308c9017e0568053010e033c12280170e321b34415901501ba173c3878073170a1c843758b6d0af62392029c0870a4639f2028c59d124d01060138054806312e4229819f0b3a014c0368207004601741fb87410b6a1c6439186ef0d3600c4747802708ca0104028824d02e2027c049822080a328740dc8221153d01060cf81e3049a2b8a018c19f00da008c02e83f7040e1d040f240258a0a1674012817d199a31b438c86770dde067c036820700a628fc0f2893d0f2e0b8c7154025897e296200ecb9b005d00467a180948013004404081cd0a6a002c1d18009015d0046008801d0222306c2bf401d8022007401280510225009603d805f0082004405180a9014214d4116805f00820044040800506a200940188ea91f6e12142408ff1200e3be40b083090d123ffa012c08100490286040800523ee282401280a081530e8c05640a384560042050c3750c4e401203dc1cd0021017e0a080108083004404085af07320cbc3068372802300740088111003701740544011803a006c02e806f00e6004402089df037a01c2020c1bd0121006e00e805d17aa03fc00e806f0746010405081d700be01745c5859d00ba0e2c8ea85b708021c6439086cd0dd6190400d882b14223be44828067016e4984532401b99aa017403785b10666468c00d807b07de12d400284d880f738fc03d82db1ff1017e02e8a0e8083017410d80a8803b0434085912d0082161c00e404180de010455f401d821644b4037810d0082435407f801d017e167405180c10d321c6c02f40a383de2a9c4658a5e803b042c896806f021a01041d1803901fe138c39087230dd61a6c06081ef003a2a9c112821317aa28e40b78fdd0932028c531820b03620492060c01d044500961bd80250fda18ac1398370817b0dfc3f640b9925602b600580ac816b0a7c2da40ad809601ba049c17502fa25b2037c02100ba3d0c01140358b3a271a010c021001e3a3c0544021801e2afc049800f0b6200e401080a900de283c00e8aa718d2084c07f80e904ba2e2c2d887ed169e091c01a9010812707bc00780928153024450740a784961fb2039c07314cd029600285d90bb620fc8c5884c8087045c0218ec30d09010e27d80428143017455f4091833e017455f8091033e01740cf807d01272a9c5324091833e00e4048809315ce04ea049c19f00ba2f9a048c59d033e01742da87230d360244607801d044102460cf805d00722f9c0be8ae717e1022608e8090810b06ac376407782be458a012c38d004900f601484d10bde161428c803d181a3ac201ec03d1369015e00581cd0019015600b87190b26024c376401780aa1ccc00b4025871e2e1200bc141002e020415e40178102005c00285b906f6017c2cc85b116d600944554017800a005c2dc405580be166c40e403397aa02244ca402584e618cc315401786f604440e880ea801b001422684c9001a30342648025089a005c1548e450a7d005e00b84c908de0ab46ce827f004a1244000819f1f3a047c721865b03b9005e264909f002e45d47fe90011fda0b643fe4025802e13247368c0d0992400401982a9004900ce2648ffd22ea11342368fed0bce0b64881817b16ad0096264909f031d005e00b844d099200364f88ff3018213240048d9d20023ff402a82fb0992004c012827f08de4a0412086a722320ddc30d8033036e3e747f0800d1df900ce12c84c919b211342d68ffb0776390c16780770066015a00bc4c900260284292844d09220004800808504fe114c80282a9056211b47f68d9d09f6005c02a8ffd043e16e438f860902561542050c44d099209fc22985ad201a125c73680091b3a400417f8085200a0aa47f6801722060f2c7fe4085981a006201dc73702ee05f44a9400b8fda073400580a1005a035a005c00b106a01cc131400b801e00ec0e6811703220674042846b000a306c0c1800a807702840e680a50b5216b4016803b01a1029600780a48143003c86280a1014b306c21240a1810209d204fcabf15122a7a04ecaa70425007e00f80731949026e2f784d6812f0edc02340939736317a048c1d7003501d65e7811d14050116022804680cb043c023405982460702021cec31cf9008e02e8e8f019e008c5a380cf00462e140329221012a142c3f684b700b1008e011809b00ca033c56b8023071612dc145824b0b7215d438c86ef08c1008e0118065019e01b404480431596275c03a807d012101d61c780cf13ae41ac38f8609096e257c1038b2315ce2c9c282831b03e6153a021c075096e010a03ac0650fd9010e285838f049216e438c86ef0451008e03280cf040e01b404485b114fa010c03a8a81128626fc53a850b0126145c2ce84b7195a)) (q (ReplayFast.packedGroup 6 0x6e3ca8002802b000c23787950a81004e002802d0036363a003c0030012004c36b85e90472000c00990cd1836000c2378013002a0e848b680070dae00bc0938001000a00247ee92711fbe30c47ea8fdb08422e1403a824d023a050c4ee4015800648742a040138012106c0018023008e001410b8ef31fb23f7c1e08013002a16040584023876e000a010c00f013900760138fd680373f5c0138fda802f000c008801f000a1eac5cd802d0426363c7ed80230042009c7ea80351fc100460328002800b000c0328004801b046c00140058006001400587ab000600140c881fb0b520162002c00303f62e6c0028025001a045c263806a800b000c00f8b9b0aee00440f180a7003a0bbc0018b9b002e167c01b8011001205e47f4800500362d7200ec01104c5005e001801108de00c426d85ef0f1e000c0088b9b0aee002400f81b302f2005c223801d012a078c0538327067618c4368403180062e6c2bb8011003a07f413082791fe500460018011099e00965cd80248023000c5cd916d036600240bc8011003e0edc0f1837d200900460018b9b00621eac2cf4009801207ec0f58003006600e4004801121d200962cf81250002047409740118006002401980391736052c0d9801f076a09540f185a5017a098413c8ff08013000c01c803302960ed412a85a500122e6c0168213004900260018cc100220ae4159803b006609542d28125083e00047eb8fd51fb60bbc71b82e3001204744f24011800600ec01c809b006609542d281250afa0ed40a585f100023f64030815722b217b42198d85002100ee00180330072084c12a858303d900e60228002806b211c7eb40259b1e3f7401282791fad00ce8398002806312942bb402f803e000a013c28d0fd9009614887ec80470a643f64021854a1fb200ec4bb0fd9006e18d87ec80330a8c3f6401787061fb200ac3cf1055004e1e9882a80230fac415400985020022006c03d00fd00260278014800b0c4c3f6400390a600c400c801d002e0044009802f0012000c002800d0b9e2f9c5f88a0f14ca144403e81f1157e241c2fb81510e3230fc00d4019803200760098011133500660bb8013001200140088be70032283a00dc0110b262b6c0424017a4c63a0c0014009a25a000e0068c0d001a000c28b81188007003473e80310006006c00480130075002600685110012173c6618c6f07aa303400d8009002e1c640088593112a00bc04240038006046200dc0ad002204a441f4019895a04748af89068013004c0028011141e2f9c0448090800b00247a18013000a00640068011004200240f3803f003500260118019002600440028021001a00240d88027004a128400e91c717360044017889502110076741801c804b09cc22885cf035a47d40e1906f06cd007600480050026004401090d5012a0064011800d0362009c00e802502760422012c011246500260118019002600340088ae700662eb41c28041006500160c88019002600240118025004e00d4002818b002205b401c404180222d3c4cd87f117e100ee0088071169d00e6008912d039a01c44a691c719722cc48578b40800b00d40098019004600940138009000a0044661802f225a06f410688950fde496201ac019004a00fc0098025002200640118027001a11442d680170e32164c0c5816d225a253401a82bf10821bb44118c32806b00444a68ab700810096573800c80470334006401981660032004c00900273034006c035037a0094025912d006a00946618f03022e008c00680170e3202542c9820f0071003601a8023004a001428c85f7015a06440e586b909a600340098cd9024600642f690052282022c09484110f0e0ffa01ac025015a04a401a40399c1e1bb201ac069004a045c01180491842045c01c80ab002e1c642c984f10dd9008e01280230a3e01340564023804a045c02880250006015c011803b006a268c4d28457133d00d602880431886009402b924d031a47ac00b87190006164c02a805316b200d45a94055958e2564143920e80a70094001803b00a2005c38c86770332010c0568c4300ae006413f818d23d61c7c304841f000a090c2aa814906320c3c11d805503ea014a02ac155043a095a028c04b0049010e0128117105600940018043002e014438c89a312de269437e82c909de015c4cf40438086039401c405180860094001805103e207d402a8ac7241a29ba02ac05103ea07c40128043002e1c7c3048665000a05dc12181350a4a02ec029920d238629b423481cb2205014e0128ac508ae015c5614051804a010c8f58055017246e2021d1eb1056064c6288055105631440c9802523d62f2400180050086164c128859d2482221c15d89e48087014403c8250806b149c0e94031822e0096008883e8047000c01f4011810e00442c581b500620092008c01108a6008c03791cb00b900c60de8010804b00e4011c733002312e4008805300ba021c10380230b9e41a40218b5d00a601b455380110086014c0368025006226f2012c01100a601b402189e50b3a16d4391869b154e023c51f401180a601b4553805300da009400883e509720b9c0f7803500b616d2008c0250972014c0368a9f03de1734285805d0b2602d438c80110dd90096029805d010e081c01185cf20d201b4229805f153e26b40128a4880bf014c25c805b0b6a) (ReplayFast.packedGroup 3 0x181db00060004014800d00160edc87085e71d1a000c000800b02620462000c0010022306a000c003001e026c0018017000e00045d7800f000a0024009801f076e3f740c4837d1f662a7c0be8b8e8027000c04b800e8013000c00b8007001e025c0048bd7000a2ad40be81891f65000600b81270002003c003800917b2000c90e83a122da4334002818900c20acc3d3808d01320dd486c400f801e0084002802d1b1e3f6c13a801c801f000c0108005005a363c7ed80190055001e23780070042003c13c8012801f001c010802d001e11bc0938001000a00547f184731fc2006c26d8f8700c1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27894 : (runProg 6 (evenMask 217) (s27894,get4 s27894 0) p27894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 27] [57] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h63 h64 h69 h76 h82 h84 h90 h94 h104 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u20 := (R (R (R u69 (R Z4188 u63 63) 69) u84 84) u127 127)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s27894 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u69 (R Z4552 u63 63) 69) u127 127),(R (R Z7761 u28 28) u104 104),(R u1 Z3 1)⟩,⟨Z1556,(R (R Z5487 u63 63) u127 127),Z1556,Z1556⟩,⟨Z2401,(R (R Z5872 u63 63) u127 127),Z2401,Z2401⟩,⟨Z3324,(R (R Z6923 u70 70) u77 77),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z529 76),Z4959,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1819,Z5598,Z1819,Z1819⟩,⟨Z2646,Z6324,Z2646,Z2646⟩,⟨Z3572,(R (R Z7132 u28 28) u104 104),Z3572,Z3572⟩⟩,⟨⟨Z774,(R (R Z5041 u63 63) u127 127),Z774,Z774⟩,⟨(R u7 Z1990 7),Z5693,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2780 62),(R Z6680 u104 104),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3823,(R (R Z7364 u77 77) u101 101),Z3823,Z3823⟩⟩,⟨⟨Z1223,Z5279,Z1223,Z1223⟩,⟨Z2245,Z5771,Z2245,Z2245⟩,⟨(R u121 Z2956 121),(R Z6826 u85 85),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R u69 (R Z4252 u63 63) 69) u127 127),(R Z7607 u104 104),(R (R u69 (R Z4252 u63 63) 69) u127 127),(R (R u69 (R Z4252 u63 63) 69) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u69 Z4628 69),Z7801,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5513,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2459,Z6028,Z2459,Z2459⟩,⟨Z3378,(R Z6962 u70 70),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z588 76),Z4981,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1835,Z5617,Z1835,Z1835⟩,⟨Z2666,(R Z6452 u85 85),Z2666,Z2666⟩,⟨Z3633,Z7218,Z3633,Z3633⟩⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),Z5216,(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87)⟩,⟨Z2054,Z5711,Z2054,Z2054⟩,⟨(R u126 Z2816 126),(R (R Z6726 u70 70) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3863,(R Z7393 u77 77),Z3863,Z3863⟩⟩,⟨⟨Z1352,Z5307,Z1352,Z1352⟩,⟨Z2276,(R (R Z5795 u63 63) u127 127),Z2276,Z2276⟩,⟨(R u57 Z3033 57),Z6848,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R u69 Z4372 69),(R Z7660 u85 85),(R u69 Z4372 69),(R u69 Z4372 69)⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),(R u69 Z4696 69),(R Z7826 u104 104),(R u7 Z314 7)⟩,⟨(R u1 Z1672 1),Z5542,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2505 u104 104),(R Z6092 u70 70),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3441,(R (R Z6998 u28 28) u70 70),Z3441,Z3441⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z5001 u63 63) u127 127),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1868,Z5643,Z1868,Z1868⟩,⟨(R u20 Z2685 20),(R Z6512 u101 101),(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z3689,(R (R Z7297 u28 28) u77 77),Z3689,Z3689⟩⟩,⟨⟨(R Z1047 u5 5),Z5236,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z2162,Z5732,Z2162,Z2162⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z6758 u101 101),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨(R u69 Z4072 69),Z7461,(R u69 Z4072 69),(R u69 Z4072 69)⟩⟩,⟨⟨Z1389,Z5434,Z1389,Z1389⟩,⟨Z2310,(R (R Z5827 u63 63) u127 127),Z2310,Z2310⟩,⟨(R Z3120 u122 122),Z6868,(R Z3120 u122 122),(R Z3120 u122 122)⟩,⟨(R u69 Z4424 69),(R Z7707 u104 104),(R u69 Z4424 69),(R u69 Z4424 69)⟩⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4928,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5573,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R Z2584 u18 18),(R (R Z6248 u77 77) u85 85),(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3506,(R Z7061 u77 77),Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),Z5018,(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨Z1935,Z5669,Z1935,Z1935⟩,⟨Z2719,(R Z6580 u101 101),Z2719,Z2719⟩,⟨Z3739,(R (R Z7334 u77 77) u85 85),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z1139 7),Z5259,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2217,Z5753,Z2217,Z2217⟩,⟨(R Z2927 u104 104),(R Z6806 u85 85),(R Z2927 u104 104),(R Z2927 u104 104)⟩,⟨(R u69 Z4196 69),(R Z7578 u28 28),(R u69 Z4196 69),(R u69 Z4196 69)⟩⟩,⟨⟨Z1461,Z5459,Z1461,Z1461⟩,⟨(R u62 Z2362 62),(R (R Z5851 u63 63) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3195 126),(R Z6892 u70 70),(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨(R u69 Z4488 69),(R Z7739 u28 28),(R u69 Z4488 69),(R u69 Z4488 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u69 Z4568 69),(R Z7766 u28 28),(R u1 Z11 1)⟩,⟨Z1574,Z5492,Z1574,Z1574⟩,⟨Z2406,Z5972,Z2406,Z2406⟩,⟨Z3335,(R (R Z6928 u70 70) u77 77),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z575 76),Z4966,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1823,Z5603,Z1823,Z1823⟩,⟨Z2652,Z6344,Z2652,Z2652⟩,⟨Z3589,(R Z7175 u77 77),Z3589,Z3589⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5050 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u7 Z1996 7),(R (R Z5697 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2787 62),Z6704,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3828,(R Z7370 u77 77),Z3828,Z3828⟩⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u87 87),Z5288,(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,⟨Z2253,Z5776,Z2253,Z2253⟩,⟨(R u121 Z2960 121),Z6832,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R u69 Z4328 69),(R Z7622 u101 101),(R u69 Z4328 69),(R u69 Z4328 69)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R u69 Z4644 69),(R Z7809 u104 104),(R u20 Z160 20)⟩,⟨Z1637,Z5517,Z1637,Z1637⟩,⟨Z2472,(R Z6044 u70 70),Z2472,Z2472⟩,⟨Z3385,(R (R (R Z6972 u28 28) u70 70) u85 85),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z593 76),Z4985,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1846,Z5622,Z1846,Z1846⟩,⟨(R u20 Z2673 20),(R Z6464 u85 85),(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3645,(R Z7253 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z5222,(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨(R u57 Z2089 57),Z5715,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2828,(R Z6732 u77 77),Z2828,Z2828⟩,⟨Z3873,(R (R Z7424 u28 28) u85 85),Z3873,Z3873⟩⟩,⟨⟨(R Z1363 u28 28),Z5418,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2280,(R (R Z5801 u63 63) u127 127),Z2280,Z2280⟩,⟨(R u121 Z3048 121),Z6853,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R u69 Z4388 69),(R Z7672 u85 85),(R u69 Z4388 69),(R u69 Z4388 69)⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),(R u69 Z4712 69),(R (R Z7833 u101 101) u104 104),(R u7 Z335 7)⟩,⟨Z1724,Z5548,Z1724,Z1724⟩,⟨(R u57 Z2512 57),Z6184,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3447,(R (R Z7017 u70 70) u104 104),Z3447,Z3447⟩⟩,⟨⟨Z656,Z5005,Z656,Z656⟩,⟨Z1879,(R (R Z5652 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2695,(R Z6536 u28 28),Z2695,Z2695⟩,⟨Z3696,(R (R Z7302 u77 77) u104 104),Z3696,Z3696⟩⟩,⟨⟨Z1080,Z5240,Z1080,Z1080⟩,⟨(R Z2185 u122 122),Z5738,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2885,(R Z6764 u77 77),Z2885,Z2885⟩,⟨(R u69 Z4088 69),(R Z7468 u101 101),(R u69 Z4088 69),(R u69 Z4088 69)⟩⟩,⟨⟨Z1393,Z5443,Z1393,Z1393⟩,⟨Z2320,(R (R Z5834 u63 63) u127 127),Z2320,Z2320⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6875 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R u69 Z4432 69),(R Z7721 u101 101),(R u69 Z4432 69),(R u69 Z4432 69)⟩⟩⟩,⟨⟨⟨Z447,Z4932,Z447,Z447⟩,⟨Z1773,(R (R Z5580 u63 63) u127 127),Z1773,Z1773⟩,⟨(R u82 Z2599 82),(R Z6260 u77 77),(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3517,(R Z7067 u77 77),Z3517,Z3517⟩⟩,⟨⟨(R (R Z704 u70 70) u94 94),Z5023,(R (R Z704 u70 70) u94 94),(R (R Z704 u70 70) u94 94)⟩,⟨Z1949,Z5674,Z1949,Z1949⟩,⟨Z2729,Z6596,Z2729,Z2729⟩,⟨Z3760,(R (R Z7339 u77 77) u85 85),Z3760,Z3760⟩⟩,⟨⟨(R u7 Z1146 7),Z5263,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2224,Z5758,Z2224,Z2224⟩,⟨(R u57 Z2933 57),Z6811,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R u69 Z4208 69),(R (R Z7591 u28 28) u101 101),(R u69 Z4208 69),(R u69 Z4208 69)⟩⟩,⟨⟨(R (R Z1495 u85 85) u94 94),Z5466,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u62 Z2368 62),Z5857,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 Z3202 126),(R (R Z6896 u70 70) u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩,⟨(R u69 Z4504 69),(R (R Z7743 u28 28) u104 104),(R u69 Z4504 69),(R u69 Z4504 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u69 Z4584 69),Z7774,(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1600 u79 79) u87 87),(R (R Z5502 u63 63) u127 127),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R Z2427 u63 63),(R Z5992 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3352,(R Z6938 u70 70),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z579 76),Z4971,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1827,Z5608,Z1827,Z1827⟩,⟨Z2658,(R Z6411 u28 28),Z2658,Z2658⟩,⟨Z3610,(R Z7186 u77 77),Z3610,Z3610⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5056 u63 63) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z2036,Z5703,Z2036,Z2036⟩,⟨(R u126 Z2800 126),(R (R Z6715 u70 70) u77 77),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3835,(R (R Z7378 u77 77) u104 104),Z3835,Z3835⟩⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),Z5295,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2267 u12 12),(R (R Z5782 u63 63) u127 127),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6840 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨(R u69 Z4344 69),(R (R Z7637 u85 85) u101 101),(R u69 Z4344 69),(R u69 Z4344 69)⟩⟩⟩,⟨⟨⟨Z263,(R u69 Z4660 69),Z7814,Z263⟩,⟨Z1649,(R (R Z5531 u63 63) u127 127),Z1649,Z1649⟩,⟨(R Z2480 u64 64),(R (R Z6056 u70 70) u85 85),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3412,(R (R (R Z6977 u70 70) u85 85) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4990 u63 63) u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1853,(R (R Z5631 u63 63) u127 127),Z1853,Z1853⟩,⟨Z2677,(R Z6480 u85 85),Z2677,Z2677⟩,⟨Z3661,(R Z7267 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u20 Z989 20),Z5227,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u121 Z2115 121),Z5719,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2849 u63 63),(R Z6742 u101 101),(R Z2849 u63 63),(R Z2849 u63 63)⟩,⟨Z3877,Z7442,Z3877,Z3877⟩⟩,⟨⟨Z1372,Z5424,Z1372,Z1372⟩,⟨Z2285,Z5811,Z2285,Z2285⟩,⟨Z3071,Z6859,Z3071,Z3071⟩,⟨(R u69 Z4400 69),(R Z7683 u85 85),(R u69 Z4400 69),(R u69 Z4400 69)⟩⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R u69 (R Z4728 u63 63) 69) u127 127),(R Z7838 u101 101),(R u7 Z339 7)⟩,⟨Z1735,(R (R Z5558 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u121 Z2544 121),Z6208,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3469,(R (R Z7027 u70 70) u104 104),Z3469,Z3469⟩⟩,⟨⟨Z663,Z5010,Z663,Z663⟩,⟨(R Z1894 u5 5),Z5656,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2703,(R (R Z6551 u28 28) u104 104),Z2703,Z2703⟩,⟨Z3712,(R (R Z7322 u28 28) u77 77),Z3712,Z3712⟩⟩,⟨⟨Z1100,Z5244,Z1100,Z1100⟩,⟨Z2189,Z5743,Z2189,Z2189⟩,⟨(R Z2900 u64 64),(R Z6770 u77 77),(R Z2900 u64 64),(R Z2900 u64 64)⟩,⟨(R u69 Z4100 69),(R Z7478 u101 101),(R u69 Z4100 69),(R u69 Z4100 69)⟩⟩,⟨⟨(R u76 Z1426 76),Z5447,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2346 u77 77) u101 101),Z5839,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6882,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R u69 Z4452 69),Z7728,(R u69 Z4452 69),(R u69 Z4452 69)⟩⟩⟩,⟨⟨⟨(R u76 Z479 76),(R (R Z4936 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1791,(R (R Z5586 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2619,(R Z6280 u77 77),Z2619,Z2619⟩,⟨Z3524,(R Z7077 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z714 7),Z5029,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1973 u70 70) u101 101) u104 104),(R (R Z5679 u63 63) u127 127),(R (R (R Z1973 u70 70) u101 101) u104 104),(R (R (R Z1973 u70 70) u101 101) u104 104)⟩,⟨Z2741,(R Z6636 u104 104),Z2741,Z2741⟩,⟨Z3778,(R Z7351 u77 77),Z3778,Z3778⟩⟩,⟨⟨(R u20 Z1187 20),Z5268,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2237,Z5762,Z2237,Z2237⟩,⟨(R u57 Z2942 57),Z6815,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R u69 Z4224 69),(R Z7595 u28 28),(R u69 Z4224 69),(R u69 Z4224 69)⟩⟩,⟨⟨(R u62 Z1509 62),Z5471,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2384 126),(R (R Z5861 u63 63) u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3302 126),(R Z6900 u70 70),(R u126 Z3302 126),(R u126 Z3302 126)⟩,⟨(R u69 Z4524 69),(R Z7750 u28 28),(R u69 Z4524 69),(R u69 Z4524 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u69 Z4608 69),(R Z7797 u101 101),(R u1 Z40 1)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5509,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z6008 u101 101),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3372,(R Z6945 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z583 76),Z4976,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1831,Z5612,Z1831,Z1831⟩,⟨Z2662,(R Z6428 u101 101),Z2662,Z2662⟩,⟨Z3616,Z7199,Z3616,Z3616⟩⟩,⟨⟨(R (R u82 (R (R Z913 u66 66) u81 81) 82) u84 84),Z5212,(R (R u82 (R (R Z913 u66 66) u81 81) 82) u84 84),(R (R u82 (R (R Z913 u66 66) u81 81) 82) u84 84)⟩,⟨Z2046,(R (R Z5707 u63 63) u127 127),Z2046,Z2046⟩,⟨(R u126 Z2809 126),(R Z6722 u70 70),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3859,(R (R Z7384 u77 77) u101 101),Z3859,Z3859⟩⟩,⟨⟨(R u90 (R u82 Z1322 82) 90),Z5300,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u76 Z2272 76),(R (R Z5788 u63 63) u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u57 Z3020 57),(R Z6844 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R u69 Z4360 69),(R (R Z7648 u28 28) u85 85),(R u69 Z4360 69),(R u69 Z4360 69)⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),(R u69 Z4680 69),(R Z7822 u101 101),(R Z270 u5 5)⟩,⟨(R Z1656 u94 94),Z5536,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2501 u104 104),(R Z6068 u70 70),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3424,(R (R Z6993 u28 28) u70 70),Z3424,Z3424⟩⟩,⟨⟨Z615,Z4994,Z615,Z615⟩,⟨Z1860,Z5636,Z1860,Z1860⟩,⟨(R u20 Z2681 20),(R Z6495 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3668,(R Z7279 u101 101),Z3668,Z3668⟩⟩,⟨⟨Z1038,Z5231,Z1038,Z1038⟩,⟨Z2151,(R (R Z5724 u63 63) u127 127),Z2151,Z2151⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z6752 u85 85),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,⟨(R u69 Z3918 69),(R Z7449 u28 28),(R u69 Z3918 69),(R u69 Z3918 69)⟩⟩,⟨⟨Z1379,(R (R Z5430 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2289,Z5817,Z2289,Z2289⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6864 u104 104),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,⟨(R u69 Z4416 69),(R Z7695 u28 28),(R u69 Z4416 69),(R u69 Z4416 69)⟩⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4924,Z7849,(R u7 Z343 7)⟩,⟨Z1752,Z5566,Z1752,Z1752⟩,⟨Z2566,Z6232,Z2566,Z2566⟩,⟨Z3475,(R Z7033 u70 70),Z3475,Z3475⟩⟩,⟨⟨Z675,Z5014,Z675,Z675⟩,⟨Z1925,Z5663,Z1925,Z1925⟩,⟨(R Z2714 u84 84),(R Z6564 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3725,(R (R Z7327 u77 77) u104 104),Z3725,Z3725⟩⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),Z5251,(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,⟨Z2207,(R (R Z5749 u63 63) u127 127),Z2207,Z2207⟩,⟨Z2911,(R (R Z6774 u77 77) u104 104),Z2911,Z2911⟩,⟨(R u69 Z4116 69),(R Z7569 u85 85),(R u69 Z4116 69),(R u69 Z4116 69)⟩⟩,⟨⟨(R u90 Z1433 90),Z5455,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2354 62),(R (R Z5846 u63 63) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 Z3191 62),(R Z6888 u70 70),(R u62 Z3191 62),(R u62 Z3191 62)⟩,⟨(R (R u69 (R Z4468 u63 63) 69) u127 127),(R (R Z7735 u28 28) u101 101),(R (R u69 (R Z4468 u63 63) 69) u127 127),(R (R u69 (R Z4468 u63 63) 69) u127 127)⟩⟩⟩,⟨⟨⟨(R Z514 u12 12),Z4955,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5591,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2635,Z6300,Z2635,Z2635⟩,⟨Z3530,(R Z7101 u101 101),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z722 7),Z5036,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1981 7),Z5689,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2771 u85 85) u101 101),(R (R Z6656 u101 101) u104 104),(R (R Z2771 u85 85) u101 101),(R (R Z2771 u85 85) u101 101)⟩,⟨Z3792,(R (R Z7358 u28 28) u77 77),Z3792,Z3792⟩⟩,⟨⟨Z1197,Z5274,Z1197,Z1197⟩,⟨Z2241,(R (R Z5767 u63 63) u127 127),Z2241,Z2241⟩,⟨(R u57 Z2947 57),(R Z6821 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R u69 Z4240 69),Z7601,(R u69 Z4240 69),(R u69 Z4240 69)⟩⟩,⟨⟨(R u62 Z1520 62),Z5475,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2391 126),(R (R Z5868 u63 63) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 Z3306 126),(R Z6915 u70 70),(R u126 Z3306 126),(R u126 Z3306 126)⟩,⟨(R u69 Z4540 69),(R (R Z7755 u28 28) u101 101),(R u69 Z4540 69),(R u69 Z4540 69)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u69 Z4556 69),(R (R Z7762 u28 28) u104 104),(R u1 Z5 1)⟩,⟨Z1559,Z5488,Z1559,Z1559⟩,⟨Z2402,(R Z5930 u101 101),Z2402,Z2402⟩,⟨Z3326,(R (R Z6925 u70 70) u77 77),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),Z4960,(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨Z1820,Z5599,Z1820,Z1820⟩,⟨Z2648,(R Z6328 u101 101),Z2648,Z2648⟩,⟨Z3574,(R Z7133 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z778,Z5043,Z778,Z778⟩,⟨(R u7 Z1992 7),Z5694,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2781 62),(R Z6684 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3824,(R Z7366 u77 77),Z3824,Z3824⟩⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z5282,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2247,Z5772,Z2247,Z2247⟩,⟨(R u121 Z2957 121),(R Z6827 u85 85),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R u69 Z4316 69),(R Z7612 u101 101),(R u69 Z4316 69),(R u69 Z4316 69)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u69 Z4632 69),Z7802,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5514,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2461,(R Z6032 u70 70),Z2461,Z2461⟩,⟨Z3380,(R Z6964 u70 70),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z589 76),Z4982,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1836,Z5618,Z1836,Z1836⟩,⟨Z2668,(R (R Z6453 u28 28) u85 85),Z2668,Z2668⟩,⟨Z3635,(R Z7227 u85 85),Z3635,Z3635⟩⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),Z5218,(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,⟨Z2055,Z5712,Z2055,Z2055⟩,⟨(R u126 Z2818 126),(R Z6728 u70 70),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3864,(R Z7394 u77 77),Z3864,Z3864⟩⟩,⟨⟨Z1355,(R (R Z5309 u63 63) u127 127),Z1355,Z1355⟩,⟨(R u76 Z2277 76),Z5796,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u57 Z3034 57),(R Z6850 u101 101),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R u69 Z4376 69),(R (R Z7668 u85 85) u104 104),(R u69 Z4376 69),(R u69 Z4376 69)⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R u69 Z4700 69),Z7827,(R u7 Z315 7)⟩,⟨(R u1 Z1674 1),Z5544,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2506 u104 104),(R Z6108 u77 77),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3443,(R (R Z6999 u28 28) u70 70),Z3443,Z3443⟩⟩,⟨⟨Z652,Z5002,Z652,Z652⟩,⟨(R Z1869 u104 104),(R (R Z5646 u63 63) u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u20 Z2686 20),(R Z6516 u104 104),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3690,(R Z7298 u77 77),Z3690,Z3690⟩⟩,⟨⟨(R Z1049 u5 5),Z5237,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2169,Z5734,Z2169,Z2169⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),(R Z6759 u104 104),(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,⟨(R u69 Z4076 69),(R Z7462 u101 101),(R u69 Z4076 69),(R u69 Z4076 69)⟩⟩,⟨⟨Z1390,Z5436,Z1390,Z1390⟩,⟨Z2316,Z5828,Z2316,Z2316⟩,⟨(R Z3121 u122 122),(R (R Z6869 u101 101) u104 104),(R Z3121 u122 122),(R Z3121 u122 122)⟩,⟨Z4425,(R Z7713 u104 104),Z4425,Z4425⟩⟩⟩,⟨⟨⟨(R u1 Z402 1),Z4929,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5574,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R Z2585 u18 18),(R Z6252 u77 77),(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3509,(R (R Z7062 u77 77) u101 101),Z3509,Z3509⟩⟩,⟨⟨(R (R Z701 u77 77) u94 94),Z5019,(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨Z1937,Z5670,Z1937,Z1937⟩,⟨Z2722,(R Z6584 u104 104),Z2722,Z2722⟩,⟨Z3754,(R (R Z7336 u77 77) u85 85),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z1141 7),Z5260,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2220,Z5754,Z2220,Z2220⟩,⟨(R Z2928 u104 104),(R Z6808 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩,⟨(R u69 Z4200 69),Z7581,(R u69 Z4200 69),(R u69 Z4200 69)⟩⟩,⟨⟨Z1469,Z5461,Z1469,Z1469⟩,⟨(R u62 Z2364 62),(R (R Z5852 u63 63) u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3197 126),(R Z6893 u70 70),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R u69 Z4492 69),(R Z7740 u28 28),(R u69 Z4492 69),(R u69 Z4492 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u69 Z4572 69),(R Z7767 u28 28),(R u1 Z15 1)⟩,⟨(R Z1577 u63 63),(R (R Z5493 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2408,Z5980,Z2408,Z2408⟩,⟨Z3337,(R (R Z6931 u70 70) u77 77),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z576 76),Z4968,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1824,Z5604,Z1824,Z1824⟩,⟨Z2655,Z6348,Z2655,Z2655⟩,⟨Z3591,(R (R Z7178 u28 28) u77 77),Z3591,Z3591⟩⟩,⟨⟨(R u76 Z796 76),Z5051,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u7 Z1997 7),Z5700,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2789 62),Z6708,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3829,(R (R Z7372 u77 77) u104 104),Z3829,Z3829⟩⟩,⟨⟨(R (R Z1234 u72 72) u84 84),(R (R Z5291 u63 63) u127 127),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2254,(R (R Z5778 u63 63) u127 127),Z2254,Z2254⟩,⟨(R u121 Z2961 121),(R Z6834 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R u69 Z4332 69),Z7628,(R u69 Z4332 69),(R u69 Z4332 69)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R u69 (R Z4648 u63 63) 69) u127 127),(R Z7810 u104 104),(R Z163 u12 12)⟩,⟨Z1638,Z5518,Z1638,Z1638⟩,⟨(R Z2475 u64 64),(R Z6049 u70 70),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3386,(R (R Z6974 u70 70) u85 85),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z595 76),Z4986,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1847,(R (R Z5624 u63 63) u127 127),Z1847,Z1847⟩,⟨Z2674,(R Z6468 u85 85),Z2674,Z2674⟩,⟨Z3647,(R Z7255 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u20 Z976 20),Z5223,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u57 Z2095 57),(R (R Z5716 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2829,Z6733,Z2829,Z2829⟩,⟨Z3874,(R Z7427 u85 85),Z3874,Z3874⟩⟩,⟨⟨(R Z1364 u28 28),Z5420,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2281 76),Z5803,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u121 Z3058 121),Z6856,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R u69 Z4392 69),(R (R Z7674 u85 85) u101 101),(R u69 Z4392 69),(R u69 Z4392 69)⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),(R u69 Z4716 69),(R (R Z7834 u101 101) u104 104),(R u7 Z336 7)⟩,⟨Z1726,(R (R Z5550 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u57 Z2518 57),(R Z6188 u85 85),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3452,(R Z7020 u70 70),Z3452,Z3452⟩⟩,⟨⟨Z657,Z5006,Z657,Z657⟩,⟨Z1885,Z5653,Z1885,Z1885⟩,⟨Z2697,(R Z6544 u28 28),Z2697,Z2697⟩,⟨Z3707,(R Z7303 u77 77),Z3707,Z3707⟩⟩,⟨⟨Z1086,Z5241,Z1086,Z1086⟩,⟨(R Z2186 u122 122),Z5739,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2888,(R Z6766 u77 77),Z2888,Z2888⟩,⟨(R u69 Z4092 69),(R Z7469 u104 104),(R u69 Z4092 69),(R u69 Z4092 69)⟩⟩,⟨⟨(R u90 Z1421 90),Z5444,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2322,(R (R Z5836 u63 63) u127 127),Z2322,Z2322⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6876 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨(R u69 Z4440 69),(R Z7723 u104 104),(R u69 Z4440 69),(R u69 Z4440 69)⟩⟩⟩,⟨⟨⟨Z458,Z4933,Z458,Z458⟩,⟨Z1787,Z5581,Z1787,Z1787⟩,⟨(R u82 Z2602 82),(R Z6268 u77 77),(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3519,(R Z7072 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),Z5025,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1950,Z5676,Z1950,Z1950⟩,⟨Z2732,Z6600,Z2732,Z2732⟩,⟨Z3762,(R (R Z7343 u28 28) u77 77),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z1148 7),Z5264,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2228,Z5759,Z2228,Z2228⟩,⟨(R u57 Z2938 57),(R Z6812 u101 101),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R u69 Z4212 69),(R (R Z7592 u28 28) u104 104),(R u69 Z4212 69),(R u69 Z4212 69)⟩⟩,⟨⟨(R (R (R Z1497 u77 77) u85 85) u94 94),Z5467,(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,⟨(R u126 Z2377 126),Z5858,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3207 126),(R Z6897 u70 70),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨(R u69 Z4508 69),(R Z7744 u28 28),(R u69 Z4508 69),(R u69 Z4508 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R u69 (R Z4588 u63 63) 69) u127 127),Z7780,(R u1 Z36 1)⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5505 u63 63) u127 127),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2428,Z5996,Z2428,Z2428⟩,⟨Z3353,(R Z6939 u70 70),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z580 76),Z4972,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1828,Z5609,Z1828,Z1828⟩,⟨Z2659,(R Z6412 u28 28),Z2659,Z2659⟩,⟨Z3613,(R Z7187 u77 77),Z3613,Z3613⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5208,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z2041,(R (R Z5704 u63 63) u127 127),Z2041,Z2041⟩,⟨(R u126 Z2803 126),(R Z6716 u70 70),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3840,(R Z7381 u77 77),Z3840,Z3840⟩⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),Z5296,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2269,Z5783,Z2269,Z2269⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6841 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R u69 Z4348 69),(R (R Z7638 u85 85) u104 104),(R u69 Z4348 69),(R u69 Z4348 69)⟩⟩⟩,⟨⟨⟨Z267,(R u69 Z4668 69),(R (R Z7818 u101 101) u104 104),Z267⟩,⟨Z1652,Z5532,Z1652,Z1652⟩,⟨Z2484,(R Z6059 u70 70),Z2484,Z2484⟩,⟨Z3413,(R (R Z6978 u70 70) u85 85),Z3413,Z3413⟩⟩,⟨⟨Z602,Z4991,Z602,Z602⟩,⟨Z1854,Z5632,Z1854,Z1854⟩,⟨Z2678,(R Z6484 u85 85),Z2678,Z2678⟩,⟨Z3663,Z7268,Z3663,Z3663⟩⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u28 28),Z5228,(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨(R u121 Z2121 121),Z5721,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2850 u63 63),Z6745,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z3878,Z7443,Z3878,Z3878⟩⟩,⟨⟨Z1373,Z5425,Z1373,Z1373⟩,⟨(R u76 Z2286 76),(R (R Z5813 u63 63) u127 127),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3092 u64 64),Z6860,(R Z3092 u64 64),(R Z3092 u64 64)⟩,⟨(R u69 Z4404 69),(R Z7688 u28 28),(R u69 Z4404 69),(R u69 Z4404 69)⟩⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R u69 (R Z4732 u63 63) 69) u127 127),(R Z7839 u101 101),(R u7 Z340 7)⟩,⟨Z1736,Z5559,Z1736,Z1736⟩,⟨Z2560,(R Z6212 u101 101),Z2560,Z2560⟩,⟨Z3470,(R (R Z7029 u70 70) u104 104),Z3470,Z3470⟩⟩,⟨⟨Z666,(R (R Z5011 u63 63) u127 127),Z666,Z666⟩,⟨(R Z1895 u5 5),Z5659,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2704,(R (R Z6552 u28 28) u104 104),Z2704,Z2704⟩,⟨Z3713,(R Z7323 u77 77),Z3713,Z3713⟩⟩,⟨⟨(R Z1101 u18 18),(R (R Z5246 u63 63) u127 127),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2194,(R (R Z5746 u63 63) u127 127),Z2194,Z2194⟩,⟨(R Z2902 u64 64),(R Z6771 u77 77),(R Z2902 u64 64),(R Z2902 u64 64)⟩,⟨(R u69 Z4104 69),(R Z7481 u104 104),(R u69 Z4104 69),(R u69 Z4104 69)⟩⟩,⟨⟨Z1427,Z5452,Z1427,Z1427⟩,⟨(R (R Z2347 u77 77) u101 101),Z5840,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6884 u70 70),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R u69 Z4456 69),Z7729,(R u69 Z4456 69),(R u69 Z4456 69)⟩⟩⟩,⟨⟨⟨(R u90 (R u76 Z482 76) 90),Z4952,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1799,Z5587,Z1799,Z1799⟩,⟨Z2620,(R Z6284 u77 77),Z2620,Z2620⟩,⟨Z3525,(R Z7095 u85 85),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z716 7),Z5030,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1974 u70 70) u101 101) u104 104),Z5683,(R (R (R Z1974 u70 70) u101 101) u104 104),(R (R (R Z1974 u70 70) u101 101) u104 104)⟩,⟨(R Z2766 u101 101),Z6644,(R Z2766 u101 101),(R Z2766 u101 101)⟩,⟨Z3780,(R (R Z7353 u28 28) u77 77),Z3780,Z3780⟩⟩,⟨⟨Z1191,Z5270,Z1191,Z1191⟩,⟨Z2238,Z5763,Z2238,Z2238⟩,⟨(R u57 Z2943 57),Z6817,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R u69 Z4228 69),(R Z7596 u28 28),(R u69 Z4228 69),(R u69 Z4228 69)⟩⟩,⟨⟨(R u62 Z1510 62),(R (R Z5472 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2386 126),(R (R Z5862 u63 63) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3303 126),(R Z6909 u70 70),(R u126 Z3303 126),(R u126 Z3303 126)⟩,⟨(R u69 Z4528 69),(R Z7752 u28 28),(R u69 Z4528 69),(R u69 Z4528 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u69 Z4612 69),(R Z7798 u104 104),(R u1 Z42 1)⟩,⟨Z1606,Z5510,Z1606,Z1606⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z6012 u104 104),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3373,(R (R Z6959 u70 70) u85 85),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4978 u63 63) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1832,Z5614,Z1832,Z1832⟩,⟨Z2663,(R Z6432 u104 104),Z2663,Z2663⟩,⟨Z3619,Z7200,Z3619,Z3619⟩⟩,⟨⟨Z917,Z5213,Z917,Z917⟩,⟨Z2047,Z5708,Z2047,Z2047⟩,⟨(R u126 Z2812 126),(R Z6723 u70 70),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3860,(R (R Z7388 u77 77) u104 104),Z3860,Z3860⟩⟩,⟨⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5302 u63 63) u127 127),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2273,Z5789,Z2273,Z2273⟩,⟨(R u57 Z3021 57),(R Z6845 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R u69 Z4364 69),(R (R Z7649 u28 28) u85 85),(R u69 Z4364 69),(R u69 Z4364 69)⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),(R u69 Z4684 69),(R Z7823 u104 104),(R Z271 u5 5)⟩,⟨(R Z1658 u94 94),Z5537,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2502 u104 104),(R Z6076 u70 70),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3425,(R (R (R Z6995 u28 28) u70 70) u101 101),Z3425,Z3425⟩⟩,⟨⟨Z618,Z4995,Z618,Z618⟩,⟨Z1864,(R (R Z5637 u63 63) u127 127),Z1864,Z1864⟩,⟨(R u20 Z2682 20),(R Z6496 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3672,(R Z7283 u104 104),Z3672,Z3672⟩⟩,⟨⟨Z1041,Z5232,Z1041,Z1041⟩,⟨Z2157,Z5726,Z2157,Z2157⟩,⟨(R (R Z2873 u87 87) u127 127),Z6755,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,⟨(R u69 Z4056 69),(R Z7450 u28 28),(R u69 Z4056 69),(R u69 Z4056 69)⟩⟩,⟨⟨Z1384,Z5431,Z1384,Z1384⟩,⟨Z2295,Z5819,Z2295,Z2295⟩,⟨Z3105,Z6865,Z3105,Z3105⟩,⟨(R (R Z4417 u63 63) u127 127),(R Z7696 u28 28),(R (R Z4417 u63 63) u127 127),(R (R Z4417 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4925,Z7851,(R u7 Z344 7)⟩,⟨Z1755,Z5568,Z1755,Z1755⟩,⟨Z2572,(R Z6236 u77 77),Z2572,Z2572⟩,⟨Z3498,(R (R Z7056 u77 77) u85 85),Z3498,Z3498⟩⟩,⟨⟨Z676,Z5015,Z676,Z676⟩,⟨Z1928,Z5664,Z1928,Z1928⟩,⟨(R Z2715 u84 84),(R Z6568 u28 28),(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3732,(R Z7330 u77 77),Z3732,Z3732⟩⟩,⟨⟨(R u7 Z1132 7),Z5254,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,Z5750,Z2210,Z2210⟩,⟨Z2913,(R Z6776 u77 77),Z2913,Z2913⟩,⟨(R (R Z4117 u63 63) u127 127),(R Z7571 u85 85),(R (R Z4117 u63 63) u127 127),(R (R Z4117 u63 63) u127 127)⟩⟩,⟨⟨(R u90 (R u76 Z1436 76) 90),Z5456,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u62 Z2356 62),Z5847,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u62 Z3192 62),(R (R Z6889 u70 70) u85 85),(R u62 Z3192 62),(R u62 Z3192 62)⟩,⟨(R u69 Z4472 69),(R (R Z7736 u28 28) u104 104),(R u69 Z4472 69),(R u69 Z4472 69)⟩⟩⟩,⟨⟨⟨(R Z515 u12 12),Z4956,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5595,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2637,(R Z6304 u85 85),Z2637,Z2637⟩,⟨Z3531,(R Z7107 u85 85),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z723 7),Z5037,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1984 7),Z5690,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2772,(R Z6664 u101 101),Z2772,Z2772⟩,⟨Z3801,(R (R Z7359 u28 28) u77 77),Z3801,Z3801⟩⟩,⟨⟨(R u20 Z1199 20),Z5275,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2242,Z5768,Z2242,Z2242⟩,⟨(R u57 Z2948 57),(R Z6822 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R u69 Z4244 69),Z7603,(R u69 Z4244 69),(R u69 Z4244 69)⟩⟩,⟨⟨Z1553,(R (R Z5480 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u126 Z2393 126),Z5869,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R Z3315 u127 127),(R (R Z6919 u70 70) u77 77),(R Z3315 u127 127),(R Z3315 u127 127)⟩,⟨(R u69 Z4544 69),(R (R Z7756 u28 28) u101 101),(R u69 Z4544 69),(R u69 Z4544 69)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u69 Z4560 69),(R Z7764 u28 28),(R u1 Z6 1)⟩,⟨Z1564,Z5489,Z1564,Z1564⟩,⟨Z2403,(R Z5956 u70 70),Z2403,Z2403⟩,⟨Z3328,(R (R (R Z6926 u70 70) u77 77) u101 101),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z573 76),Z4963,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1821,Z5601,Z1821,Z1821⟩,⟨Z2649,(R Z6332 u104 104),Z2649,Z2649⟩,⟨Z3575,(R Z7147 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5046 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u7 Z1993 7),Z5695,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2783 62),(R Z6688 u104 104),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3825,(R Z7367 u77 77),Z3825,Z3825⟩⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z5283,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2248,(R (R Z5773 u63 63) u127 127),Z2248,Z2248⟩,⟨(R u121 Z2958 121),(R Z6829 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R u69 Z4320 69),(R Z7613 u104 104),(R u69 Z4320 69),(R u69 Z4320 69)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u69 Z4636 69),(R Z7804 u101 101),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5515,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2463,(R Z6036 u70 70),Z2463,Z2463⟩,⟨Z3382,(R (R Z6965 u70 70) u101 101),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z590 76),Z4983,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1837,Z5619,Z1837,Z1837⟩,⟨(R u20 Z2670 20),(R (R Z6456 u28 28) u85 85),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3642,(R (R Z7228 u28 28) u85 85),Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),Z5219,(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨Z2083,Z5713,Z2083,Z2083⟩,⟨Z2825,(R Z6729 u70 70),Z2825,Z2825⟩,⟨Z3866,(R Z7413 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z1358,(R (R Z5311 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u76 Z2278 76),Z5798,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u121 Z3046 121),(R Z6851 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R u69 Z4380 69),(R Z7669 u85 85),(R u69 Z4380 69),(R u69 Z4380 69)⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),(R u69 Z4704 69),Z7828,(R u7 Z316 7)⟩,⟨Z1712,Z5545,Z1712,Z1712⟩,⟨Z2507,(R Z6172 u77 77),Z2507,Z2507⟩,⟨Z3445,(R (R Z7011 u70 70) u104 104),Z3445,Z3445⟩⟩,⟨⟨Z653,Z5003,Z653,Z653⟩,⟨(R Z1870 u104 104),(R (R Z5649 u63 63) u127 127),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2693,Z6524,Z2693,Z2693⟩,⟨Z3691,(R Z7300 u77 77),Z3691,Z3691⟩⟩,⟨⟨Z1076,Z5238,Z1076,Z1076⟩,⟨Z2177,Z5736,Z2177,Z2177⟩,⟨Z2878,Z6760,Z2878,Z2878⟩,⟨(R u69 Z4080 69),(R Z7463 u104 104),(R u69 Z4080 69),(R u69 Z4080 69)⟩⟩,⟨⟨Z1391,Z5437,Z1391,Z1391⟩,⟨Z2318,(R (R Z5831 u63 63) u127 127),Z2318,Z2318⟩,⟨(R Z3123 u122 122),(R Z6871 u101 101),(R Z3123 u122 122),(R Z3123 u122 122)⟩,⟨(R u69 Z4428 69),Z7716,(R u69 Z4428 69),(R u69 Z4428 69)⟩⟩⟩,⟨⟨⟨(R u1 Z405 1),Z4930,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z5576 u63 63) u127 127),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R Z2586 u18 18),(R (R Z6253 u28 28) u77 77),(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3512,(R (R Z7063 u77 77) u104 104),Z3512,Z3512⟩⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u94 94),(R (R Z5020 u63 63) u127 127),(R (R (R Z702 u70 70) u77 77) u94 94),(R (R (R Z702 u70 70) u77 77) u94 94)⟩,⟨Z1939,(R (R Z5671 u63 63) u127 127),Z1939,Z1939⟩,⟨Z2723,Z6588,Z2723,Z2723⟩,⟨Z3756,(R (R (R Z7337 u77 77) u85 85) u101 101),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z1143 7),Z5261,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2222,Z5755,Z2222,Z2222⟩,⟨(R Z2929 u104 104),Z6809,(R Z2929 u104 104),(R Z2929 u104 104)⟩,⟨Z4201,(R Z7589 u28 28),Z4201,Z4201⟩⟩,⟨⟨Z1470,(R (R Z5463 u63 63) u127 127),Z1470,Z1470⟩,⟨(R u62 Z2365 62),Z5855,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z3198 126),(R Z6894 u70 70),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R u69 Z4496 69),(R Z7741 u28 28),(R u69 Z4496 69),(R u69 Z4496 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u69 Z4576 69),(R Z7768 u28 28),(R u1 Z16 1)⟩,⟨(R Z1579 u63 63),Z5495,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2425 u63 63),(R Z5984 u85 85),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3339,(R (R Z6936 u28 28) u70 70),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z577 76),Z4969,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1825,Z5605,Z1825,Z1825⟩,⟨Z2656,(R Z6404 u85 85),Z2656,Z2656⟩,⟨Z3593,(R Z7179 u77 77),Z3593,Z3593⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5053 u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z2032,(R (R Z5701 u63 63) u127 127),Z2032,Z2032⟩,⟨(R u62 Z2790 62),(R Z6713 u70 70),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3830,(R Z7376 u77 77),Z3830,Z3830⟩⟩,⟨⟨Z1235,Z5292,Z1235,Z1235⟩,⟨Z2256,Z5779,Z2256,Z2256⟩,⟨(R u121 Z2962 121),Z6837,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R u69 Z4336 69),(R (R Z7633 u28 28) u85 85),(R u69 Z4336 69),(R u69 Z4336 69)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R u69 Z4652 69),(R Z7811 u104 104),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,⟨Z1640,(R (R Z5520 u63 63) u127 127),Z1640,Z1640⟩,⟨(R Z2477 u64 64),(R Z6052 u70 70),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3388,(R (R Z6975 u70 70) u85 85),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z596 76),Z4987,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1848,Z5625,Z1848,Z1848⟩,⟨(R u20 Z2675 20),(R (R Z6472 u85 85) u101 101),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3649,Z7262,Z3649,Z3649⟩⟩,⟨⟨(R u20 Z977 20),Z5224,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u57 Z2099 57),Z5717,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2838,Z6735,Z2838,Z2838⟩,⟨Z3875,Z7437,Z3875,Z3875⟩⟩,⟨⟨(R Z1365 u28 28),Z5421,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2283 76),(R (R Z5806 u63 63) u127 127),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u121 Z3059 121),(R Z6857 u101 101),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4393,(R (R Z7678 u85 85) u104 104),Z4393,Z4393⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R u69 (R Z4720 u63 63) 69) u127 127),(R (R Z7835 u101 101) u104 104),(R u7 Z337 7)⟩,⟨Z1729,Z5552,Z1729,Z1729⟩,⟨(R u121 Z2535 121),Z6192,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3456,(R Z7021 u70 70),Z3456,Z3456⟩⟩,⟨⟨Z658,Z5007,Z658,Z658⟩,⟨Z1888,Z5654,Z1888,Z1888⟩,⟨Z2698,(R (R Z6548 u28 28) u101 101),Z2698,Z2698⟩,⟨Z3708,(R Z7306 u77 77),Z3708,Z3708⟩⟩,⟨⟨Z1090,Z5242,Z1090,Z1090⟩,⟨(R Z2187 u122 122),Z5740,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2897,(R (R Z6767 u77 77) u85 85),Z2897,Z2897⟩,⟨Z4093,Z7473,Z4093,Z4093⟩⟩,⟨⟨(R u90 (R u76 Z1423 76) 90),Z5445,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2342 u101 101),(R (R Z5837 u63 63) u127 127),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6878,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R u69 Z4444 69),(R Z7725 u104 104),(R u69 Z4444 69),(R u69 Z4444 69)⟩⟩⟩,⟨⟨⟨(R (R Z461 u12 12) u26 26),Z4934,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1788,(R (R Z5583 u63 63) u127 127),Z1788,Z1788⟩,⟨(R Z2607 u122 122),(R (R Z6272 u77 77) u101 101),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3521,Z7073,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z710 7),Z5026,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1971 u101 101) u104 104),Z5677,(R (R Z1971 u101 101) u104 104),(R (R Z1971 u101 101) u104 104)⟩,⟨Z2735,(R Z6611 u104 104),Z2735,Z2735⟩,⟨Z3763,(R Z7346 u77 77),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z1149 7),Z5265,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2233,(R (R Z5760 u63 63) u127 127),Z2233,Z2233⟩,⟨(R u57 Z2939 57),(R Z6813 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R u69 Z4216 69),(R Z7593 u28 28),(R u69 Z4216 69),(R u69 Z4216 69)⟩⟩,⟨⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z5468,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨(R u126 Z2380 126),(R (R Z5859 u63 63) u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6898 u70 70),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨(R (R u69 (R Z4512 u63 63) 69) u127 127),(R Z7746 u28 28),(R (R u69 (R Z4512 u63 63) 69) u127 127),(R (R u69 (R Z4512 u63 63) 69) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u69 Z4596 69),(R Z7783 u101 101),(R u1 Z37 1)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R Z5507 u63 63) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6000,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3355,(R (R Z6940 u70 70) u101 101),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z581 76),Z4973,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1829,Z5610,Z1829,Z1829⟩,⟨Z2660,Z6416,Z2660,Z2660⟩,⟨Z3614,(R Z7197 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z823 1),Z5209,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2042,Z5705,Z2042,Z2042⟩,⟨(R u126 Z2806 126),(R Z6718 u70 70),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3854,(R Z7382 u77 77),Z3854,Z3854⟩⟩,⟨⟨(R u121 Z1274 121),(R (R Z5297 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2270,(R (R Z5785 u63 63) u127 127),Z2270,Z2270⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6842 u28 28) u101 101),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R u69 Z4352 69),(R (R (R Z7646 u28 28) u85 85) u101 101),(R u69 Z4352 69),(R u69 Z4352 69)⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R u69 (R Z4672 u63 63) 69) u127 127),(R Z7820 u101 101),(R Z268 u5 5)⟩,⟨(R Z1654 u94 94),Z5534,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2487,(R Z6060 u70 70),Z2487,Z2487⟩,⟨Z3415,(R Z6990 u70 70),Z3415,Z3415⟩⟩,⟨⟨Z605,Z4992,Z605,Z605⟩,⟨Z1858,Z5633,Z1858,Z1858⟩,⟨(R u20 Z2679 20),(R Z6488 u85 85),(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3665,Z7274,Z3665,Z3665⟩⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u28 28),Z5229,(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5722,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z2851 u63 63),(R Z6748 u77 77),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3879,(R Z7444 u28 28),Z3879,Z3879⟩⟩,⟨⟨Z1375,Z5426,Z1375,Z1375⟩,⟨(R u76 Z2287 76),(R (R Z5815 u63 63) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6861,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨(R u69 Z4408 69),(R (R Z7692 u28 28) u104 104),(R u69 Z4408 69),(R u69 Z4408 69)⟩⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4922,(R Z7844 u104 104),(R u7 Z341 7)⟩,⟨Z1749,Z5562,Z1749,Z1749⟩,⟨Z2561,(R Z6216 u104 104),Z2561,Z2561⟩,⟨Z3471,(R (R Z7030 u70 70) u104 104),Z3471,Z3471⟩⟩,⟨⟨Z667,Z5012,Z667,Z667⟩,⟨(R Z1897 u5 5),Z5661,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2706,(R Z6556 u28 28),Z2706,Z2706⟩,⟨Z3716,(R Z7325 u77 77),Z3716,Z3716⟩⟩,⟨⟨(R Z1102 u18 18),Z5247,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2196,Z5747,Z2196,Z2196⟩,⟨(R Z2904 u64 64),(R Z6772 u77 77),(R Z2904 u64 64),(R Z2904 u64 64)⟩,⟨(R u69 Z4108 69),(R Z7482 u104 104),(R u69 Z4108 69),(R u69 Z4108 69)⟩⟩,⟨⟨(R u76 Z1430 76),(R (R Z5453 u63 63) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2348,(R (R Z5842 u63 63) u127 127),Z2348,Z2348⟩,⟨(R u62 Z3181 62),(R (R Z6885 u70 70) u77 77),(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨(R u69 Z4460 69),(R Z7733 u28 28),(R u69 Z4460 69),(R u69 Z4460 69)⟩⟩⟩,⟨⟨⟨(R u90 Z485 90),Z4953,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z5588,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨Z2623,(R Z6288 u77 77),Z2623,Z2623⟩,⟨Z3527,(R Z7097 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z719 7),Z5032,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1975 u70 70) u101 101),Z5685,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R (R Z2769 u85 85) u101 101),Z6648,(R (R Z2769 u85 85) u101 101),(R (R Z2769 u85 85) u101 101)⟩,⟨Z3782,(R (R (R Z7356 u28 28) u77 77) u101 101),Z3782,Z3782⟩⟩,⟨⟨(R u20 Z1193 20),Z5271,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2239,Z5764,Z2239,Z2239⟩,⟨(R u57 Z2945 57),(R Z6818 u85 85),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R u69 Z4232 69),Z7598,(R u69 Z4232 69),(R u69 Z4232 69)⟩⟩,⟨⟨(R u62 Z1515 62),Z5473,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2388 126),(R (R Z5865 u63 63) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3304 126),(R (R Z6911 u70 70) u101 101),(R u126 Z3304 126),(R u126 Z3304 126)⟩,⟨(R u69 Z4532 69),(R Z7753 u28 28),(R u69 Z4532 69),(R u69 Z4532 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R u69 (R Z4620 u63 63) 69) u127 127),Z7799,(R u1 Z44 1)⟩,⟨Z1614,Z5511,Z1614,Z1614⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6020,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3375,(R Z6960 u70 70),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z586 76),Z4979,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1833,Z5615,Z1833,Z1833⟩,⟨Z2664,Z6440,Z2664,Z2664⟩,⟨Z3620,Z7201,Z3620,Z3620⟩⟩,⟨⟨(R u20 Z926 20),Z5214,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2052,Z5709,Z2052,Z2052⟩,⟨(R u126 Z2813 126),(R Z6724 u70 70),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3861,(R (R Z7390 u77 77) u104 104),Z3861,Z3861⟩⟩,⟨⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5303,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2274,Z5790,Z2274,Z2274⟩,⟨(R u57 Z3022 57),(R Z6846 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4365 u63 63) u127 127),(R (R Z7650 u28 28) u85 85),(R (R Z4365 u63 63) u127 127),(R (R Z4365 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),(R u69 Z4688 69),(R Z7824 u104 104),(R u7 Z304 7)⟩,⟨(R u1 Z1663 1),Z5538,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2503,(R (R Z6084 u70 70) u104 104),Z2503,Z2503⟩,⟨Z3427,(R (R (R Z6996 u28 28) u70 70) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R Z620 u5 5),Z4998,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R Z1865 u104 104),Z5640,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2683,Z6500,Z2683,Z2683⟩,⟨Z3675,(R (R Z7295 u77 77) u85 85),Z3675,Z3675⟩⟩,⟨⟨(R Z1044 u5 5),(R (R Z5234 u63 63) u127 127),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2159,Z5728,Z2159,Z2159⟩,⟨(R (R Z2874 u87 87) u103 103),Z6756,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,⟨(R u69 Z4064 69),(R Z7451 u28 28),(R u69 Z4064 69),(R u69 Z4064 69)⟩⟩,⟨⟨Z1385,Z5432,Z1385,Z1385⟩,⟨Z2299,(R (R Z5822 u63 63) u127 127),Z2299,Z2299⟩,⟨(R Z3118 u122 122),Z6866,(R Z3118 u122 122),(R Z3118 u122 122)⟩,⟨(R (R u69 (R Z4420 u63 63) 69) u127 127),Z7701,(R (R u69 (R Z4420 u63 63) 69) u127 127),(R (R u69 (R Z4420 u63 63) 69) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4926,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1759 u97 97),Z5569,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2581,(R Z6244 u77 77),Z2581,Z2581⟩,⟨Z3501,(R (R Z7058 u28 28) u77 77),Z3501,Z3501⟩⟩,⟨⟨Z677,Z5016,Z677,Z677⟩,⟨Z1931,Z5665,Z1931,Z1931⟩,⟨(R Z2716 u84 84),Z6572,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3733,(R (R Z7332 u77 77) u85 85),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z1135 7),Z5256,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2212,(R (R Z5751 u63 63) u127 127),Z2212,Z2212⟩,⟨(R Z2925 u104 104),(R Z6778 u77 77),(R Z2925 u104 104),(R Z2925 u104 104)⟩,⟨(R (R u69 (R Z4120 u63 63) 69) u127 127),(R Z7576 u85 85),(R (R u69 (R Z4120 u63 63) 69) u127 127),(R (R u69 (R Z4120 u63 63) 69) u127 127)⟩⟩,⟨⟨(R u76 Z1439 76),Z5457,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2358 62),(R (R Z5849 u63 63) u127 127),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u62 Z3193 62),(R Z6890 u70 70),(R u62 Z3193 62),(R u62 Z3193 62)⟩,⟨(R u69 Z4476 69),(R Z7737 u28 28),(R u69 Z4476 69),(R u69 Z4476 69)⟩⟩⟩,⟨⟨⟨(R Z518 u12 12),Z4957,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z5596,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨Z2643,(R Z6312 u28 28),Z2643,Z2643⟩,⟨Z3534,(R Z7114 u85 85),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z725 7),Z5038,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1986 7),Z5691,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2774 62),(R Z6668 u101 101),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3803,(R (R Z7360 u28 28) u77 77),Z3803,Z3803⟩⟩,⟨⟨(R u20 Z1200 20),(R (R Z5276 u63 63) u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2243,Z5769,Z2243,Z2243⟩,⟨(R u121 Z2954 121),(R (R Z6823 u85 85) u101 101),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R u69 Z4248 69),Z7604,(R u69 Z4248 69),(R u69 Z4248 69)⟩⟩,⟨⟨Z1554,Z5481,Z1554,Z1554⟩,⟨(R u126 Z2394 126),(R (R Z5870 u63 63) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3319,(R (R (R Z6920 u70 70) u77 77) u85 85),Z3319,Z3319⟩,⟨(R u69 Z4548 69),(R (R Z7757 u28 28) u101 101),(R u69 Z4548 69),(R u69 Z4548 69)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u69 Z4564 69),(R Z7765 u28 28),(R u1 Z7 1)⟩,⟨Z1565,Z5491,Z1565,Z1565⟩,⟨Z2405,(R Z5968 u77 77),Z2405,Z2405⟩,⟨Z3333,(R (R (R Z6927 u70 70) u77 77) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4965 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1822,Z5602,Z1822,Z1822⟩,⟨Z2651,Z6340,Z2651,Z2651⟩,⟨Z3579,(R (R Z7158 u101 101) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R Z780 u12 12),Z5047,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u7 Z1995 7),Z5696,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2786 62),Z6700,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3827,(R Z7369 u77 77),Z3827,Z3827⟩⟩,⟨⟨(R (R Z1232 u72 72) u87 87),(R (R Z5284 u63 63) u127 127),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2250,Z5775,Z2250,Z2250⟩,⟨(R u121 Z2959 121),Z6831,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R u69 Z4324 69),Z7617,(R u69 Z4324 69),(R u69 Z4324 69)⟩⟩⟩,⟨⟨⟨Z141,(R u69 Z4640 69),(R Z7808 u104 104),Z141⟩,⟨(R (R Z1632 u28 28) u64 64),Z5516,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2467,(R (R Z6040 u70 70) u77 77),Z2467,Z2467⟩,⟨Z3384,(R (R Z6971 u70 70) u85 85),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z592 76),Z4984,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1838,Z5620,Z1838,Z1838⟩,⟨Z2671,(R Z6460 u85 85),Z2671,Z2671⟩,⟨Z3644,(R (R Z7252 u28 28) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5221 u63 63) u127 127),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u57 Z2086 57),Z5714,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2826,Z6731,Z2826,Z2826⟩,⟨Z3868,(R Z7423 u85 85),Z3868,Z3868⟩⟩,⟨⟨Z1359,(R (R Z5312 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2279,Z5800,Z2279,Z2279⟩,⟨(R u121 Z3047 121),Z6852,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R u69 Z4384 69),(R Z7671 u85 85),(R u69 Z4384 69),(R u69 Z4384 69)⟩⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R (R u69 (R Z4708 u63 63) 69) u127 127),Z7829,(R u7 (R Z317 u5 5) 7)⟩,⟨Z1723,Z5547,Z1723,Z1723⟩,⟨(R u57 Z2509 57),Z6176,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3446,(R Z7012 u70 70),Z3446,Z3446⟩⟩,⟨⟨Z654,Z5004,Z654,Z654⟩,⟨Z1874,(R (R Z5651 u63 63) u127 127),Z1874,Z1874⟩,⟨Z2694,Z6528,Z2694,Z2694⟩,⟨Z3692,(R (R Z7301 u77 77) u101 101),Z3692,Z3692⟩⟩,⟨⟨Z1079,Z5239,Z1079,Z1079⟩,⟨(R Z2183 u122 122),(R (R Z5737 u63 63) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2884,Z6761,Z2884,Z2884⟩,⟨(R u69 Z4084 69),Z7467,(R u69 Z4084 69),(R u69 Z4084 69)⟩⟩,⟨⟨Z1392,(R (R Z5442 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2319,Z5832,Z2319,Z2319⟩,⟨Z3124,(R Z6874 u104 104),Z3124,Z3124⟩,⟨Z4429,Z7717,Z4429,Z4429⟩⟩⟩,⟨⟨⟨Z440,Z4931,Z440,Z440⟩,⟨Z1765,Z5577,Z1765,Z1765⟩,⟨(R u82 Z2590 82),(R (R Z6256 u28 28) u77 77),(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3515,(R Z7064 u77 77),Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),Z5021,(R (R (R Z703 u70 70) u77 77) u94 94),(R (R (R Z703 u70 70) u77 77) u94 94)⟩,⟨Z1945,Z5673,Z1945,Z1945⟩,⟨Z2726,Z6592,Z2726,Z2726⟩,⟨Z3759,(R (R (R Z7338 u77 77) u85 85) u104 104),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z1145 7),Z5262,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2223,Z5757,Z2223,Z2223⟩,⟨(R Z2930 u104 104),Z6810,(R Z2930 u104 104),(R Z2930 u104 104)⟩,⟨(R u69 Z4204 69),(R Z7590 u28 28),(R u69 Z4204 69),(R u69 Z4204 69)⟩⟩,⟨⟨Z1472,Z5464,Z1472,Z1472⟩,⟨(R u62 Z2367 62),(R (R Z5856 u63 63) u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3201 126),(R (R Z6895 u70 70) u101 101),(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨(R u69 Z4500 69),(R (R Z7742 u28 28) u101 101),(R u69 Z4500 69),(R u69 Z4500 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u69 Z4580 69),(R Z7771 u104 104),(R u1 Z17 1)⟩,⟨Z1580,(R (R Z5498 u63 63) u127 127),Z1580,Z1580⟩,⟨(R Z2426 u63 63),Z5988,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3351,(R Z6937 u70 70),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z578 76),Z4970,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1826,(R (R Z5607 u63 63) u127 127),Z1826,Z1826⟩,⟨Z2657,Z6408,Z2657,Z2657⟩,⟨Z3596,(R Z7185 u77 77),Z3596,Z3596⟩⟩,⟨⟨Z800,(R (R Z5055 u63 63) u127 127),Z800,Z800⟩,⟨Z2033,Z5702,Z2033,Z2033⟩,⟨(R u62 Z2792 62),(R Z6714 u70 70),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3833,(R (R Z7377 u77 77) u101 101),Z3833,Z3833⟩⟩,⟨⟨(R u57 Z1248 57),Z5294,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,Z5780,Z2259,Z2259⟩,⟨(R u121 Z2963 121),(R Z6839 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R u69 Z4340 69),(R Z7634 u85 85),(R u69 Z4340 69),(R u69 Z4340 69)⟩⟩⟩,⟨⟨⟨Z261,(R u69 Z4656 69),Z7813,Z261⟩,⟨Z1641,Z5525,Z1641,Z1641⟩,⟨(R Z2478 u64 64),(R (R Z6053 u70 70) u85 85),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3390,(R (R (R Z6976 u70 70) u85 85) u101 101),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z597 76),Z4988,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1852,Z5626,Z1852,Z1852⟩,⟨(R u20 Z2676 20),(R (R Z6476 u85 85) u104 104),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3651,(R Z7266 u101 101),Z3651,Z3651⟩⟩,⟨⟨(R u20 Z980 20),Z5225,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u121 Z2112 121),Z5718,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2848,Z6741,Z2848,Z2848⟩,⟨Z3876,(R Z7439 u104 104),Z3876,Z3876⟩⟩,⟨⟨Z1369,Z5423,Z1369,Z1369⟩,⟨(R u76 Z2284 76),(R (R Z5810 u63 63) u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u121 Z3060 121),(R Z6858 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R u69 Z4396 69),(R (R Z7680 u85 85) u104 104),(R u69 Z4396 69),(R u69 Z4396 69)⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),(R u69 Z4724 69),(R (R Z7836 u101 101) u104 104),(R u7 Z338 7)⟩,⟨Z1734,Z5553,Z1734,Z1734⟩,⟨(R u121 Z2538 121),Z6200,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3458,(R (R Z7025 u70 70) u101 101),Z3458,Z3458⟩⟩,⟨⟨Z660,Z5008,Z660,Z660⟩,⟨(R Z1893 u5 5),Z5655,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2700,(R (R Z6549 u28 28) u104 104),Z2700,Z2700⟩,⟨Z3710,(R (R Z7320 u77 77) u85 85),Z3710,Z3710⟩⟩,⟨⟨(R Z1098 u18 18),Z5243,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R Z2188 u122 122),(R (R Z5742 u63 63) u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2899 u64 64),(R (R Z6769 u28 28) u77 77),(R Z2899 u64 64),(R Z2899 u64 64)⟩,⟨(R u69 Z4096 69),(R (R Z7474 u101 101) u104 104),(R u69 Z4096 69),(R u69 Z4096 69)⟩⟩,⟨⟨(R u90 Z1424 90),Z5446,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2345 u77 77) u101 101),Z5838,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6879,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,⟨(R u69 Z4448 69),(R Z7726 u104 104),(R u69 Z4448 69),(R u69 Z4448 69)⟩⟩⟩,⟨⟨⟨(R u90 (R u76 Z478 76) 90),Z4935,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1790,(R (R Z5585 u63 63) u127 127),Z1790,Z1790⟩,⟨Z2613,(R (R Z6276 u77 77) u104 104),Z2613,Z2613⟩,⟨Z3522,Z7075,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5028 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1972 u70 70) u101 101) u104 104),Z5678,(R (R (R Z1972 u70 70) u101 101) u104 104),(R (R (R Z1972 u70 70) u101 101) u104 104)⟩,⟨Z2740,(R Z6632 u101 101),Z2740,Z2740⟩,⟨Z3776,(R Z7349 u77 77),Z3776,Z3776⟩⟩,⟨⟨Z1182,(R (R Z5267 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2236,Z5761,Z2236,Z2236⟩,⟨(R u57 Z2940 57),Z6814,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R u69 Z4220 69),(R Z7594 u28 28),(R u69 Z4220 69),(R u69 Z4220 69)⟩⟩,⟨⟨(R u62 Z1504 62),Z5469,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2382 126),Z5860,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3301 126),(R Z6899 u70 70),(R u126 Z3301 126),(R u126 Z3301 126)⟩,⟨(R u69 Z4516 69),(R (R Z7749 u28 28) u104 104),(R u69 Z4516 69),(R u69 Z4516 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u69 Z4600 69),Z7792,(R u1 Z39 1)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R Z5508 u63 63) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6004,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3359,(R (R Z6941 u70 70) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z582 76),Z4975,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1830,Z5611,Z1830,Z1830⟩,⟨Z2661,Z6424,Z2661,Z2661⟩,⟨Z3615,Z7198,Z3615,Z3615⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z5211,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z2044,(R (R Z5706 u63 63) u127 127),Z2044,Z2044⟩,⟨(R u126 Z2807 126),(R (R Z6719 u70 70) u85 85),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3858,(R (R (R Z7383 u77 77) u101 101) u104 104),Z3858,Z3858⟩⟩,⟨⟨(R u90 (R u82 Z1316 82) 90),Z5299,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2271,(R (R Z5787 u63 63) u127 127),Z2271,Z2271⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6843 u28 28) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R u69 Z4356 69),(R (R (R Z7647 u28 28) u85 85) u104 104),(R u69 Z4356 69),(R u69 Z4356 69)⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),(R u69 Z4676 69),(R Z7821 u101 101),(R Z269 u5 5)⟩,⟨(R Z1655 u94 94),Z5535,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2493,(R (R Z6064 u28 28) u70 70),Z2493,Z2493⟩,⟨Z3422,(R (R Z6992 u28 28) u70 70),Z3422,Z3422⟩⟩,⟨⟨Z609,Z4993,Z609,Z609⟩,⟨Z1859,Z5635,Z1859,Z1859⟩,⟨Z2680,(R Z6492 u85 85),Z2680,Z2680⟩,⟨Z3666,(R (R Z7278 u101 101) u104 104),Z3666,Z3666⟩⟩,⟨⟨Z1032,Z5230,Z1032,Z1032⟩,⟨Z2147,Z5723,Z2147,Z2147⟩,⟨Z2852,Z6751,Z2852,Z2852⟩,⟨Z3881,(R (R Z7448 u28 28) u104 104),Z3881,Z3881⟩⟩,⟨⟨Z1378,Z5427,Z1378,Z1378⟩,⟨(R u76 Z2288 76),(R (R Z5816 u63 63) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6863 u101 101),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R u69 Z4412 69),(R Z7693 u28 28),(R u69 Z4412 69),(R u69 Z4412 69)⟩⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4923,(R Z7845 u104 104),(R u7 Z342 7)⟩,⟨Z1750,(R (R Z5565 u63 63) u127 127),Z1750,Z1750⟩,⟨Z2563,Z6224,Z2563,Z2563⟩,⟨Z3472,(R Z7032 u70 70),Z3472,Z3472⟩⟩,⟨⟨Z669,Z5013,Z669,Z669⟩,⟨Z1924,(R (R Z5662 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2709,(R Z6560 u28 28),Z2709,Z2709⟩,⟨Z3718,(R (R Z7326 u77 77) u101 101),Z3718,Z3718⟩⟩,⟨⟨(R u82 Z1115 82),Z5248,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2198,Z5748,Z2198,Z2198⟩,⟨Z2908,(R (R Z6773 u77 77) u101 101),Z2908,Z2908⟩,⟨(R u69 Z4112 69),(R (R Z7568 u28 28) u85 85),(R u69 Z4112 69),(R u69 Z4112 69)⟩⟩,⟨⟨(R u90 (R u76 Z1432 76) 90),Z5454,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u62 Z2351 62),Z5844,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 Z3182 62),(R Z6886 u70 70),(R u62 Z3182 62),(R u62 Z3182 62)⟩,⟨(R u69 Z4464 69),(R Z7734 u28 28),(R u69 Z4464 69),(R u69 Z4464 69)⟩⟩⟩,⟨⟨⟨Z493,Z4954,Z493,Z493⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z5589,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨Z2632,(R Z6292 u77 77),Z2632,Z2632⟩,⟨Z3528,Z7100,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5035 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1976 u70 70) u104 104),(R (R Z5686 u63 63) u127 127),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R (R Z2770 u85 85) u101 101),Z6652,(R (R Z2770 u85 85) u101 101),(R (R Z2770 u85 85) u101 101)⟩,⟨Z3789,(R (R (R Z7357 u28 28) u77 77) u104 104),Z3789,Z3789⟩⟩,⟨⟨(R u20 Z1195 20),Z5273,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2240,Z5765,Z2240,Z2240⟩,⟨(R u57 Z2946 57),(R (R Z6819 u28 28) u85 85),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R u69 Z4236 69),(R Z7599 u101 101),(R u69 Z4236 69),(R u69 Z4236 69)⟩⟩,⟨⟨(R u62 Z1516 62),Z5474,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2390 126),(R (R Z5867 u63 63) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3305 126),(R (R Z6912 u70 70) u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩,⟨(R u69 Z4536 69),(R (R (R Z7754 u28 28) u101 101) u104 104),(R u69 Z4536 69),(R u69 Z4536 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u69 Z4624 69),Z7800,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1620,Z5512,Z1620,Z1620⟩,⟨Z2454,Z6024,Z2454,Z2454⟩,⟨Z3376,(R (R Z6961 u28 28) u70 70),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z587 76),Z4980,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1834,(R (R Z5616 u63 63) u127 127),Z1834,Z1834⟩,⟨Z2665,Z6448,Z2665,Z2665⟩,⟨Z3632,(R Z7217 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z943,Z5215,Z943,Z943⟩,⟨Z2053,Z5710,Z2053,Z2053⟩,⟨(R u126 Z2815 126),(R (R Z6725 u70 70) u101 101),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3862,(R (R Z7391 u77 77) u104 104),Z3862,Z3862⟩⟩,⟨⟨Z1341,(R (R Z5306 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u76 Z2275 76),Z5792,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u57 Z3032 57),(R Z6847 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R u69 (R Z4368 u63 63) 69) u127 127),(R (R Z7654 u85 85) u101 101),(R (R u69 (R Z4368 u63 63) 69) u127 127),(R (R u69 (R Z4368 u63 63) 69) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R u69 (R Z4692 u63 63) 69) u127 127),(R Z7825 u104 104),(R u7 Z305 7)⟩,⟨(R u1 Z1666 1),(R (R Z5541 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2504 u104 104),(R Z6088 u70 70),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3430,(R (R Z6997 u28 28) u70 70),Z3430,Z3430⟩⟩,⟨⟨(R Z621 u5 5),Z5000,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1867 u104 104),(R (R Z5642 u63 63) u127 127),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u20 Z2684 20),Z6508,(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3677,(R Z7296 u77 77),Z3677,Z3677⟩⟩,⟨⟨(R Z1046 u5 5),Z5235,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2161,(R (R Z5731 u63 63) u127 127),Z2161,Z2161⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z6757,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,⟨(R u69 Z4068 69),(R Z7452 u28 28),(R u69 Z4068 69),(R u69 Z4068 69)⟩⟩,⟨⟨Z1388,Z5433,Z1388,Z1388⟩,⟨Z2308,Z5824,Z2308,Z2308⟩,⟨(R Z3119 u122 122),Z6867,(R Z3119 u122 122),(R Z3119 u122 122)⟩,⟨Z4421,Z7705,Z4421,Z4421⟩⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4927,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z5571 u63 63) u127 127),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R Z2582 u18 18),(R (R Z6245 u77 77) u85 85),(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3505,(R Z7059 u77 77),Z3505,Z3505⟩⟩,⟨⟨Z678,Z5017,Z678,Z678⟩,⟨Z1934,Z5668,Z1934,Z1934⟩,⟨(R Z2718 u84 84),Z6576,(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3735,(R (R (R Z7333 u28 28) u77 77) u85 85),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z1137 7),Z5258,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2213,(R (R Z5752 u63 63) u127 127),Z2213,Z2213⟩,⟨Z2926,Z6786,Z2926,Z2926⟩,⟨Z4193,(R Z7577 u85 85),Z4193,Z4193⟩⟩,⟨⟨Z1447,Z5458,Z1447,Z1447⟩,⟨(R u62 Z2360 62),Z5850,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R u62 Z3194 62) u64 64),(R (R Z6891 u28 28) u70 70),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩,⟨(R u69 Z4484 69),(R Z7738 u28 28),(R u69 Z4484 69),(R u69 Z4484 69)⟩⟩⟩,⟨⟨⟨Z519,Z4958,Z519,Z519⟩,⟨Z1818,(R (R Z5597 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2645,Z6316,Z2645,Z2645⟩,⟨Z3550,(R Z7128 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z758,Z5039,Z758,Z758⟩,⟨(R u7 Z1987 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2777 62),(R Z6672 u101 101),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3821,(R (R Z7361 u28 28) u77 77),Z3821,Z3821⟩⟩,⟨⟨Z1206,Z5278,Z1206,Z1206⟩,⟨Z2244,Z5770,Z2244,Z2244⟩,⟨(R u121 Z2955 121),(R (R Z6824 u85 85) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4249 u63 63) u127 127),Z7605,(R (R Z4249 u63 63) u127 127),(R (R Z4249 u63 63) u127 127)⟩⟩,⟨⟨Z1555,Z5482,Z1555,Z1555⟩,⟨Z2396,(R (R Z5871 u63 63) u127 127),Z2396,Z2396⟩,⟨Z3322,(R (R (R Z6922 u28 28) u70 70) u77 77),Z3322,Z3322⟩,⟨(R (R Z4549 u63 63) u127 127),(R (R Z7759 u28 28) u104 104),(R (R Z4549 u63 63) u127 127),(R (R Z4549 u63 63) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27894 ok27894)
