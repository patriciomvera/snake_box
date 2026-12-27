import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s37984 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140753462083774) (lf 936836688792567840) (lf 57349)) (node (lf 2214846491) (lf 117656804573248) (lf 2214846491) (lf 2214846491)) (node (lf 105015642742935) (lf 8043600170231632674868) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558295504352788506) (lf 6124985639985762959368) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 106507) (lf 3195173) (lf 1044939574134489150) (lf 106507)) (node (lf 12013854883) (lf 6715425574329711493144) (lf 12013854883) (lf 12013854883)) (node (lf 1017928978064244931) (lf 1026920777309962294) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 141302345375905) (lf 7674755336560062316552) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1543675923) (lf 3539285) (lf 1543675923) (lf 1543675923)) (node (lf 828759099600830600) (lf 774704902110019612) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1495239061920104460) (lf 117654858416186) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16712016103) (lf 7010483405318030360596) (lf 16712016103) (lf 16712016103))) (node (node (lf 7896026205551489900678) (lf 123154362793995) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1450033) (lf 8855401011470265925660) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 8412679180088710447180) (lf 6107603027) (lf 6107603027)) (node (lf 9445818464107210014896) (lf 101165136658454) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 1597573) (lf 3350935) (lf 101166210400294) (lf 1597573)) (node (lf 14966579355) (lf 136348502523968) (lf 14966579355) (lf 14966579355)) (node (lf 16711622809) (lf 1080962874132086836) (lf 16711622809) (lf 16711622809)) (node (lf 15101304989) (lf 7231799291609604079624) (lf 15101304989) (lf 15101304989))) (node (node (lf 112711552966797) (lf 3178801) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517413499043) (lf 981868287690752024) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182403) (lf 9150503894947532996662) (lf 125908377182403) (lf 125908377182403)) (node (lf 1035953273856082082) (lf 7453151215494289850380) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 15944596496403) (lf 3342687) (lf 15944596496403) (lf 15944596496403)) (node (lf 11678351531) (lf 8412526031313100505116) (lf 11678351531) (lf 11678351531)) (node (lf 8117504253868195217548) (lf 131948912394298) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1630361895557480490) (lf 7674728321559367811092) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 101715631349911) (lf 85770967138332) (lf 101715631349911) (lf 101715631349911)) (node (lf 16174686353) (lf 6715425585324827770924) (lf 16174686353) (lf 16174686353)) (node (lf 8043744303020015894674) (lf 8855401042256591503444) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 8560226081394077073430) (lf 2023635) (lf 2023635)))) (node (node (node (lf 2483200005) (lf 3162383) (lf 8191147095726255112234) (lf 2483200005)) (node (lf 53330676293657) (lf 1080981567373705302) (lf 53330676293657) (lf 53330676293657)) (node (lf 434205) (lf 8412634130898297126964) (lf 434205) (lf 434205)) (node (lf 12913148743045081579550) (lf 7674566185375712411656) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1433745) (lf 3309887) (lf 1433745) (lf 1433745)) (node (lf 56628540137507) (lf 1116976278525181976) (lf 56628540137507) (lf 56628540137507)) (node (lf 12027736550504854511622) (lf 8855464076158700388406) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9003074085041038983332) (lf 7674566187574735667212) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117108525670547) (lf 3391851) (lf 117108525670547) (lf 117108525670547)) (node (lf 130303739125925) (lf 918820090991296540) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448523) (lf 116555346772032) (lf 14027448523) (lf 14027448523)) (node (lf 13503521126143666798638) (lf 7231844335302459260950) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 85232590957989897410068490) (lf 98965106720820) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 819754100241744018) (lf 1008900880973905964) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 65427317907527) (lf 9150611998930776129622) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986667575) (lf 6125057710773940551712) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 188423) (lf 3408153) (lf 104465953243198) (lf 188423)) (node (lf 1008894837687255184) (lf 6641530511643681980440) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 4362592305) (lf 8412697181293080428596) (lf 4362592305) (lf 4362592305)) (node (lf 193520556818464) (lf 765686708141637640) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 5435957257) (lf 3244363) (lf 5435957257) (lf 5435957257)) (node (lf 15637733541) (lf 8412724187497681911832) (lf 15637733541) (lf 15637733541)) (node (lf 99740291179273090748661770) (lf 954875276826345530) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108016365787996386) (lf 8191291194421656813580) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 30238650343447) (lf 3375481) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243499) (lf 85769021030428) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 123152416636992) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657386792661942320) (lf 747680006213517334) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 2214830093) (lf 1035927978913873974) (lf 2214830093) (lf 2214830093)) (node (lf 34638307581975) (lf 7896161321232462676012) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950551) (lf 1117024657037197418) (lf 16711950551) (lf 16711950551)) (node (lf 16712016057) (lf 828755800662294560) (lf 16712016057) (lf 16712016057))))) (node (node (node (node (lf 548869) (lf 2105569) (lf 6494019617145101828134) (lf 548869)) (node (lf 2080595991) (lf 123154362794048) (lf 2080595991) (lf 2080595991)) (node (lf 9076653869361651925158) (lf 819754095341912116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 7231790284410349322248) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1155085) (lf 3162407) (lf 1044946171204288582) (lf 1155085)) (node (lf 8338730055520019054755) (lf 7822230218754297856024) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 1116992771199549494) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 8560289124092278980616) (lf 7181475939) (lf 7181475939))) (node (node (lf 5570224147) (lf 3490135) (lf 5570224147) (lf 5570224147)) (node (lf 1044936280432230536) (lf 8412490002516081475612) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 130306155323595) (lf 1117012562409111610) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145189) (lf 8191075026037589147668) (lf 16175145189) (lf 16175145189))) (node (node (lf 13745439023113) (lf 83571943882776) (lf 13745439023113) (lf 13745439023113)) (node (lf 62126769446929) (lf 8412724189696705167388) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839151171) (lf 8412724216084984234060) (lf 5839151171) (lf 5839151171)) (node (lf 9445818463007429755056) (lf 1071957876451164182) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1335443) (lf 3178761) (lf 1044936279760633894) (lf 1335443)) (node (lf 8191210140627843104918) (lf 1117004866834595916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 3959775259) (lf 963869282075672628) (lf 3959775259) (lf 3959775259)) (node (lf 8265136760400524181660) (lf 8559964864919107715080) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 918828892453732493) (lf 3309873) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11611185285) (lf 83569997725720) (lf 11611185285) (lf 11611185285)) (node (lf 14295801989) (lf 8855392018564662329398) (lf 14295801989) (lf 14295801989)) (node (lf 1603338648727339076) (lf 8781316788803793485836) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 29139004497941) (lf 3490145) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941055131685) (lf 9150395794262824747036) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898083468) (lf 963882476215304256) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 8560226080294565445652) (lf 15906676941) (lf 15906676941))) (node (node (lf 12416393367) (lf 963856091224653852) (lf 12416393367) (lf 12416393367)) (node (lf 3959857203) (lf 7896017206044386557996) (lf 3959857203) (lf 3959857203)) (node (lf 186922681647124) (lf 8486529211176512684116) (lf 186922681647124) (lf 186922681647124)) (node (lf 1728691) (lf 6125039693076896153626) (lf 1728691) (lf 1728691)))) (node (node (node (lf 10000343173) (lf 3293455) (lf 882798990151155754) (lf 10000343173)) (node (lf 87046201075363972919787536) (lf 1035947770123173978) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 35738356244535) (lf 7896161325630509187124) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321375) (lf 738665110377365512) (lf 15101321375) (lf 15101321375))) (node (node (lf 1695879) (lf 3178821) (lf 1695879) (lf 1695879)) (node (lf 10847144912192639614982) (lf 8486421091800106762264) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1908933) (lf 1116992771199942710) (lf 1908933) (lf 1908933)) (node (lf 61029942616103) (lf 765688907164893196) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 117110136316053) (lf 3285391) (lf 117110136316053) (lf 117110136316053)) (node (lf 130303739076749) (lf 1008892084880883740) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 1008923970718318656) (lf 16040714443) (lf 16040714443)) (node (lf 16175194319) (lf 8191075027137100775446) (lf 16175194319) (lf 16175194319))) (node (node (lf 86871888846994) (lf 963869285364187188) (lf 86871888846994) (lf 86871888846994)) (node (lf 1387137825643986964) (lf 1080958476085575724) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12618104422856248672278) (lf 8486511200076538052698) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023655) (lf 8191093047033168429088) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1237127) (lf 3195163) (lf 1044942878038360132) (lf 1237127)) (node (lf 3422855203) (lf 7526974227183351070744) (lf 3422855203) (lf 3422855203)) (node (lf 1441187619047604256) (lf 9150593965840568942644) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025212113) (lf 855785093397463048) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 9731940489) (lf 3457357) (lf 9731940489) (lf 9731940489)) (node (lf 12416508041) (lf 8486529178191163850776) (lf 12416508041) (lf 12416508041)) (node (lf 120410416439491) (lf 112157300195386) (lf 120410416439491) (lf 120410416439491)) (node (lf 1108016365787996326) (lf 6124994653782087483412) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 84022336846697872777953286) (lf 3473785) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449600047) (lf 8412634117704157593628) (lf 7449600047) (lf 7449600047)) (node (lf 16174948557) (lf 125351439925312) (lf 16174948557) (lf 16174948557)) (node (lf 132507192107185) (lf 6494019608349008805910) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86322065875085) (lf 4295442443) (lf 86322065875085) (lf 86322065875085)) (node (lf 11437512784544503578662) (lf 8412679162496524402732) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2040021) (lf 1103473178908606496) (lf 2040021) (lf 2040021)) (node (lf 1941725) (lf 7674638256163890004000) (lf 1941725) (lf 1941725))))) (node (node (node (node (lf 548875) (lf 3187075) (lf 8191120071929467584550) (lf 548875)) (node (lf 6375596055) (lf 125351036977163) (lf 6375596055) (lf 6375596055)) (node (lf 9076653868811560468630) (lf 918833285130829876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990912328639266970) (lf 8559955857719852957704) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 81000834017446539126980612) (lf 3309863) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 55528894275589) (lf 8486313005409049673752) (lf 55528894275589) (lf 55528894275589)) (node (lf 11953940561512599404548) (lf 1008906378532094006) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6913024035) (lf 6051198665889813790732) (lf 6913024035) (lf 6913024035))) (node (node (lf 14161191059) (lf 3440987) (lf 14161191059) (lf 14161191059)) (node (lf 58827831894059) (lf 9150359765465805717532) (lf 58827831894059) (lf 58827831894059)) (node (lf 121509793849485) (lf 1117015860944044090) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712081641) (lf 8191102047635353419796) (lf 16712081641) (lf 16712081641))) (node (node (lf 1261021641035644936) (lf 963853892201398296) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11216124835161333678096) (lf 8486529180390187106332) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698586323) (lf 9150611993433217990732) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 936831191234428950) (lf 811091) (lf 811091)))) (node (node (node (lf 1089541) (lf 3293449) (lf 936839987327451174) (lf 1089541)) (node (lf 53328528793625) (lf 1026937272333533268) (lf 53328528793625) (lf 53328528793625)) (node (lf 532539) (lf 1035926877187342388) (lf 532539) (lf 532539)) (node (lf 53332690001999) (lf 6051252706886319079432) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 647185) (lf 3359031) (lf 647185) (lf 647185)) (node (lf 15369281669) (lf 954846689523925016) (lf 15369281669) (lf 15369281669)) (node (lf 125907840311429) (lf 963870382929657910) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603338648727093284) (lf 7231799293808627335180) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 46731190509573) (lf 3424613) (lf 46731190509573) (lf 46731190509573)) (node (lf 24741897609229) (lf 7822239228152575868956) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 112157300195392) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 693636810684973078) (lf 1957999) (lf 1957999))) (node (node (lf 10805780617) (lf 954857688062918700) (lf 10805780617) (lf 10805780617)) (node (lf 3691405331) (lf 819749694074175532) (lf 3691405331) (lf 3691405331)) (node (lf 14295916693) (lf 9150621005030519259220) (lf 14295916693) (lf 14295916693)) (node (lf 2007253) (lf 6494001596149522546714) (lf 2007253) (lf 2007253)))) (node (node (node (lf 11074117765) (lf 3227925) (lf 1044936280431722544) (lf 11074117765)) (node (lf 123705863938201) (lf 123154362876000) (lf 123705863938201) (lf 123705863938201)) (node (lf 34638576148511) (lf 954862084163272756) (lf 34638576148511) (lf 34638576148511)) (node (lf 14967070927) (lf 7231871349203642138632) (lf 14967070927) (lf 14967070927))) (node (node (lf 927837191354318982) (lf 3162439) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15503515811) (lf 8486457120597125791768) (lf 15503515811) (lf 15503515811)) (node (lf 1712265) (lf 117653516058682) (lf 1712265) (lf 1712265)) (node (lf 61029808136231) (lf 999900281742016524) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 117110136283269) (lf 3482023) (lf 117110136283269) (lf 117110136283269)) (node (lf 1062944631225090188) (lf 1116978477548388380) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192781) (lf 1080981565829988416) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317645164718) (lf 738672806958759958) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 119857371898002) (lf 100059853537287) (lf 119857371898002) (lf 119857371898002)) (node (lf 1098979476296319140) (lf 963864884029161516) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967038103) (lf 8486529217773582450784) (lf 14967038103) (lf 14967038103)) (node (lf 16577781943) (lf 7010510433512864399392) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9739988966106397196292) (lf 3326235) (lf 127555697705030) (lf 9739988966106397196292)) (node (lf 6644097059) (lf 702645111867277336) (lf 6644097059) (lf 6644097059)) (node (lf 5570601027) (lf 8855473082258443518004) (lf 5570601027) (lf 5570601027)) (node (lf 141302345490641) (lf 1044936277747367944) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 10805715081) (lf 3260753) (lf 10805715081) (lf 10805715081)) (node (lf 11879620745) (lf 1035911484293300248) (lf 11879620745) (lf 11879620745)) (node (lf 119860459299010) (lf 981901273039798330) (lf 119860459299010) (lf 119860459299010)) (node (lf 66528037642343) (lf 675621312663830548) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 100615582834835) (lf 3219847) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819243183) (lf 8412670146501176623132) (lf 12819243183) (lf 12819243183)) (node (lf 132505178579089) (lf 1080990361923141696) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363505) (lf 7231916392896497319958) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 121506840682637) (lf 126452897726522) (lf 121506840682637) (lf 121506840682637)) (node (lf 101717107957927) (lf 8486529189186280128556) (lf 101717107957927) (lf 101717107957927)) (node (lf 2039961) (lf 5534653800828964536328) (lf 2039961) (lf 2039961)) (node (lf 17248805055) (lf 101165807747104) (lf 17248805055) (lf 17248805055))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260675) (lf 7453277330577507614758) (lf 77978150488493595035746308)) (node (lf 12819112095) (lf 7114063879) (lf 12819112095) (lf 12819112095)) (node (lf 12416639129) (lf 1008905279020417076) (lf 12416639129) (lf 12416639129)) (node (lf 14832853197) (lf 6124994647185017716744) (lf 14832853197) (lf 14832853197))) (node (node (lf 112710479126669) (lf 3244331) (lf 112710479126669) (lf 112710479126669)) (node (lf 10773348927598900822020) (lf 819738699360550936) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14295802051) (lf 1080963973643763766) (lf 14295802051) (lf 14295802051)) (node (lf 15369789635) (lf 828743704692031500) (lf 15369789635) (lf 15369789635))) (node (node (lf 12013756563) (lf 3211615) (lf 12013756563) (lf 12013756563)) (node (lf 90068884532267569981440010) (lf 7527082315773431414812) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323533) (lf 1117018059967332410) (lf 130306155323533) (lf 130306155323533)) (node (lf 61030076604459) (lf 936849887495585812) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 84122774184073) (lf 1080947482513244184) (lf 84122774184073) (lf 84122774184073)) (node (lf 16174686383) (lf 1035913683316555804) (lf 16174686383) (lf 16174686383)) (node (lf 14430134467) (lf 9150666036628746534988) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 7674755344256643710998) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 8191291208715307974694) (lf 4630585349)) (node (lf 53328528777233) (lf 981902375571374166) (lf 53328528777233) (lf 53328528777233)) (node (lf 532533) (lf 7822338320538517733428) (lf 532533) (lf 532533)) (node (lf 12913153249393756520526) (lf 7010483398720960593928) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 647215) (lf 3162431) (lf 647215) (lf 647215)) (node (lf 125906229436549) (lf 1026904284635594776) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687948871) (lf 1008906379203444790) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229124) (lf 8559964867118130970636) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 83418980840616371454885892) (lf 3408231) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97318390292645) (lf 8486322014807327686684) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 981901273039798336) (lf 7449731147) (lf 7449731147)) (node (lf 62129856897103) (lf 6125039690877872898070) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 50031738724379) (lf 819754097288069172) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170915) (lf 94562295431212) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 9150566962934502342742) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 8191147086930162090010) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 13221798021) (lf 3227927) (lf 8191237171017337569328) (lf 13221798021)) (node (lf 8264866511433774596240) (lf 1117019160485757030) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 11732412989545260630046) (lf 8412679166894570913844) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8265145767599913156766) (lf 8191102041038283653128) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 3288473613) (lf 3293511) (lf 3288473613) (lf 3288473613)) (node (lf 8486322024707295297670) (lf 8412679151501408124952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 126450682822714) (lf 1663051) (lf 1663051)) (node (lf 135805726957799) (lf 999876089399001100) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7822230218758660702340) (lf 3473779) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288719399) (lf 981870486714056732) (lf 3288719399) (lf 3288719399)) (node (lf 12396716465226540220432) (lf 119853881704512) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129856716849) (lf 6272640665065582018582) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 15944730714125) (lf 963870384875814966) (lf 15944730714125) (lf 15944730714125)) (node (lf 1098979476296204436) (lf 94565114052652) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1761493) (lf 9150621013826612281444) (lf 1761493) (lf 1761493)) (node (lf 206716307161192) (lf 7674593220167616217120) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1122437) (lf 3277089) (lf 1044949475108126800) (lf 1122437)) (node (lf 11476967587) (lf 774702702684110872) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 918834384642457654) (lf 14161584323) (lf 14161584323)) (node (lf 123709890896033) (lf 909801896486158344) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 14027071633) (lf 3391829) (lf 14027071633) (lf 14027071633)) (node (lf 12416589961) (lf 9150666008041444212760) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921869) (lf 1080980466318344250) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257893) (lf 8559964871516177481748) (lf 15638257893) (lf 15638257893))) (node (node (lf 118209782210711) (lf 100064618266635) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452267) (lf 9150539909450900865052) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353681) (lf 1117024657037197376) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419314385) (lf 8191147084731138834454) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 990879889489084556) (lf 112159246352448) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 101717107859607) (lf 819754092523339828) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 7453115184498247565320) (lf 52232909840411) (lf 52232909840411)) (node (lf 16040845503) (lf 1044936279357980704) (lf 16040845503) (lf 16040845503)))))) (node (node (node (node (node (lf 90117) (lf 135255903944894) (lf 7674755349754201849888) (lf 90117)) (node (lf 2214846487) (lf 117653516058635) (lf 2214846487) (lf 2214846487)) (node (lf 135802505322647) (lf 8264961099116549947444) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610379350219) (lf 6493920521460625080328) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 221195) (lf 3227941) (lf 1044942872669372484) (lf 221195)) (node (lf 15235080355) (lf 810731499703140376) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 1035927976698921014) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005126304) (lf 8191264170624869285896) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1812111379) (lf 3359063) (lf 1812111379) (lf 1812111379)) (node (lf 1044936280432230564) (lf 7527046286976412385308) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1495237412451287052) (lf 1080981565829988410) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712016103) (lf 7231844334202947633172) (lf 16712016103) (lf 16712016103))) (node (node (lf 7896026205551422750854) (lf 136348502523915) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737416622125) (lf 9150548916650155622428) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933443) (lf 8486466156383682871372) (lf 5704933443) (lf 5704933443)) (node (lf 8892402629997261095088) (lf 936849887629803542) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1204359) (lf 3482023) (lf 909828290939273254) (lf 1204359)) (node (lf 12819095703) (lf 1008918475777507404) (lf 12819095703) (lf 12819095703)) (node (lf 1116994424628740248) (lf 1116991671687921716) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 14832804045) (lf 675614715594063880) (lf 14832804045) (lf 14832804045))) (node (node (lf 774704907479523460) (lf 3211569) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 125905692565667) (lf 1008889885857628184) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295867589) (lf 8412670160794827784246) (lf 14295867589) (lf 14295867589)) (node (lf 1876069) (lf 7674512144379207122956) (lf 1876069) (lf 1876069))) (node (node (lf 46730922074131) (lf 3375457) (lf 46730922074131) (lf 46730922074131)) (node (lf 11544125602) (lf 8486313007608072929308) (lf 11544125602) (lf 11544125602)) (node (lf 8707800064226900869260) (lf 136347495776314) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177957) (lf 8560172037099036901396) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805780631) (lf 85766202163207) (lf 10805780631) (lf 10805780631)) (node (lf 1080961229026328720) (lf 810742494819418156) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1744981) (lf 9150548947436481200212) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 8781587010278994346006) (lf 2023603) (lf 2023603)))) (node (node (node (lf 4630683653) (lf 3211535) (lf 936849888971980842) (lf 4630683653)) (node (lf 87045020344130017658339344) (lf 1117010364392734806) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 368669) (lf 8486421107193269551156) (lf 368669) (lf 368669)) (node (lf 15101321435) (lf 8191075019440519381000) (lf 15101321435) (lf 15101321435))) (node (node (lf 1695889) (lf 3350935) (lf 1695889) (lf 1695889)) (node (lf 56628540203047) (lf 7822338305145354944536) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768159698950) (lf 9150611981338590085174) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 828753600296828940) (lf 1892455) (lf 1892455))) (node (node (lf 117110136283283) (lf 3441003) (lf 117110136283283) (lf 117110136283283)) (node (lf 130303739125901) (lf 954848888547131420) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 1080980466318344256) (lf 14966989007) (lf 14966989007)) (node (lf 13503521126143398363182) (lf 720658408449245206) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 120407194837147) (lf 98960341893131) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 1026915279751823404) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 8855473100950141190230) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040055) (lf 7231862355198526914592) (lf 2040055) (lf 2040055)))) (node (node (node (lf 319495) (lf 3490073) (lf 999903583229689918) (lf 319495)) (node (lf 1335331) (lf 6715317487938654404632) (lf 1335331) (lf 1335331)) (node (lf 4362592289) (lf 8486484157588052852788) (lf 4362592289) (lf 4362592289)) (node (lf 1585320401457250336) (lf 7453250292487068925960) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 3288604689) (lf 3260747) (lf 3288604689) (lf 3288604689)) (node (lf 12416589991) (lf 8486511163792654336024) (lf 12416589991) (lf 12416589991)) (node (lf 99740291233317385788735498) (lf 963882476215304250) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870068535266394278) (lf 8560289126291302236172) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 47830836387863) (lf 3408249) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449468971) (lf 1080949679992602652) (lf 7449468971) (lf 7449468971)) (node (lf 15101206735) (lf 1080987063388209216) (lf 15101206735) (lf 15101206735)) (node (lf 13577312605488242360368) (lf 7674593214670058078230) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 88521223397525) (lf 1080963975187660854) (lf 88521223397525) (lf 88521223397525)) (node (lf 65425170161687) (lf 8412670155297269645356) (lf 65425170161687) (lf 65425170161687)) (node (lf 2040023) (lf 1103463281693196296) (lf 2040023) (lf 2040023)) (node (lf 9445854497302812360888) (lf 7231889376796291186720) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 155655) (lf 17249018097) (lf 828755801064947750) (lf 155655)) (node (lf 4228112411) (lf 123151745286155) (lf 4228112411) (lf 4228112411)) (node (lf 9076653869361651925142) (lf 8855256909476329340980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253867210) (lf 666607516339306504) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 42334217805837) (lf 3211559) (lf 1044949469739221062) (lf 42334217805837)) (node (lf 1351717) (lf 7896017195049270280216) (lf 1351717) (lf 1351717)) (node (lf 46734412128261) (lf 918834384642506806) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778806307) (lf 5534689831825006821388) (lf 6778806307) (lf 6778806307))) (node (node (lf 10134659219) (lf 3539287) (lf 10134659219) (lf 10134659219)) (node (lf 1044936280432214152) (lf 8486276978811053899804) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 114912724082829) (lf 1026943867054456890) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145189) (lf 8560009907512451268628) (lf 16175145189) (lf 16175145189))) (node (node (lf 18143619768329) (lf 83571943931928) (lf 18143619768329) (lf 18143619768329)) (node (lf 11215908654132681342992) (lf 8486511165991677591580) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839151123) (lf 9150593979034708475980) (lf 5839151123) (lf 5839151123)) (node (lf 974947) (lf 7453367393773962166294) (lf 974947) (lf 974947)))) (node (node (node (lf 1597587) (lf 3211529) (lf 1071957877524906022) (lf 1597587)) (node (lf 1318945) (lf 963886877550231636) (lf 1318945) (lf 1318945)) (node (lf 34638576115755) (lf 981883680853590068) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826911) (lf 8781325793804024987656) (lf 1826911) (lf 1826911))) (node (node (lf 918828892453707908) (lf 3326257) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15369347237) (lf 1080947480969297944) (lf 15369347237) (lf 15369347237)) (node (lf 15369543813) (lf 9150539923744552026166) (lf 15369543813) (lf 15369543813)) (node (lf 1603338648727339044) (lf 6051207673089068548108) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 46731190542357) (lf 3514795) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703019) (lf 819740897981153308) (lf 3288703019) (lf 3288703019)) (node (lf 1695823) (lf 1008918473160097856) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 8560289130689348747284) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805780629) (lf 1008892087498440732) (lf 10805780629) (lf 10805780629)) (node (lf 3557187619) (lf 8486313016404165951532) (lf 3557187619) (lf 3557187619)) (node (lf 1531270608053633044) (lf 8855464092651374805076) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1108019663920054450) (lf 720660607472500762) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 11074084997) (lf 3326223) (lf 8560172049193664806954) (lf 11074084997)) (node (lf 123705863954589) (lf 1117012563415990362) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356244527) (lf 8265096207105371308084) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245099727) (lf 6272640657369000624136) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1433759) (lf 3195205) (lf 1433759) (lf 1433759)) (node (lf 10847144912193109417990) (lf 9150503878454858579992) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1613961) (lf 9150666024534118629430) (lf 1613961) (lf 1613961)) (node (lf 57731273252903) (lf 828759097855049740) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 99516339626117) (lf 3309935) (lf 99516339626117) (lf 99516339626117)) (node (lf 792728653582860428) (lf 1026906483658801180) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 1026938369496236096) (lf 16040845519) (lf 16040845519)) (node (lf 16175194287) (lf 8560009908611962896406) (lf 16175194287) (lf 16175194287))) (node (node (lf 981871590655615122) (lf 1008905281637974068) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101716973740181) (lf 1116987273641410604) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104419007622332438) (lf 9150593986731289870426) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023639) (lf 8560027928508030550048) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1368199) (lf 3244315) (lf 1071964475802632260) (lf 1368199)) (node (lf 6644080675) (lf 7895909108658213191704) (lf 6644080675) (lf 6644080675)) (node (lf 1597507) (lf 8486529193584326639668) (lf 1597507) (lf 1597507)) (node (lf 15101321425) (lf 101164197134344) (lf 15101321425) (lf 15101321425))) (node (node (lf 10805715085) (lf 3178833) (lf 10805715085) (lf 10805715085)) (node (lf 15637880999) (lf 1026904285038542872) (lf 15637880999) (lf 15637880999)) (node (lf 981897982156300482) (lf 1080976068271767610) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1908841) (lf 6493929535256949604372) (lf 1908841) (lf 1908841))) (node (node (lf 84023517438318590189256710) (lf 3506553) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91277957943850287122169894) (lf 8486421093999130017820) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432081) (lf 1080989262411497536) (lf 14027432081) (lf 14027432081)) (node (lf 132507192074449) (lf 828755799991205910) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 121506572230805) (lf 116557292929082) (lf 121506572230805) (lf 121506572230805)) (node (lf 11437512784544503578646) (lf 963864885371519020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1745049) (lf 134702523793446) (lf 1745049) (lf 1745049)) (node (lf 140753864851676) (lf 8191147090228696973344) (lf 140753864851676) (lf 140753864851676))))) (node (node (node (node (lf 286739) (lf 3195139) (lf 828759099599880230) (lf 286739)) (node (lf 6375858207) (lf 126450682822663) (lf 6375858207) (lf 6375858207)) (node (lf 12416639157) (lf 954862082686664756) (lf 12416639157) (lf 12416639157)) (node (lf 999919527894007962) (lf 8781316786604770230280) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 81000834017453136398098442) (lf 3326247) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 10773132750418740527108) (lf 810731502924365848) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11953940565910645915652) (lf 1026920777310011446) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181459523) (lf 6124985642184786214924) (lf 7181459523) (lf 7181459523))) (node (node (lf 10403111059) (lf 3473755) (lf 10403111059) (lf 10403111059)) (node (lf 58827831861283) (lf 6715425576528734748700) (lf 58827831861283) (lf 58827831861283)) (node (lf 130305886871693) (lf 1035953265466703930) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974505) (lf 8560036929110215540756) (lf 1974505) (lf 1974505))) (node (node (lf 1261025489527685128) (lf 1008889888475185176) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11216124835161333661712) (lf 1026906484061798428) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14295916739) (lf 8855473095452583051340) (lf 14295916739) (lf 14295916739)) (node (lf 811059) (lf 999881586957139990) (lf 811059) (lf 811059)))) (node (node (node (lf 872488965) (lf 3326217) (lf 999890383050162214) (lf 872488965)) (node (lf 18143888220177) (lf 1035944471588290644) (lf 18143888220177) (lf 18143888220177)) (node (lf 483381) (lf 98963160563764) (lf 483381) (lf 483381)) (node (lf 53332690001951) (lf 6125039683181291503624) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 253963) (lf 3408183) (lf 253963) (lf 253963)) (node (lf 99517413499013) (lf 963853888912883736) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182341) (lf 9150548930943806783542) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497681093) (lf 675616914617319436) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 46732801187861) (lf 3457381) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703013) (lf 7896026204447548293148) (lf 3288703013) (lf 3288703013)) (node (lf 7449747535) (lf 1080976068271767616) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929895) (lf 7453178242589612261398) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12416458905) (lf 963864887317676076) (lf 12416458905) (lf 12416458905)) (node (lf 3959840803) (lf 819749694476828716) (lf 3959840803) (lf 3959840803)) (node (lf 14832803989) (lf 1117009263874359380) (lf 14832803989) (lf 14832803989)) (node (lf 2007221) (lf 828753601236353050) (lf 2007221) (lf 2007221)))) (node (node (node (lf 13221601413) (lf 3277077) (lf 1071957878195994672) (lf 13221601413)) (node (lf 123705863938193) (lf 1080987064931844192) (lf 123705863938193) (lf 123705863938193)) (node (lf 96111964126363120197550110) (lf 8855392017465150701620) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070879) (lf 747672309632122888) (lf 14967070879) (lf 14967070879))) (node (node (lf 1187857) (lf 3211591) (lf 1187857) (lf 1187857)) (node (lf 12282355879) (lf 954846691000483864) (lf 12282355879) (lf 12282355879)) (node (lf 15638077577) (lf 119852807749690) (lf 15638077577) (lf 15638077577)) (node (lf 108203214782563847118798918) (lf 1044936278015803404) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 6641530511650192507012) (lf 3359091) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1062946280693858444) (lf 918820090991345692) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750395921) (lf 1117010363385823296) (lf 53331750395921) (lf 53331750395921)) (node (lf 1974385) (lf 7674584207470803320854) (lf 1974385) (lf 1974385))) (node (node (lf 1286173) (lf 100064618348598) (lf 1286173) (lf 1286173)) (node (lf 1098979476296319124) (lf 981879282807078956) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16577650839) (lf 9150612004428334268512) (lf 16577650839) (lf 16577650839)) (node (lf 16577650871) (lf 7231871362397781671968) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1188959098322862084) (lf 3178785) (lf 130854232637510) (lf 1188959098322862084)) (node (lf 3422904355) (lf 8855139800492854706200) (lf 3422904355) (lf 3422904355)) (node (lf 5033746499) (lf 9150620987438333214772) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 1071957875511640072) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 11879456905) (lf 3293521) (lf 11879456905) (lf 11879456905)) (node (lf 12416491657) (lf 8855473066865280729112) (lf 12416491657) (lf 12416491657)) (node (lf 119860593516738) (lf 1026937269984591930) (lf 119860593516738) (lf 119860593516738)) (node (lf 66528037642341) (lf 7453160227091591118868) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 100615985504407) (lf 3416479) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040468655) (lf 8486457122796149047324) (lf 16040468655) (lf 16040468655)) (node (lf 16175079633) (lf 1117019159478976576) (lf 16175079633) (lf 16175079633)) (node (lf 132507191877809) (lf 792716002487304214) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 121506572181645) (lf 126450682773515) (lf 121506572181645) (lf 121506572181645)) (node (lf 101717107957911) (lf 8855473077860397006892) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117015867253227672) (lf 6124949611188743929864) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16577847519) (lf 909828290536620064) (lf 16577847519) (lf 16577847519))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 8191147093527231856678) (lf 1106053)) (node (lf 14966595743) (lf 9060565056) (lf 14966595743) (lf 14966595743)) (node (lf 16711622839) (lf 1026919677798334516) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 6493929528659879837704) (lf 14832853149) (lf 14832853149))) (node (node (lf 112711552868493) (lf 3309867) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611185315) (lf 83567179153432) (lf 11611185315) (lf 11611185315)) (node (lf 15369543875) (lf 1116992771199598646) (lf 15369543875) (lf 15369543875)) (node (lf 15369789603) (lf 7010429357724455305228) (lf 15369789603) (lf 15369789603))) (node (node (lf 14161240211) (lf 3244383) (lf 14161240211) (lf 14161240211)) (node (lf 96218878664867) (lf 7822230220953321111580) (lf 96218878664867) (lf 96218878664867)) (node (lf 121509793800333) (lf 126450951569466) (lf 121509793800333) (lf 121509793800333)) (node (lf 58830516477995) (lf 1044936278552674324) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 101715094462613) (lf 1116976279532273688) (lf 101715094462613) (lf 101715094462613)) (node (lf 11879686289) (lf 8855473069064303984668) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 8412679184486756958292) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 8191264178321450680342) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1409392645) (lf 3260685) (lf 7010555475006696325162) (lf 1409392645)) (node (lf 53330676293661) (lf 1008923973335646294) (lf 53330676293661) (lf 53330676293661)) (node (lf 532525) (lf 7896125296833490157620) (lf 532525) (lf 532525)) (node (lf 105784551419033653416149022) (lf 7231844327605877866504) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 81605370723245044590002182) (lf 3211583) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8412526040113556504708) (lf 1035911484024553496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027664488512300269574) (lf 9150593966940080570422) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9003074085041039229092) (lf 693631313126834188) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 86321931657363) (lf 3457383) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318390292621) (lf 819740901202378780) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 1008922871206674496) (lf 6375989319) (lf 6375989319)) (node (lf 62129856897071) (lf 6493974572352735019030) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 85231410240267290920763402) (lf 98965106671668) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12148170899) (lf 918828887084318764) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470535) (lf 8412724221582542372950) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147447) (lf 1044936278955327514) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 7231862348606289805445) (lf 3277079) (lf 999895880608301104) (lf 7231862348606289805445)) (node (lf 1008894837821505688) (lf 136348502524010) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12819292335) (lf 8486466143189543338036) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 8560036922513145774088) (lf 1843297) (lf 1843297))) (node (node (lf 5435957261) (lf 3342663) (lf 5435957261) (lf 5435957261)) (node (lf 11879637157) (lf 963853890255241240) (lf 11879637157) (lf 11879637157)) (node (lf 58829979623499) (lf 7114063930) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407277777063) (lf 1044912086343794700) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7822230220957683957892) (lf 3506547) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228259887) (lf 1008892084880932892) (lf 4228259887) (lf 4228259887)) (node (lf 12396716473473078771728) (lf 1117012562409111616) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129454063665) (lf 6494001593950499291158) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1946378253) (lf 981884783385329718) (lf 1946378253) (lf 1946378253)) (node (lf 1499191) (lf 1080958476085624876) (lf 1499191) (lf 1499191)) (node (lf 16711868629) (lf 1117018059967381604) (lf 16711868629) (lf 16711868629)) (node (lf 25233924214) (lf 8191102054232423186464) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 10268844169) (lf 3326241) (lf 1044957171689521246) (lf 10268844169)) (node (lf 12013838499) (lf 774702703086764056) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 954863182198292534) (lf 15235326147) (lf 15235326147)) (node (lf 17248821457) (lf 936823494653034504) (lf 17248821457) (lf 17248821457))) (node (node (lf 14027202705) (lf 3424597) (lf 14027202705) (lf 14027202705)) (node (lf 15637881009) (lf 6641602571436743295004) (lf 15637881009) (lf 15637881009)) (node (lf 42336231399437) (lf 1117009263874179130) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257893) (lf 693635711173345300) (lf 15638257893) (lf 15638257893))) (node (node (lf 6715326495144419672198) (lf 9060220939) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226791) (lf 8412679153700431380508) (lf 12819226791) (lf 12819226791)) (node (lf 8855446076609906966672) (lf 7896161338824648720460) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132506789224625) (lf 8560081966206000955414) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 990878240020267148) (lf 116553870213127) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 135802102669479) (lf 7527091336166825705524) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154224275530) (lf 7674476113383164837896) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140753999085790) (lf 7231979448788838760480) (lf 140753999085790) (lf 140753999085790)))))) (node (node (node (node (node (lf 155653) (lf 2105593) (lf 828753601907441700) (lf 155653)) (node (lf 4228128799) (lf 119852807749639) (lf 4228128799) (lf 4228128799)) (node (lf 135801968320663) (lf 8412535051706494795828) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610379350171) (lf 828743704423596040) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 352267) (lf 3260709) (lf 8560199085085080240196) (lf 352267)) (node (lf 12013887651) (lf 810731500105793560) (lf 12013887651) (lf 12013887651)) (node (lf 46734412128323) (lf 100062672142390) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859683) (lf 8560199052099731406856) (lf 1859683) (lf 1859683))) (node (node (lf 3422724115) (lf 3408215) (lf 3422724115) (lf 3422724115)) (node (lf 1044931881714614408) (lf 7822194192156302082076) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912724082885) (lf 1117010363385823290) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908967) (lf 720657308937617428) (lf 1908967) (lf 1908967))) (node (node (lf 1253401) (lf 810731504870522904) (lf 1253401) (lf 1253401)) (node (lf 62126769446959) (lf 8486484144393913319452) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704933395) (lf 8855401037858544992332) (lf 5704933395) (lf 5704933395)) (node (lf 9445818464107209818288) (lf 999900282413105174) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1335431) (lf 3514795) (lf 936849888703545382) (lf 1335431)) (node (lf 14966579351) (lf 1026932871938015239) (lf 14966579351) (lf 14966579351)) (node (lf 4228341803) (lf 918833285130879028) (lf 4228341803) (lf 4228341803)) (node (lf 14832803997) (lf 7674521149379438624776) (lf 14832803997) (lf 14832803997))) (node (node (lf 918820095555379332) (lf 3244337) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 125906229436579) (lf 1026904284635545624) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369609413) (lf 8486457137089800208438) (lf 15369609413) (lf 15369609413)) (node (lf 55531981545509) (lf 8191020978444014092300) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 46731190509587) (lf 3408225) (lf 46731190509587) (lf 46731190509587)) (node (lf 11678343330) (lf 810733701947621404) (lf 11678343330) (lf 11678343330)) (node (lf 8707854109071898132620) (lf 1117024657037197370) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177933) (lf 1044916484390305812) (lf 16175177933) (lf 16175177933))) (node (node (lf 101715094462601) (lf 85770967187484) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466419) (lf 810742495222071340) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 9150566961834990714964) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 8560289131788860375062) (lf 1859795) (lf 1859795)))) (node (node (node (lf 4630814725) (lf 3244303) (lf 1044936280029069354) (lf 4630814725)) (node (lf 87046200935750735069642768) (lf 1117010363385823243) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11658630516849915559964) (lf 8855355988668131672116) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 15101321431) (lf 8560009900915381501960) (lf 15101321431) (lf 15101321431))) (node (node (lf 1302663) (lf 3522881) (lf 1302663) (lf 1302663)) (node (lf 10846928735012479320070) (lf 7896125281440327368728) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1712325) (lf 1035927976967716918) (lf 1712325) (lf 1712325)) (node (lf 57731273482279) (lf 747674508655378444) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 99516339658901) (lf 3457387) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318390243469) (lf 963856087936090140) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 1117009263874179136) (lf 16040730831) (lf 16040730831)) (node (lf 16175194343) (lf 7453205264187376533526) (lf 16175194343) (lf 16175194343))) (node (node (lf 120407060603027) (lf 918833285130780679) (lf 120407060603027) (lf 120407060603027)) (node (lf 3557187621) (lf 1035922479140782124) (lf 3557187621) (lf 3557187621)) (node (lf 65426780905495) (lf 1117010363385987158) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130791) (lf 738678304516898848) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 581639) (lf 3522841) (lf 1044939579503476798) (lf 581639)) (node (lf 2617548835) (lf 702645108646051864) (lf 2617548835) (lf 2617548835)) (node (lf 35738356162593) (lf 9150566944242804670516) (lf 35738356162593) (lf 35738356162593)) (node (lf 193520556703776) (lf 7010555456314998652936) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 5436088337) (lf 3342667) (lf 5436088337) (lf 5436088337)) (node (lf 11879637129) (lf 1008889886529028120) (lf 11879637129) (lf 11879637129)) (node (lf 120410416455883) (lf 1026932871938015290) (lf 120410416455883) (lf 120410416455883)) (node (lf 1071984270166999206) (lf 5682272796012252938260) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 47832447000599) (lf 3424633) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243495) (lf 1116978477548437532) (lf 4228243495) (lf 4228243495)) (node (lf 16174948559) (lf 1117015860944044096) (lf 16174948559) (lf 16174948559)) (node (lf 1657386792259289136) (lf 8191102048734865047574) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 88521223397517) (lf 1116992772206690358) (lf 88521223397517) (lf 88521223397517)) (node (lf 65424633159703) (lf 954857686116761644) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761433) (lf 1103463281961631756) (lf 1761433) (lf 1761433)) (node (lf 2105581) (lf 7010555469509138186272) (lf 2105581) (lf 2105581))))) (node (node (node (node (lf 155659) (lf 17248952545) (lf 7010528451209908797478) (lf 155659)) (node (lf 6375596059) (lf 125351036977159) (lf 6375596059) (lf 6375596059)) (node (lf 9076626847213796245654) (lf 9150404814656219037748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253867162) (lf 7674512142180183867400) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 80999653353768227677749252) (lf 3227943) (lf 8560289160376162697290) (lf 80999653353768227677749252)) (node (lf 55528894275619) (lf 8264952076524132401176) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042021381) (lf 954863182198341686) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181492323) (lf 5682263784414951669772) (lf 7181492323) (lf 7181492323))) (node (node (lf 10403094675) (lf 3359067) (lf 10403094675) (lf 10403094675)) (node (lf 1400875) (lf 774704904928591900) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 123152416636986) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908965) (lf 828753600833699860) (lf 1908965) (lf 1908965))) (node (node (lf 18143619751945) (lf 918817891967762439) (lf 18143619751945) (lf 18143619751945)) (node (lf 11216124826914795126800) (lf 1008892085552283676) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107586579) (lf 8486529206778466173004) (lf 6107586579) (lf 6107586579)) (node (lf 974931) (lf 7674728322658879438870) (lf 974931) (lf 974931)))) (node (node (node (lf 1597603) (lf 3227913) (lf 8191237165519779430438) (lf 1597603)) (node (lf 18144022470681) (lf 981901276059746388) (lf 18144022470681) (lf 18144022470681)) (node (lf 34638576050203) (lf 1008905279020466228) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 5903651732698609958920) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 253969) (lf 3195187) (lf 253969) (lf 253969)) (node (lf 12148056197) (lf 1116976278525132824) (lf 12148056197) (lf 12148056197)) (node (lf 125908377247941) (lf 8412679167994082541622) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134550210374361710628) (lf 6124994649384040972300) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 46730922074117) (lf 3375461) (lf 46730922074117) (lf 46730922074117)) (node (lf 26941055131661) (lf 819740898383806492) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 1026932871938015296) (lf 5436465227) (lf 5436465227)) (node (lf 15906480301) (lf 6125012669280108625942) (lf 15906480301) (lf 15906480301))) (node (node (lf 10268876937) (lf 1116978478555529244) (lf 10268876937) (lf 10268876937)) (node (lf 3959873587) (lf 8855247897879028072492) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 9150611997831264501844) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2040053) (lf 7674566195271317061658) (lf 2040053) (lf 2040053)))) (node (node (node (lf 13221568645) (lf 3178773) (lf 101166881488944) (lf 13221568645)) (node (lf 123705863954585) (lf 1026943869403299936) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738356211759) (lf 8412670159695316156468) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967070935) (lf 6494001586253917896712) (lf 14967070935) (lf 14967070935))) (node (node (lf 1695903) (lf 3227973) (lf 1695903) (lf 1695903)) (node (lf 88859811120685952352403462) (lf 7896161310237346398232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15637979273) (lf 112155286831162) (lf 15637979273) (lf 15637979273)) (node (lf 61029808365607) (lf 101164465569804) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 117108525670533) (lf 3408241) (lf 117108525670533) (lf 117108525670533)) (node (lf 1062946280693907620) (lf 85769020981276) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1712209) (lf 1035945568885194816) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 8781370837496880168982) (lf 16040911055) (lf 16040911055))) (node (node (lf 119857371906203) (lf 1035926879402246196) (lf 119857371906203) (lf 119857371906203)) (node (lf 99517816152213) (lf 918828887084367916) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856248573974) (lf 9150612001129799385178) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023607) (lf 6494001599448057430048) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1122313) (lf 3277083) (lf 114361557975110) (lf 1122313)) (node (lf 2886000675) (lf 8412417942723020161048) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 8855464075059188760628) (lf 4765294659) (lf 4765294659)) (node (lf 17248821471) (lf 936849886690279432) (lf 17248821471) (lf 17248821471))) (node (node (lf 11879456909) (lf 3211601) (lf 11879456909) (lf 11879456909)) (node (lf 15637733513) (lf 8855464059666025971736) (lf 15637733513) (lf 15637733513)) (node (lf 113263389532354) (lf 1117004865827602490) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129454243941) (lf 828744804740546580) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 84023517546404981246148614) (lf 3539321) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11879702699) (lf 8855355975473992138780) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353741) (lf 1117018059967332416) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074417) (lf 7231889371298733047830) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88521223348365) (lf 117656804573242) (lf 88521223348365) (lf 88521223348365)) (node (lf 11437512780695877238806) (lf 9150548925446248644652) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2040033) (lf 134705745166440) (lf 2040033) (lf 2040033)) (node (lf 17248936159) (lf 8560081971703559094304) (lf 17248936159) (lf 17248936159))))) (node (node (node (node (lf 548883) (lf 3227907) (lf 7010555472807673069606) (lf 548883)) (node (lf 10805829787) (lf 126452897726528) (lf 10805829787) (lf 10805829787)) (node (lf 101717107974297) (lf 963869282075623476) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101305051) (lf 5903633718300100444168) (lf 15101305051) (lf 15101305051))) (node (node (lf 81000834017453136196747268) (lf 3162411) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 10773348927599370608674) (lf 8855247886883911794712) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11953940565911115702276) (lf 1035927976698970166) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7181459491) (lf 6272559594774731063308) (lf 7181459491) (lf 7181459491))) (node (node (lf 12013723795) (lf 3490139) (lf 12013723795) (lf 12013723795)) (node (lf 90067113590792198824411146) (lf 810733698726395932) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 125351439925306) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040041) (lf 8560054943508725055508) (lf 2040041) (lf 2040041))) (node (node (lf 1261025489527668744) (lf 1026904286984699928) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 11879702701) (lf 8855464061865049227292) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 9150621000632472748108) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 1044917583901933590) (lf 679987) (lf 679987)))) (node (node (node (lf 1409359877) (lf 3178765) (lf 1044926379994955814) (lf 1409359877)) (node (lf 35736342732825) (lf 1080980467862077524) (lf 35736342732825) (lf 35736342732825)) (node (lf 483373) (lf 1080962874132135988) (lf 483373) (lf 483373)) (node (lf 52232909938767) (lf 6272613635771236352008) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 385055) (lf 3522871) (lf 385055) (lf 385055)) (node (lf 125906229502117) (lf 981868287690801176) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 9150566945342316298294) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909316706469) (lf 7453160222693544607756) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 83417800140907063963435012) (lf 3506533) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941055082509) (lf 8264961085922410414108) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 1117004865827602496) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929871) (lf 7674539171474529533974) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 6789122479188201341064) (lf 1008900883591462956) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 92484965266054652776169490) (lf 7822239236948668891180) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14295802005) (lf 9150666041026793046100) (lf 14295802005) (lf 14295802005)) (node (lf 2023543) (lf 747682205236772890) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074183301) (lf 3162391) (lf 855780690921766960) (lf 11074183301)) (node (lf 123705863905425) (lf 1117015861950873696) (lf 123705863905425) (lf 123705863905425)) (node (lf 11732417495893935505438) (lf 9150539922645040398388) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14967038159) (lf 7453232278088559411208) (lf 14967038159) (lf 14967038159))) (node (node (lf 1140957193) (lf 3227975) (lf 1140957193) (lf 1140957193)) (node (lf 15503581351) (lf 8855392002071987912728) (lf 15503581351) (lf 15503581351)) (node (lf 1908873) (lf 123151745286202) (lf 1908873) (lf 1908873)) (node (lf 108203214782563847118798886) (lf 1071957875780075532) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7822122132367603810436) (lf 3391859) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1433647) (lf 954848888547180572) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 1026940568519524416) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913489) (lf 8560027923010472411158) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143888236565) (lf 100059853537291) (lf 18143888236565) (lf 18143888236565)) (node (lf 9002839869819446395028) (lf 1026915279751872556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631447) (lf 1117015860944126048) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 747685503771656224) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1188963496369373188) (lf 3211553) (lf 1044946176573243466) (lf 1188963496369373188)) (node (lf 87650737709102135901454371) (lf 9150287705672744402968) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 6644359235) (lf 9150666023434607001652) (lf 6644359235) (lf 6644359235)) (node (lf 15101305041) (lf 7453367386077380771848) (lf 15101305041) (lf 15101305041))) (node (node (lf 14026940553) (lf 3342673) (lf 14026940553) (lf 14026940553)) (node (lf 15637880997) (lf 9150620972045170425880) (lf 15637880997) (lf 15637880997)) (node (lf 1679437) (lf 1035944469373550650) (lf 1679437) (lf 1679437)) (node (lf 1621357445551800420) (lf 7674521155976508391444) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 118209782161559) (lf 3383707) (lf 118209782161559) (lf 118209782161559)) (node (lf 11745452199) (lf 954848890023739420) (lf 11745452199) (lf 11745452199)) (node (lf 15101206673) (lf 131948912394304) (lf 15101206673) (lf 15101206673)) (node (lf 132507057856721) (lf 7453277321781414592534) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 720662262378037388) (lf 131950455947322) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015777091751) (lf 1116987273641803820) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 7231754255613330292744) (lf 1794139) (lf 1794139)) (node (lf 16577847487) (lf 936849888300892192) (lf 16577847487) (lf 16577847487))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 855785095410728998) (lf 1204357)) (node (lf 10671579287) (lf 7114063883) (lf 10671579287) (lf 10671579287)) (node (lf 12416622745) (lf 1035926877187293236) (lf 12416622745) (lf 12416622745)) (node (lf 15101305045) (lf 828744803935240200) (lf 15101305045) (lf 15101305045))) (node (node (lf 95118293049477) (lf 3326251) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148056227) (lf 918817891968040984) (lf 12148056227) (lf 12148056227)) (node (lf 117111747289283) (lf 7822338321638029361206) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 7231790286609372577804) (lf 15504007363) (lf 15504007363))) (node (node (lf 7748434236364146507923) (lf 3277151) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 95669055742114) (lf 7896017197248293535772) (lf 95669055742114) (lf 95669055742114)) (node (lf 130305886822541) (lf 1080990361923141690) (lf 130305886822541) (lf 130305886822541)) (node (lf 1630363545429098570) (lf 882786895523250196) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10268893333) (lf 810733698323546119) (lf 10268893333) (lf 10268893333)) (node (lf 16174686381) (lf 1116978477548781596) (lf 16174686381) (lf 16174686381)) (node (lf 14698569923) (lf 8486466160781729382484) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 8560199059796312801302) (lf 2007219) (lf 2007219)))) (node (node (node (lf 2483134469) (lf 3293453) (lf 792726997603581994) (lf 2483134469)) (node (lf 35736342700049) (lf 1026938371845161046) (lf 35736342700049) (lf 35736342700049)) (node (lf 532509) (lf 8043699249423435006004) (lf 532509) (lf 532509)) (node (lf 12913153249393756454942) (lf 720650711867850760) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1187975) (lf 3244351) (lf 1187975) (lf 1187975)) (node (lf 1368103) (lf 83569997774872) (lf 1368103) (lf 1368103)) (node (lf 12027736546106338197510) (lf 8486529194683838267446) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003056068993060733092) (lf 6125039685380314759180) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 99516071190675) (lf 3309929) (lf 99516071190675) (lf 99516071190675)) (node (lf 130304007577771) (lf 8855256896282189807644) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 1026937269984591936) (lf 7449731143) (lf 7449731143)) (node (lf 61030076833871) (lf 828750302432985110) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 85232590831888008332066826) (lf 98959939239947) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12282388643) (lf 954857684640153644) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470487) (lf 8486529212276024311894) (lf 52232641470487) (lf 52232641470487)) (node (lf 7986798679) (lf 8560172040397571784730) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1105927) (lf 3293463) (lf 1044931877553094704) (lf 1105927)) (node (lf 1008894837821505680) (lf 1117024658043895920) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12819292319) (lf 8855401024664405458996) (lf 12819292319) (lf 12819292319)) (node (lf 53332689952801) (lf 8781397851398063046664) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 2214731785) (lf 3162443) (lf 2214731785) (lf 2214731785)) (node (lf 12416508069) (lf 9150548914451132366872) (lf 12416508069) (lf 12416508069)) (node (lf 58829979639883) (lf 131948912050234) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143526567) (lf 8191264172823892541452) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7822230220957885309060) (lf 3539315) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449485359) (lf 1026906483658850332) (lf 7449485359) (lf 7449485359)) (node (lf 12396716473473078755344) (lf 1026943867054456896) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1657386792662138960) (lf 828753600967917590) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 18143888187405) (lf 1008906381149601846) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638307680295) (lf 1116987273641459756) (lf 34638307680295) (lf 34638307680295)) (node (lf 14430150809) (lf 9150666049822886068324) (lf 14430150809) (lf 14430150809)) (node (lf 25233924200) (lf 8560036935707285307424) (lf 25233924200) (lf 25233924200)))) (node (node (node (lf 1187977) (lf 3522851) (lf 1071978769453793374) (lf 1187977)) (node (lf 15235063971) (lf 7822194189957278826520) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 963870381587251254) (lf 14161633475) (lf 14161633475)) (node (lf 15101206689) (lf 999873890375745544) (lf 15101206689) (lf 15101206689))) (node (node (lf 7674638256168252833928) (lf 3473749) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 15637815433) (lf 6715389547731715719196) (lf 15637815433) (lf 15637815433)) (node (lf 44535388872717) (lf 981902372551442490) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145191) (lf 6125039689778361270292) (lf 16175145191) (lf 16175145191))) (node (node (lf 7895918115861830975622) (lf 116557292929035) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452263) (lf 8486466129995403804700) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 8486457149184428113996) (lf 1728595) (lf 1728595)) (node (lf 141303419117745) (lf 8781442895090918227990) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 990879889489035404) (lf 116557292929088) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 105015642841239) (lf 7822239241346715402292) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224275482) (lf 8190984947447971807240) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 140753999085758) (lf 8560145022098342395936) (lf 140753999085758) (lf 140753999085758)))))) (node (node (node (node (node (lf 286725) (lf 2105585) (lf 1044936279626416164) (lf 286725)) (node (lf 6375612447) (lf 119855827861568) (lf 6375612447) (lf 6375612447)) (node (lf 7010591510958326464662) (lf 8486322028001467220020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 7010429355525432049672) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 614411) (lf 3309861) (lf 8560289157077627813956) (lf 614411)) (node (lf 15235113123) (lf 7527082313574408159256) (lf 15235113123) (lf 15235113123)) (node (lf 55531042021443) (lf 1080963973643714614) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 8191291192222633558024) (lf 6913040483) (lf 6913040483))) (node (node (lf 1812127763) (lf 3424599) (lf 1812127763) (lf 1812127763)) (node (lf 1044936279761125512) (lf 7895981168451274506268) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 121510062301387) (lf 1080983764853276730) (lf 121510062301387) (lf 121510062301387)) (node (lf 136905372803301) (lf 7674566191972782178324) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 18143619768341) (lf 819738704125280280) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446957) (lf 9150566931048665137180) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107619411) (lf 9150548943038434689100) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464106941382832) (lf 1044936278686892054) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1597575) (lf 3547567) (lf 999900283486847014) (lf 1597575)) (node (lf 14966841503) (lf 1035940073541779532) (lf 14966841503) (lf 14966841503)) (node (lf 4228341787) (lf 954862082686713908) (lf 4228341787) (lf 4228341787)) (node (lf 14832738461) (lf 8191029983444245594120) (lf 14832738461) (lf 14832738461))) (node (node (lf 918828891648401540) (lf 3260721) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12148121765) (lf 1035911484024504344) (lf 12148121765) (lf 12148121765)) (node (lf 15369674949) (lf 954863183674900534) (lf 15369674949) (lf 15369674949)) (node (lf 57731139018789) (lf 8559955859918876213260) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 46732801122323) (lf 3440993) (lf 46732801122323) (lf 46732801122323)) (node (lf 1417261) (lf 8855247889082935050268) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 954875276826345536) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177901) (lf 7674755343157132083220) (lf 16175177901) (lf 16175177901))) (node (node (lf 10268893321) (lf 85766202163211) (lf 10268893321) (lf 10268893321)) (node (lf 3691421747) (lf 7822230229749414133804) (lf 3691421747) (lf 3691421747)) (node (lf 186922681647172) (lf 8486511196778003169364) (lf 186922681647172) (lf 186922681647172)) (node (lf 1859763) (lf 8781695096670051434518) (lf 1859763) (lf 1859763)))) (node (node (node (lf 9463472261) (lf 3260687) (lf 1071957877793341482) (lf 9463472261)) (node (lf 87046201075363972919820304) (lf 1008926172358901850) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1564735) (lf 9150503893848021368884) (lf 1564735) (lf 1564735)) (node (lf 15101321423) (lf 6125057697579801018376) (lf 15101321423) (lf 15101321423))) (node (node (lf 1433735) (lf 3547567) (lf 1433735) (lf 1433735)) (node (lf 10847144907794593103878) (lf 8412634115505134338072) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027366537) (lf 1080963973644107830) (lf 14027366537) (lf 14027366537)) (node (lf 61029942616135) (lf 8191102043237306908684) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 99516071190661) (lf 3162479) (lf 99516071190661) (lf 99516071190661)) (node (lf 130304007577741) (lf 981870486714007580) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 981902372551442496) (lf 14966972619) (lf 14966972619)) (node (lf 132507192058031) (lf 7674566193072293806102) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 120407194820755) (lf 954862086109429812) (lf 120407194820755) (lf 120407194820755)) (node (lf 3557072917) (lf 94565114003500) (lf 3557072917) (lf 3557072917)) (node (lf 12618104422856248672326) (lf 9150666042126304673878) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130743) (lf 7674584212968361459744) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1122439) (lf 3162395) (lf 107764488126532) (lf 1122439)) (node (lf 2885984291) (lf 702645109048705048) (lf 2885984291) (lf 2885984291)) (node (lf 4362477601) (lf 8412724202890844700724) (lf 4362477601) (lf 4362477601)) (node (lf 15101321437) (lf 8191147077034557440008) (lf 15101321437) (lf 15101321437))) (node (node (lf 5436219409) (lf 3391821) (lf 5436219409) (lf 5436219409)) (node (lf 15637815463) (lf 9150593950447406153752) (lf 15637815463) (lf 15637815463)) (node (lf 120410282221763) (lf 1035940071326974010) (lf 120410282221763) (lf 120410282221763)) (node (lf 1108013067185963174) (lf 5903633724897170210836) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 47832447049751) (lf 3449251) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449468967) (lf 7896125283639350624284) (lf 7449468967) (lf 7449468967)) (node (lf 15101206733) (lf 1035953265466703936) (lf 15101206733) (lf 15101206733)) (node (lf 132507192107217) (lf 8560036930209727168534) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 121506840682651) (lf 9060220986) (lf 121506840682651) (lf 121506840682651)) (node (lf 11437260579116744491030) (lf 9150539918246993887276) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843413) (lf 134700241305622) (lf 1843413) (lf 1843413)) (node (lf 2105565) (lf 792721500045443104) (lf 2105565) (lf 2105565))))) (node (node (node (node (lf 286731) (lf 3162371) (lf 7231889380094826070054) (lf 286731)) (node (lf 4228112407) (lf 125353386082368) (lf 4228112407) (lf 4228112407)) (node (lf 9076653869361651826838) (lf 98960341942324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999920078253801626) (lf 8191020976244990836744) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 81000833945388945089052676) (lf 3260711) (lf 8560289163674697580624) (lf 81000833945388945089052676)) (node (lf 55528894341157) (lf 8412526029114077249560) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953868503918561476612) (lf 963870381587300406) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6913024067) (lf 5903624713299868942348) (lf 6913024067) (lf 6913024067))) (node (node (lf 12013707411) (lf 3391835) (lf 12013707411) (lf 12013707411)) (node (lf 58827831877675) (lf 8855211860285916020764) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 1080987063388209210) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712081641) (lf 747678906701889556) (lf 16712081641) (lf 16712081641))) (node (node (lf 1261025489527685140) (lf 954846692946640920) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 91882494649641645491191824) (lf 9150593952646429409308) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430150867) (lf 8855464088253328293964) (lf 14430150867) (lf 14430150867)) (node (lf 974899) (lf 8560172038198548529174) (lf 974899) (lf 974899)))) (node (node (node (lf 873787397950718084) (lf 3260681) (lf 909818389160575014) (lf 873787397950718084)) (node (lf 35736342749209) (lf 1008922873824018516) (lf 35736342749209) (lf 35736342749209)) (node (lf 32439015923739) (lf 1026919677798383668) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034719) (lf 6493947543058389352456) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 385041) (lf 3391797) (lf 385041) (lf 385041)) (node (lf 15369412773) (lf 918817891968090136) (lf 15369412773) (lf 15369412773)) (node (lf 117111747289221) (lf 8486466144289054965814) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603336999258325028) (lf 828744804203675660) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 46732801155093) (lf 3391845) (lf 46732801155093) (lf 46732801155093)) (node (lf 3020251173) (lf 7527091322972686172188) (lf 3020251173) (lf 3020251173)) (node (lf 5436465223) (lf 1035940071326974016) (lf 5436465223) (lf 5436465223)) (node (lf 1080994217999302828) (lf 828747003898052630) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12416393365) (lf 94567060209708) (lf 12416393365) (lf 12416393365)) (node (lf 3691405347) (lf 9150395803058917769260) (lf 3691405347) (lf 3691405347)) (node (lf 186922681532436) (lf 8855473099850629562452) (lf 186922681532436) (lf 186922681532436)) (node (lf 2007269) (lf 6272640667264605274138) (lf 2007269) (lf 2007269)))) (node (node (node (lf 10000375941) (lf 3195157) (lf 936849889374634032) (lf 10000375941)) (node (lf 88521223381137) (lf 1035951068658057312) (lf 88521223381137) (lf 88521223381137)) (node (lf 34638576148527) (lf 8486457135990288580660) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245099679) (lf 828753600028393480) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1695919) (lf 3342661) (lf 1695919) (lf 1695919)) (node (lf 12282290339) (lf 8412670144302153367576) (lf 12282290339) (lf 12282290339)) (node (lf 1908945) (lf 116553870213178) (lf 1908945) (lf 1908945)) (node (lf 56631493189671) (lf 936849886958714892) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 117110136348821) (lf 3457393) (lf 117110136348821) (lf 117110136348821)) (node (lf 1062946280693907596) (lf 1080949679992553500) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192783) (lf 117654858416192) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 6125057705276382412822) (lf 16040911023) (lf 16040911023))) (node (node (lf 119857237680274) (lf 1116991672695062580) (lf 119857237680274) (lf 119857237680274)) (node (lf 101716973625493) (lf 954857684640202796) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134423) (lf 9150666044325327929434) (lf 14430134423) (lf 14430134423)) (node (lf 16577781975) (lf 828753601639006240) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 9739988966106397196292) (lf 3293467) (lf 122058139484230) (lf 9739988966106397196292)) (node (lf 3422871587) (lf 8486204919017992585240) (lf 3422871587) (lf 3422871587)) (node (lf 5033730115) (lf 9150611980239078457396) (lf 5033730115) (lf 5033730115)) (node (lf 15101321377) (lf 999900281473581064) (lf 15101321377) (lf 15101321377))) (node (node (lf 14026940557) (lf 3244369) (lf 14026940557) (lf 14026940557)) (node (lf 12416589989) (lf 9150611964845915668504) (lf 12416589989) (lf 12416589989)) (node (lf 119860593524939) (lf 963886874261880890) (lf 119860593524939) (lf 119860593524939)) (node (lf 66527500755045) (lf 7231799298206673846292) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 84023517546408279781031942) (lf 3187075) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879702695) (lf 9150503880653881835548) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 126450951569472) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419363537) (lf 765694404723032086) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 121506840682645) (lf 125353386082362) (lf 121506840682645) (lf 121506840682645)) (node (lf 11437512784544503480342) (lf 9150593961442522431532) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1843353) (lf 5460866824533992112136) (lf 1843353) (lf 1843353)) (node (lf 17248936127) (lf 855785095008075808) (lf 17248936127) (lf 17248936127))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 792724798580326438) (lf 548899)) (node (lf 10805829783) (lf 126450682822667) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297269) (lf 981883680853540916) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853205) (lf 6051207670890045292552) (lf 14832853205) (lf 14832853205))) (node (node (lf 95118293082253) (lf 3195179) (lf 95118293082253) (lf 95118293082253)) (node (lf 10773348923200854310916) (lf 9150395792063801491480) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13758931139) (lf 100062672191542) (lf 13758931139) (lf 13758931139)) (node (lf 15504023779) (lf 6493920523659648335884) (lf 15504023779) (lf 15504023779))) (node (node (lf 14161207443) (lf 3162463) (lf 14161207443) (lf 14161207443)) (node (lf 90068884478223274941366282) (lf 810733699129049116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301325) (lf 1080989262411497530) (lf 121510062301325) (lf 121510062301325)) (node (lf 61030076801099) (lf 909828289731313684) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 88520954929301) (lf 1035911486239457304) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849709) (lf 9150611967044938924060) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698602707) (lf 1117004865827848268) (lf 14698602707) (lf 14698602707)) (node (lf 1666396739890462770) (lf 1071939182068809750) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 2483101701) (lf 3195149) (lf 8191264187117543702566) (lf 2483101701)) (node (lf 53328528777241) (lf 1117009264881107028) (lf 53328528777241) (lf 53328528777241)) (node (lf 483357) (lf 1116991671687970868) (lf 483357) (lf 483357)) (node (lf 52232909938719) (lf 828750301493461000) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 647199) (lf 3277117) (lf 647199) (lf 647199)) (node (lf 125905692565637) (lf 1008889885857677336) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687883331) (lf 8412724203990356328502) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108474179749) (lf 7674521151578461880332) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 83418980732527781374738436) (lf 3359079) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288702989) (lf 8412535038512355262492) (lf 3288702989) (lf 3288702989)) (node (lf 6375989323) (lf 963886874261880896) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929839) (lf 6051252714582900473878) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1269787) (lf 1116987274648551468) (lf 1269787) (lf 1269787)) (node (lf 12282405043) (lf 819749697295401004) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 8412697199984778100822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147495) (lf 8191102050933888303130) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 13221666949) (lf 3211543) (lf 7453340386469849055280) (lf 13221666949)) (node (lf 725166411895472272) (lf 1117018060974129252) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 11732417495893667069982) (lf 8265105214304626065460) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967038111) (lf 7674593206973476683784) (lf 14967038111) (lf 14967038111))) (node (node (lf 2214731789) (lf 3260743) (lf 2214731789) (lf 2214731789)) (node (lf 15503646887) (lf 9150539907251877609496) (lf 15503646887) (lf 15503646887)) (node (lf 127557309071496) (lf 125351036977210) (lf 127557309071496) (lf 127557309071496)) (node (lf 128108608643239) (lf 8191237151226128269324) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7822230220957885309074) (lf 3424627) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3288719403) (lf 963856087936139292) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502292496) (lf 1035947767908483136) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129856913457) (lf 8781388851895389683734) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143888236557) (lf 954863185621057590) (lf 18143888236557) (lf 18143888236557)) (node (lf 1098977826827436180) (lf 1035922479140831276) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108007568553951382) (lf 9150666047623862812768) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 206716307161192) (lf 7453232291282698944544) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1188963496839159814) (lf 3244321) (lf 999913478834339920) (lf 1188963496839159814)) (node (lf 11208532131) (lf 6641602569237720039448) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 100059853570102) (lf 13624713411) (lf 13624713411)) (node (lf 15101304993) (lf 7674728314962298044424) (lf 15101304993) (lf 15101304993))) (node (node (lf 11879587985) (lf 3375445) (lf 11879587985) (lf 11879587985)) (node (lf 15637717129) (lf 1116976278525526040) (lf 15637717129) (lf 15637717129)) (node (lf 44535388921925) (lf 116555346772026) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621361844068098150) (lf 8191029990041315360788) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 118209782145171) (lf 83571943604235) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226795) (lf 8855392004271011168284) (lf 12819226795) (lf 12819226795)) (node (lf 16174948497) (lf 136347495776320) (lf 16174948497) (lf 16174948497)) (node (lf 132507057660081) (lf 7674638250666331865110) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 990879889489084564) (lf 136348502523962) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105015777091735) (lf 819754092120686644) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909905947) (lf 630578719320277000) (lf 52232909905947) (lf 52232909905947)) (node (lf 16577716415) (lf 999900283084193824) (lf 16577716415) (lf 16577716415))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 882806693175001126) (lf 1335429)) (node (lf 12819095707) (lf 131950455947328) (lf 12819095707) (lf 12819095707)) (node (lf 16711622837) (lf 98963160514612) (lf 16711622837) (lf 16711622837)) (node (lf 15101305037) (lf 7010438362724686807048) (lf 15101305037) (lf 15101305037))) (node (node (lf 112711552835717) (lf 3408175) (lf 112711552835717) (lf 112711552835717)) (node (lf 15369281699) (lf 954846689523875864) (lf 15369281699) (lf 15369281699)) (node (lf 125907840311491) (lf 918834386655871030) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 666609715362562060) (lf 15504007331) (lf 15504007331))) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (node (lf 95669055742114) (lf 8264952078723155656732) (lf 95669055742114) (lf 95669055742114)) (node (lf 8707854109071898132676) (lf 1117019159478976570) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1630363545429098538) (lf 7453367392674450538516) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 88520954929289) (lf 819740903148535836) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030833297) (lf 9150666010240467468316) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 963886875604074580) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 8191291199919214952470) (lf 2023651) (lf 2023651)))) (node (node (node (lf 4630618117) (lf 3326221) (lf 7453277332776530870314) (lf 4630618117)) (node (lf 53328528744465) (lf 1035945571099918422) (lf 53328528744465) (lf 53328528744465)) (node (lf 434221) (lf 8265060178308352278580) (lf 434221) (lf 434221)) (node (lf 12913153249393488019486) (lf 7453205256490795139080) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1302673) (lf 3277119) (lf 1302673) (lf 1302673)) (node (lf 56628003266595) (lf 1080947480969347096) (lf 56628003266595) (lf 56628003266595)) (node (lf 12027736550504384708614) (lf 1026920777712959542) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003074083391570215076) (lf 720652910891106316) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 99516339626131) (lf 3342697) (lf 99516339626131) (lf 99516339626131)) (node (lf 95119232770189) (lf 85766202408988) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 1035944469373550656) (lf 7449862223) (lf 7449862223)) (node (lf 61030076833839) (lf 7010483406417541988374) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 85232590957989897477251082) (lf 98960341893127) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12282388627) (lf 963864884029112364) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 8855464093750886432854) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 1044919782925189146) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 73735) (lf 3326231) (lf 8191264192615101841456) (lf 73735)) (node (lf 1008894837821472912) (lf 6346382606463792283672) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 105015575691422) (lf 9150548929844295155764) (lf 105015575691422) (lf 105015575691422)) (node (lf 193520556818512) (lf 6494019600652427411464) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 3288473609) (lf 3195211) (lf 3288473609) (lf 3288473609)) (node (lf 11208532105) (lf 9150566928849641881624) (lf 11208532105) (lf 11208532105)) (node (lf 99739700883462732043010058) (lf 136347495432250) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941351) (lf 8560199054298754662412) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 47830433718291) (lf 3252619) (lf 47830433718291) (lf 47830433718291)) (node (lf 3154468903) (lf 1035913683047809052) (lf 3154468903) (lf 3154468903)) (node (lf 14027448525) (lf 1035951066443415616) (lf 14027448525) (lf 14027448525)) (node (lf 1657386792662138928) (lf 7231871356900223533078) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 2214830101) (lf 1026920779659116598) (lf 2214830101) (lf 2214830101)) (node (lf 30239992635415) (lf 9150503889449974857772) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843415) (lf 9150666050922397696102) (lf 1843415) (lf 1843415)) (node (lf 17249018089) (lf 6494019613846566944800) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1253513) (lf 3178789) (lf 1071984267011932264) (lf 1253513)) (node (lf 11476983971) (lf 774702705905336344) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 1008906378532044854) (lf 15235375299) (lf 15235375299)) (node (lf 17248821409) (lf 1044909887320539144) (lf 17248821409) (lf 17248821409))) (node (node (lf 1204243) (lf 3490133) (lf 1204243) (lf 1204243)) (node (lf 15637880969) (lf 774704901707366428) (lf 15637880969) (lf 15637880969)) (node (lf 1495239061920104516) (lf 1026938369496236090) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175145191) (lf 828750302298767380) (lf 16175145191) (lf 16175145191))) (node (node (lf 7896026202252887867526) (lf 117656804573195) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16040583343) (lf 963856089278496796) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 9150539935839179931724) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107210014928) (lf 855785094336987158) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1302559) (lf 116553870213131) (lf 1302559) (lf 1302559)) (node (lf 100617327796375) (lf 7896026217641687826484) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224209946) (lf 5534689829625983565832) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 140753998954686) (lf 7674728328156437577760) (lf 140753998954686) (lf 140753998954686)))))))
set_option maxRecDepth 524288 in
private def p37984 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3428fdc08522f147e64688828a3ef074c12b40a981de02a249cc9551271210e05d88df1085472e23991caa297452c05d51f586be44728f9c0fb23dd47c646988df92e2237a8f7c36d01a1210602f80bb108225bc4148073000e44828f6c39f01a147ae02980a4a29b03ec8f448d5817645340b5484581762104422896f12be20a446a8071001212ea8dfc0bb108221144b7895f105223548df84baa3d301ac1b780d0a3cb082c04191e4a3cf0f8444851e5820e478e1f0917888c311841c851e18ad603428efc0330121477606f8535102d4586296805f22c1476e02f84bca3b3037c29d86cb102d475e05d884112de23ac2ac51d58a76205a8e9c3790649474602f800900e1212e42580baa383017c8e051cf80a6028a8e6c05f031605aa8e5c71909c5472632e8678a38f20b4477481780be205a8d5c0bb0b8646aa8e2c81d0981464e0c59192a387210405d51c1817621044b7882900e5448689082c6917f22fc05d51bf801201ca4aac97312aa1e5a8dac05f236946f641688a4a22b445403b51bb831646e606e91b780be01da8dac03700dd46ce0c580dd06b222428d8c05f228146be02f803900e145562328390a25f19742ad489180be455448f8891058a004c003912ea2ab017c418885d22a9452e8a582ca917f211c4a488bea26f006405d91371025226e48f889aa34b09e48d251ad80d208942e8817c919b257c46651ab9096130446dc8c311b545b68b680baa353210c05d5139885a02ec89c81ba8cf302ec2ad86791081469e1b9877e909f00d402f80dd03aa01c44278134a34b0ce419151a3a2fa090a8d0c05f01aa0234038919f905a20e218ac42d062946762c3862d0bf9466e0428314a33310e460fc431183d465e1a9835106da0c928cac4330872336a8c9c05f01ba080c121816910b221da8c8c8f5118620fa8b9c89b123e20f2628c0ed068a45ca5bac27f06ea0c92549cb75152631440958b2496eb4644094812f16e94646569813314e1463e4a48846a31b16048894825904a23fa8c5d0e10cc1243e4b9890e92cb259c4b24849909202ea47cc97311f1462637790a6a28b03ac8a251878a2a029a427c84f12e220aa8c2c54501a120860748820a30701a411183f702f522564b78894a30309b436882cca2ff257c446517d90ee20b64af882ca2f7062c121517980c202ec8a6816ea2ef225c8a9838c906f25c441b5117a22e0e328bac6ab224f1e5c893892ca2e701440515171911645be4b88896a297452c446516380c6458a8b6c84112de20d28a3c053014d222606c83350719208602380a2903b236c05d88211095204644488911022207441488d9228d45ae42280ba902f02ec42088451022205c41488d5228f451c039516992be23528b3c377067e0c828b2c891123e23628b1c26d058d458623984bca2bf11cc2e184c2a2bb00a4192515b86ee0c928acc0f90cfa097a8abc66f04bd4556037800502d1454e4b888a2a2a315040685149a29202ea42cc95f10b1453e37e8780a29b21648a5c95f1089452642390d302d122a640e88a8a28f002425e514583da253a42ac96f10a9450e030803701ba062c8a0c06f222b02ec88a882890db2524436513fa1b20e2a895d12b111144f61048168a27725bc444486992e221a2468c96f11a144e6434913792e2210a89ac873048944ce0718243017644544395131821605ea42dc85b1292223a897c16900de44b642a912b92de20a2894c971109d449e4ba8952a24b2074448494192e62502891c0e50485448644880bb103a212288fc3770641447613682c4a237044c0e851198716445e05d88a1222b25bc420494f809e028a411c823129d22d62b3877e904f201c3a287fc8507209c45a428185020a0c3d551138b52444647f87db104b20944b5510f846e198204cc0990a5122be4b988aea21b1ecc1db83d2a2172f0c2188bd4a21343fc3305107a19e00ba882c2410cc1440e47d85a8916325d445851018cbe43fe47c8973124943f62c385fca1f705941f5495792ae1e5a47dc96711f543e63e187fc90c7209443150f791ee24364ba890ca1eb1e5c488896712ad43ce47b890392ea240a878c02900561a82877c28706f20c7a876c7c102ca1722875c377063943a61ba831ea1cf123c00c88c912de203a872c7d721c7197c870c96512ce249a86fc8050fc536562bf85a69b27437c6c986ed0de636526c9cd990dde364a86fcd911b1e1bc46c650dd99ca33b43798ceaa1b7001c0008359058e0e3486cc88912de228245cc96f1171435e06180cd04b1435646b90d39292216a868c0c9005d433e13d827d0f55433607882172197067c12b50c98a960342863c1110b4143162a190c384361962860c0f1042e067c12c491792de245a85fc1970216055285ec61f0a51098605e80c504b9096e13080bf04b542ee39687eaa17303dc1d146818aae234433cc96f11d519c634086790fd519a633886690fd542de3d982af0d8142d610d8256a16711dc28290b18a8213aa857c2b9054a00ba856c6270fd542ae1bc8320a15309fc18e50a78fb21aac852c963125f25cc49750a38c3e1faa850c4db0c0115d62b1857501a1427e3dc87daa13b1eec3ed4b4fa13a10c421e8b4ea13b2d8c21b8cdca13710f42218bdaa1332d8c21d8b0ea12f164c2ca802ea12b09fc1ba82d8a12718b4848c5870bf5) (ReplayFast.packedGroup 6 0x9e418f52d9810e021496952d792ca250a96ac5510a014b4e3448720a5a315243a852cf8b021802401c7cb10054b3603188d922d244948b5800f058d4b2e07580d0927324e436a4875848621d40464459885a1162964c83711a54b1e23992c5897a4b0e8fc8072a583086c07c920a92b301842e1895921aa05ba95fc1dd01194af601c92bb81be01ca229c35b08ca21244608452a57318840fe52b7807212f495ad1f900e14ace02380a4a5630dcc3b992af8a8a1d42913c113244d192e32585970c154ab610e811303914aae3968526a55304640e452a78b9e182a952c465040a01ba951c5d103054a86086821503c6072294fc0db007e13f404841cd8392073408d860aa53b0ca41339176a28b085c12f4671a28a07b40278347068a096c93487b10ce14a6e31287eaa5331f343fd529791b612ea89cc08506c244e294ac61f0a3d48de443881aa25744ac16350cda46e4332949c93d122217ea948c7490ff54a3e13291b5251b44ac1625165a2ca0b22945c3b707a14a260eb8242a50f14c4495528580d2088c06852838f96202432287fea50300cc27e807124ff467c047527d906623d42ad527b8342095a90bc069242d1df63be87778eee1faa93cc0d5006601c293bc36322d549d639287eaa4e7089c22f52718c461faa937c42d041606ea936c82d00e949ae1b882272419432611390c8a4d305540ae810f07a1499e23684baa45f088c034922e90eb20dc43a5265858e005c25e526388060ff43d550c986fe43228b2d165098145f68be8244a4c313f4047525f87b6117a3bcc82900e51dd63bc87750fd5145e07781f30a2e029292ec0090975496e2e1816ea26b24ac89a5259827e0a7401747f18fe21faa92bc3f708bd4916922845ea4ab214c40c5253a19e0aea928c073249f44ac8fa524da24a20c48db524b8d6e0c22924c6cb22be458a923c45f0f9649161bf87faa4871b2c920c46d097948fe111923d821605ea91dc687214d48e62b98788a46f097c31081faa46b15a43c4517786ae45dc18b52339212227a90dc90d0bf548264168070a30f03bc8c3447b905a46da23cc47b08f21eaa8f2c0510692147405351df841a24aa8eec071225a44f28edc8090f9619143fd51d9881e05f28e6d1551149472e0c5913ca38710cc09a51b3a24a20c403951a1830a46da207c7d30811101e20387a3081d4606165915fa2ca12f28aac82d00e501de02f8076a27f018c89f514b81024822890c0632241450e031914aa25f039c9005099810e47724bac35923b12046032881092e7080c8a1488d80c6223218ac085062925c6070855692df14c4897496786b645524afc087239525761b291e492b701948c049598a6e457a427c103109d255e04091a092a7080c90d4951840647324a5c2032365252629791da928f02048ef407380be01ca03ac05f00e901c602f80708377020c0dd42c580c60b12048c081012102560408094862f021418b41bd810606f20e0c083038112fe03284be897b019425e408d81020232270c08709c112ee03284ba8987019426144c180ca13020dfc083037d0b2603182c8859b018c16642cb80c60b2a0b7c06102dd05ae030816a82db01840b6416980c205a226fc08709bd023e040808e8127020404949458aa213fa18cc0850631138e04384e2927f426c84c493d92ce255a483c967120d24c64b3893091cf25cc473481592be2052441c95f110521464af8850925725bc8e1480f92de203a46ec96f128d231e4b788dc84eb231c13a48c5918e2312432c8c710c924a64958928922b24ac48a49099256242247fc92b11fd24ee4a88944926f254449d48e992a223a2499c9511265207e4ba881e924325d449b48c3918624fa48fc8c3124123d646188f4919f230c467491d923e252a465c91f1279221e48f8886888b252422248b79292247243cc94910f10ed64b883b4902725c440948ad92e2232a440c97111011e5e4ae8796913f256c3cb487d92b21e5a40fc9530f2d111645b8444876b22b41da436b913e0daa13ac87d04e9006640f80189037206c00c48199032006240ac8150031204e4098018901f203c00c406f81ba017c03751f580c647d289ec10700c244f2914c2012451437e3d690de8d771ebc35d43d58f660f521ebc7b307ad0b6603582d882f701a40bd418180d206020c1c069030505fe034817e82fb01a40be46b98f5e1ae2360c7af0d811af63d786bc8d7f1ebc35f45b78f6216da1e9c7b307a50f663d983d887a31ecc1e847e38f5a1f8a84ac06b212948c640487eaa45f0dfc8c2522d90ee090a915c069042e06840bd406fa34601ba898c21700d2065c89852298106040c0ea81baa44f01a410b819f02f54896396834ca2a70d6c07184650715225e8a98896a4471cb428f50c58ce6431203bc0df00ed22fe31a88bf08b14476337825a9183247c460488d86ca082c216911d08b222344af88bc91cb230c47252218ad2147a90fc83510cf25bc433513fa23a0c3c89f521d8102036419a803d0119486e080818702d14866110920ca42f085c068521582e204728c7c75b0ab50b1e03182c6817718f405d918f1239484e21a8b3ea42319f412c4847908e02ea907c8eb0aad483607d920b8a860342904d16d0121481e1cc80d0a40b177c12f520381e60342429c94910a548063ac8558a3ff119412151fd8736)) (q (ReplayFast.packedGroup 6 0x6c0ac898f025e382c3658e10a873508c20f87c30fc2270420d89971dea3b942f8806b00ce008c00d86e90bd205644c7812f1c1e38043fc943580d2019c011801b02b2263c0978dff07c2381a77ac9dd0482274a4cbcee5018a17c405e87c328461f8412f841b083e019c72189970bc617a477a9434932f019c71e8e4500d638cc36580691c2a261c4cb83e1286f1ba43fc8e389dcb508c20f85f12862508c3f0841f0f86106c2f48ee5286a17c42f18ef4a86b271ca19c43913f93c06145838106093bd6011801b02b2031405e825f00d63bd40978f051e163bf4365942f1dde1ba277ac9c9139626e42bf86631de7248c8764eef80d601a47848ee71dfa1fe478083e113a610e44dc4ee5804617c400d9423083e17a40ac80c5017a1f0c3f0825f019201a406e85e3286650bca1594310316063477a8ef11dee13142bd86591dde13d401c83eb00e63bcc41586090a1620dc7458ee5011d50cea18806b00d2062c0c68ee91de21b2c77c5431931610e44c24ffd87c23ff277ac18b031a3bd2a17ca1508722732938c72524e150b651d8241140150ae03587450dd150a60978e00a84f186c3f5498f931e28bc12089fca1e7172487985a6a84b05944f054238f861c5486f542180d2019c7c08e6b03163fc2a0fc06b00d20edc206541d80d6506e34b86e69247240c49154198afe505c87990eca82f04bc98e51d1905e235c8e884baa82b0d64890541390220b1aa08c7a50f520a22a07c61b03f95036132940b86ce0b1a8aac55722aa23baa04c52d09ee137c24788cd11c14a464039290a80f143ca02c47709d5500e3e687fca69f0d7406c916a90df10b4196886f03760014009934e90df21bc436889b10760c54003808ca80317e40e0534f86ae4d3a9ffc209020e05ba9fec0eb03ca028a9fdc59927f311fc3d54197832e05f29fbc35f05991e1e02b85b509691e0e3c187e50f0d4fd60f4815ca7e7083c0b753f18c32139432553ef967a10f464c50bb8f6642ea9f4c5df27d14fb62a4847f09d94fae97093d6a7d31ee46a884311a05244e49d8912a7cf136438e4b71a7ce4fa4536812f16e14fa60948133159d4f9e5478b21025631329f2c963125e1aa29f1c6890d1a36329f0c74527bf1f243fd53dd8f6e1f5a9edc7d30f551e4e3c983c8a7b31a2435453d78c421a0a9eac41522194f4e10c9342a7a31fa40fc81f7009e029a37cc6970df14c3e344930f0e394f3e1dd814307ad4f36399868d0e394f2e39680a1069d4f2624d84ab005d4f1e02980aaa78b0e043af53c3a016408c38c902aa7830a9c1a553bf854e0f62895d12b00e541468228ed3065a41429dec8f72777240c2e453b982564c7237cc6f90d71209e3e488269d634ee475b84f71d614ee627c84fb1f194ede1af892aa76b11cc89b53b389124ec644f93af91fe169a9d6c7230fd54eae3138524a7531eec85353a79ed20f8480453a58e86247442453a38d121aaa9d0c7a707ad4e7e26d85faa73b16042d44ee59dca3a2c0eb8ee6a1f71f0487d539b8f82059409585c921e616a2963c4db0e410fae29a92c685071eec1f587db050625b29ccc8ff0b514e5e47f896b21394e560198071233e251a9c9c81d09754e4689681688f171e2c3c885c6a71f0a1414387aaa71b424c316890f124a19829c5c08506ae2122271c53508e6130c8f884e2a71303ec2bd538780c6099440745398a7211cc36884c2a70b041c46a538389da13cc30c9314a703021c29b892aa6ff0994149537d81da0cec053537b843e07229bcc0f7266d143630f850d0fd54dde07b9375843603429b9c21926914dc62c085fca6df42943ec46af8d121aba9b6c4f909ee3a729b5c21924092f966a0843b17c94da63af9367904625a29b2c96311f216a29b1c8fb1285302660493618872325a9afc6870d1a32fa9aec43915014d6e239853526b34ad425d478f81f203ac75143ef8a5e4b0c26043e787ce1e3c1f75357806613e404753558da213029a9c5f909bd4d3e196934ea6a301540ac534f811a45cc8cd534d90da20ec047534b8412041c0dd534986e2117a9a3c65b0aad4d168cf808ca6870ddc0685341806a0384038533f8202041c74645198a32029c393857aa67b04640e8533b814e1cac25a5339902620aa99bc21901a14cd601a807091ab018446a521fa43e0232999c059005d4cc640487faa65f1a743e887aa912f0d5c1c5889723354cb61ab826706520c5a995c53d0d8e12f2994c75907214c9e10e811303054c9610f837708bd4c8e1a380ed014d4c865a1843d199d4c7e34386aaa63b15fc2d451758d0e45d298dc2a707a14c6621c8cd8a62f18743f553158b2e18320aec10d0391055e0ae801d02ad4c4e25286b8a62303bc2bd530f8d524c364988942a617202c3f553098e461e22983c0ef014d4c1647c892f0d521e442d353038b2216da980c2b507ad4bfe38486b8a5fb1f4c2eb52fb8fa6102a97cc80d0fd54bde3d987eaa5eb249432f52f38cca43843ed52f18106021c96785812207440c4884a1792c61f6a4f9ca17086227ca977c925124e23e44b285a90f1a1f6a976c2410cc94bae34d8699005d4ba62d485a7023e120c0fe85290456153433252e78b22182a8f6c7a10c150e5e1cb91eca5cb1d2c3a480d125c215e434152e38e960342970c2530496034296fc14f07ad4b761bf8750a5b7) (q (ReplayFast.packedGroup 6 0x303a8aac0e122a921be1ad886ea54708949515259855a496289cc20b22714e0e2a49382a7cb1bbc9f251d181c24742a04c46f28114d3e040934ea653039c99443ef81c20fba4acc21112b111661b08458a25f14cc89754a38f72528aa6bc0f72289513601e944ca8c3018ca305401841a500228cc0ef0a31535601b937ea6ab14f49aa526181b649829bcc37126f14e6e2bf939aa57f00ec95f5239901a48e291ac72524694a0606d9280862b0d8418a496f81ca25ba4b3c0e312cd257e29a895e92b70d8c4ad484f831a213aa4bc52d292d534e1109478a9a319fc77a545f8076517a879c62721e5065e10b8196a99f1bb498f495380c2254a4a3c0d5128d4f560a293d4a7c3201c9f04517809e145a87cc80521f1435e0d190d6a99b1b44a0954cb8e26135aa64c54b06f20342a63c5510cbd27a621c843313d12096412909ea98b1ee48889416a9871534036848309ad2116422800300224d62a60c92b002212eaa5fd2d70fb552f63d386e6a977062c37454b981be504aa5bc7a9081952d623684bea9670ca48a954b18a920de43a854139dde504a9fbc26d27ed52be2198431150952b640487fea95701540ad5321a64210c421b8b54a95310c421b8b56a94f1bcc3788d12a0eb41d483f87192089529624486aea94715fc2e554a181da0d141d149578066255aa4fc26506ca0b12959c0e925655276024810b03320552581cb0316121224582549b8b221832a4cc69f005d525e23784f709bd43a613f90e8a4af087c1bb9256a92b01143538490a5334a6422f54938226460aa1bc621101a50daa48c27705b119e61ad80e70eb619e2a47c265058a0a64440888aa91b45a425d53e58f6e1a1c9f287d8a8171b44a0548839072220c14b548b8c4616daa44c1e50149521e39487af290b187c91854838b02169aa40c1df048951fe44582c6a8fb092421e8244a8f719ac2fa8658a8f318240e554778406038c46a538ba336226c9c5547587b64c9243ac0d710e951ce2d087aaa8e32804a37c43d135119ee20c89dc8ceb19ec33a87eaa8db0844a35c5c302d551a61088168a8cf10ec1c6546588460bd41eb5463906e0232904d20910ed517e0ee945ea8c302141368812a8bf035c04753b7a76e20d2a2ec6b928b71e942db545992d21f5aa2bc06b0f9e1b9aa2ac35928a9378e033802300361ecc3d88de3035e0562a2ac35f1cbd514e1f0894aa8a345f4038544f905201c2a26c3350121512e4b487dca893247c42f544780d21e943cf85d6a88b037c1ac892b11aa20a40028070a88709b4890516386be458a451c8811145392617a8e48a86f1c9c3f54dfb9d0213ec6fd542d886627da3c5c78b0da509c6138826f103d50ae3eb881f12c14ef646b916921a645ac006816aa70b1a5c35d52c58f6642b28eec18b23b9479e46f888a8dd30d948f346e58dd21e7c3724ef5818a02f477a51c38022130a7d5c7750efa0c2275dcebb1f56076475f4ebb83ba075475d510983123c1287fd3e50fb943ce39680a10a51437e2c886589e7f0994a0a4eff8f9250aa77ac1b304bd389e8c587dc884303240138420937311cc26f498f84124e12408d1c32451176e06280bd030a097c77644218e4a13b21f2c7150bc617a41f244178836265a1f2c8110842263c0b283e50312062c06280bd030a097c2ed854d00ce008c00d84d7090626e4713841713ad389e2bf91090b5526e60c280230036105c4ee498f87ca108440881890316176c2a68067147617a426b8a2b0906198487f85ae90230f9406280bd0842061412f85db0a9a019c4dc8811031a17a426b898f090650b43e0857f277a16aa408c0e100d601a47a48f4b1e863ce429786cb10223bbc71382c69ddf005c00392c49373176c1f280e1018a02f4210818504be01ac03489b91e923d2c7a18f390a5e1b2c40882cb1c4f0d9c1b28f4d0ff23cfa4dcc0c5017a3bd21f2c0c5017a10840c2825f0bb61534034806707ca38543e1942d21be17a426b898f090615fca21806900ce38a4711806b1c321b2c71383db0f8243cc2e486e70dd2242434287f9113e0f7470f43e5818a02f4210818504be176c2a6806b00ce26e41ed8165140228eca1685e909ae3bfc7228e331c7a120c3e186cb07c20f94a1b90f29373031405e8421030a097c03580670046006ca228e451c6638f43e186cb21be107c20d89b913c217a437489d702b204bc7775445818a02f42108ef5830a097c011801b1dea17a420bc41702b2106c776544388363bd2210c421132f1f0c86f44218842265aa20c7230d7150fe248943d915a20aa776c06900ce3bb2a1dc82911a212eaa1cd2c9011d43ce4f08a33147e15fc0b290f2a86b1cac3f544178f8e105ca0f52b788da4adaa18d1bd071950be456848e9dff031405e8067030a090412f8e429ddb3bb477f8e0500d2019c0c38e1c9dff01a477680671c6d3bb677f818b031a3bb277fceff03123cf2a14c2cd10b605ba7fbc18b1fed3b9603480671c4e390c0c38e0e932f107ca1845db8be2508c20f9431132e3b94a11841b0f861f8420f85f100d6019c011801b1dea50a412089cb0bb617a40ac898f287650d4097942f1c1e1fe437445db80d601a40338023003638640c381651c0228ec2ed8158a853508c3f089971dca107c2f8806b00ce008c00d89c1287228542f48159131e50a4a1dc0670046) (ReplayFast.packedGroup 6 0x39c3ac835d222d285e3dd8a16acc310fc5f650a58fae42949d1565f92c64c3649788f927464c342d45275900e49d2b2ec7130609596e64b965988762edab2bc43b1769595626c92d2a4371f041d3889e925b486c49656538f8258cab28c847116e18eab27c8f92639590640294e72c82196249ec3a70f8224f2b26c1b703ed4c3608f828b07ad0cce344875f06560ccc9869648ac97047c98e56498d121c7ab23c4391ad52f8e21d8be2ac8b0de487c5643883e508ab20c80521f2152ca7351e18a8e19622afc55f23c1244e489871cac7f00b42d053638e624d8c38f53af8afe4ebab1ec11f0b5d58ee3168660abaf161c31695d7233958e63c482f109ad58de24493aeac6b013c0ac56338afe4ec2ad8c72325fe1aec26295b0ac6318ac2e4562f8aa24bb2b16cd4f08762faab15c43b141158a6398862b2b45589e2cc90aeac4b152c32c5623822e05fab10cef30cbd587e2cc9570ac3b047c8c6561b823e0f5ab0cc43b136d585e2a384eeac2b0abc35e56138b321eaab08c43b13692fbe5f7843b1ac9583e0a582b907ad44068809482ac1b132c183560b8c56111cab450edab76014c0fd50a18b0e18b487645ff89b642842ff87910c561c7439895a2ac13120ca415607870e1d7ab02c54709d957660db95d8a4ab0ec41d792550269580e097939cac031d242b2877eabff0b4437355fd901e232424855fb8d2e1af2afcc7d10dcd57de39186c0a2231eec8889482a1c7438c3ed55bb83ee07ec07580a6ab670ac4360449f893e1afaacdd5bb2b652e9eacd8ba7184d4c4e3869312abeb139428f55f38de250aaaf8c5470a92568aaf7c68d0e661c7aaf6c7bb0f722ffaaf5c43b17412ea65d4843b185157a65d6843b1869579e10c81f6abcb030c32c55e39932325c9e68c94abc31eec3dc8c8eaacb13bcab285d6aadb07dc0fd80eb04bd149eab68526abbf120401755dd819e196297fc72325fd576e23b84eca5eb18b497a9092aa731ca4a9c4601836e1802381c7030fc5576611581f6abaf244448390ecabab11dc27855a3900a568aae9c17b0bad2e765ce843d1aed57463988780ab9f0e6418055cd85ca1b92410c8210a51572e8c587daab931a6c14f86baab8f11045ae55c580aa16da9b7d36f27b12e9e21d8ba6a75f4f649d78934ab431604acac57f1b712bee57d84390882568204cc62701312beeaca8afaab8712249674bab986210ec5d555c1825e16a2addc4392b7556cead98bae942f0e9c4aa8a16ab7f122498255bd857a1b9aaddc43f17b956e621c8d64ab6f10e46ae55b58e621e0aad9c43b186d232e46588d8ab0f561c49a55b185de1e228c4c6870f6e4622ad7c3a70f7e207a8d3d1a70f1156b63858788ab571f44206558d8d2e1f44ac655a98196095a3e3c80b0f8d569e2b68682ab4b24044328194a40f0e8490347c78f8e1c4420d87e2ab471f0c3fd55a1887e2c0257dcafb08762c5a9fcc47d27f1567e385877eab3b15cc3bf5595887a5652acdc439087e2f3aaccc54901a1565e2be85a8ab2b110c5d2559380a20292ac8c3810699563e37793dcab1b0b5c373558b80420292ac4c0ef0149561e47f85aeab0b4acc1a9558388722d7aac0cb19087a3092abfc5410a921e12abed3c90d7155ee2a084ecaaf30e743c4557789123652abac7cf0dc155ce8ca8c1eaae31f2c3d5556f847608d4570556d89e61504294556b848208ec53654f9a9f22d72538c23b14e155a640294e6aacf0cfc19d8300aacb03340bd553d81960334a9e52f5921e4bd2619c4331865200e2238802aac700ac0108158aac30284aafd2e90fb9544e2188c1c983330642188c2c8e031c043725511aa2210cca89555d887210cc66a555b887210cc669555992764b4a60bcc17086230aaaabc4391a85555621c8d6caaa710e46bc5551874e0f22aa7c4a521e5553621c8d3caa9704bc8c655498872356aaa3c39d06a555162a690f2a5d3189c4b1896b11f224a497453df90124f7aaa1c54d0eb950ae34687b72855550647f8934aa7f0a1c13c86baaa7b0c9401684f2a97f1edca5f93ccaa632c8c21e8c30aa5b54c4a96553b8de24f72a9cc4a50df154de24186b8aa6b087408981caaa671e542d450f7a12643dc98e5531888210e45b2552f8de61d7aa96cb29087a30daa95c441173954a64b187dca6c74d8c2d45527890616b2a6fc62d28312c96a6f8b2486730c2419c8306aa4b110421c8b62aa47166c3d552cf8b024b3c87b85a6aa43166c0bb92fcaa3f4c144b1551d826604bc533551b88822cb2a84c57f2a114c2e3d6930aaa3304ac8c65517901a1a0a889c57f2225545688885ae986710e466f4c1f983e30caa89c439199d54466098431184d543e33290e1a1c21f72a86c8071001542e888931caa1304cc88955078df61aea889c7b92225541621e8c34896312c415b86beaa0715a438484a509ad540638684d6a9ff2e7c0998db4a9fb085406854fb85561b02986d30d0d5553864b187d6a9b75384a6d54f9846e2ae2a7bc4cb036953d6617843d164153ce58d844108722d5258dcb1b087a309a592cb25087a30caa78c7050dc953be38586c0a9db090453054eb88663412a74cc21086e2c9aa73c7c30ffd53963899234a9c70e6c1a954e1887211042198b3ea9bf10e42208b60a9b7536ca6c54dd842a0972a6dc43d08622c52a6ccb17086e)))) (q (q (ReplayFast.packedGroup 6 0xd409384750e011d8e38987050e1a294c5278a4d0d9e1b44a6786a90eba00dcb8546a5882e295403480671c3a38a420c841d05ea132438689dd1396385c7108a4d0d4a285a1eec41714aa1ee43eb896d118a25ac4318963125e4ce42dc806900ce264c2f9971114a2293c16097130d9e12dc3b183a507ba0e9c1d889cb14125c6470e81911c520bd4b0d5719930201a402e93870ef21c0401a8039031e1ab411a8a4d13561c340a78ef8a70f037c06e84688ec729445279713096e4ce436886cf2e220b0420b85b90be6264c52a87b90fae25ac43189691046258c457892f00d225542be858b0b0e291c30b9719270e5c7406f80dd0ec6063c529811f0e2616dc2628fa0ae3b2604034805d0ef21c0401a803907921ab44e58a4d2e371c341578f54a70f2604033805d0a9a3e543bc870100721ab4526870d094e135a3bcc037270e1de2b8cc06900ce0644714811f2e2b13242db4f9581c203940c94a51882e29543dc87d712d2208c4b18941125e01a403387051f2a38a43e4841714aa1bf4529806b0e0a1b94398941d0dce29343428a5128961aa43ae967f006e14bcb40571180d22774b888a4f0e0a5c3c7c3571193ba105c52a87b90fae258499c97112e261b3cb8a970f00d601a42069717874a207ab8ad3392e261b4403580690b765c3c2038f850ff23e22b89c41714aa1ee43eb8961120625a449b80691f2a3e042e582fb099e1c4c3c88f731f22294c3ac86d2ae231f344ee570f88265c1ab86c53b0c794ce6035806926723d72b85c48922a94ce699c9709883a5c1e50497058872272a99cc06900ce01ac70c84170b72264c2f98f5d2672063477a8f38a67301ac0348993018a02f477497031396053c504825f135608d479c4701a67201ca20bc06b00d2008c00d8701082e17c42f48993145e5c1420f89cb02b204bc7745705882e01ac03487011eb9105e38a84172e0a2772380c70113ba1c5420b47018e025c162f18a3b02ca17c44c947018e2a01ac03397031396107c18382a700d6019c18480c7017a01a47c38f810d96293c3e287010fc61dc41d1570388722822b80c0670b86062c7055365a6ca1f5ab7fc80728055bf61d6844907d15beeb24828b061a0d32b7cc0a506a55bde51d92ff0906129c6ca8a2eadeb01ac03487d12bf21e9c208470180d61c02a2dc72b28b61afab79c4830a9a135a37ec6fd1dfd5bc61bc96efa71e0c928e8c52f23a14ca61ae932888b3082c22c5691830e5bba3a3c6ff0e8d4aae05092aaace31c14b3852218c464882258c72d0961513606c944ca57f035c95f54e7900a539a9dec61b2d210a8e39582a2832f042c0cb514980c24522229c20508a544fe188913e8a4701849de45218a461fa4290515f8da2457ca0556ef84065af29acc18b23a2434c4a88015000a4d62b70c8090c2a5b82a73c7c30ff60dfca734c85992e10c464256ed8d7257249e456eb87760f4ab74c0f923095b9e1bf845e967710f459d52e38e924b8ab72cb3b087a325ab71c37326ed5b863218682adbf05dc20656dd88160b742085523ad4a548ab6dc17108191d1e1cc87470f055b663d087a302395b5e07480a6adab1a6425086b890df0364437464b8c36192ab69c18d030e386ab68c86910555b3e36f87aa8c975a4c308864b04420342b50c4b32d410a8e34d82a30d7554fea9f8324ad9b08540e856cb80ae0562b64c21903e916662cc8480ac271f4cb0956b385725aca5d1c4311745093e0a2824f03f95b1e0a2825ead230714b4856c5843a05f2930c03f24c10c8e13c8322ad870874089817aad83087c0e856bf88ee00ba7a6cfa30cba3d32b5ec10102d511f623e84eaad77103420496b9844605f2b13c7af27b61ebca919626931f170c4c753db876e4f6a8ecd1d9080d56561f0888ca1a3186c2cf81c51b4a58143084da58c365a4c30684ed038a43422b7c56f2b2a3692b5bc1c30c1955feabf84eead6742bcb5496b2ad6b1f44b5287aaad6704fc1e956b1881a5abe08b87aaaa471f4ca9156ad8d761e9c34c869b07ae5aae09f802ead530ee41dd802ead431284b5056a5877a5a928c3c053230d5a9e2cb9692ad4b0efc01756a39c52170c73f544580c65112b50c14f2d3d5a56b4a956cad3f4f3c1eb83b9005d5a760a783d8a5f3188497c53ab81424eaab4dc14507b12116032884482f305e497e5699821e04443d556978186033412f5695843607da955c62725555a4e30d860aad23167c306568f8b3a13b2b46c5090fd55a2e64b8abd02ca353a638c6ef0de631c2b44c2cf28215a1e18687312c911c861868720ad0b0cd44ab472189b21c82b41c28b06015a0627b9154acff1a2438e567dace60f42b3dc5810afe351ab3cc48327c959de128825326d559d689394ceabff05947c553b38f8215fc9d952e59012188497287fa8adf16042c38da286671bb439983328ac315bc2b080d0ab6b1c4cada5565ac2e5592a4cc69d2931488639284a324411a7e34f95fe893b12742db531f8dde4c7aa25d44b0d555526aa48c64ace70a74156802eace31f4416b966f8d3a1b9ab36c4892b0e5292997c599265d59ae21c8c04ac3b58741eb4be397c634f2b25d64b07ad59a68c88556accf201c3a293e10f0249ac3bf5665918e20d2a25c93328954ea634493a886670ccc4a6892f12824e8c197c32f2c914e2e1ab938aacc7) (ReplayFast.packedGroup 6 0x108abbdc59708f95de65eb8d6f061e3362bbbc7af2a3214743959146aeeb179c25a577380be01840328e22aee319741234fe981c203747f4576f80be037c1ab8846a37b46f48da50e58f7218b4872576d88760232b6bc0472dad4c1e0289306925b160434484890d52136c496576b8b0e4e7a3b6c76d29615da639486c0aecf0434088860caecb18942db576388264a2a94ac56d25295d861bc96e8aebf0d94165575d86b25d6e365972ca3031b2c1b29180aeb31f3c34f966f005d533629e94cca87f00e423784fb287e5d5e06a8072aeab1d442a587fe9df73a7c78281d71df55d4e136915f8a7a457a528ca510ec9220e01e833511065132ba8c03301195d3e083816aae9b041c0de574b8a8e1824a0257498bea5d1e2a39404ae8b080c0c5806ea37b46f41c557438d96504aba0c4730a6a12f2b69c5412bb544de11281809c0744dcb698e028d6b1ad4b87573f84ce0ca444b573d830e3a62b9dc08506ae0ca488c5739a0420f848305737919e20fab9acb8b14de09045af514581e24512b99d56d2e63085c0fb56c582265b12b97c04902b1230e364940d1126230c37a572da59a12f4b95c011002e4482535d72b048208ec535572b956608dc5ab447f88fe184430686bd2e5311dcb0257278a7e14cc32f55078d2e541aa3fc06100c60fb2a30d46128fd5c9630a86430c19066e0cd9723821605fab90c22303015c7e47c9416ae3b05241ec523b8f6e48eab8cc0df286201ca412c8251b295c4e3428a16ae2314b42ac570f80b20aeab85c5730e8e117ab84d6a9005e04f41e95707829e4432b82d6c30bad11fe3d2860d0c2211fcb0257038c364c2aad2d5a50b5d5bee2a384ea923318ec0de886912315bde27b875cad07039c298911892671a24499893b2df61aaab15c0592d7d4c462859310ac3b1934b53561b8bf23ecab08c6d10d9241c2a5cc359297154be10a81c8aa3307c43f5550383ca08540e48023259522ae073838d0ab223d4455549b806a040c0ea80dd28af06f4b688070a89713dca4a542d81ea019c113920aa6cf14d423984baa673040c10081bca4b7084492d531f81de150428580a5004213aa89bc18d03163baa7f5cfeb1fce170c79d4f498c2e526a784c3812d0526ee4dd89c09def23342484ee580d23b947a48f0903163bda7a4c189031a3d227fbc43113ed39be21c89ce9c431f0c5104e179c2e291e52389c09c2f10e44ddc43113752956080858b0b91294e16186d4949f3e147fb8e6e949b10e4523c43313cd28ee3ea85f2945f042408085a8944725aca9d4a098192031c3a849b58aaa1de24d5c95511660fb24c9d6f30cbd176e25b84b9226d105e25392fe835f50b44e74127ae0e26ac0938a3b0bb228bc4ee8a470b02105c52a89b514a606bc52786f10f6e1f644b188f9024e28ec2f285a91326047c2ed49dd8f9601a44e5c5971c2d26ae0938a3b0f96105c52a89b514a606bc52786f10f6e1f644b1890f11f210744c9812714761ce44ee80690bb228bc50489cb0bae18ac3268a470b02520c8c695190bfa120c08f89ab036e5a541eb87e90c4e1e9c35f8a23091229324e5c12714761ce44ee841d082e295450481af149e1edc3d485972c3a291a39cc7d30e7126d60938a3b136a27743e987392e0d26d64e58713024e28ec03580670bca26d450483049c2f19342eb4a0985160f6c0d78a4f082e295484e842312c60abc497931f1499272e389806b00ce0c244dac39d2c5626d20d7c12714761f3c20b8a5500d6019c38286e528ae50743988685149a1bf452986f328961f741458969060a208c9e24127882e295403580670f72049c0d78a4f2e06272c38286e50e6226044ee816513261074184830707020abc5268a0914a61bcca978a51a6ce1f62504c1af0dfa293a4c0c7d10e73104ca0f41afae0e2604093873913ba05944c981af082e29540358067083a0c1c14582af205241c452686cf28952606093873913ba05944c981af082e295403580670dde29344c089cb055e10741834981824e1ce44ee81651326105c52a86ef149a26042dc86f114a61ee41d387db12c6258447c96f70d0a207a4c0c57f0bd628ba39cd70f0e711d8e0c481871c891ce60d780c7017a01ac0338309060e282439c83a3054e5c1239cca0900d6019c0d78309073a5842352c06b00d211d63d3879f081906be0d789dd08ea5c1a33dc3a9103d11d6035806908260edc3e6840c835f049c0b289932e1206bc09381651326105c52a87b900d6019c18083810dd6105c52a806b00ce1f644b189690e261c34497882314a62934a67952f27ca1d9439c80450bd628bc244915507bb393c3688e6a835f1bac20b8a550f720a2c3ec89630e261c344978a53299e2932093c127035e293a093c4170b720f742f98a550f721f6c4b0890312c623e4093933900d2019c37786f10d921b2c5268a531f2e172c2e695032dee15f42c3862b27da11d20d7c7c9035e049a23aca470c2e182a1eec1272672105c52a87b90fb6258448185eb145e528c3658a4f0f9206be375841714aa507452686f31dfe294a093d339082e29543dc80690fae258c4b48961125e208c48183dd0bd628bc2bf94a30b9214ec3528763024e19ec7c341278d4a17ac517841714aa1f5c4b4882312c624bc4b0898100d201743b18f87083a06cc0d7827113963d2c77c8a1701ba)) (q (ReplayFast.packedGroup 6 0x1bdaa25c46f289550a61bc80f100ce5d84751936d01a10b36107806107c250a48b5917922fe004c1665429801a003ca1450d98eb2039c1aa837b06ee3a4c74a98151d22458c86c9820b06b0d541b783711d263a6c13683e127ff0b3442d93fe92e73a2c36fc4011d351b6e0428e9f00ca1b6c75380d3018602fc06086df1bde03d407892031d463a3c74b852f0eb60d5c1949117040e60d475246df84ce0a2c74f86db1d4e1b0c06980c3006e01cc1f58829105620c475086df110222a474b835706520a5c1c697c70eb611dc751850509d91b7e07d8ea3308e03dc74780fb1d46034c05f80370d8602146f28e9f07de16e44b9836106c63a6c75486dd0dbe612c745984f8b8661363fc8ea4b09710040c196af822a5aba4b9c05f12e624ac7458201040a3a3474d8401264d612607d8ea3308f14bc74f5845830a062cc21c17b1d1560b62dc85c33059489e108820d040e3a2c7468e8f244e519c6f7584191a2606c84a8e9f0d8613028e4c531239160fe74c82dd1d2160f6c098e90a407019c901583b83a60722c1cc20506b624aac1bc08506c245aa0d4c1a91d3147ce1ac835f1d2e47cc74a524da49a0b12999c479266560a674c83f91d15492603380f10996086c74e84d11d3e3a8c236852f09aa3a9cc14854b01a20d541bc837d1d2a4924749583583fe080c1008e8b1d1a069c2e8811302f95f9e0d391acaf2308940be5415b00a3a9a9b6c26506b214bc03280e70a9615247528ea1010e5e4474782070cba505449586cb11d63a9c2978557099a4db2bc8c0870a5e0194bc888d922d244948b582c5042208341ed8e8b244e3a32bc8c47309aa12f43658ea6a8cf019474b80e7006e01cc41488d12276519c749835904ca5b4c1628ea907b6152c2a48ea51d424e049b38211041a16e474593271d19519e74b80e7006e01cc41488d10a56519c36198091d52152c2a48ea51d42021c9b385b90b863a2c0d197912d8a10047468e9b04165f9aa33d1611d421524a338ea8b06703c43c78def306300dcc15582f806e0faac16c1831d1544ae29d912b1d4960ae0708072b053132c74e846d1d524ca43aa8e9705e21bd2c13ce97304b0be474c518f81ce463ac11c6cb058d4dae9948ea7300a4dac6f7582186520e32c0fc3f91d31519ea3389488deb1b1cbe3932b11961bd2c0ec47312be23848b4932a82e705cc205581b87ea3a62a21c0852885606674a93251d196056b699814b02f1b4429e916922fe12f400b940aada7039c1b394cca85b1414b69512b8a5e50b475148418d9244ac42058159bde604e1798e98b02313d4276512b8006003c895580f83fe1fe474d820b041e3a347458609223560360d28e98a8cf11b474e932909923a9a994d80d265260341ae875901ce519ac06c6c706ba1d6429788a111ba1d0ac04ce9706ba039ca668e933012602e16e8e98b0133a5c1ae875901ce3a4401b8073106222a41c6843b07214dae1ae80e7299a3a4c95ac2eb1d3106960ff81a51d1e48ac0d0811303023a341058e9b26d6030422f41a583fe080410382051d1a3a9474d81a51d26495e1bd845e834b4c9c92b8e951d3e5b0c0d28def0b72061495a97538ff23aa295ad75326aa002495a5807a8163a7ac02c2ff1d31600e368846d0a7a130a1a2c345230d600604b81fca7a31c949e857ff87421e2407a830aaffb10cc66757fb8862359a5eecbdd08622f2abfcc727073a5ecabfbd7eb086a10ec60757f5950a11045335491a9220c2a8bdc0dd22f55fce06f80e11eed5fc62188bbcafdf5a9497d56b78c365adabf6c8072efd5fae21c843f08662ee269ccd391a4e5dac69b57e98c4e147aa57d4af153610e45414f21a6da3c82793d7e91e4e13ec75157e989fa13dc75057e786b64702bf2c46d26555f2604297c8afc7191c94857e180b212d29cac0d527295f7e027815aae2313dcb88484186ce2102beed1910ab15f6e46a85232fb3005425d4ffd9e963ff47ee51038b02440c2fd57cbaf960c22bebc2d706115f562a88664afa7160409585a8afa3104c88652318c4248c2be7c39d05755f3640385690e4a1dfa489c4db122617eabe5c2a707455f261b09148a15b1cb485651f9806647e4bab53b58f461e9c3704fef9fde062c7bf4efb8a6a4ed275dcebb1df552f63d194bcaf8f3a443538e9caf8b185430857c383ae0912be0c5970c255efe016802b07815ef639486b8af770a9cb4d57b98e4e4c2abdbc58709b624f44a1871caf6b0d4407680a4af670a9c1a657adaf5a3152bd8c2bd06015ebe6388c6b0de231b2bd6c489188d5eae30490c282db04040b657a984ca0b22bd3c07523f24d9aadcc713073a48d2893d1270d5156de8fc807498d356e46344c67ab6e319abd2c8d111915e8e28a91eaaf43036c9b384f928715e7e10796bcaf3b315c21c8d48af3703848d7579984f258aabcbc4f922a95e5632a9290af2704cc5c74aed8de22bb2594cb79025e2ca26d8cdad1b6a1bb46d8579182f600a416c578f8872326abc6c74b0f0136a637886f31b515e2e6d586ef1b5d5e262bb8788af0f40a47c383e120c95bde39996f7279956461869590a5370e044994ab78f624a6a551caa308622adaa70d30529c102ae02780aaaf0b0aacbc1c72b0d755e060788258aa47548c01756e38a965b8abbfc7cb0cae1ffaacfc7232b3d5df6181830500fe) (q (ReplayFast.packedGroup 6 0x14d475045718ea215c4b02439191c6435c0898e8d04165b3c749806301061014423984711c6044c746820b01061014b678e9300c6435c4238023002614ac06891cd1d4a229c44780291d461e3c9068e8f1d2e11941c887530ea21b0c8b19824a1af008c00980d307f203442a28ea291c7044c746820b01fe008c01480131d5260bc06983f901a23a8c2a185411d3e3a9475085f921ae238c4af9824a1af0fe475185431d4a150475085f9016221b445b81bd0c7a074c32d823921ae3a3ac17cea92d9e3a4cc3481131d1a082cb678e9300c6101401483251d2a09b4216982f06321c6475094430056008c009852b0a6613b42af8ea2b05f020c202916f30ce46a2b67d81f2d9d607601b91c0ade314f41728def30120b9c40b86c71d4d5b3e74f8de5022e045401482d90dba3aa40898e8d080a5b3c1798def303a5bc41068ea50a8e150c7508ea322a66022c0ec02907f2037c7518e970a82150c1738ea11d4a3a9c2fc981d304b0c9474a56f19bca1b741798def1d5214f43618083102d5b3e6f28117022a00a416c86dd1d52008c00980d12d9e37bc17280f51d455b3e011801301a2034c6f28117022a00a416c86dd1d5214f436181131d1a020c20296cf102d0b8675382e11d215b3e011801301a208341008ea51d1e1e3cae6d3773011524e751878f01ea3a3c6f7818b236d454e74f82d905b61b0c8a98e91305e37ba202d493080a3aa41ae98608db757340b74405a9260d5407f80290db6152c2a48e9f1d4a3a84b6782d907b6101474585c324b6573686a9366880b00a4a4983552d9e0b646f28117080a100474d96f12b995b3e3a686dba9260d540118029002603441928e9506ae3a5cb6786db307d5b3e1d087508dbb1b74b6754939d260d7c74a835522b947ce1b38ea9002615148f953838a6218ac009949307ee3a340c085b91d3e4e0c75085f926ce235c45b8640a707460c015801307ee0604a4998251d2e4e0c754836705c63a4ac12c35d27063aa20d2c213034a0fdc74d51c9840e47229ffc3670b861b449ff48bd9d1e080c1ed80d31d2e004c036818b01fa3a641fa8e9b3096119422b88bd105a0b74c2d55cd86c23a52a5dc53306d245aaa0ac37324054cfe36582ff1d4d490e1b99184a38b068c8ac515385fa5732854c0850652445a291c5230975257689293f687f30384072915280273a7c8548ea300263a2c10b8e8f01ca14bc10e8e8d010607fc1fc8e9300c6088c74d8365125623ac1128ea50cba25746f7855709ea211c45b80cd0c7a17d42fc8ea12382501401c8e9c92bb42a4751852f00263a2c10e8e8d010607fc1fc8e9300c6085c74780e504463a6c1b2916b22d24712009d0a91d4614bc1fc8e9300c607fc0098e8f01ca25742e18ea5044e088474d8e8d267e0d941f0808322d645248b4818b1bde471626a84cb1d4e490c74e495da1523a8c0098e8f01ca14bc1fc8e9300c607fca0a8e9b043e3a34041895d238a0fe474983591d2e42a475180131d1e14bc0729359297525768548ea300263a3c29780e526b237bc1fc895d1d2550568548ea300263a3c29780e526b237bc1fc8e9306ca0b344aec6cb2829004e8548ea30a5e0fe47498013042a086c10c8def1d1a3a9474d80e10b862572a5dd8251bdd42a685484d11bdd51aec028deea15342a48c0c4cf1d4d42a61fc8e93215251ac06e8e8f042e3a2c10d8ea504323a6c74f83e10d96170c8c0801722c951ae85483f91d2607fc74f86cb2e5a0d9474d94bb28d644b48db54bb8432088c747818b1d1521061b38840a15302c485491d59d4a473629d8e9ea1530fe474981ff044a089c10d8e8b1d3652ec74743f983fe0fe474788c3042a086c10c8def1d1a3a9474d80831d320b8c16e8e971d22037c1ad803721510fe61fc9862a1533a7c29d91c087f342a40c58e8b1d320fe416e8e91006e0874746808305c63a5c1118e9b06b6089475280dd03fe4734a598e95212a1b0c8ea8e9ea15342a4c30585581c6037c8a9ce8f118637ba854c0cb1d320ba416e8def1d2261b441888a930e23a6cc2a8e8b042e3a3ca5991531d2a0c9c85458559d320ba4c38986b1d4a61bc42a985d1d1e085499f9854b0e361bc42a8e9f28d707fc111821f044e3a2c99f946b1d4961be414986d30c5615e1ae9856b0db01dcc30586b844e086cc2e8e8eb0d31b4474f58678a7a3a7ac32c5c30981618e1798deeb0c3616474b585fa56a3a9ac2ed85901963a5c8decdef1d3611941ad80dd30163a448de8327065242a474a585ba36a3a42c2cc2e31d31615e3ab8390b0ab51b474f585381c24702c28c2230305612e1ad83691d2e3aa407d854523d151f62a8947caf8f06140b4820303663a3aa14c4191d31492603583ff0f5611e408b90970b411bd6296846f09c10bb674e846d0de90b9617282ed1d2e4ca475348c380260bce1748e9880273a7c9248ea509963a744618e93300a3a9c07880670d9611b429d84bd11b245a489288ef22c63a541bc80131d16085c90b96e90a923a8c75098251d2e0b26073875b2e21004e74998051d4e1b2c2658e9d08da4924752853b097a236489291631d2a235c86988c300260f8474c8e9b05e60be410c8e9128523a5a009c2c90026496a461c4cb300a3a9c7498ea92f8e604c46157c7b00a3a9c3ab982691873a44be388c291970bec74c46f79196) (ReplayFast.packedGroup 6 0x20c74f8061080a14ac2a4854b10963a8475288db08e6170c25d42df9d2e068474588171d26114c1f08e9b07b60b7c8ae44539d2e0b7c40b8e931d3e068474580230026114c74d88e30a5614bc89580d10f1e37bc4a58e8e91c73a5c2298e9b30aa070475481a11d1608240418e9f080a03fcc27917888a70b7cc2a88171d2600a447184533049238e74f81a11d16008c009852b0a5e034475180f50f1e37bca298e8e85bf61540e08ea9102e3a4c0d08e8b04123a7c20280ff0056033c1bf83791d363a541f0842d05be60bc22941c1902e3a4c0d08e8b04123a7c20286d10a7a238c0e08e9730aa44741f08f3f1d35070647180cf1d3e205c74986d103423a2c10480ff00260db41b88e951d3609b4c1a842d07c24ffc2dc895b223a3a9444583f910d23a8ca3d81c091c73a7c40b8e930da20684745801312b2238c45e914187c2117c74d48e39d3e14f440b8e930da2068474582090106018420288491096449446d911d22de3a5c471940b1bde005c00384c302ca45028b7c1a11d16205c7498e991d3e14f410484050106018442491250da20bbca068e90a23b3a7c29e81a11d1608242028083102e3a4c368914292b33a7c29e88171d261b440d08e8b0412020c20283db228622f674f81a11d1603fc011801301a60fe40688ea30a86150475289591d41205e74f81a11d1603fc01180290026447440b80d307f261547518e9706de47a4921920d05b215047548ea507b60b9c7508ea70d8e256240bd11d117a0684745820901063a7c202916f1d523a6417582e91d4e37bc3638816a39b150c3358658a2df020c0d08e8b0412101403081b7223a22f442390d310922304b6c8e9f01fe00a4009837d05b20f6c1df917924b604742dc8ea50b3e152c32c87f90cde3a6c2058e8f08ae0b8c2328e96917b3a7c0d08e8b004600a4009852b0a7a14ec2978ea91d4a3a8c1be96e9241a0b6406880f5117a37ba88ec1b70342447495a916ea23b49ec75181b7223a0dec8e681a11d1608240418e9f00c2101401180130a8a0344a498829125614ecc26527b836e44741bd91cd0d860684745820901063a7c03084050a5e5bc44258ea911b64756c32984ca39b0684c2a90d71d2e0b9c8b7511da39a617a229ce9f03423a2c041820901fe10148bc85c31d4a45240c28061235221a4937842d03a6114c88e8e8ea39b06dc74f81a11d16008c00986eb22de0df48e6852b0a5e0344751878f01f603d47478e971bde46f60c591bca39b06840db86eb22de0df486b86c303423a2c10480831d3e101474c82e9102e37ba8b7d6d9276a1b843d2811ca2bb004c22f4f3f86e20ddc74b8e9530aa510a179c2f31d2537261f088b98ff23a6a42dc1a11d16008c009926b01f63a6c8f483e11d2515c620290951d2a02148e04563a57a3a7217fc2ff00e50c6695d82ff800e0b1217ec85b27ed0b86c2c8e9285bf21ac8bf826d04730f8416241a19d3e08e416f8ea906e63a5c1be8e9302263a341bf8e9b06f23a54216826d30aa0bf420282e1058e1b2c74c8ea705fe37bc18c8185034246dc747882908ca22e422a431984720b7c754837d1d260b841bc8e9504da101406083731d2e0b1c3658ea706fe3a6c8fa8e9907b6044c746842d30aa004c0c082f51d225cfc232928304be3a3a170c23905be3aa41be8e9300c6044c746837f1d360de474a842d06e63a5cc2a82fd019e020c20280ff0056222c8bf8869305e45aa16fc2e1111608e416f8e9706de3a4c1b6856285c3044c746823905be3a5c1b88e9b06da3a54216836f1d2609b417e80cf080a03fc015916f10d20c640e0871923a90b7e74f85711d260b7c6f7805f02263a3411c837b1d360dd474a842d30aa0bf40608083080a03fc009853d109244e445481d305c21194747927b1d310b86c2a973f30ae0b8216fc1131d1a08e42b88e9306f63a6c1ba8e95085a3a6c4618e8f08ca6154b9f82df1d21238ec2a86d11e7e60f22b8d86730aa0bf403181131d1a020c202916b302e3a7a2b1ce9504da601a17ec2390182044c7468405004602b4106820104163a947478e9b2192230c1bd8ea91bde3a4ca668e9e84733a7c17e8ea90046004c11c80d101a65b3c74981131d1a1014368853d0ac63a3c100972c8ac7034c1c8c8c3299a37ba17ec023002608e406880d307223a6cb678e9300c6044c7468083022e101401580290ff23a9410688a71d4214dc4249125064a3a5492f91f484733a7cb678e930472457474a852b00c6044c7468083080a03fc17e8ea90a9615247528ea1041a211c436842928010bf6136852b02263a34202940b0da2224ca2188db041a15c475284730a8e3a8211cd6cf0226045c00983f921ae3a8c2a185410c2608e46f780dd238a3a3a11cce8d07f23a8c2a08ea10a863a942fc8ea911863a3c0fa80e31d2e08e417e86e48473230c7478e9307f23a8c74f86d1170a08e42b18dc88ae314ac25e439182263a3407f802911c60e4443685710a9615248e68ea48ae30e4443688e321ae044c74696cf1d2600a42b886c31d3e6094105840501fe00ac2169443305f070429a91d58bea13cc75045718056238c86b81131d1a020c202820b2d9e3a4c0318023002603442b88849113603fc01483251d2a09b489c8443062947367509401085a6092453c4f309da18643064571a3aa3a7c2978ea30ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x101407f82cd1d1e080c9ac82df11aa37bc99f973c859b05bc1658ea9102e0b9c75282fd038a0b947498e9f03423a2c03084050046230cb718def1d2e46fc16688d911b64494419831902c246da166ce9f05963aa41738ea5118637bc0d08e8b080a01840e2816f05fa205c8df9367301e3a82165c16f05ce3a9474f82e51d261b4417e81c503423a2c20282df04060e44747416f838a0b947498e9f03423a2c20282cb02de114c75486d1059a3a6c1b883771d2e3a5486c91631d46224c46d853930063a848598e9c82df033c0e282e51d260b9c7528e9f03423a2c07f80ad07f261547518e9710b60dcc1b6816f1d523a5442e86d112b9114e0e282e51d260684745840501fe0dfc1bc8e9b1d2a083c1f091fa859707141728e9305ce3a940e08e8d03423a2c20280ff0c123a8404382cb08a63aa41bf8e9b041e478a229c2cb03823a341738ea50c123a842fa81c505ca3a4c74f81a11d16101436882cd09c63a6c38c83771d290b2e06781c505ce3a940d08e8b01fe02b41fc98551d463a5c42d837306da05bc7548e9510ae237c26141c585ca3a4c1738ea51d3e004c2dc81c507f2615417e8ea31d2e033c335885b06e60db432c8ea91d2a1b449fb91e70985071674f81a11d1616e41728e9305ce3a940e08e8d01fe008c1658203041e059c7478e9b118619bc3fc8def117a3aa475086d108e607149608ea32da6252474b88d726ee434cb4b97c71d31071633780c1019e430c0e294dc8597114c0d08e8b05ca3a4c2b8816507b60b2c74d8e9f00c210148b5882d10960b9474981c11d1a1014a2193251d29212e36591b70dbb51ac753457185963a6c1738ea50ae25d4a165ce9f03423a2c1728e9300c210141f082cb102e45ac416917f0dba1b2c753949f05fe1b5c74846dd880a0b948a18e928daf0bdc6f7457185ca3a4c74f84050da2450c229c2e71d4a0704746802b010e3a842a3845285970b9c75281c11d1a00ac06782cb010e115e75084538c1213ca165c2e51d2606847458061080a45ac8bf82cb1d520de48fa8e9485973a7c20286d105950b961738ea505ca0dd474a837d1d520214202836f1d2e61540d08e8b00c20dec74d820f10962394261892b10e62124460916b10b2033c07f801308a63a3c232845711aa2544b9e82e91bdd115e10785b90cb2196c124816508ad130e0e08e8d1d3e17d4304895f1d41114e17283751d2a0214202836f1d2e61540d08e8b00c20dec74d820f109623941be8ea9019e0b9c75281c11d1a3a7c22985b90cde22f48618ea10bea257a229c2e506de3a5cc2a81a11d160dec74d820f06ea3a5404280c105ce3a9420280ff002623540c2915685cb0b9c75281c11d1a046c08c81a11d16101407f80291bca0bf426182e51d521b7440b82d907b645e410788b885cb114c1728def1d3e6164c0444c388a60b9c75282fd03823a3474f81a11d1610142dc84c302c615c475482e51bde062c747866f117a3a8404396f08ae3068474584c302c6114c2a682e71d4a0bf40e08e8d023604640308405004600a40098de50dba205c2a582d91256034441487f90f9a5b742058e9105c60ba4c1980fc8987114c1738ea505fa0704746811b02320684745840501fe00a46f284c31bde230c747820305ca3aa436e881705b20f6c8a442e585ca3a7a261ce9f03423a2c2dc845305ce3a9417e81c11d1a101407f80290ae2130c101820f1d1e3a6c33788bd1d421fe447180c305ce3a9433781c11d1a046c08c8029002637943fb87ab0dae0b64a14825e8daf3aa474f845305ce3a9417e80290dae3a9cc0d932922a63a5a471ce9f0ff23aa401195cc917b151cbd5457185ce3a940e08e8d0056004c04380031d4201c42a3860909d620cc32c84f511ea4d1a261c0612292212c8d883db11b6002416c86c31291114e1738ea505fa070474681a11d160184202802300263a8c96085431d1e034410180f51bde062c22985b90cd619643048ea1010e24ac414949288a73a7c202884485fb008c00980d307f203442a18ea285cf0bf474982e730aa6182173c1c11d1a114c17383db00520bf4749837b05b24c9474a80850d86068474582111d3e018420291aa85cf0bf4749845306f6068474582111d3e170c20280ff05ce45e40428b751d290b9e74f985521ae22f474b82e71d51114e17e8e931d3e008c00984530986034c1fc98551d463a5c921836f1d5222f4173c6c705ce3a9a261ce9b1d3e03fc0d08e8b08a6496c42c82fd1d2608442e18061080a45e4c1b8e9506ea205a229c2fd1d26068474582111d3e170c20283db30b23a5c74c985505d20b746f78e91006e01cc41985712382236c36191c285fb130c74b8e9f12b23aa436882fd03423a2c009845311c622f217ece9f03423a2c07f836d06e23a5474d83e105fa496a4acc4c31d2e068474582111d3e170c20280ff00260dcc86b881722f2238e1ed9140902f00a404298248fc31b4416f44c3b0aa114e0d08e8b04223a7c2e1840500520b7c36886cb1d523a9c229808523a63a52229c1a11d1610141088e991d3e170c0e08e8d023203fc46a9179030a0f6c3f0946485bf4b34b9584c283830b7c0e08ea9102e3a4c0d08e8b0412020c74f840501fe008c009837321ae114c068920301ee03ec6f78e8f1d46062c297898f22923724752445383823aa40d08e8b0412) (ReplayFast.packedGroup 6 0x1429d82df040e3a3c3c7982b0632002494b889285bf001406982ed1bde017c16f82cb05fa3a8a0d4c16f002606a4c0f817a85fb46fc001982a859b05bc00982cc800b001474f41b3807260aa0d2c16f002606140bd83f31d3100160b78013034a02dc00281b30b720b360d4817c834b069474982fd1d460b2c166835905da37bcc2a941287d70f6c0b78013030a0584c214375830a05bc00985b902c60faa0d9c00500d20dd429a81b31d410dd617e8ea3059a0694749835930aa0b7c165c6cb230106ce17e8ea30026454417e8ea3059a0694749835905da37bcc2a94cd1d5246041bc86cb1d2a458c449913b11b620a425f80092575001617e8ea3059a0694749835905da37bcc2a8e8b1d320b2c36183751d52504c84c853b1d423a9405886730366001474d8ef5219100161f0975f111e44ec869882927e6001495d41b385fa3a8c33985b9218a22f430181b303f642d21bac2ed1bde0b340d28e9306b26154a6642cb9d160b340d28e9306b20bb46f7985500be0b2c75486d10a7a1f844f99121228624ac0038165289d0b2e74582fd1d460b340d28e9306b20bb46f783810026460437586cb13e652e484c89751d423a9405883751d2a458c89d8829257a0b2a1bad7612962009c3b792352c090bf616681a51d260d641768def30aa004cb6982fd0a5e3aa4a0986c30d963a9c1ba8e9506f203440348e8b07f214e40438ea10e2652c229cc05f125645ac8e091bf105245fc00391b702ca0b121fcc20f0a723a6a1bac1a51d260bb46f782cd2da63aa417e83751d360dfc1fc8539250a3a2a29cc2113099101630281ca87f30694749826d010a14bc1768def059a0d64c2a805f02de004c495916b237e20a48bf85b9236e0b140c2816507d50dd60d28e9304da021429782ed1bde0b341ac985500be05bc0098375125645ac8df882922fe16e48db82c5030a0f841f5c17d1d150dd629782ed1bde0b340d28e9306b261540b78013041e3a2c1ba82c5112644ec41492bb236e00240c2817d0b724a5a1bac20f1d160b34c2a83db301906960d2837d1d520b341ba8ea326d63a7a1bac1a506ea3a541be8ea9059a61541768def256a3a9c3ab980b1d224a741b78719114a3a84416942d0ac50696035801307d63a8c8a88ea11d3e0fac751806b002606949058ea4834b0fac751806b23020b34c2a82ed1bde004c06885451d521b1c1ae9099034a3a621f5c06b059a0bb46f78013256a3a9c06883eb1d3e4ca475485710a96152416c8ea51d420f6c29c98290b861b6c9b3800511b620ccc1543eb9d4e3a7c361852b05da37bc166875b30aa004c9948ea90a9615247528ea122c245a446d88ef1066463c4b791b70cb63a3c0c2825e86df0d5cc1041a5834a084474542cd9d2e0b341b74391b08a3a3a172d27d30550b3617082cd0d963a7a166c2ed1bde0b34034806b1d160b947498e9f07220fac4f083e11d363a641778e9104ca00dc039882911a244ec20282c71d5202e48ea43eb859a0bb46f7806b1d260b941ed83eb1d220bbc74c43ebaf5200dc8d943919d320b3403586eb297a0bbc1eb8e16859b0b841c88ea905da37bc009836707d603441668e9f0a7a504a1f5c36705da37bc29583eb28263a7a1f5c2ed05ca37ba1c8c2ed1bde004c0d083731d4603441fc85491d3e3a848b088d9224a0fac01b8e9105b63a4c8b191a51d290bce1ae916a85db609c1798ea301ea230c747806700263a7c1c882ed1d521514068837d06f20dfc7498e951d36458c8bf88a5296660f2176ce9f05e63a8cc028ea70eae604c26382ec872303d4c028ea700ce004c36586c71d263aa41be918485e70bccc028ea70dae3a2c1c88e9f06b214bc365918f11de45a48bf92648daf0d64c2a98051d4e230c74782031d3e14bcbad45c18a9250521c8c8c31d1e05bc32e97e71d490bfe297924085fb3a7c74982fd1d22170475496d326521b7217ec35900ca0fe4295816f0026605475485490a963a84752808708e60bf4b968849125645ac3659125105245a475384bb305a0f6c17f86d685fb05bc009820704223a3c74588c305fa37bc9b388d911b6449441991b705fe06141c845c186b20e042a48ea10a963a9404383f90a56033c009936d1bde00dca3391c1040e3a3a2b8c3811d521524750854b1d4a11cc043826300ca0fe4295816f00260af413b827f1d223a541ab83290ae242a4424916b27161d6c44d9169265a12ec25e871b305a17042dd85c312723a2c21586de8ae3033c00992270a730844109897289c7062cc1444c3a5463a9222bc03708a7034c0394405a2762344a05801726550e461ed817a86df232c75342fd82de004c2dc82e7834605f2172c0dd1d1e0b940d98e9885cb0fe4751801301ba456474742cdb0aa3a5c1fc8ea306e60dbc1b68ea91d263a5436491631126236c74f932b08da0b2e2628e9c838b081c9c041a181f6490a058ce8f1bde062c0d088b9016202dc03581c18dd23a4a0d0c01303420dcc90641a19d1e37bc74b81c11d261fe46f781a123790706a2988b883430df41bf8e9328a63a6a0b7c02b1d3e0704746816f0a5614ec29a84571d4905be0e08e8d03423a2c20280ff0046004c1738ea5038a05bc1658ea9102e152c06882cd1d461e3c90c80f51d1e3a5c6f7818b28ed0b360b782e71d4a205c17e81c505ca3a4c74f81a11d16)) (q (ReplayFast.packedGroup 6 0x138e3ee818f10c625aa261c69d0dc111861ce87272471115e3c685a887f70a9cbb143f38e5a0d4a1f8c43d08622d1a0bcc65702f10fae015802102a50e46035837d2b310dd62a393748683159c85e43199f063c640c48e6c85e70854bc042ed84424782175c3bb027e4c02170c72b0d7d0b7e68584311ab90b36601843318fd0b2e262976484ff1a2450b4277856605441eb41e78e5a4eaa0e0c7a70f3e10220d4c72b0556541a0d2c531042624aa0b7c37f266d05a607182f281fb14c406d84f90bf206f4438886d11ca20ec26f8009011d02e63f381fc816b087cb6440b181ca4a1a009c0532d7d001605880051d26004c74d835b30c1004e00280131d25001674c80b106ca3a6c1b38ea9000a02f48f98ea3034a3a2c1768def01fa3a3c0c580b9016a034c0b48e91006e46d4417883310f223d43fc8ea50cba25bca3e915482d302c41ac82ef1d2d03f6058800501ee3a5c1ad8e9b06ae3a541ae8ea906b23a4c05c81a51d163a7c07e8829309e610207ec00501ee3a5c05883591d2660ccc1f40b181fa3a7c0d28e8b000a0bb4297853d0a763a8c3c78ea901623a9207ec1691d2603f4009c0050182004c74c83f508bd05a600981691d22099400280c101fa05bc414913b24be0b120b7c1691d220bb46f7803707e105a60d28e8b000a02f41768def02de05a40c58e8f0f1e06a441481b31d3a0704449917f11b6079c04280871d2a5e6475041e785da37bc00281a51d16062c747878f01a6017c8b583751d3e4974c1541c1800a069474582ed1bde05a40c58e8f0f1e06a441481c1058a0fac0b282df1d3d07061768def000e60aa0d4c0fd05da37bc0d28e8b02d2062c747800501a6017c0b78de5227606a449583eb0412084416291f51d1a3a941318e9526f643ac0f383410fe106a60428083001e3a547469475058905a60d48e9701fa0694745800505da37bc0e081690422080c7528e8f0f1e3a7cb69975282d305a400241c1834a3a2c00280d305da37bc042808301663a547469475112106a607e81a51d16001406982ed1bde03dc747820311220f6c0d48085010660620d4c1a51d16001407b8e8f040605a606982ed1bde017c88a40fd834a3a2c00280d305da37bc74d820f01fa3a5c07b8e8f03160704c3080fd800a034c1768def00be06947458e9b041e05a48b5917f125620a407e8e9307c20c6207ec0fd034a3a2c74d820f05da37bc02f800501a605a4495882903523a7413f8031006e3a4413b8005018202f41768def02de0b6436196bf1d42426474f427f834a3a2c74d820f05da37bc02f800501a605a4495882907e506a61768def007206a20b4c0fd1d3606947458005017a05bc04280870006003c74a8ea102d23a4413c962b1d3a06a4414913b0472602c74941a9800a034c1768def02de004c0d980710f1e0e420b4c381034a3a2c74d820f000a034c1768def051605a4747878f04fe3a4c1f081a9060a132474e427f800a3a6c0b48e8f0f1e0bb46f7800301a63a641758ea70eb601cc41888a908c105a61768def01063a3400181a51d1605bc009818b30764a9207ec1a51d163a6c107800501a602f41768def02de0f6c1658e93059a0214043800d1d2a3a8413f82e11d3a58ac74880fd0f1e3a3c0c5816881fb021c750800501063a34006800307b6069474582ed0a9a616407e83f3105221549f985b91d3e496c75283f98cde22f21f9c2ed1bde0fc6229800482d305a489691b485c30b34006800307b60694745820f000a034c1768def05c23a5c07b8e8f03164e4403842e1859a020c74680851d2a00341ed81a51d1600141768def02de004c170878f1d1e1194c1d919285c300140698e9905c220c445482eb1d4e1d6c1c6832721d10b8617681b31bdd0b361ed81a51d16083c00280d305da37bc02f892b22d620a4439885905c20b340d98e9c85c30694745820f000a0bb46f7816f00263a8c3c780fb1d1e3a5c8e584651d1a60ec8bd42cd834a3a2c10782ed1bde001406980bd02de379474c83f107f60b34c0e8e90859b09dc99942cb834a3a2c74d820f000a034c1768def0dd20f6c0d28e8b1d36083c00280d305da37bc0c58e8f01ee3a5c74f85390006003c94692ba835300e40d991c11052003c89d82c4834b001406982ed1bde017c0b78013059a16e40d280f71d1e06a446882e1059661142718e991d260fdc74d8e9f040a0d94a6042e1800a61240d242cb85c23a4c0d4913b05960f6c8fa8e95122e00140d280f71d1e03ec75182cd0b72034c1768def234a3a44947949f309202d41b38e9b1d521fe475282fd8cba18fa170d81f059706941708e9f0352234400281a501ee3a3c07d8ea3059a16e406982ed1bde05bc297935526ce13047548ea10d861b2c753876d1d2a0d7c4228207098506a60d282e1105200140d280f71d1e03ec75182cd0b72034c1768def0ba23a7c752852f040e46dc16f818506ca3a649c18e9a834b3a7c74b81a91d260d6416685b9034a20a4468913b05fa0b2c1638017097d0bf616685b9034a20a44688e9703523a4c1ac82ed000a44ec0b78ea301fa14bc25d8017058a0f6c9158e98834b0bb46f7800501a605bc00981a5234205ea0d2c2ed1bde3a5c0d48e93059a16e400280d3017a05bc6f283db0fa60bf475285d508ae01cc8db8e910072069486793331d390bf61ac82ed1bde) (q (ReplayFast.packedGroup 6 0x3ad4924535589fa00fc23682ff2f4a1242291d7db0022148a0e2c65d03894d4e29e84c08e8714cc1ae87590e851b6e2e186daa6a3136cae151918a5a13e42ab9191012122eeb09952288b3082c22c842d117621a40df4f998f72429275ac7ab1d63167c2ce802e91973ac44658eb509fa3e621a0c72d06814d36a3188d2a67f11dc25284eca67314cc3ac855aa66f083cbe4532d8d1a1ccc489445791f2115a194c7d912c6250479f83290e3d48ee3db87332b1e4ad491d8f3f12d25cfc41180e70eb9146e28d91ea971b560421c8b8c862f09b41af8316a6530844b41531780e647a401a8004a1d343a488f8408a5931524276520fa4064b2494f51df8106477a0e2c52d01ca07149075311843e4aa286dc35901be436cb8c52d781be50c495e471d89ee1c7295ad53b25ae57ba588d07f2c2240a2471c8e316a210d458841f5a56a07d2973d0d522f54b3601a80dd031a01c295ad40f223547c6042835722d5473e93380392b6d3b2604280811d9115b64dc91f126cd1496406861f0ada1e2429280ed239d0ade3958709056e0a8c9e452a58f52164c2ca967325bd4a8e2449587095d473e29291cf0a3d149e050872d0a4d4a7615582e0a52f1f3432194aca52b15443b252918dfe46aa93dc46d10b50a5e407887f052d484e155839d2bee484c8ea835296534acc1a542b78d724bac15b86c095af0a6c154802e825304a493d8a82825304a40958c12952f23e49ce4a7594ea2ca4095812918a929d656b8a7502662a5a947cf0b0ec63d2a946c7a7077e55f2943c56d0f1149f61208235169149ee93d8b43025e299293dc13302522a7a938cd6b0862345a932c21f112147f61b2836120152e362208b5295cb0e548fe4a7194e235845c6823515c9497e15594eea4bb1c2c15595f6a4af35ac21c8c6ca48b17449569314a487335c920c43d16951e763d1879d0f525bba916c11530a1489e3d387a30f524e3c5ba91d30dc5073e0e78610a4331ec49385181840246024b9c20112e5484e39195ac84730d9411c520d8a766192905c0852edd434601490d0a35746ac413486f841621ba4dcc53513711bd627b86f49d531cb475452038a5e499a447c401111d130e3e784c2a3f70c9cbfb51c5842e4712173c21705cd1276311849ca3e71074bdd46b58e4a4a5213ec27d0d693fa606f8fe8a3d300ccbab5145833e45128f3c7cf2cdd28262a093108843108450451e383aa4ce24a8c80912a1478630b92e68fe307b43f8481783c6205a8ecc7cb2f29446e10e911aa3ab03bcbd1464b8b2e192a8e1c3bf2d6146f62999662a3671c24ad850d1803a43428d5ceff2ccd46963d993daa343201cb005193a9220c228c5c0eb23d54616075948885db1824176510780aa441a8c0c0d72f8545ee104974ea2f30d64c114405865a5d420f5c221021a07ac202516f8f4252da8aec2132749454e0a68141293145269f088bd104d29c6538823704822d82538ca711579450e24494e0a1c3438488751418f6e1f6a896c4672a1d44aea8f87dca24b15fc9745121870a1cec3af511d8aa219942338764a22b0e042a68764a1d71a1cabb86ed2a8212ba55bc727156d43662248feea1af1a1c34895fc92a7080c236804310ee21cc8b48859102a24ac17f895305821a4439d86d4a17b059427150b38e461c24bc450a98f5e4eb2851d18b213d426613c91d2a0a7194494850478afe1ee43ed95cb12c625844b588f9120624a498e8d950b92295432f80430406061c09a80e510a248b27f7c3ad21f518fe386863e9e7f4da43ec4efb8b024e742fe811f2c993aa62528ea78e1a53ea752c70d12413a8e095936494471ebca1a478591fe288a126ce9f0ada1c94406824d04aa4b8c3fd950d0f0a1f349a4490b8b96064c432890a9d4304ac88946d78f621b5a74fc80d0c3e569a74ed0471daa0cb48294e699fde39a274dd1d902f507360e6860e8c9f193cb5b4e998f9a5aea74bc5730be53a5628b92f69d271c2cbc24e91894a4bfa747c0f704bd3a3639186ba9d173f3c7ae818b1c9d39de805842d203939d61bd82d88fbf1f7c3f54e6d851646226f7c3b72c4d37961d689549b9314bc2ac4c7f807e123cb9b808e9797018402f81928f1f01943c741c183821b8a5a3c5d12d892c06aa98c7495ff05342da95de931f14bc9ac4771840609123b4c7710ed21faa4b9c18d2935257e2e8913692bb1e9c1df83bd279251024adc129025e2d524acc70d216d25463e486470e9a1fea490c4a52ed11e2e3de890312421e2a472c8e5160210c457f48e58876484a471c443086e2f2a0e7c1c9039e088430548d59cee13e473a48cb9d623e2a461c01f0052055245ec37b24e522e606095a891370f3c9a845298a521864279852091271f243ff4891a48a1ffa447c22324ad21c63538075287a124a42ec53726a5216ec15852f2875212e0438efa90934bac15a82e0908b04340e5481d809e562240bc10d042a072a3f8c0eb0fc3013c05247938a92501a3c7d7e50a7a20723b6c03f01ae075c9a681bc8eaf1c9c9e8471b883a5a6a38cc227104d1ba697586bc8dc315443ae46df925e22bc3c986aa8dbb1c9440690a28daf203498b46bf8e4e0aa4aa34399900e0e64bc6463fadda572497593c92b65180eb5483d68ae34e8435e44af89121aa220ac4af29150f561db8415028e0f522b1c2d729e1) (ReplayFast.packedGroup 6 0x27924cfc3e52846197c51b86fd1dda047c98e890110ca23dc481857f13060614011801b02aa074c0348067284201ac745805d07b61f040b293251c3a063c75785c91ed610ec06e822f0066023429d93b688c73bb408f806900ce01ac74584071cd227941f08463031d262e37e942307ca031c062806900ce4a2c4f2845f13ee112473447778692586237ec1852846031405e825f0eee1bf42ef8a428dfb508c32f8777146e1bf408f898b02ca1fd44f2498b845625660c7964f10c11dde37e811f04560f943bb89590f761f6c4b58863031e05944bdc43113d9256606280bd030a48123bbc0c5017a061412f85df0dfa047c32f87f50eed254e1458a331362462415a8a308eef4e0c4ec950b13ad1bf606280bd030a097c88683d30cde19fc3d188908cbf061406280bd0cbe179c12f465fa8460f94035806900ce3bb4a1085d90bce053c09382411e7a197c52181650b86279452784070fee507a32fc069024e090479e94210cbe1fd49c187db12d624a44ec899f0b86443a32fc16528dd0f9e0a797650f520f4a1f2c3e7143e0f9437e8a150cbe1bac38a870d1442283c343958f1e9a1dda32fce1707ce0f9406380bd00d6019cbe5865e8feb1f34a0f477780d6019c4b18969125e208c3558f090ebd1c3e2a68a508dfb0f9c1f280c7017a01ac03387050cbe0c241d182a71c2d0f9e1f386fd1429197e1f2806b00ce0c1a223c72725ed0f9e389844707ca01ac033830706120e741f3806b16210f9e4d783e70dde283c157865e888f111c4e98a4707ca01a403584070fea507a223c3e707ca01ac03384470dd61bbc1838309141e0e741578952888f0f944bd806b00d2019c02e84470ff21c4c18487730e1e0b0c83d907920e23e1c73882110b8614ec07091be8e1f01ac814444787ca1c4c03580692f0d0f9e510880b07ca1c3c71087e287cb0f9450f86fd142a0f9c50084470f7a1ddc09385ed0bde179c510898b13fa1f5c4b188f9270a4ee44d2477787ca287c37e8a151efa0f9450f80670e26256450786870eee59e426b477792b2283c1f28a1f0e260f9c500909f12c623e43dc8447100e01ac033854d0ad227e4abb90a713fa439414587b1140e0c1430b877692b30f9450f871307ce280484f896311f21c8c9d0925f216e254e4d7865f887e2702223c3e5143e1bac77f8a150cbe049c22385e91442385c3778a0f0e46129c4ac465f87ca287c3758eff142a0f9c500880700ce15cc2f684d714421bbc50791b32b3e4c249d086850e620e7447e8a1b135e24ec38f830f13cd111e7be865b07ce28044fe857f07ca287c3758eff142a201c3ea86ef0be6283c20c841d2366274cb8989c087cf0f9450f85e30bbe17942ec8a21024e3bd44c589fd07ce23fc4b587db0fba1edc3758eff14290f9e1f28a1f0bc628844ee8a072906580cbe98483138226941f386eb1dfe28543778a0f0e4625621f3c9dd140e520c241858107ca287c2f18a210f9601a43ee896307ce18aca2385d725fe1ea450d930d141d0f9e4b5892912c6243ca4185810bf63bec32f84f70c4e27e21f2c3e707ca3c04510844712a627743228a07024e17942ec87dd131627f44b1896b21c223e44878929134a4e749b894c7023e06dc4fc86272d29254e7808a21088e28043dc87d912d624a44b0890307ca0f9c54b864312a6164430b81271f46531c4c58e1713f2443c2518a2e952f28043dc80c9018a281c32c85870bde179c2e4898b13fa552c8c681651382047cbe889d28ef31ccc3ae44478de228543e48f5687cb0f9c1f28a21088e28043e58a970de21de21f2c5ed07c9111e2dc83e70f72427c4b0896b120624a422381270bde179c4c589fd0afe17240b289d30826291a223c7d507ce196c77a84471f4f107470b47799eae2852223c98b088e385c88787791dc93e8e2f58953824e288450087b90fb225844818969126e258c47c897b00ba27f42f9857f26ca572c6ca818521c617242e38a55040603942a7895303be090a54bc9dd140e17942ef8ef50bb2262c3ee8ee513fa258c08f8a9687cf0f9c7beca211e03107c70b43e787ce285438283e7142a1f247ab862b00d6019c372941b0dce1cc45078685288e28043dc90a71e023cfa7abc06b0dd61bcca0d8a0e87cf0f9c7a6c733143528be2db8779829e2692223c65b0be50f9e36187530192031c3a887b70de21f644b48823126e258c47c897b00d201741f385e5140217bc09386e10bd627f498e8d9500863bd42238fa7099e3d32223cd950b8628bc369868f21ad0f9e3db86f10fb22584458862b12f601a4033898b274a20248ed87fb100228043e6844713a6059487d8fa707ce38ac7cb83b105f6133c17a84b71efa3e8c7ab80e70ef14e964c587b70de21f644b188f90c56031405e812704be4e94500862d140e28ec8f084d9297e286a9d2c0c500461f2c4ee85d90ff6281c4fe87e7273a5f4c08f89a503a207da9d0c483094e36544fe53918d0e1bb435453858ae6019c2f785e7131627f42bf9385138204bca9394caa70b188440687b30dba42a44fc9577141d4e0e3dc87bb13b14e061bb879ca6eb1ca4256862328b9046e08d95baa6db1ccc38e875ca6d71174bf653698056008cbe892592ec54d6627c8946a4932dd41a5504f96ea0d32765d04f1d9e039c765504f81b2036c82743ff8e524e120bac3ff02ea)))) (q (q (ReplayFast.packedGroup 6 0x3d042438700890b0f9412e81af0eba25643fb899b0dce28dc0968123025e273c20989e505861efc4c180c500d601a4033805d0bbe290c2bf8165090a3d8479c8e19096e45647b180e10e021a441d789aa890b09740d7875d12b21fdc4cd8a370dce04bc4e7841313ca177c52181650afe196c1f2812d02460b0c3df8983018a01a402e82c10bb63d0c48585cb22b219bc4828f911f2623e4070853122aa1c042428d948bb709740d7875d12b21fdc4cd8a370dce04bc4e7841313ca0b040b2857f07ca04b409182c30f7e260c062806900ba12dc36786cb102620ac2ed982b257626247a591591f41262617d84cf1eed176e20989e5032621846f289f68587260c035806900ce01740c68187048208f41178e231c32049c16082c30bbe176c52149599e0209723aecf0114b11b9e12e8f010dce08ac3fb825d07ca01ac03480670046006c4cd8241024e177c521875d031605944f2841302b25c047008e0b1dca1b443658e131c220bec70187f908ca381a3aeca3707ca1b9c3fb899b0482049c2ef8a430afe1ef403580690eba1534267857314ba4c7447e88f71046240c2e589590da21b1c7b3495988ce1d823aeca3707ca1b9c3fb899b0482049c2ef8a430afe1ef4231822b0eba23dc48185c90c5620249eb475d8bbe4c7452146e78fee1b9c09385df0bda266c51b8a430eba27940b289588ebb1b9c093825d0bda26441f246e787ca196c3ae87f70dce09724c0c43b29a91b9e70b841f0be5118e1f2846308622682357c7a90b6d06be12e86e7035e3c0452d41af84ba3c043738705035e01ac52b87c9283506be4c489990d5e262437385ed0bce290c51b81af0afe1fdc4cd8905018a26044f287c102ca17243e488090c562242357c98900d61b9c38294bd0fee019c49788f9133e049c2f685e71336290c51b857f2aee28a42b384d709061abc2d5828b023e04bc1eb89ce933f262432d899980d61b9c38294bd07ca10f421d87f71c2e097420f85f3136e26b44cac2a725bd262637383e50ebb178c7fb46e78e0a262477f806b0dca1fdc1f287c90dce1a14a0e875d132a28f42ef9447024e1fe431582412dea572c3dd89de8ebb01ac372873107ca1fdc3e486e70eba266452085df288e049c3fc862b04825bd4ae587bb13c51d7637987dd12c625a449788230eb9262603587050dca1cc484f89691046258c4978eff0f925074373868507ca26243ae843113dd26264c483e48ebb019c37986a92de61d724c8c4131cdd262621889f4930b1edc4c249878e66307a4c2c7331e7d25d61ce897492ef18b4a63497580d6019cb2e43f381420fca3fbcfa704b91fd605680708dfb4e5c2d74463887a0f9212ec25d08c61a963fb83e484bb09741f285eb086227aa130c5c3214509761f294231fee118c1f287f704ba17bc093425d87ca2934231806900ce0974130822b04761a942f281b50dfa047c88946a58fea2612130c25d0d4a01a4035916f0cb629342d18463284609844c291a50be5098612e865b0bca385c9ea941f0f6a572c1308ff100d23cf42e1947084bb0f9412e89750bca25ea4bac97504ba196c1f28463018a02f4035806900ce25dc12f89871e7a3fc47e78e370f7642741f095cb12da14ec10888c5288a11a24bac25d07ca2934231822b04761bf42f287f78862262237ec06900ce26444e489a9028a06d212ec65b0b46508c03480670b72427c2bf896311f216a408f825d045606d42f9425d8afe427c4b188f90b523654021811f12d624a42dc865b149a168c2319423018a02f403480670fee199437e979b105617cc89481b504ba074c94081350202040c75781e51e5d210619d83a28fef4e0cae54777840e091237ec06900ce38742e18e6a88c7118c70b465f8872271a231d42307ca197c37e84630eee1fdc3fa89d68fef25f40348067284201ac745909d12d225ac4b68823125223143fb853b1082177c4ee8127145a09043178f3d1c6e19941f080e1133e11a2420d4210a7618ac4be81850046006c776815500d201ac0338e8b0be628ac40493d70b8615342b984cf1c3a3cf451a8f8701ba08bc4ba88410ec11fde0348067213a25ac494896112061eec0c28a4f0fee17cc515864302ca28b42c385c88fef177c88281268eef0f9423186fd1dda047c03480670cbe508c0358777149e1fdc20389a48fef1bf403380690eee293c1f284630cbe3bb408f94230fee507c4d2c9a50bbe049c9779104934b06142f993830c861f6c8c68a3912c2276c2bf816527751dde0c280230cbe006c37e8eed02aa508c3bb85f30c56118c08f806b10124f5c2b389a5076e3a624d2c809004e006c01293830fb646344b188f9134a369498e8a38934b03144c5c7a111211dde31584630dfa3bb408f806900ce50840358e8b288e1ddc3e585d70afa16a447f896b213a1f7437586cb0dce27823bbc06b00d245bc97e44638dfa3bb408f806900ce50840358e8b0cbe1ecc0c2942307ca28dc4c583cd08c6049c2f982411e7a38dc3bb862b0a760844a239571130601ac034857d22de16a44f2890107c223142349387133f0d6429c47779dda047c882892511f24e744ee8a4a88c7202432f86fd1dda0614011801b02aa18843d987eb2846197c51b86fd1dda047c2ef8a43263a240443281850046006c0aa862113160f341f2806b0eee07e4231899f1d32) (q (ReplayFast.packedGroup 6 0x4564335800f03163f5429d8fda801f01ac0338e590a76394a006c3e500d601a40068f61020a0904093800f0a7614bc7b2866b1ec5003e035806900ce003470c825d07ca041411e87f70046090409385e7031a3ba444d8f4f006e01cc41988f51056220441488d1003605641e1822f058602cc3db87db12d2208c4b188f902463d8c2ad86f11ece448417d91c11eb6003c1c382928247179c03580691ec2133c26285731ece3d7c3789267263a28d2082c2c307ca02cc3db87db12d6218c4b4882300d601a4033800d1c323d8423181d30fee031405e805d00363ce40c7825f22b219bc01a865b1ec63d94c1580e10a5e20a4415883322aa20dc47a84f50ab61bc421d808d22423ab48ef91851e5902ce035806900ce003470c8f61035e1fdc06280bd00ba27cc08280b31e72258c4b5825f22b219bc47c88630bbe179c7b18f65031e28fc51980e10a5e16ec01a81231dde1c0423685a6820b06bc035806900ce003470c8f6107ca0b0c3fb825d0046090411e822f031a049c77485df0bce226c51f8a331e9e427c3dc857f006e25848c68073120620a42e489172e1902ce0d782c30fee031405e80690046006c84f909d147e27842ec85df0e7228cc12f8159139a04bc773400d801a06bc1f2843113e100361f282c308c6097403480670f6e1f6c4b58863001a08ac12081270166388c0c886d10d96047c7158e29099e0bec70184651012387c3fc93d681670f940068241024e179c2ef822f047a08ac12e82c30f6e1f6c4b4882312c624bc3fb806900460634059836704de00dc01c81051de2226c7a841058bbe01a436786cb0a5e12e415f86ad020a26cc1558a3c84df049c2f385df07ca118c0e9806900e620ac4198837110223d4177976d04de12142e6853b097228e432196e1099e3e922e6c7f704ba01a4011801b1de2226c0ac8f5107864dfa242c1270bbe0b0c1f287b70fb625a441180bd00d2006c19380a709ea159c15f8f910a66581c2ae43678f6e1f6c4b08903231a28ac25c86350b990bbe16187f704ba01a4011801b0dde1b2c77881590786226c7a8826505310afe36884b92c0e28e452085732dc109be0348eb30d9614bc75c84cf1d6d02ce09385e705860f943db87db12d2208c23181d30fee01a4011801b016609bc039882b106620dc44088f5057e0bbc1b380051d66056436886cb07863ae4a6a84cf2c0e156c75b436780e620ac41b976c85df0b0c1f287b70fb625a4411846303a601a47a88eab0da21b2c04681052c0e156a15fc25d0bce09bc039882b106e118c0e987f707ca01a4011889b000a0bbc040808d1dd60e0c8e0426f8fee09740348023006e00cc002889b1d5502ce23181270c42179c16183e50f6e1f6c4b4882312c623e449781af01661b3c365826f0006001c01b80390d5a0afc21c843b224216bc4d88a35138e254c4ba42bf85861f543fb825d00d201748b591bf22fe0b141ed84232e3628c42bf85aa84df049c2f384630c4202cc36585df05861edc3ed8961120601cc414882b1066245c44088f504de47044be897f25e215fc31e85c884df049c2f3825d05860f943db87db12d2208c3fb806900460d6415f843908764484149855b020a226c1778eea820b3d4c2678f548167118c3fb825d018e02f403480231bce3bc444d81e91ea23cc401b808323820d641af83671ee63dbc7cb87691081003616183e50f6e1f6c4b5886312d2208c23181d30fee031405e806900ba006c0c78193006a00347a1825f22b219bc32d8f911f260384298982b22aa20a4415883309ea20dc47a855b0de210ec04691211d66477c8c28f30801b097416183e50f6e1f6c4b58863031e064c01a846303a61fdc06280bd00d2019c013801b0d9e1b2c24285db04be4564a68865b001a3e8426b80e10a5e60ac8aa882b09ea20dc25a97770876023475c400d818a1fdc05e825d05861edc3ed896b10c6064c0c780350d961b3c24285db04be19bc8ac896112c6118c034805d099200347cf8f8d0a7611b417d8f7706b24aec06f882911a2477c9338f350b76079413889551d6e0414040880e801b03143fb80bd05860f943db87db12d6218c0c9818f006a1b2c36784850bb6097c32d866f0cee45644b0890312d2208c034801b01c214bcc159155105220ac41984f511a244a447a855b22421d7446586e7230a09bcc29863726ce11cc00680b28c6f01a402e8f9b23be3cca137c08701063cca059c03505860f943ed896311f2258423181d300ba02cc407826f087204e440f85a51b29003601a800d14aa048cc29863714591d76064802709d91b9e06480c700d2183ca8188ca8bb70b0c3ea87f7019201a40138f4b099e13247a38f410a5e11b442d85b90be6196c8aa84f509ee3d14b7084ea890b00d408f82c30fb6258423181d30fee031405e80690b46179c70b825f07863d2c26784c91e8e5d94c15857d1056207c894810502710b0e23181af0fee09741f280c5017a01ac034875d12b2266c16185e70bb2385c312814f024e097c52184132ada09044f281b702ca575c79c8f4314961b2c2c897151e950b0e3fb825d035e1d744ac899b07ca031c06280bd00d6019c3738a37025e04b409189cf08262794161848504be176c0c48e3307c2117c71c45db930601ac034806700ba3ce470a8f4305821b2c7a582fb0e1a133c2648fe914ae) (ReplayFast.packedGroup 6 0xa0a006c617260500263999606800f001c3fb86a4800f001c2ef8009001a001c2f3825d02ca003ca198022801f0b0c0d780070bbe006c4b188f9001a003c0c3931c8047275c20989c6801f09741f280070bce00340598165001e275c209865e801f0034059815f02ca0b0c3dc825d035e001c2ef801b12c62584007805d0afe444c0c4812f025a02f401180fd04e208e444580690192204c25b80c5018e019c012842b064a3982064c41312f101a611c888b076a0d94034806712aa1a1c36686c50d9e523c06440fd84ba06bc00680070bbe02f401183e50586003c00d896112c625b446280b302ca444c096812f031215fc0af87b900d2019c21d846908620d6413882c5111622041da829312aa1b3436286cf01931e2c72496a2818b1a3c4aa40bd858602cc889812f137502ce00385df001101ae3a887fa804728fc209942480371f6c84f87b7147d001e007800d07ca0b0c0d787f7018a02f4093825f0482001c2a6801b0bb2008c08f8665124e4bbc4b291411465008e0118665124a249c47c89650fba42743658a3313c2277439c8a492c06273200dc00707ca049c12080c50fee02f412f800d05861f5423180c90be60414165800900461644035400787ca049c12080c50fee02f412f800d05861f542318007020a006c011c067221238f200dc2c3024e0f94120800700120984006400992f60f92003c01b07ca049c12080c50fee02f412f800f001a0b0c0d780670b7217640038e411c7a38ec29784c91c8a1b2c51984c111ae569445b812f139a1ce44f087bb02c2444432095ca800f16e400d83e5024e090406287f7017a097c006846303a603240c48a4d000e21fc44088d110ce20ac8f480091e0e40047ff8ec126ce07a48018fad280e082408380b2801317642dc87f704ba008cc158009006e009c782889b1f89009e29784ba800f00340c485d90b720f940938241018a1fdc05e825f001e0974011802701fa005c003826510b63c1c44d8fc681fb003c09380c50fee02f412f83e50482006c2ec800d0312009c12e802301fa09bc44d8f071e0614bc26481230d963c2a137cfc70a5e048c7e186cb09923f2a091c5d90b720b0c0d791650dfa28ca07ec00f13020f92013c7f704ba0f940118f05113626047e2401b87ca049c12080c50fee02f412f800f001a0b0c3ea846304ba019c011801b004e38f4800818903663c1441581051102176444d81591f8a0f0c4c0402787ca0b0c12e80670906135c37587dd12d624a44318961024e090406287f7017a097c007800d0faa118c0e980271c82065408f8101008603f490188d311ae220486981230b4a4414097925b0f760bd4138843b052638c2091d12907ca10e409c40fd8192031403385b90b8617cc72190df2ec9009e236848307ca049c12080c50fee02f412f800d05861f5423180c9031200e401385f3020a5d94783859110b601ae32c85c31dc9009e01c846d07ca0b0c033848309ae1bac3ee896b1252049c12085b910b61992007c00d05861f5423187f707ca031405e806b00ce003c093825f04823f5471981891dfa009c7ec80fd1fa600e4236885b0b7204162f9814f1c2d03f606287f7017a097c03580671c663f5416187d504ba008c26485b52d963f742f9889b078616e47e0803730620fbc42d882b0dde005c4408298804f03143fb80bd04be01ac7ea8127058615342628fd3004e20a446880fd0f6e4bca07ed4b5241a428a013c0c50fee02f412f806b098a3f4c0338e331bd2118c06480c723d24af475e8fcd03e61df42bd8a0925560e8a007c00d058606bc3fb80c500d6177c00784cf22b219ac2b9802703163f541378fda804f01ac0338e531cb639642e18a3f0de22902007c00d001e118c31085e70bbe196c16181af07ca01ac03380fd0456061c117818b1ca6009c31585c32a2e28fc5158a410f0a048a013c06700d6003407e818b0fee097401185e7030e380444d8e470036056472b8de307ca08f400784630c42196c16180c9004e396433687eb020a3954c08806b00ce06bc23186211cb219b43f58e5508423974729865b0aae23bc4799169119a22a448e82ef144e0bfc2868e5085df01ac0338e53058609743db86c70fb6396c4b184c905f625047288e4d08da0114248835d0eb20dbc9698740820b01ac0338e53020a155c47788ed22d2237cba0936713721edc0b2918d0826275a15fc6f11309041605e806b00ce009c00d84f509ee13e4728933b1be503f6006800f08c6179c32d82c30fee09741f2806b004603f413782bf031204147ec8efd01c2226c7e0803722aa60ac27a88291066234447a855b0eba3f5c9b38163010e5d048e087b70de20e1439d8f3e820b196c0e980c900d6009c33790391e22078c0f68fb71d8e0824083803323d2455441484f509f2219c0829036857f01ac0338e330cde3962137c00d001e179c2ef865b07ca0b0c0d7825d0422170c51f8a2b0f6e1f6c4b1896111f222c4091812f1392104c4ec96fd13d9048e9ce863b123645a493384bb0b0616aa07ec65b03a603240358067004e40c47298fd5031219bc787903303c607b41088fb51d8a041c01991e901fa4554414902f09ea219c082c4eb016717d40de400f80d6019c00780b30a5e14c47299033031619bc7ea40b380d6019c72b9031031614ec7ec866f2071003e3fb80c500d6))) (q (ReplayFast.packedGroup 6 0x30c41fd843517ad28de21c8c5a946b10f45be4a3388862f5a518c58f0bad193e7a48547039d18462cb864e839f164430b81cf021a1842517c45d08b61592516c43d168928ae3d885bb123915962b2857701a123962418d9482a3239421e8443086e2ee20a1c151028522d64068725116928a64cc85b68383070416b86eb0e8a1b92513c43d163928862188cee93cf2d742218bd487ab10cc66841c183820f5437986ef1ae21bcc377843918e20fec21d8bf28c03126401741c18c0207041ea89e713dd286e21c8c5293df1bcc50d94e893cf1bac16b94bd23ce1f4c209840d13de279a50dc6f32a49283e2208b62940f10e455f41c187aa1bcc37781c1141e11045034a0f87aa1bbc37981c11b862e6c6b883d50de61bbc84f896311f210e463897d1023e053c98e8dae940f31c41fd844317e527c62a5837301a107060e083d50de61104a8283fb213507060e083d50c021bcc16b87d116c610e45038b2693cf0b5c37589e7060d18061ea86f30c0207d24c4d55718a507d64f88439086230820e0c3d50de607043e882d7083227dcb3886eb00fe0c1c3678b27131210fc58741c18fa20b5c20c89f72ce21bac03f830713125f5c0e094a1074642e407d81f493e333742198c3493cb10e462e41f588321bac03f830703ea279437341f5883210340ce81f493cb016426b425584aa05ba1eac9e50bbe0f520a1c143005d27964f88d6b13ca10f45ca49f18de2283c4f28b91088231ac1fd89f0941f27941ea85ef141e286c50fc9e316b9286e4f283d50bde283c50ac43929e9283e16b87d1140f0edc2098409140e10320e0c7d10381281e111817d021644320e0c37106e607024fbc3bf2db527964fb89e51b7e427c4b188f92c8e31b4be884132e0e047c98e8daa93cb1bc44f24a01aa9a31324fbc3d513ee28042f38d3c94030f544fb85e713fb10c467949f9951e10e455c49f793f218044fb8c2f298a352a4fbc60113ed27e61ea89f90bde2ae24fcc60113f210e454749f98bde0f561ea92708c031f449ea83b70dd65f449b484132ec60b5c3008409081a479cb5c43d587aa1d3437897d107f65d8c300967117e210d4a53474d8e9a27de21c843118351d363a68cd693eb10d45ea49f188862fc24f1c43d088230ba1eac9e3172a2d2c5c48b930de22e44b3887d105ae2d744f883b708260fec2068b0921d20f54187825b14da09047f049f188662c824f7c1770d9d279e2b1967105ae1f4403c807d0dce1024206845b25091d362198c2e8ac71d342b143d58dd601fc1ea89e693db042c20649e793ce05c401749eba3865aea4f3c2cf053a0c1a1eac2ad07a927966b38431294d278e21b924293c3490c21994f493bf08dcbea49dd93225d9238bc725250d140638b850093b71c94962461f8c3e42ea1b3c62706cd276632c889093af136c9c641b98372575a4e9d7550ff9273e994818e939b089caee845e856716dc01285950b260acc150802e9393200410c9298938f41c4769907b20f23e1c08290689383030c06682569377195406849b78bf215b205ec0bd1bf613dc27e8df893670d5c80549b1ad82074432494ac835f06bc0fd49af847e4462461d11521e502e64618890816b02e444880b50ffd26b6b6197329357053cbe846db8422040436d49a992f618dc06880ef2571230e10f95e682eb230c1eb4007800e05d24d2c0072991268600394fc933f001c75a499b800e3ac245dc0071175266600391069323001c9524989800e2b5a4c2c00715c90ade00382b69307001c9464981800e454a126c007049925fe003920692fb001c57f46e9800e1ba24aec00712b9180e00386029093001c4244375800e0dd24bdc00727d525e6003949892eb001c8a84013800e004a4b2c00726652566003962a8343001c0d0416f800e05ba4a9c0072fdd247600396b49217001c97548f3800e5d6246ac0072e11226e00392e290b7001cb71463f800e18fa325c0070c95210600396ac8fef001cb5f478b800e5aca3c2c0071bdd1d7600392e48e83001cb544739800e5a822b0c0070ac11bf6003969e8dcf001cb52455f800e157a367c0072ce51b3600393c88d8b001c9e946af800e47ba356c00726ed1a9600393428d1f001c9bc4397800e0e5a32fc007259518de00392e08c6b001c9604601800e49622edc0072191173600390ae81a3001c0684575800e15d2017c007005d16ee00390968a1b1cb4a42448f8c5a428a242c6432e4a5a3c3074463a3da0972217c28b274510ae34387bd2ce9108610f845e87cb0c341c093ca876b1bcc1374387890655143324377900e42b43cc839d07e64f2c13c836f864a474c1bb87fc86cf028495581fb09b2180218ac72d01420d42177c82325361d7a165c68909b6160424493512aee4ec447e842f2ab10b1626d930e8587001c3e6940324d61fea14cc4db09121604a4188fd11ee24ec486967f2c5217ea141c0070f9220249ef8951295a1cc41bf954327d509c6014963e84df56fca944261a10e42142fc8fbc84bb190c9984239800e59f20d7d6cd03f9049e10a81e304ad048e01e833104ce02348b98314820b170c90740fd800e052cb5540c9901a5672063c10b02f90316b57817c817b23546fa40b3807249ea034c46d091d019e2bf8de480bb0ebc4aa40258d5e0f5a011c14f25be1ea4bb2401ba1a64742007c1610426) (q (ReplayFast.packedGroup 6 0x71e54b81c70c26105c52d461395fe071a2cfcc290a5310c460a41c78dd62ce439191a1038e48e44bf88070ae6469c324897b02a1071e59c8723038e18fc00e86bb1451129669c8d40838f1bac4038b390e464684252863f073200ac27690a90c52316c2cf8653038e184a252c7230ad224842528e91246a314434c852896732a5c52dc29f0dde28f651e8a5a964310c469e4b09800e1eec3db8b390882301a38bc7b70e2d1aee3758b20882f1c8c3128417094e1aec3d28b0912152c86157884096231e9c1dc83bb0d9a4bfa585c581273d2bfe57f84a7161e2bea57fca9714661bbc4f34a3394662c2c21d8b5e946710f45194ae5992a10f459c43e7829e0f9c1e98a41895212643a049dd829e277214eca2f055a0a745204ad78c22165c9de95d2952f001c37589f6945f0f441ec814b0e810b7637587cf0d3e28bc37282dd0dd6130e26193b501fa0f5a520c0fd0e820f4a517c6eb09864ed407e83d2945728ac21d8431176128ae63b8435176528a6bf591fb17462e924fbc74522921b924c1c983179d266e29f915c930710d4667495d886a33320bac3b902e9254e41393e1044e5c2a45dcbb3051e324a3c2c7230eff0abc4208e8d0f4e583a38bc7b90f7632ba35cc4ad0d711b062188ce68d67201c39392128d071e141a642a5854a16ea323c08909b64b522eac643262252b22ccc2af0e3515e607795928acb324c2188c808a3726c40e186431121117622e843108762f2222ecbdb086a33721ffc2af07fd102e6b184311a1d10060ab800485d3203438b42c38afe09fa158c7b3054e1074bfc922707a10a7e885843b14810706b358c9282e710c4617407b92f21b8a003c0070382129c5ca81c1000e0b0c14f82b105d2129c587807b02e50ba634b967114550b0e0e08007094e2c3c03d86eb2bf605ca0fec10b2f2101ee25387cd0dd61c8c4038bc512ba57dcb1c8a2f0aca5b7411287fe800f07045718ad70382001c03d82c3000e070437581fd08b61004395953f172a1cac4048a5708b615d437582e888032b5c0e0800700f605ca0fec6eb0382001c03d880915ae1f344e982d30ffa0dcc1828079018252b4490866f0cce132c35e8b951452029c0fe42e989961b041cd80d10c8e0ba433b8a2285d31a0c9eb851b06a1001e17487d5000e17ca16dd585060901ee4048a570f9a1bac5e297e30af20342003c1c115ae106400382b1053e01ec161c2ab02e75fac590407b8f9a1bac391880712ba2a5c0b889f708160b6c5179308800f070437589210f9a0ba40b980070f4a01fc5728419060e0b4c167840116c605c43d796ef05861acc22e807b0b3204ec3f083508b330074a7b811d230a0d4222ed0b929ee04ec0a842c3972a0b0a200c6eb0c7e1b3439582c3874603ec26b40078dd601fc20c8307059e2d8c1698ae50f5e5e1435e87ab0956001c23c899b218e42e4a7b407b873601ec18541738e460b0c3a48bc5100e10643e686eb1d1a5ffc3d380d108ba05ca0fec1fd15f50fdeb4c81548587201c375877f05861e02174c1c118d62b5c20082e9055e0aac59042e983822b8c0e086eb05d2116c22e83f70e5654fc1a68c6d073626ea1fbc40118d62b5c59042e9880231ac0e08ad70bbe0fdc24d84ab0dce1f342ea8bf108224bec3f282e905c62c8457f834c880307042cc84ab09361b9c4a98bd7117605dc2008b109177254c0e085990956126c37387af130631b439586b325fa447cb4488ba98db548431f498392a6117422d86eb0caa034403e86c107365faa4a9c1c10b3212ac24d86e70f9a1754b6e89528bab1f343d781770c7e242c3f295710baa1ffa4a9c1c115ae31ac2cc84ab0936254c37387cd08220b8c16782d317e21f94bf58325069916660e08b952fd50fde2cc86eb130605dc1fb84010dd201e418349838b32117422d86eb0d7a5da43d292fd0caa034403e86c12712135a360c30b07ea0c122ccc7cd0b3205dc31f87e50ba21ffa2ccc7cd0dd61b04158829f2dba1e9c4c186e72f7a1f943ff85990c9a585a360c6bd0d821e9c3f28bf098d70704403936b23b22f1462dc0d117e70e848594bf18f9a104416989d28af325fc2bc930897af0aacbf54bc588b61d2cb7f4bc3895a5ef25d5c6450d052c3e1578b0e8d731894375872926ea5da40a086b8972b1cac7534b938d0a54da5b1c6eb0f4e0efc36686bc964357a43788baa87931f6c4b188f9115e54cc1e44b1189561bac366890b0546447c1444b0f8dd6050e35e85710d321a6c0a14a298f4e1e7c485810b08211aee00e84b30d761ae637596d50f5e1ae43d2879f14512c260a0976495ff1bac5ba830495cb01fc20c830a95c70abcbb14ad783821bacac64a978dd61b3448586b884775cd411a823b15c51e16ac9834e8d771bac36086bb0966242a2e6c5cd0d321e12489c68d1225295e3e6845d0c921ffa292c8b50e4a295c29249e7949a279a52ed3c72dae532a527ca5d149e30c252ec4391755296e5eb843519b12966be6922114af1cc49f34a55887a2dca527c43319b1293621e843b1611292e21e8a6c949310dc5ae4a479aba10f45c44a43886233fa520c43519ad28fe21e8b7a93eb4f540a841c1838227d421c843118360fec21d8bc293eb335c2198c2f07f627d251cd70702a1070651c86ef038210e4a8983fb147b10c421d8bc494731bbc0e08cd90866) (ReplayFast.packedGroup 6 0x2ad4502893f875a379446ac58b04c91f6e67e8aa10de315fc378474199de33c454f85870de30594b1882828dd32f3c5de8be121b229f2188c61b038f1f242cb8ba2823710743a088d481731fa43d59699023501f603e831103ea0c440e380b9000e1bac37886e90bd61bcc52782a32f0a3aa45ca86850d32120c36690d10fb610e464a8d3f1aae1eec1d3888b8b024ec23edcc4f180e444463146f3835228a2374c00706221f5421180b90dd628a42c2c2ab054606a45ca872b0c520e5416c960c862302e403e86eb17ae0c442c2960f18b611722c2c31101720abc3758bd707ae047c587807d148e24fc3dd8b95090654545bb843d1a850c4605c86eb17ae1bc4188960f18b628f437580b917ae0abc1eb8311027e583c37486cd1216316c189c2d1051242ac37243118de202e415786eb17ae0f5c08f892105722c3c003831114662e542418ae50f760c4c2ef8a07213e258c47c8d9514aa34fa205c43d14dd0c4e37887db12c625ac47c89290b5e369c5688d7d13be2dca188c1a902a104b668e86ef1a2d02e603e80b903ea04b42f385df000e01f405c9271025a4fa422e82a706260c4464c431380fa02e4003812d27d210c46438d2119f2340c84e86890afe258c4aa88f9074a592a05cc31308161614096888b23e6179c2ef86f3000e1594379812d0b0a188400386eb0f761f6c4b1896111f222c44818761154a33cc67f81650afe4c742e4811f0f92202431580b91125222e379829e825b04b4003807d11163264524c431190d291e03e800727dd222e00386f30aca04b6096888b148e01f4524845c949b120c1b34a49a3e607d2523c07d169d222e189812d0de616148f9829e8b0b1bcc2c1c88b248504b609685830b0a1bbc03e8d1d0dde10c46b8458580fa160c0968d1708622f222c1c12d0817529c37886f32ff504b603e812d03ea04b4189c6f30e990b7e4b589290872090462697d50cc23104315872d01422b5c974858118c10b760368306858f565c3d5412d80fa291c163845d05be1eec938840b025a0b74188ccdd1aea35446a1909d0d1215fc6f2896285bb1f5484e843112c625ac67c8aab1a0623e449482411b2a55dc33284832a8a4372096c2a70d861eec03e80070dd61f3c16e869f0e62474c18a8a4919ba2afc6ba8d331a860eb484e86890912258c4b08de511f2250445885850b0616bcb24812d06220c4c212946107d1292684e843112c625ac67c8aab19d623e44949105091218aca418ad71a0d0b7e0a789912eca12a424c86fd054e1172163ca470f761bac379829f054e18043ed896111620b7c16387bb0fb625ac49489611162258c47c876119ae33cc5528cff0482365433297d5090615348798ce48ec31eec21883ad1572352c69e857f02ca37941f687c90d0a56f2163c2c71b750b7e37987bb0faa001c523829f0fb625ac49489691046258c473807d0dd61f3c16e869f05be1cc415391d3062a191c2188aa52c5e4372323c2a7062a35a46968551298e1d84315838115ae4f043238d5485bf1bcc16f4601932a008c9e783b909521802523c07d14922d3c3dd86f31116291c3ed896312d623e4431892916961bcc375843d1a7a2ae4a7c812b0cca0654a6185ae949301f42ec8a490c46128c5a787bb0de6291c3ed896b10c62da45368b5d16f605941208ae114992da63dd86f30fb625ac431843d08862ae46a594f917aa0594570c18f023e0aca524c07d0f761f6c4b58929169e1bcc5248b69087a34b2524c6f3148e5f54ab594f8911710c452442c795c2357486c8d0a84cb22c40b290fb07da09941b282c71116204c3498589103d31ae40489510f92190c24281c31121316e15182eb0d9a212246ac8d5005208e215cc2af17ae10741e842a5829e008cbb282b90549306e3268ad697b72f6c61a4bf18c86254440493df0e9e25ea5edd4c51aa12f5e3d383b907761b34b0a4b0f894e2c3a5e4cd6b0dde35c25d8c02b09d9071e5d886f1146a071c5e2c1a915f52ec603e94e900fa54925d1c64d2e0a4c52249c11f0019006600c88cf09252d8e315976a96731f3cbe085d70bca5b0a588d28325ba476a54bc43d166d071e03e81c6946b54c42209582940f28d46a649ef940e2a520e3c9ef13c105ce62c84391a9501f60e3807d02e62a5c584c625029e0acc2548499054e1bf254bc1c702e62a5c03e80070dd6201c90c82da95ff134418446bb86b25c621cfc35925ad01f60e386eb00fa1c9c1ce86ba80fb01f40b981c7000e1bac1ce82a72ff24254268830480fb071c3758aff02e601f423091f3073e5fe43a38b75064a00a44798a3a95ff05cc0e386eb14b71c9c1ce82a706a65fe43d98b75244e1b941eb876f1d29278e11282230ffd05ce0e380070faa1bac0b98781873a1c9c0d482ab0c511aee403878882e72a5c35d81730dde1c7ea898c3082e705cc60d46bb8d761bbc35fc43326311aee219843919ad18a6bbe909506990e7e04e86be80fb18a40e386eb073e1c9c03e94db054e105a314c6eb000e071c39391ab100e56e431482db873a1c9c16d97f88c531bac0e386b30e4e46ac40395b916121f6c4b18941125e0e743c087310732001c3ea829b0d060b64186977d051653cc5c68b25294a1c7c4f1868d17210b6e84a82a705b5184e21c8c4e882f413c182429b803e0a6cb7c413d856e0ad4588813d07ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3eec0af816323d25b440de40d7813e1bcc4fb80d68c8f0e7439393a312660a2c398830b021313443c140d78f76027c3ea842300fa1c142f387dd12c222c44b18941125e0b5431281d30c8e0e9ca3f8439086610fc38d874d1f0e5a2c34493d927464b6450b8045078e0a3423881091e36206440a886d10724d2c7dd81e303d23fe476980d70119191e04f87d5084601f438285e70fba25ac49489691046258c4a0892f05aa189460f8a290e9a1a249ec93a309060a2c1a8871b1f0e191c61481651509191e32389ef150e4474546464782ca191c62e471bae4626b2323cc3b2c5e315a261c4311505109621f8bb2881b136c6aa4351862a1c84955432f94fe2edc5f590d9178d0b5604f87d505aa1c142f9832f08c22bea197c09f05aa1f54211815700fa1c1478d8a93178a1f744b1892f0faa108c0ab8f1b16e24e8c1e387d5084617cc6f68afb29d253cc1da850d17190c4e5ae8a6d04822e2216ac09f00fa1c143ea84230bce096c7fc86c3178a29c403e81750fba258421c84412bc22d5c5ae89a3134e2cb45338f990d120a44158c3a711aa285a0bac147162e2a1411b8c2c828f10f4a768b1e823752a4516840c813f027c03e811b02a22c0c2cc93d50e360a7c515828b2751046e04f841d0f6606a415391f305624efc98d971d2642160c5a781470f521e9c1da8b0f0e5a046c382807f0bde125c91384d7090228241a8409f813e01f42128b03088a10840ba841315c65d8c886829f0516047c9d190a5126a1e349cc4175813e1094581828300fa1c1418987cf0d3e28ac3dd87d712c625040e985b9078642949b7828b02ea130c4a0832f05a905d614587cf0d3e16e41e186c3087610c40ba84c38e62130a222c9ab029e264451597650f76120c9b7829f055e1ce2212c09f02a10c4e189829e8843260c21d97f088131becafd409f813e10241fd81a905061f3c52384211aba324c84e896312d225ac473882312521c1444a869f0e62474c3a386471ad5108652389df013e074c1fd82a7064e0a0c3e785b9078601f438288950d3e1cc43278a652a520b56361892f12824f649d1967f2c9201142378267052621fc44288d12276111425f91630852109481a8fbf21020b542104a6580fa2d4c1378ba2948f027c20482a703520a0c3e7807d08621f744b58929148e342c55282410e0a1a7c327874719ca5f5468b4a4780fa10c43ee896b1252258c4a0892f13be027c2048327050616e41e186c3070e4f649d18705112a1cc40ba48958f9e1c1434f82a7098505d602296492cfe099c237829310fe2254468913b233612fc8b1835720e240d4171905c813f0a9c4ef8175013e2d3c37f874693bf1764141493f927e10f42188a64813f4c845bb81a90b0601f41da8b0f0e5a027c52387dd12d20bbc39894f08813177c141c07d050610223e8c44314f51ba659684431765124e5e8844316ad0a0e1fd82a703520a0c36187d5092617ca300c68916190e1e218807d1a1a2d4c554826f260a09041c38ce88927180403e8a9d0fae25844818963128224bc2c18b7727b24e8c96c8689090601141f8840d0dd224fc54d90a10fa2124c4ef4a9b98ee10dc596493f94ce10dc54d47d18fae25ac431896112c6059485e8191046e017c49f8b3e8dd32d6c21b8cd4881b52a466843f1887a10c45a48b2b168a2994850927d07e2124c85e428380fa0a0c204c15116061ba43e883b705ae104c8868409081a04fcb5c46e982a228ac54e87d712c6258447c88b100460a7c37d8697055e5854241873900ce1ba421a8ccf1b2a3342374c6e91b2a2f42033c43b08621ba46ca8bbe80472a743eb89611162258c515815126de429434484830516008c5a68067086a333c5868cd080cf1ba45e8806717712d360a88a9d26de120c852828b00461a243eb89611162258c515843b08621ba45df8b0d8afe5c5c9864b038fb62f6421a8cda8fb710ec2188bc687ff1bec1ff4761887610f45838afd160a42742bf965e8e832f3c2218b548de31a8c21d843d160e2c0c9d78b04894b12945ec844316c1129621d843d16190a0e3d9850d07f62a745b481a900fa179c5de87d712c625a44b0890f1046240c3a092710b0618842528c6b05061bc42188d2c8507160c54e87d712c2240c45889691046258c4878705050610c43b08c928507320467f87db16c60a0a3a0ca9d0d121d0254ec7b90f7657842188c7c8e8301f43eb896312d22584487882312062f243108c6b094a450c3788431191659ec6f246f198f22a7467186f119d512963108c6b169a1d0421884a50c560a0a3a0c74118f52f26587914326412ef603e8c850f761f5c4b1896111622d4c3828ba322861d8468a4ba39a6210c46744b5399ee10c46a04b0f961e333421b8b5296ef2d2c5b9ccdb086e2d825b4c6ff08c12d3667c84311a852d2e21e843116992c3e21e843116810ac637f82b081371cb404d94e2838f18640e3470f87021c3a04fc72d054e4efc98d83b90c9e49a404f91968c9f0c541f98395064905760e784ed019a05743274a5b85aa0e541814747aff2296c3a383248bab1ea42ea972495c311e455ac05709692a8631b81f6949f474c3724a47854e2dd4171922486271bec34b961509360abc5eb83d7062603f24fbc6ff13ed25764ae8bcc940b0114132469d8d3a587a217c42f0e35277e3dd8d4719a6) (ReplayFast.packedGroup 6 0x104187815f167601040af8cbf01ae331418791992cf227720afc30f0082057c54b815f061e035c03e89a688ab10f42188b2a888b10f421d8afc82bf057c03e8b090889057e0af830f0082102e21c843d1625057e1878041038228a402080d70e2e01f43eb8963128224bc9d1868927b20a2c241835102be10e4603415f80fa035c38b87d712c624bc9ec86890872010406b871700fa1f5c4b4882312c625040af8bfb0e264db4605430f8082035c38b807d0fae25ac4948963125e2a6464a8c97191e324c9af93a327b20114187840b0bce3242205c48313ba2cb464b89410b4608dc2218665091e2ecca04873d2bc50c3e3eb8963125e324c9d1828b27b225a441189410faa2fe445d951b090632541a88c8b26da3264118c727073a1c4c3144143855e22541e840418082050c25382a5172a28a2116cc1f150a2e946078165061e3e1c48c90448287010406b807d0bce050c1168231088a050c116807d01ae01042f38a290463189438b87d712c624bc4b487d50e362c24211840b04621d343eb8961116225a4411893712c6250449793a30d124f6496c828b008a0d441588617094a0e9cad7828d08660f1ca3f858b0b1248ec40d88c108aa0c6455f4455a1f642f41028454894b2a14612816526da3e1c3898c34856330c455d8a130561102e6a68d4b185210cc91d8d5106331c4c323422d8286179c02080d70e2e01f43eb89611ad235bc5818687143a353cb458d610c4a22c403e87d516121c6c2118c1f1f0e0e9cad78713099e13548c483ed0b1616246ba8f83136a38720a1c041028608b4514807d088908ce24189dc845b050c2f380410c4a035c38b807d0fae258c49787d50e362c24211822d0463120c9ec874c845b059c03e87d712d6218c4b4893712c62504497822d0c2e12e43a6862527464f6496c8045295e059411e8f87023e133c26a85b72ee63e0418c8e1d0afa12dcc15942b10520ec41d7880e845b10c421c8c1c82cf10e429441438fb60104584919880830104090c70d094e2e5451482af0285010606b871700fa048402081670816124c4f387d712d224dc25c861712d6218c4b0890312c6250449793a327b24b6414580450906179c11887d10fae25a449b84b90c2e25ac4318961120608cc11642318462299a205c1670082035c03e89a713cd05d621e843b160d059e25280418242035c38b807d0fae25ac4318961120625a449b8963128224bc2058617008205d49d193d925b2059c0228483135612e42f397f5045b08c4220822d185a047c850800d185526ae61483f188822d5a0bac07d01ae0484205804113c1059e3ea807d01ae0484205804108461c5c3eb8969126e185c4b18941125e4e8c9ec92d9008a10e41f884b90bce096c0ba8ff9099e13547fa8e3730a607fc0b381811e790fc621c8a2680831c5c3eb8969126e185c4b58863054e4f3c0bf83f1023612e44d58b5d157228440b285e704b60c4c6ae8f37217a3cf47a5819321c2010417d84cf2fe618cc8e049ab854e1c5c3eb8963128224bc9d193d925b2120c02285e7127e08ce3eb8969126e12e430b896b10c625844818231045a047c1eb800d074a50ac21b858719a508b60b290bd032208b411991c0846305945ad90a116b2003408f90bd032208fc11891c08c3b379491d43f1854e1c5c30e89a714964f3c0bf87d712c2240c0b285e704b60c4c7a584c907e1269e38b87d712c2240c4b1892f27b2120c2f383f090934894534473d8e26296416d423d82ca42f40c8822f047a470225cc68d0e7a12e4369461d887a10c45a246178d1a1cfc529440b964a035c38b807d0fae258448182a7279e05fc2058b4b157a5a2c2f3825b14e235847a590bd2142132408f800d1ab1102e5bf843d1a9d048606b8a35024228ca132c7d712d6218c4b0890302ca42f42e58191047a11b4380412181ae1c5c03e87d712c624bc4b089a713e60a9c503840b16be2aec5098d6727464f640228617023e04841eb83a504c9185e85e82370bce357a205c07d01ae1c5c3eb896312c222c44d38a07120624d420586170c3a10f4424440b854e24bc9ec8483004a047c2f3823b217a102a4d3cb99087a35ba4d1cbd1087e30a24c7cbe9001236fa152c2af0549260e4038ab687cb4ad41f282be92fb10e4548493595d236f486c8d12923305fc0c0802901960c7a46acd2f0d6a5de4b2a484997162df453790a1170909de9e7884905c21e9c13b4313862655bca7c8d5c85731c3415c48958e1a2f5a442c809175521fe0739338880b035420242fd8a620bf22dec0e50b791ce606e898e854b1ce415245d58f461752230c71308c121c61b890b89097202452b459387fa48b224ec593093920562d8897c8e03017c3804037806e21c23c5c06510951d1e10689188e43038cc1c40b1840e02c217ec20705f916f6103977089c71e2c51741638872350455e971f1a9d035e04f86f3013e0b5438280d702be01f40b18a290faa108c38285e70c4a1c6c7c381c10e0a179c3ee896b1252258c4a0892f12c225a434493d92746191c241828b06a210e41e295e1192232646478c8b103e16f4a634163813e0b5438280d726c2057e3ea842300fa179c3ee896b1252307caf68bf917fe2a0460182412c7630042c8815f2eca120c253936f1809057e7fc87dd12d6218c0e9811f03da078c27181951da6)) (q (ReplayFast.packedGroup 6 0x3c1d283b1075e0f5c08f819084cb01f40af828304fe42744b088b1126908be0c981390afe08b484e896311f201f4a15822f074a0abcb2541918afe059484e896b10c6258c47c87bb0b56064401c8264801f1eec0b2909d12c2240c2e4853b116225a4411896321f625541f6800f089a1a4c34a915f2e5a0e243af422f82be01f4117927104ff1eec249909c8327427409c822d12c623e43898193047b2394139419380fa010484e896b10c608b43dd816512c2240c09c857f0b92528c29d862b0e26064c750828312c608f43008b90847b1c4c3dd816502be42744b08903027215fc2e4862b294614ec4b58863008201f43ea868d032617cc389909d12c62504230852513ce3a8484e8961116243644b195bf1681064e3a987d50be63a5c40681928273057c84e8961116243641168283008201f409c8cf9045e33d209cc7d50082057c1168713050617cc74b846102721c8c187843d08762c1209cc80d0ea6059484e896b10c6258448187bb00fa04e42e585c90a7618ac0c98a5500fa50ac1d2876117c5064e32d816527ae08ac12590bd0326060401a8fa11f2a0b9209cd09d12c6250403e8791058604e43788be2827342744b088b10f2a1eeca3f858b21b20f0c4b1894100fa074c67990a526de4b6450287bb02ca42744b088b10f2a0fb41608969126e12e487d844d28fe16242c5896b10c6258c4a090a526de4b64022823d1032214c09c422d82be1f54211848f0afe130c116827f0de642744b187bb08722a3c3448de5150509fe84e8969126e01f416a827f0e1a0ca47c3897d0f761a34399942b07be1b5213fc07d05aa42744b48823087a09fc3bc854d0c2509fe548827f15d1184e84e89691046258c4a0868d00124f3450b84d914ee2a3c53081e72b7e2a1a16acaf3152a0e9ca15422d89861f54211815f008201f40b2861305aa1c147c385f30c4208b2309d09d0872258445890d900fa30841178c1c8987123c3ea842302be010403e87130be63a5c23090790c2610e42614613a13a25ac4318961120601f4750816529463e1c7ca80650a5e05fc9939721123203fc7dd906522724112247c7d50846057c020807d091e0b5438285f30c4208b47c381650c51123e0af804100fa123c309862988722a22309ca1b0c2608be0b2909d12c222c486c896b10c625a441189370f761a3430b84b900124ad439982bf0ef21b541c4806305824e2c8cd822f113242f40c9882d006a60aa247c7d5008217cc2308ba685871c94187852484e71c8c85b415fabc201f43eb896311f201040af8c8d1532323c139809f282e2fe2139c15f191e0104646857f2bc201f43eb8969104624dc64a868d28560b0c64c92b50e660afc3bc82730daa039c89f848e858701f40af8c8f008232342bf8c9528560e9454c95e10fae258c47c93b9165a1c4c1618493192618761578723094b583c420449392c218044b142c382be0af65fc82b1886631da0afd5e100fa1f5c4b1894111f201040af809f05aa0ac469b8ab3185204bc379843f02e616bc36f8bd10d1256fc241828b06a234a2158c04102be0b54382809f0de60ac45588a8505862ae2158c7d500fa108c2f9862102ca3e1c116c181264e5c8cb98415fabc201f43eb8969104624dc4b1894102be08b46a68d510d1a185c95a8733279a0afc3bc86d326ce039c46c88a906560e2a116c22d02be578403e87d712c623e402082b1055e0af415b8d3e857b1c3415789212bc21f5c4b4882312c6250447c868d057a2ac455f8aaf08a34db46ca42bd8d1a1c3415786a3078657843eb8969104624dc4b188f902ca114439982bf052a1b541c090071eaa0af40cd8305099615c2228c2af1a860ade44a964a856301f43eb8963056234fc6b3857f0d12379466c42b180fa1f5c4b48823126e258c34682b705624ad439982bf0ef21b5407382c108a234f42bf8de5091f0cac44b44518fae25a449b868d0e661b5403188230ef20afc07392b50972258445890a524765cec2288fee856301f43eb89631a8615fc6f28cdc845b057caf0807d0fae25a4411893712c6250402087d508460ac41948f8700c208b46a68ab3140630a46a88617279a0afc3bc81610a5a039c21f9118845b0594116432982fe06049939137005200ac08b80cb019a0c94453875120e90ac63eb8969126e258c4a0870d09aa0ac469b8d4d156630a46a88d4b2b7e1a3439993cd2a9615b436942b18fae25a449b8963128225841168329091e4294344936f25b20a2c02282b10e660afc36a83812f61123e69e94c5185d0ca65ed8d42852b1a3430b92b50e660afc3bc82670652039c1c588a305290ade346807d15622afc55c857f0c3908b65588a85157e15fc1d395f31575057eaf0807d0fae258c020871302be11842b9822d056e1c8c85b8483061e124c47c8d950e810c3e3d992f8856f1c4c0af84610ae608b440695e100fa1f5c4b189410082123c346830f1a6e352cadf82b6861f0104af0822d061e123e03e87d712c6250469f8d672b7e4dbc24188d4861f578403e87d712c60104346830f1a7a15fc6f28cd6861f01f401142b79a521c949628524845b203402087d5084601f415b822d13450ade542843f14f508b60b28f87030244dcb9180cb019a3c6c4bd895b0459057e0208a3a82431c4c35982eb056d035e38595f6815302a452e40418242) (q (ReplayFast.packedGroup 6 0x4c820c9c807088d058e03e8163013e057c13989fd00fa027c84e87bb0212258c4a082c10012177c0c94109821225a20c9c4310f764dbc344909d12d624a44b4882312c625044978193068233e49b68ce0868336bc6be962f1b4d0cbe46d889c82c3063c0ca866502c2614a141c39d0e4e1c4c40395d1126509ce15387bb1a7a34fc34487d712c625a4497894110464f6424183511a4e04249b68d4282130a9c1ce97f90e4e1c4c49990950e620424182423d8e260b6a0b1ca2900fa00240af816314021eec3eb896b1252258c4a0892f27b210e454494f30d121eec16085df1872312c12097d50cca26242a6871d073a56d20b1c7bb0fae258c4a0892f0faa108c69e8c270d124f649d1844109060a2c5aa83511a4e177c3dd87d712c624bc9ec8c27074e1a244aa847127460a2c022828d13fe27ec4b5892912d2208c2dc8d3b0866058c361870520e2191c25f8d4311a6235c37094c72faa204c45b9727040e163432041638faa34fc91d82311a85057e2ec80088273195c4dd4041941e30d2004c04100123212020c00902c658b40b1813902be01f4141871700121f5c4b188f9008208f45f241638272057c00482731a9e09fc0b142738082002409c828300fa1c5c3eb89611162057c139896311f20b964728b9482c710f45bf415f8082002409c828300fa1c5c3eb89611162058c139815f00fa1c5c3eb8961116210ec197415f80fa1f5c0af896284e72b4c1398d4082c701040048139050601f438b87d702c60b942188d0085cb01040048139050601f438b87d702c60b944b1857f06822bc457586871bca2aa21a0c041001204e4141807d0e2e1f5c0b182e512c222c44b190d90faa17cc3d9850d00fa3454adf8ce885cb01f438b87d712c222c456982739b3e436467b416392c61c5c6a0815f9ade353c6b486870afe379466d413980fa00243ee8963183e01040b1400f9172197a004c15f001e09cc222827305ca00240af807d02720a0c38b87d712d2003c1a0872d065210f45728b3d05862cda1a0c7170fae25a44118963128223e421e8ae516662cf4597868d08a109ce007827314550ca6386832884e704e4172800902be01f414187170fae258c4a0800f054e09fc139831505820c3466095ef197909ce38b83c304e61f5c4b0896308620d02139c7170fae25a4411893712c609cc65643418c023202172c041001e0b945154329855e2482004c15f02720a0c007804100120c3e21e8b3080133294346807d0e2e1f5c4b4882312c625041878ca900122ed413f83e5194632749b6936e861f595c172c7d508c217ca09cc00f02be04e40bac43917fd04e6007815f027205d41728a812a12298a172cea108722c4a0bac15f001e4d743ea8423001e057c0ba806705ab10e4af54175827215fc3dc807d02be003c0ba8a290fba258c4a088f90e5a0284aaf82c1180a32dc097952706810b06852868926de08b6145848306a105d63ee89632cd656fc21c8bfa8273057c007804108722ff2033c70d0b09008e21c8a8a801f003c0af909d12d2208c4b18941125e010403e81390506019c1168023058205d484e896311f22e5444a84832c7a4c02160c283078642744b48823126e258c3dd807d05820b54503843d1702002458342d58e5a10f45c08b7d16f60b0e39982ee858301f41398a3e804701f4020815f213a258c497894112d2208c00781390506019c116802304fe0ade21d8431177d09fe157870d03231cac0c84023878642744b4882300fa09fc0118dbf1b7a0f944c74023a13a258c4a087bb00fa4294344936f0516120c1a8802284ff42744b48823126e258c4a088f90f7601f41398dbf1b7a36043468733279a4db437084db09b2169c6dd8db70afa190cb49427392824294344936f2b7e12346c28d8300124ad439993cd04ce1b4c9b3822f8526221c46c422d9b4236743468009256a0afc5f0830d07020a9c91297b31af61cac9b693d91b35019e09c800f02be01045108067045a04840a8422d827201040af800f1442019c84e896300fa1f541168a3f0e26250434485f308c21492116c43d16f656fc5b340678e26057c84e89611162258c47c8041045a0484139848300cd08b6020815f001e290c389909d12c625043dd807d0faa4dbc241822d0e4a15a4313851f09b259fc39888b50be508b603e909d12c656fc2188ce282cf025c0684139801e059c0af400f82be42744b4882312c6250447c892f008201f41168283001e04e40c9822f047a099684e89691046258c3dd807d087a29cc5378a6d00124ad415f90a52b7e297c186838105162122117c57f213a258c47c822f047b0abc15b422fa13a258c3dd822f15d21a246f28aa6845f0f0c84e89630f7601f4346942b1bca0ec41d78aa50d1a42744b4882312c625043dd807d214a4dbc96c95bf090e1234241822f1556002453c422f85160c9c1a88293131a48da0c9cad115aa1a3400492b5057e29f41868381054e4894bd98ac30e564db49ec8ace827342744b188f900fa1c4c09c8193047a42744b189610f76180452541938e2642744b089630f7601f40c986010f0a2ba20c9c57f0e2601f4a1583a50c3a01f42bf87bb213a258c3468de512c218045524191912a129209cc431153d003e0c9815f213a258448181650272528c2bf88b121b208b4141807d045e27cc13282af1a3a) (ReplayFast.packedGroup 6 0x5846498c9519321a243db953b0e664dbc4b1896905de2504411872d26da322a117c4450dd105863ee896312d224bc49b8823087a2b9459b8b3d0f6e1a349c8822f299d04260af809f0082017403e812102c21f7421e8109166d058604f812100fa3254649810927b9057e020805d00cf102ca8d8bf880bb0104515816102be010402e809f00fa0a9c13f80670862320463d8c83190e09bc1f28c7880cf326464a87b7256a019c186831482c30104515816100b9019e6468c932286322a02ec04100ba0b542128bf880bb01f4020805d0fba258c3ea842302be019c4a0892f00fa59ac34493d92746120c145835108722ff42578bfa80bb0024020807d17f22a6402e85df00fa32643ee896b125225a44118963128223e44ea89d1064e32442ec8c8d025e16bc22b83c90b5209cc241828b0f220d44645405d8faa017464987d508461f744b18969125e0c62020c04106222d2c18880410fb6099413f8265013e09dc0048311008208ec14a807d0f761f5c4b5892912c610c416f427786220104132809f054a10c413b426584ca0c46020831116e50c4e878957086230104581823b008235d43dd8311062609fc6b44313813e35bc153807d0fae258c4979391090627746a091431a620fcc38790f2862301043ea8423183e0c440338d688623010455e807d0f761f5c4b188af0012057c6a0812f2a96450caa88d591a620a2c30893f1130a0fca139d4c70aa21b84bea82070eca5c9c1ae89ae84770104581823b00822dda11dc23b073a01f43dd80410faa0174139809f054e0fcc218827719ee34548a18ce885bf0e1c68a427793ba120c68a93e51a3509ce11d82658082466211dc04116ee010411d809f2ae508ee02087d500ba35a41ce807d0f761f5c4b1892f1ade1a1c11d82a707e634c4adf86a90466350211dc7d51cda08c2020c04104760542020c265008209cc3dd823b04ed0b0e58892830c8a2024149c0cd248d09de395870d2f0a42dc3d384832602047ca8a932084cb010413982af04ee12cc25085b50df908ee03e8009008209941498273013e09fc3dd87d712d2208c14a823b08b90a56310928323b60a54588423b887610c451e8bc10ef21544194823a852701f43dd82650fae25a4411896300820024139809f054a09fc14942958a8a59dc442429380fa1eec22e8421147a1a3439994bf256a1d7c26c832b2c3a2ee45e985811bc909ce51487d50846019c020426580821c8c385877f0faa0104514805d8e160aac0d4819104610106020805d053d058e1d68c0e80bb010402e80090b7201f451483c3013e1a243dd8a3d08ba1f5c852936f066625a449b8823045d017602e804102a10176020816300ba051c14f87bb00fa450c11ec95d047710c421d8bba828f201c4ed405d9452010602e8041028e10c492041478476051c04f805d008200242ef823d0862345c1f28d12847b08ec0a3809f00ba010484e896b125225a44118937064e1eec00485b900fa08f45128ac727c636346c78d8904ca1ccca5f92b50ef20e24882854f0da61b5413684310ada18bc9c5423da13a25ac494823d08ce10c468b97d51a1509966c682bf1b1d08f63dd84311a2e294415f85511ba108ee0a3809f02c208f20a3c05d0082285402e804102c600240a392570f9642742d185df13f20b7c63341478faa108c1ce87270e264a4440383990f1213448c9405d80824274004816300fa017404f8147021209942dc87bb064e42744b4893710461a248a190a526de10f421c82730e5a1ecc4b688c512d624a4a428293173608ec5c582ef0cca441439887590c56200c2344293a13a25a441189370f7608bc5a7427396d608bc5b64147a13a258c4a087bb058210e49b790a522861a244b4832705061b0484e8969104624dc3dd85b9028e08be0228733256a1de43698267045e480a0a3c43119d5017621c909d12c610f43dd9143125e25a43ea842300ba2c643968319164e0bbc398873323b62c8c12d81470e0a3fe202ed09d12c625043dd82c10faa108c9b78487214a01148a1868912d2208c49b83270b720a0c13986c306221c1483884bf11a610e44408c3d0526160402e42738f7616e421c8c430c2e10e42188c450e664ad43bc86d304ce466c1979202808301040b18ab900fa1eec3eb896311f200243a6827316ba5f4c6aa864d025625a449b809f1ace185c15383c312d6218c4118a0d14220c9c11e8d6b0bbe0a5415f877904b60c4c4e78fc8847b0e7440394e5047909ce04f8d6704e605846b54273a97e0f9426c8d2d2c3a10320b0c2a7073a5fe439381930e260d4c0f983990f3a0f5a020c2c30082058c04f87bb00fa09cc3dd807d0fae258c4a092d912d624a4431936f091a25a43d985a3169e2f2439682ef290a1ccc39b87351576357c5af812b046e0582161c041013e00240b185b900fa0a9c3dd82c302121f5a161c6890f761f5c8a1896312d224bc4a0893727b2120c1a88d331a5e48ec39994bf0da637942c0856c84e70a0ca2c404182c61eec03e87d508461f5c4b1892f27b2010413985a302ae1c1478d951d0b4a2a147518b1684e701f4139404180fa1eec3eb8963125e4e8c14581630faa09cc11887bb0fae25a48a18a35171a1cb4161804084e71eec3eb8963125e4e8c14593d9090625048a1868906a230942198ccc82c7057c210815f02c6)))) (q (q (ReplayFast.packedGroup 6 0x104004807d145604940b08c91087a47cc59a416182c208bc39695610f1a0adc2b24161991a10f48f98b3080cf019c141813c80cf04f4020807d0fba258c4a0892f038228a434493d92746120c145835100cd046e08d8a2a827b0104117816105be04f20b0c041059a019c03e8041145204f4004830f03a61f744b5892912d2208c0c287d513a22754645823102c23262117c455153504f6188804100fa0c6409e822e86330c6421e8b2f166e09bc59843199916324c1378c8c827b049409e4311808228ac00491f3027b04f4020830f88720bbe2188bf6827b0104004807d1916324c13785eb191901060208b03008204f45bb42778872166460f413d801247cc09e8041233104f600485e5027908ce497930504661aaa118c5510dc25f54a6387652e4e0d741039132827b01046a7813d052a358209ec041027a35d450e8a1903a61eec004818500fa1f5c4b4896b104624a41188d310e5a028489282771a8108c6bea8551298e1b8410387650c620d74899413d801217bc020800905de17746a087270f7601f46b087d712c624bc09e8d31014208c49748d690f2216046ac861127e20e5c1f9828b0d5504f63dd80410faa01f400482ef0bba35048a18d69027a0582177c0410012353c2f7872700821eec03e8d610fae0bbc69880a1130644946a042ef8f76010403e87d712c623e44c18d4104de36546b4848324b90bae0a282b485ab4e74a41811f14990ad615a872d07ae0b543d3849e85ab0ad41eb86030f4e12c215cc3b9057d0ade3ec8963128224bc1164233890608ca116c68926de08b49d1423b900e1ffa08dc1450475010602085e500110176404851a8083002402e827700820ae403e85830f761f644b089632642180408d404180ba00242cc80090082017413b91f30f7601f43ec896112c6108414f8601056d0afe3d191d327021ff20b0c7090f01017600485ef02c20174141cea914510586514805d050609dc3dd804100fa1f644b188f9172a120c21c82bf1b2a315c61d816118b90afe6258c3902c2314a141c05d0e121f543c08a2882c31544150405d852a09dc020807d0012061402e82bf29ea1eec3ec896312821a249b790a525b201143dd87d912c623e44b0843d29e6267416a8b1c80bb1d340e982770f76010403e87d912c6250447c896100120614344936f214a4b642418045051610e42cf843b050628a40b0835100ba0a842a88c39138a0b562bf8487263a495440f42838f7601f43ec8969050628a215fc43900810a868968a508083010414ac5ef0011077e15086028293190c9ef41318d12449a092c009029210749df40418082049415c800880830494020800900fa046c2f585830f761f644b189610c024c82092c0410f76002403e830f0fb225a441181250262077ca9c8295162e30b46148c27186a30c42bf84430ef24ad415f942b086e15541d78896852b0e9ca798a3508820c64a1541df8f761f644b5892912c623e45c68afb29e61cac14a8b17185a30a461a931d03be5f5214ac70d05d504c60048041061e04942538b9515f504963dd807d0fb225ac494896311f225a42f5829514520c4458b8c2d1852270c4df8c2f184e0b5461a8131104a0494344857f0e5a121c4aa81df075e0bbc851866510261cdc39a86330aaa46a2187c041001201f419487090bd61eec3eb89630e460bac6148c27104a120c92e8afa85d71eec1d3830f05d60fc2194c0410f7601f413b87d712c60a54a6c83118622571a14ac8f9143e1a2414a83a708822554a7983198afe2d5a188c92f078e4e8a187c44116a90bae47c857f1b2a2e4c4aa423385160482020c0090bde010413b823305bf1664004423b856a0bac98087a707721b34170423380fa28a411d823307aa30a2119c72b0f761f5c4b188f91b2a15fc24186f905be15fc618823328550b7e39586f9074e10cca158cd885831cac31f404184ee010403e87bb0fae258c69d8d491aba15fc3448de519a901063dd8277008201f43eb896112c60b04514829f08421804668843517a10b063eb896312820b04050872d1a7a352c2bf955e852b309c98e8c28808301f43dd82770fae25ac49489691046258c47c88e703a600240c2804107860a5469e8d4b053e34b48238d950afe0c9c24586330c5a355430d819319ae35ac6f297d50aa21b8443a8500852b1eec3eb8963125e10ba020c07d0e9a1eec3eb896311f224bc9d18041078e10cc14a8cce85ab010461742958fae258c47c9143263a34a213bc5eb001109ce1878c8c84cb10e4625423baffa309a119c3a702c508c62b4954e82c31f5c4b18941175a314c8a182c11889057e0a68141121504263d094ac80bb312c8a18c3e808330a46129577184d00260208009192e2cec02080090212325c02e809f198a057c13f965882bf1edc663807d0fba25a44118963125e32fca6793910516120c4ee8ca72286327cb2c812191860fca084c0410012325c3ea81092cb20aac0d48121046104260208009192e32fcb2c80410012325c59d839d0082002403e805d013e0a9c66283f30f6e327c8a193e50466329a02ec04118120026020800900ba08ba004c07d008204240af809f054e0024395816100ba2b9421e8b3d256a564415f4161992a3264a9d8733256a25a41868823278a0d32004c0410212057c04f805d001201f41e183270b72) (q (ReplayFast.packedGroup 6 0x1c9cbfc83990f39066e03584bf054e0f5c1dd87a30f5200940c88413083e027c3d99437101218840cd89b103ee15942f3862b05260e1c0e085008337190c9de87a90f46147a0aec0cf139101ae04f8509053e107c0dc811f052a0afc04f8413083e10740128509053e06e40cd806b052a0b6415381cf02ba11dc01684e904fe121c26b881d27120d2a13fc25b212a456c2388d7919360f7c13f8ffc85b3142414f841d083e027c035835115f22b2c57a8add15be2b9c57b85870c5a4cb2035c1b9023e142414f841f013e01ac2f382be80d7104c284829f054e009415197850f3e01aa15fc47105e906e628482a707ae0a7c0dc85d5083a107c2f98a4100190a7e012841305b506e620f8509054e027c209841d07ae0eec0bf80250f4e5e141dc87a300d6096c0dc827f053e0be424392b3091e0afa035c80906de121c0928305072a274c22f80cd0c9201aa092c2d91cea04921a9cbb12a5d0bd62618d7884ff124c0e0c6ed07e1009601284bf0aaa0bd417d81c10327064c39381f306a5070613f80250aaa107c25f83cb132a047c375809f0382130c21ec4af039310c468f8ced039233ea13fc55504fe12fa1a8c3511aee34d46a983df1aca275c6ad435189722e7421e8b8716de2e0c4eb8b8e85731c34397402585ea009440384bf2ff20ae41eb41d1a156447c3fe402585ea0bec3758413083a107c04f84bf07ae1ea43d183b9077600942aa829306a215c42eb864d0cae15b40e881f70fd21f9c15f97b286a3027c209841f083a1bac17a84bf07ae1ea43d183bb004a15542f982939012188428d82930a3e288c0fb85650c560e1c2808583093e326c66f8d731a6a354c6ad83511a890e1e6cc83871b8d160e280849f086233b4684892d19f514066d68d911b9a376c6ec95a12659009617a83d707721ea417d85012f66290415f87e7004915c64d69183062205ea2b6c7a30f5248acb6685d70cae5a5412f87e70182117c4e94565912208643ff429396224a0c32282928aab107c292c09f086d147e404851b2e49142604f841f11c514063f49714898735b46b98d350392351225fc41f092f027c22844798952003204fc09f07f6002222ec6532d6d0e860bd9183248a0c463f3977e853f0c4449f409f813e2b8c004423d88f251ca04fc009053e1f4c04f823d076e130c3d981512fa204fc11c87250ad2125c9fd97e8853f00242618a39013e08f439280090e260a7c91c84bf0742212c44d429f88ba28ea11ec009098628e4004829f051608f4be841cd8a92073222ec9f500110a7ebb18008813f027c00483b709860f4414580072a5224bc22e829f299e28f2278d2971096190c08d861508b64b440e6412da94e04b224cc9dd029e126452086cf07ad130e2098008897f1c4c06444b9848208d45c744b3894627721efcac107be2d92258c97f0f050a56157870d12421ecc395827f172a5e1415184ab0f4a1e7c8cb8295069912be2188d18894b002422844a18906048224fcd770862348a249cd19086235b2247c7e506a512365ba8a4e890f0be45944437890e10c421b8b64890f2d4421e8cde88e310c421e8b5088cf1c144794457930a0c1222acd45086233ea195c6750cd61424305431186560c447084451888e2f72226d6c312be3d22222c44519d9111e21a843b19bd11162188d34885f0a9c32741af83a206bcb6381f8884b35e42188d2488430dcc1d1423d823e0a7c2108b032cda08f2206c021005a267c27743f19a3e10c46b9434daf6a0d321f6cb2119e50f96bc58db487bf08dc11a8d6487ab1bb457c4331842e0cc21e4cac108622ab21e1c0cb017e0e8a1d8c70527690e5e26584c9061107066cc8ddd1bbe07046da4389891236d2187c611061e192a1c3cdb5199637746928dcf1bbe37841a8c7bf059506e65cf8dc715f2332c6928dd70372373a1a0c54527110cce3d187a90bad0cc689896eb02f50cbeab2802b09e10cae947818d03163be2194cf271e423c7a18cc6bd0ae21a6c34c80fc86231d8c714430f89d20342175d8532382035476742df85be1b24365907285bf4084363902a859b4014761833120150b1e8318f8507c2409a15bc02b0042055215ac7b3023e0f2c16342a18182032c12c4295814a0304b774283806a00cc00242778b8641ca11dd721226e52b2119c615090908c649190a0845f41cc81586cb20fd072637681c18d0e4a8a0b0c7c5083e1c0a0a2c5812c6d04f642587cd0c2a190c12e81cd0a9213b4242802b0391046e3e6825c80cf0fcc18a836d2ddd01063e6823a8013019c02096e5052a0104515811b00ce010409e8c9f00120bac0a2411b8082019c65c800902c232c42ee8ca7027a327c08d8cc7197e28ac03e872d0fba55844b189690f22208c11941618082019c65c807d0f721f5c09e8c9f0012596c39680a10bd64494653413d8082019c08d8cc71972325c004807d027a32c42ee8ca704de09dc65f413d8aa201f43dc82a08237019c020811b193e051c0a2411b8082019c03e8009027a1774653826f197e046c0a2c04100ce302209ec067008232c40208067001204f42f58ca6827b1ee4020806700fa1f5c4b188f91b2a120c09e856921e6596a09ec04100ce325c8cc804100ce01f464f826f197e046c004412586fa1ff2033c0090bde019c09e80410012049451582b5028a08ba092c067027a) (ReplayFast.packedGroup 6 0x3648f842f98a5a13dc4b842f581ce445c8eb832709ea5b5a171c85511a2170c29d97d928d90b8601c80712f3603747ec42db8a0e5a3216cc219043655a2168d3f92af50b2e06080bf08be5902161c05f00ca39aa15fc53f0a7a41ba15ac3eb02a61b9c4f6420f841e4702149c7a105250abe810853b204d0a763e9829c855b0a7c6198c2285531eb440290ac854f0aecb8795c4813b128c87992ab0a9a0272152c5cf24c50a7e2188433186d0a761df96de829b05342549764852b053423c42938f4a1ea44f540fd98ea1bb4639409d89b24bd203cc84b0f9a03f202dc09d055201e4254814d00b50a268e391b685031afc38f427fa33e47a204cc56b0131064e1ba8192847b03442af95f4828f051c8cb423b891216b211cc1411029079e012925283bf0da44cd41cf81ca4722094c1d3025106d6100876c82f307fc32c4171af7e4fe20b0c591123904ee0a581670276129c0b0413b82ce2e543ea81cf02ce1cac00484ab02761c34bc187a51216132c2f9841702f2548432a8984827712ac24d800902ce1cac0a586e70e1a18fc20c807f2f060a8c09d8171036a1e948cb81e52429073e0a58621101207265118166838f20243fd92af27ad0706321875c8373036c8c84147809e051a0d7c57f0cf5057e3d2815f2ec906a63d787ea82cf009451441618c4a0b840af945a82970094a6d4147869a1f840608324811735fc0458be6828b09c414041438c3249d209cc7ab051216ea07ec66b0ac2116ca5640a1817e579204fd1f522e20c5a04dd051138d01ee69a8d7709b6356a033c7c100cd01ae9c7836e80cf48cc8504025804a01ac03d8067004a0edc3d9841305ae56ac9978177047101ee04d802500ce1f3c050807b0b2e193407e809f0272071c15b81430e0a2ce455a85d7293a04feabd84d68273193401287cf089a28c207ec64d004a1f3c56b409f80ce01ec3268597014200943e783d307b20eec15685d708ce49140bd888f062101ee050802500ce1f3c04f807b092e0a9c98d81a90f521e9c1dc814501fa04fc292829d085e1c14197848d14b6120426584c506160e6c09c8333066210941e4849f0926051c66f8d651ab6351469a93510aa210a48214147886234246888ced0482136c7f9413f80ce4a0c322923f066503f603d809f029e10da03dc09f00f602860128067013e1ecc05083cb0d3a10dc09f814b01fa0b4423340b98c4e149a050c02500ce028424b82a707ae1e9c1dd85250ae21c141999575297a195432b874f05c6059c92440a18bbe019e012806700d720140b0406780d6019c292849723e617ca04dc09f0a4a47cc228407ba77e1142033c06707ce1492035c06b00f6202430f849680f70094033809f092e0a9c98d81a9074a149403d969d092606bc24f84310d12341467d8ced2766322203dc80912a21f2404d4067804a027c3d987c90a4a01ec1ff84930966115424b82a70e5a02841f9831500ce465c17d82e3061a127c2be87a5003e00b40ef86e30d12047c9b1407b8a4a104c012809f00f60e941dd849908aa111424b81a90926127c2448689017210c464d96531aa502e66829653191101ee05c8525004a104c3e4841d013e1ecc24b82a7035226541eb8493093e11540a5813f12f21eac15a88fd11ee1c1449d8903028e267c16894112d0e01ea0a3c3c9035e10c46828d091a22428464440b98a4a009420987c912a2188440480b907760f2c28d8aa10e9e0ec205cc09f01720a9c292841310121884511802512a21f241eb8995027e146c2428493028e06be64d8d351aa6337c6ad8d771a8a1f041654147813e10741e4809f083a009420985250f66202431080b914460a9c4ca83d70f9204fc570862112a21f24404851b090a20243108a230926254427787c90476127c2188d0519f634246768c8909b61224aff40b9804a104c4a988090a4a1ecc91886210f921cbc157840901720eec1e5851b21d902e629280250826254c3d992310e5e0a9415784090d2e1bec3e483d72c1e02e40e0823c828b1f2437f93e1104e1d1445e86e28137190c30a848524ca224a012d643028a009429286270f66051c3e5849707f60a9c217809b01420c5403382c3005200b42cb8527035e54f426281e6828b051429280250f66125c8f9872d290a17ca0a2c09f004a14940a78991082a127437e82a708a1028e00f80a280d70fec24b4025ac8601ac0128293277e047c98d87a3054e5a740dc91f307f6027c14a8145183609fc0e741b9a6361c4c0dc4145828a10c40e44293813e590c22841c99a3e34146768d191a4a43ac67d419b871236620c9c5490ff50646ad189cd21f105166bc8d6d1ae634d46a990eb1a8901aeb218524804b104c03587cb083a00943268ad7004a12fc0358413083a1ecc14a8145077607220a2c3a10335009604f841f097e0a9c20980250aaa06440c981b91612073c25784250862347c6768d231a1233ec37681448327155420f809f0826009425f82a703220f5c96f8193039e047c13fc43d0849073e6b68c9b1ae634d46a28cdf1ab6122434387bf075a222a0e4c59b0625066e3e589ca80d701ac0cd814f079e047c012841f013e12fc0c881c903270e740c941c9892610940e482f48383190c31088090632070426296e08383078c2b287a108fd066e035841d083e12fc15383d70776066c24c85f28373))) (q (ReplayFast.packedGroup 6 0x9f4811847309f24d9c42e84df0b863ecc2fa911b1eb909f606c902504fa513484c900484fb13d427e827c860b036481280d3018637ac2ab855b231e13d427c875320520f7c81142fd80220364812853101a60714477855709ea13e427e902304fb407c23b92c8838b01b411580d9204a02fc6f59169105a49e40c28e8b031a0f2c786810b018e16e43e985cf2406009c80f846b0b6a2664189401180ca0364812853101a640ac008901301ee03cc7e78e4f04fa408c23984f90aae071447788ed079e237c1a4427da056004480980f31c9e03dc7e7806501b2409405f8331060a25bc47788eb105a245c93c82fd030a3a2c0c685b904f90c16008901301ee3f3c10380f31c9e0364812853101a6030c39d8305203e0f3c477891b0aae18f427a85f528090f3e05f9169105a4d4c90692790b723d740c2818d04f90cc67e782072056020406c90250a62034c05f81cf016245ac3aa882922d240a426483308023020403280d9204a14c406980c3017e37ac1ae875910fe073c47788ed11d63f3c4168837125606948ef80f107b2084480e8fb31c9e0a947ae803324f2408c08983cf030a13d427e817b2d8a407c201977b219e2562001d02100ca409c06c902501da03ac8098fcf0006408c043801120560d743ac81ce8023408c0748e4f01b2409481383f30022407a1f9c53100725a02008d023010e03ac7e780ed2026019406c90250022402c1ab81cf07cf1d6c26490288023014c81180ed01d2393c06c902500220f6419f924b06210f6672798312009004606c90250a62034c06180c1105220cc46888f522c2156c36187530ea1000e076901301b2409429880d3000620a441988d111ea00442ab887f08d613d4964902a800703ac7e7820701da404c03280d9204a14c406980c31bd6000c2ab855b231e21fc27a8753205240ac1ef900b23e20f648b4801087bf4fb496494b10db210321ecc46d05ef132480f401181b24094076901310fe40ac29880d30aae13d49f6855b0ea603ac7e7820701d2393c06180bf1bd612ec4a485b90b861b0c7ae94b12016482c45b863d0bea11f427587ab00561f340c1400381d63f3c0748e4f00ca0364812853101a623bc475916905ee02c400191df002206147458fb3097616e4b6242f781da404c061835d06ae40ac80582f709da00b48e942f781d2393c06c90250a1e0bda1ebd17d24f10bde0d9901e8007017c47788eb105a02c40018070854b393c01980d9204a14c4bcb428780c23d720bbcf0d01f6408a07cc1a71eb903bea2682f72009036607780f51d86393c06c80f924f105ae188900a81f7074c0eb8fb3021a51e207cc177205603e47e780ef1d8603ec809824f050e05ac7864287905620dc19b92be849f081c10290270ff240720b5d021105e21e4414885501b205dc81580f51c9e017c07c8fcf01de3b0c07d901301a602fc1278535055e408c14385b90ba23d748bd816b1f6603fca6987f903a647fc80e42878cd61fe4176901d1f661194944424f905223440408721203a093c2dc87f9204e0b8c7ae819d018d093e25d926726ce11ac80f90230a0a4b2206cc0f51c9e017c0778ec30066020407c8fcf01f6404c05f8deb030a3a2c0c683cb1e1a031c08585b90ba240841579027040e114c414882d11a21c8406c926709764074805901f08d60a941438057005d05de07a8e4f01de3b0c01980f91f9e034c0bb9027049e01c41e9c1851d1606342e881fd1e19093e810853d02ee409c07d901306ba03d4727805f01de3b0c04080f91f9e034c414824f125608047d9417782ee407c07d901301ea393c02f80ef1d8603e47e7853f040e4d3c41692bc8663393c7e79279030a3a2c0c68f0d018e16e41989020849f20ac41b882902ee407c07d901306ba03d4727805f01de3b0c019808101f23f3c069824f0e4224ac80e82031eba044c1e784fb2046182488d43cf811e074c9bd424f8a7a40820bbd0210a7a03ec809835d01ea393c02f80ef1d8600cc04080f91f9e034c05f8177049e4d3c41691b1259a0614745827d818e3c32127c0f91f9e03bc07d80f5017e37ac10382050402080c813901d1f663d748e69327168e18143039263033a4ab4127980104fa0c020bbc0f91f9e05dc1038203204e08d62e88f5c82ef408429e80fb20260d7407a8e4f00be03bc7618033010203e47e780d3017e37ac9a791a9125620b441b88a123624b340c28e8b079608d478685cf0ba605dc80285b5219e25941e696ca87973f3c7278e8b031a48f478643c9900a1f0cad192730ff904ee155813a877f0fcc84c93ca823b270445c89a1242e04721ddd4ff18e90ec6373840e874b00246bb8cc90892348a159c625029e0aca1d0c0dd226909de83e82771f110e6e0048a74873310e40128c1e872b1824b7d438b88de13ec42e9665011d0e260d683878b6a5b2a06bd309098a035a07ec0fd18dd0d4601282ac810b021493b434d81ba468c8dc43498e7e1382199c7550ab10cc693384c120d61b4480f432f820251a218cc28300e104fe97f87090d3204fa18bc065010e14d48b5423581c60cd490e823507150c56376849086274a2cb6542d780fa1bfc00482d72bf21e9431289810b6e120c34290fe862309e401282ba86174c1c1a4866880a3014407785790a3215ec4039426860b13f434082fe85f7030405f845e81b3) (q (ReplayFast.packedGroup 6 0x409c2e19020830713f4b34926081e7028481380d9204a197408c8ec3030616f4232901301e6393c17e902083070284813820701b2409432e853110e605de48b863c8233036481280a1204e14c400180d3017e03a407680eb1c9e404c7e7805f0cba081c05980fb203a11941ad85bd10e6245c0d291df0c76282c7d985b90bde5b1207dc115040e164c1fe85b902f618ec0c2891f10f60912059c0d9204a028481380eb1f9e197407480d31eba3a2c3b88877105a0f3a050c00301b2409406980b3041e3f3c1fd8183203e090c727827b05c200e4414882b105e219c41b887902323ecc07d926100de0914761865b01da028480985f508ca06f480e810707e503ee07d8ec30306407c121827b066504660c1901f01b2083c121827b1c9e0b8441488c7048e000c81280bf0232072ca69817681f7060c80f80d9041e090c13d8e4f05c220a446382471f9e000c81280bf03ae03ec7d990230232072c2fa94968487091c1078fcf000602fc0748ec30486075c9548fb2848f074c0c1901f01b240941238e4f04f64a041998ec2848f074c121c183203e000c059820f1f9e0fec3d387a301b2409406980bf1bd603cc07490131d8600fc27e9261060a20ec41e883f10f222a447a912f20561fe480e846506b6091c121838f030a153c06282872295060e0c183ff8996393a1fdc205040640741f9c5931eb903ee0ee80fa837f25cc7d94183841e3f3c0c18f5d040601b413d805f0006036481280d3204214bc0df80ed202646e441691f120160a141f980870106408c7d9811900250fce001806d041e3f3c81081bf01da404c02f81831eba080c06c90250a5e034c13d91b9105a47c480583f3270240721f9c06d041e3f3c81081bf01da404c06c90250a5e09ec02f872110520f3a0c1c06d04f6017c1078fcf0166000c06c902501a602fc2c98115030640741de83f31e1a00d40389021105214bc0df80ed0026404c81180870e410fce00180b3022a0674bc8427b841e02cc00187a70f4602fc6f58185018a3a2a107c0b300061e9c3d180bf1bd603c4727820f203e09ec0c280c51eba06243378f0d0b6a17cc264899684f7083c80f80c301821ab480980bf0cbe3b0c0788e4f01b2409413d84f509f25ca4811427ba4f220ac41b800301824e54a26832704f5083e05f80c10186197c76180f11c9e1ab48098003041e09fe193833504f70cb4802900b04f60c72107c0d9204a13f413f41778bea525c81140b381664084107901f01d23b0c01f80d9204a13f42dc920311a6237c41b8176816716e4107901f01b2409472780b32041083e06c9025041e0f9e2979020879f46e4727420f8b72000c06c9025017e083c2e890211eba0f3c2658e4f23a2434c8bd8fb30c9a4cf21e7c003079e03c41f38fce879f061400180bf0182393c0c48f0d021e015c2da8159076e117a1a4c1d3004a056a107d01d018603041e78fcf0d5a404c1ad83491d8603c472780330102034c2e8820f1eb90f3e80e85b90006034c10283cf1c9e03cc809835b0ba240847ae852307cf061c7868389804a043c1c443cf81b20cdc812434981b2409407480eb1c9e3f3c19bc3cf20410716296902281f703ec786417781d23b0c0788fcf28be3c3406980bf011e05dc0e981d70bea03be4228fb28007000c06c902501a64084032852f06923b0c0e280f320260cdc80f84fd01de407426a90290eb63724477916905fe1fe416f40ef81e23f3c07990130102036481280d306b6081439091d7106a1d6c0779028866f132c0e2c3491d8640840018e4f037e071406180c11f9e1ab4809833723d10f7e2dc9202866f20ac41b8337128d071600183491d86036481284fd203e030c0609021037e3f3c3568396837f3b0c727803301b2409429780d3045607141e78331107221ac43b88e111de078480f81bf0aae460427a84f907a73eccba59022837f036481280d30cb602842fa817709f2408c3048fb303ae08041218431037d05de06980bf28be023c4dc817683c307849404349800603a40758e4f1f9e0cc48dc80d9204a000c07480eb1f9e0cc4199901f01da404c414883111ba22a41a484c92052259c80e87f920560b7c3a143cf8b72174439c8f5c8693000c07480eb06620ccc80f80ed202603641f39024866703b480980e91c9e036481290210a5e034c06180c100724adc03886c3105220cc41688f506661d4c3ac875120550cce06c902511a2480c2dc80eb1f9e03b4809852f00ca034cb88855b2046196c1768fb3010608043908169203a1fe481543319f9e0f4c72743138a660cca001c003039f4084008c0bf0182030c06c9025204e19747e7865f1d860c4c81181cf017e030406180d9204a19747e7865f1d8603dc8098011017e030406180d9204a19747e7865f1d8603c4727827f84fe251a189c0d9204a19747e780f7202602fc06080c30cbe3b0c0788e4f0a6211cc27c830526b220e441a9169118e4d9c31684de860b0304008c327066a0cb480292db2015000e813902100063b0c0088fcf01e20a9613e82a5204509f60788e4f00660364812853122aa073e06c9025018613d427e95db203d0046040806501b2409429880d3040e00440e780b122d623ac0e285571c9e13f4079901f20261d6c26690288023004406c90250a620bf472780f320260d5c805830511de23b48b488df106e) (ReplayFast.packedGroup 6 0x409c15792030cba45a4477918f12de155c809875509ee40ac2e09022805f000c72781851f6600bc78681d50206132c80f84d109aa4094814902101ca11b40599027007a0102059d02100ca14bc000822512be001c04985db134a407489c900a8127408481582df26561d5437b40418082408403284d1204a14bc07284d52052045c01484cb203e3ecc786810303aa0804041822b1bd6409c32e81831d86024c80e97210806498c059901306061d6c17a835706ba402c815833f21dd02ce26a9029004a132c80f8f0d05e2401435380b32566522c7528b7081671354bb281f70fce18843f185f28127020c33c91392026402c1b680968083132c80f8fb31e1a040c0ea8201010646b481384d109aa40948149021055e039432e806503063b0c01e817d02fe088c80e86792272404c805833b00820f0a01ec1d50b72480c46988d710d221e491484310b7900be0018e4f030a042c012972f005e1764bc8402fa04e042c0c280031c9e0094b9785d902fe17a426a85e72052134400390250cba31a2001c00300da08ac1989027031a3c34745810b01ba0614810802f1f6600f404980ab0b4616d47a4901f007211b4012815307d6013c76181d7071631fc27e902309ea42c481240ab804a055a049c22303a6032c8138207021603740498e9902fd024e80e8fb3055e017c6f585b90b9e174cb778092807b01b41158331055e40840c68f0d1d16042c06e818502fa16e40128387203e00e49619266805f01b41158331055e000c8138207031a3c34745810b01ba061410e93f51d8660ecb6285cf0b725b0c810810b006600bc811803d070e407c9b384fb287100f62dc87d3204237ac1e890cf00aa17344b281e7203e0c9c9a69266805f5b142e796c30fa6042c6f593f913320f4404096c50b720874085805f00020e1c80f926711a645a441b916b24c20d544ba9024800701b41158331204e081c0c68f0d1d16042c06e805f030a00046f587a90f461e9c0018ec3010200cc05583db07fa0ef41db901d070e407c81082af007a00bc7d9911b255a0874b6296a703a60c3c4ba85b90162266481282cd241d00be813820701ba075c017403d81960d54062916b0b7245a4933402f836e4074019902700be00bc058900b23fa00f2058c081063a474c193902b011a0da48b640ab80063b0c036822b066206347868e8b021603740c283cb247e5b0cb9180cb1f6616e481082af03ae00ba050c02502b100be7d9901d0022407c02b85b502b20f3480281230f3a402a008c46d23f212ea001c7a70f4601b41158331204e081c0c68f0d1d16042c06e805f030a37ac0278003044608747d980112e4600bc2ec83f6805f0abc81085b901064074065804f03a6024c142802f08d612ec8b4916b06b6404c04bc33b063d024e810900b227260dc00a948c802308747d9808304464074065804f204e081c08583db077a0edc373815308d6074c008900b23fa00f481082af272500f62168083117e1162008d5670639000e02787a70f460cc474581851bd60f2c06283fd077a0ec42dc901d27ea11ac81082af1f66020c25d9169306e45ac805836923a640aa000c0bf00061e8c0088fcf00023b0c0748e4f007a074c0498185031a0f2c78683b7009e0ad2049c0011d8603a4727805f01da404c050902700223f3c10380d9204a197405585310006034c05f91b9105220bc419887911ea4cf4124896f1f660e148ef403d80023b0c076901301d2393c050902700223f3c10380d9204a197429880d3007a21dc43d8879105a23d4905918f201640a404982e1236a01c480f900500621adc19f83108127000c0008ec301d2393c076901301b2409405090270a6200447e78207007a21e4905900b050a02cc08a80bf018206140c683cb1e1a0edc027831d012e054a01ec0011d8602cc076901301d2028481380111f9e081c06c90250cba000c06980bf0b7a09142328185203a0ff41e540018142409c0088fcf01b2409432e853101a60204061855711da23ac478883710f203ac2de808f000200f401980b1200a393c17890130706024a075c0eb1e1a00447e780ab017e074c0eb80ee8187036481284fd0186407a075c0d9204a028481380111f9e197429880d3007607740c1901f018659a404740c38156036481280c309ea13e4a0290228023000c06180bf0182197c07b8ec3202609fc0088839017e0304061865f1d8603c472780330156036481280d3253e4d64048901f204613d4a02401181d63c3405f80c10186197c76180f11c9e0284813800322d220b493c81891eba045417385b9204200449b380fa81d702ac0509027102e3ecc1068003017e0304061865f1d8602040788e4f006603dc80980d9204a0284813853105d60d6c1ab901d2702402a055c5f501e6073c7d980ab1d86075c0ec8fcf1e1a03c407b80eb00aa0c02075c0030bea03cc0e78fb301563b0c0ec8f0d021e02847a483488157028400187a90bea073c30686190fd23d247d980f303a603ac7e781d51e1a043c05597df079a0ee40a341cf81e6074c00180bf255103ce05081cf01e504660c48f0c81e703cc7e780f102323b0c05082a5204d03ee13e902281e7046476180d9204a028481385310006034c05f822b0cba081c079901d01f63d740c1901f041e18ec48d891f10b221ecb4882451e1a0e24745420f8142))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc761804b1c9e005c81280031f9e0614000867d0126096485a8217204e3d742629021055e407c2e180108127074c0018fcf002e409433e80731d86012c727803301aa37ac04981ef098a407c7d584cf23d240a41849021105220ac23688d1106e4cac047902b09ea0d02049c0031f9e012c7278f0d03123d7400b91c5204901ce00b902500063f3c03981ed1e1a012c7278189238a3d72039c017204a000c7e78185000248440258e4f00be005c81291d5203e000c7e7818503fe085410d8219042e3ecc813901d1eba020c0c48f0d0ce21fc480984f50a16037c1ad902308de14dc421885c809702fc00bc01700063f3c0c280010096095c00b80031f9e061410c8217080e17b42f380250736055c786404d8bce055a025c01700063f3c0c2825a802f005c0018fcf030a00040f68f0d0096393c0c48f5d042e097c00b80031f9e012c72780e103ca3ecc0f890210a5e01940008deb0cde19fc81387eb041a013480f805323ca147499180a707b2404c1a1882d23e2402a026c01700063f3c0f28fb303da3c340258e4f0cde409c106865b03123d7410b80350206020c810846d01c214bc03991c122aa1c04419835509ee3bbc47a865f2046156c2a4873b2055012e00b80031f9e07b478681e51f66040c0f881d3204214bc6f5804700963d7426584d5203e40a4026865b0cde19fc81387eb0b86480c3a391690bf223bc811918f0a264c8c809404d830a40840328001002e000c7e781ed1e1a012c7ae84cb203e11b402381e51f660824041852f09aa040c00c8043205207c40e9825f2d2a0864813901d0b86480c46988d710d222b440990d3269606f4937949509221a2c1d9925b0bee09d41f187968097000c7e78217002e06140f28fb303e240842978065000237ac8a284cb09aa177c337867f203e40a40c090270fd611b4003820d0126030c1a387690841011681093670982408c3c982de802f005c80f84c91d86000c7e780b1042a3ecc10d9027204203cc0268f5d0b8603ac8118017203e393c0c48f0d0b6a015c0838219203a012c02280cd00c2036c04081851bd640a407480fb03a607bc89c876907860ce480540fb82aa0adc08888a681e7005c076c4cb203d03ae27c89b681d340ac16f875503bd02c600b901f009601340588f5d00c23b0c06d80031f9e06140008deb0996393c0c48f0d26e6407412b8e8f024e074c0f7866f0cfe3ecc3f59027020e14c489c900b06da0cf419040b19eba06146f58475004a1f348e184cb070e0464727404d809a03a40588e4e81d306140018fcf042e5b140cb8001219902c60018fcf009a3b0c0c2804b042e01140c08017203e00042649029000e00bc81180ef05be1b941f885ed29ad00be27c802e809b3b0c0018fcf042e0614026923d1e1a00ecb618fb303b2012c02285b901b6408403280b12f42408a058c0031f9e085c0c2923d1e1a00ecb618fb303b205ec07f8029000203a480e820b2272402c1b680b081d30dc434794d70f9620240c9404d8b72012c00b901f1d86000c7e781850fa60a740748f0d007603ac0e980ed2052001c079868f29ae1784810804d0d3e5e841f890230a920b7a079c0ed1d86005c80f804b01d203ac0e98f0d00760a742dc80031f9e085c0c28e9b077a0136814800120425e8481187f7009a393c1f782df01df0dcc2a4921681db005c17b40eb80063f3c10b81850002095a074c017203e061406cc02501a7042c1c340cb81b65f74047404b802e0e5c80f402f806660ac415883701b6023c8aa81d30cb6096200bcec3002e393c27e81b3105620dc9308443128d005e76184fd007e00bc00e804b200a135481486a70196404ca2688831072005c77b40cba04213f401f80031f9e11b49aa849105be232442d88d1204e480c2e185b901230b9c7ae402f89aa40a40178ec305e2401427e8091119a52542369020812313f401f80db107249842218090808b14cc298902b10b6409a017d029004a3b0c27e80db00063f3c0c2800120260c0c3ad802f1f6608541f3855911da20dc8fb9260805f1d6c27e80db00063f3c0c28001005e0b24897855d0ab2408c815865b0a5614c40b79027203a0dd4150837903a621bc805402f89fa00fc06d88ef11da233441b92610122074c0ec8327065a3c3480581570622168c3518494800706140018e4f005e3d740c38f0d099601242689021203e4094236852f09aa0094072902901823ecc08380cb1d86075c27e818324c200f40da80450cba20fc881901311ea0b22065c02f1eba06140c38f0d0006393c02484cb203e1344812902108da009407280c11f66041c04184d50a5e080c0308019018601160178f5d030a061c78680031c9e0124265901f09a24094810846d004a03940608fb3020e020c26a90290a5e080c030838105e2401402294951192233446888671256203c47797e524060bfc134826b04ce155c3de85bf046e25540dd842706d50066814800109ea029c19380c505e24df400c9005201612242458267052d0316814901306061d6c17a833f13650066178937d200a402c02286a704ce0062061c0832052404c181875b05ea0d6c1ab901d22ce402a060c10d02a605640e981e90b463b0c01ec4fd18fd00be0018e4f005e1354814402f830a00bc0018e4f007a02fe2689024807b0394b6285b9043a132c5a39021203e) (ReplayFast.packedGroup 6 0x154036c4d11c9d015693c80d524fd00a600881d3003601842a08003000215ec0148ec300da134c3bd8e4f2026255c193805480db40a400d80610a8200042bd80291d8600440e98069203e000c810846d09a2393c93c895710520c9c468932b20561dcc8098055866a0cb48028323201500a6008801b00c21504034901f1bd6013c28b81ed03d214647e787750fd61df47d9820120521dbc80980832056038c1ae878f20410046030801b0002004428587e0802300440148e4f00fe02aa014c01b00da3b0c0019279106222a4415883700c215040008029200a01542bd84f5272a513419382cd20260f0c35740558ea61dec3b5901320560d7444440298036000c03085410022000402a80250e1a1c4c0ad857b005213d415d8327272901b6761806d003601842a08069002200040378029003a04347d982dd004a0c240ab808f0af604fcbe7408f800649e4415883701aa01a480f803f09ea023c0eb81ab1f9d01be00882dd004a52aa030c069203e006c008902300c2042c0248e4f099e067481480bf02aa013c02a806f1d8502fe034901f002201840248e4f0072408c00181d3017e3b0c93c80d509f649fa05fc0610216067400880252c69018600d84cf1eba0184811406fa00a1a9ca1f406180d2407c00d800309a2393c8108535239e006c810853509a2393c8148061010e01a480f80110b72170c813806f03a602847e781ab017d02862a1803920420184001800101ba080cba291af256e20a416f886712561fe41aa901d01a2112c110934b1f6501be00d90210a6a01a480f84d11c9e00e48148087000201bc41488d12e821b0c16f87f9203a02847e787212562404a050c1ab216901be727800300e901a6262801a80af0394001803324f220ac417883710f2023c9ab918109ea0f4a025c0e500060a22024c10b00920664050401ba042006c0d58fcf033a3d7410181ad1c9e017c81280e50bca000c29787390b86409c0348057099203047d98083018a45ac069901300963b0c01981d712ae10ec03740d3800205a41ad902b0bb64072025c01b035a393c0d58fcf033a3d74101902501ca179439c85c3204e01a402b84c901823ecc062886b00060c1c1018c5103a6012c1a640c59c9e000c23d40c1a052393c02f800305da0884811847b0a5e0004477831706aa03442a5902b062602141ae84f509f2402c809937d1d8501a600d819d1eba06ac7e79025035a393c39c85c3204e14bc07285e50006000480f84d700725e6c23692b70dd620a4415882d10aa078476180691f6607a40f582ed129e488c3f040698e7216fc2e2820300be039404181072396204c1d7869112aa24e445994bb07d1006e81280110006006c7e780e501a6407c0348e4f00921354810802508da5cbc060810b1f663d7406280b1a5ce480a049c0e500061dc40c1887b1d8623d400c855680d302c400180d3203e5e6c41988f5105e21e4414886710aa01b47e780e50022047c00081d325023b0c0f481f31f66020c10082450cba409c19b81fd0be63d74034917b2e9a024c56a971121ed034e7e780d301b23d72069d0210996393c26480110e7203162dc80bf932e17ca058c0110155006e812801100060004058901f00ae132c7279021017e42d40aa90bf204e03fc7ae85c3003651b205fd0251c9e0384810800303a607b40f18ec31f6600cc93c88291056219c41b808f26ae13d481184770f0e138c1c380d301fe3d7410482e3037a5d2481340b1802202c472784d5204240a4012846d0a5e055c0e981ed1d8600fc27e9261019601dc41c82ff119a0c52058c25b0006074c0f692811d85024e0728003000237ac727805f00725e6c0378829105e21e4122854f12560d541c2901329420e8c18383470fbd01a63ab930a80470c5cba083550e7640ac3fc9754802f2b1c56586ef1591004600890250b46000c6f585b50b66407c2f585e9004613d400b8e4f09aa4084814806900ee0bfc16f807301261da418140938b46004481285b5203e008c27a80171c9e16cc26a9029204217ac03b82ff000617a403480730e4a201cb1c407788da234c8b488ad11de525480282f12026039c3ad8dc880e700dc5768aee80d31ca435c8b95104100de37783d4802f000c01c80172f35008e01b85b5203e00448128003000217ac2ec8ac509fa3b0c3f0814f00462aca01bc5b5203e004481285a300064084236806900e6393c01c80372f3501ce00185e90bd62b2c26a807d205101a62da901f0b724084236852f00ca17a42f58003000213f476187f1009e1f840538fcf03a607a40a08fb3010608040348e4f09aa006406290290582041c1788f5d200a5c8c353800715dd01a610080e50b72000c01c979b00de20a4417886710f2091432e902703fa3d74025c431269500dea17882a802316d480f804b204611bc00885a3000613442f584cf0bd2393c8148037200a408c0018deb00fa2b2c57b84fb09b63b0c56f91e10ca20142025c0112af6134472780030b4616d480f8011000215042679029204211b401b90050af604fc2f585b30b6200b4012880707d62adc153401189ea00447e785a309a216d4727901f01ba00e40018071002f408441588ad00d1004627a85a30006128c2ec901f032e3d7426884cf1c9e40a4810803900d2232446788d105c620ccbf2902700ee40ac42d90128007)) (q (ReplayFast.packedGroup 6 0x23bc9a382f280af01540448e4f01aa393c2dc8013203e0044786800320420c6441488d110aa499c05b82af2d7a08d202ac01100263c3402b8fb303b2002c2688e4f203e010c001805509ea036202bc013203e00447868003007a3d7408083f9204e40841578045a8da170c42f88db24cd004e0088f0d0006004c76180e920421314812800b01b607740ec8fcf1f66132c7278319105200f47ae82e307f2409a01ec11305cd004e23b80111e1a000c00080450a1e014c05281d30996393c01a84c5204a0384038882b2252004c25a85a30bd604dc08081031eba5b147d940138992000428791470546004c01e80530002143c0528547277a575201ec50f2bb500560088f0d042e08740df8fce8017032c00583090016404c0658e4f007a005402c80030d6e255c193832d02d5002e06580eb064e393c01e801500b2004478680c102063ecc0808f5d001603fc047902501b600ec001800100aa49e427a84f9105a408c23b87f7072a09e4813900b0a62015c7e780ef10e240ac80e82130109005604780890002401400a8327059a0cd4809836d0745005606f80111e1a03040818fb302023d7400a902501b600ec046883922d201fc81096c50b72009a06fc0df01d7393c001895681bf037c72780111e1a03040808f5d02063ecc10e801501fe00f481280db007602240018001059a1abc03888291056234441b93572046151c8109027004e015c2dc82e71f9d03060658e4f204a036c0088f0d0076022400183190182255a065c4cb007b409480f9261107221448b480032502393c0088f0d007600f42d280d3026a40849308839119a45a441a84fd01020194065846d24060bfc248880f0f7a0a3437683ab22e9034e0088f0d0202040c7ae8fb3034e5b141ef9020807b498441c885101b600ec01e8015026d032e29780ca811f40843a9902500223c3401d852f011e407c065c4fd0195023e2658753204a036c0088f0d0076000c7279281203e49e402a8829106613d427c886711ea408c07490210a5e156c32d80d3204e0bb4ba38fb30bea478c0478fce81a7036c297855b000625bc1718fcf1eba0b9c08980d281bf393c80280032d0a404a022d02100a6143c00091eb228e11dc2dc80111e1a000c26584c5099217647279025205212d401a80e10a5e0a8c03880c5002620a447780ff11a2037c0228f5d0ba24ef2074c4770b72000c00080810996131426490211c9e0b0c812902901c249e429780c5105223bc46884bb0982005416f80df0a923d742e8902700ae3f3c074921680af004478681dd0cba015a074c16f06aa069480e40df80064744869852f00223c34000873922f65e7ca368fcf1f6640748138375072a176c1b884f520564804809408f80223c340ec8103105220ac4338837011e06f206cc0111e1a3ecc0ec8e4f0206000c000901f250240942a0867d0af64084267846d24f240a4414882b11a2219c41b932b011e40ac0de87670ee61dbc2fa957e811f004478681d9000208341059027203a151c362868f011d034e06d80111e1a3ecc0ec81030076000c32d91451c9e255c03880c1905644a421f8134809f01b406c902100223c3400180dd01be20a441788d110f2013c0e981dd1d864c7c304902705c64ab47ae404f8a82000c00084c5203e03a42bd84cf20525f948158773049e034c80989750182013a074c0030cb619ac1228207204d037e00892cd1e1903660088f0d00061344727803501ba482481084d11c9e03740088f0d006a3ecc10081d50a9a13640018245098a01c44b9901f105220b497a88d110aa03648bd92671eba089415740d9800225d42a080111e1a21ac91480d920261abc1b88e7681b30804000897501a640ac81082010106019429e816881a7000c1b9837f20264074060c0e323fd02fe2dc85c301565b147ae402d8642474c3f7801f005a288cbba40ab8b8603e2049c0111e1a000c112821b04423d747e78fb303aa1dc2034d79b238e0be2027c21f2039006e06d8556802300442f3801b007f17bc055401b8022196c00181d3007e3b0c02781ed03d23f3c7d98083040201a480f80bf204a03941228877105a5e6c727801b204213547ae806508da14bc0838092817f01a480f803f1d8607b47e781e91f66080400881d30cb6000c2688e4f00720374a284069807e3b0c0f68fcf03d23ecc10081d3002201a405f84c71c9d02fe32d800301ba091443b8879105a02fc8da9004817f461c28a8deb068a0cfc185901320160abc9054069807e3b0c0f68fcf03d23ecc10081d30022196c001902501ca091443b882d09960f3a024c4f50a1e07142ab403f8022074c32d803f203e012472780691f9e02fc812805781aa000c93c8057105e409c43c8776817f00fc262901e811f402c202901280d301240e9801103c6092c7d980691eba177c0cb40698cfa393c06a805f0102409403483e700c101a67278003105249e2030c20900062154433892b227a4d2c1aa844f07b6117c80e404981da00fe01f80db01aa01b4812403f83a6004432d80491eba00fc2689025204214bc0c1403f83a6196c0018e4f2502409433e8fcf007e1dc2024c01103a6196c001810b033a46b4813801b1c9e4a04812867d1f9e081c1eb403f90ee00a641692788037179c02440118006006c034901f00c200440e9802909ea142c761803f00df) (q (ReplayFast.packedGroup 6 0x86c32f854b20560d741b190130676402a00bc0111e1a04040099023204214d403280151f9e021c001946d204e086c2658e4f006a01c40308828802b408400a8019203d0056009902308e6005c00a90250cba039429b800309ee01a42ab8e4f11de00dc8b480268033005400c8ec3002e409432e80e5040e000c00084cb018a21dc47780230489005600b82070026408c0088f0d0006131480f8043002a1344727902101ba01c44168316802b005403640378b72005c3158011017e170c0558040802b02bc0088f0d098a407c02180132046005c29b800300e220a481092b705c63d742678037002a40a480981a105bd00560099023043a586c00a403780020d6c1ae901d245e40aa011c1d3009247aa00bc017204d00660088f0d03ba002a00bd0210026408c0088f0d0046005c00c85b90ba24d9c03b8f5c802f00447868023203e010c0099023204211cc29a80030cb619ac2f685ef204a039427b80690aae393c47784d522d2233481482ff09221b0c35180370d6a005a011c01320464084239853500ca004478680030002131426584c9204a393c81480e5006a01c4062882910d6234425e82df0bb6407410298372016269411082251f663d740ea922908625d1200cc0132046408429a8065010e004478680030002407c00c854309a2133c727902901ba4adc8d782df1052093c495835501a208841128fb31eba07540504019a03e004c811902108e614d4001902501ca13dc00c84d51c9e5e6c95b8829106620b436188d1118e23d4a4b84e11b9217d43a9873320561fcc3f6854b02f2008a00cd01f0026408c81284f701ca408481484d700323ecc110804b1b9223bc476916911be0bfca4b82df0bea5892025c0010eb61d5480989f1205500660099023204a13dc07280111e1a010c239853500ca021c0018001020607540058ec300960b241898019202640ac80283730bb6512c80e88c92272203c8058263012d012e0ea82010206010c47788f110a221e409a843922450066009902305920bc4809401380963b0c00c8fcf00223c340ee800b0026407c0218003009e13d4037404ba04200647e780550a16409407280111e1a004c80f80430006019429780571f66020c081820103aa012c4958847109a21b4408404b80be012c02c800106aa0344113901d23fa0d6c809833b01460c7a02fc0110032015c02a851103ed015e025805900aa142c812852f00323f3c07285130a22000c0008deb044203441aa87eb0cda0bb42dc85d11eba080c291404b80aa142c8128013203e14bc00c8fcf01ca13d40088f0d0006409c02b82070cba09142ab81d511de012c7d991691c9e02fc901405980aa142c812852f00323f3c07284f500223c34001854709ca409c02b82070cba09142ab81d303aa23ac7d982e32a6a3d7202ac0191f9e004c80f80111e1a000c0008055204a039402c80cd0a56151c8138057040e197412281d303aa4acc0528fb31c9e0074bcd81cb105217d40bb405980aa409400c8fcf0026407c0088f0d00b2017c2dc85d120423d74297926700ef4354b48405fa042016400c801100be393c95980770cce07dc304961680ef017c72792b300b2006400882ed03ee186c277405f80aa40942978013203e11b403280590c5600647e780e500223c3402184d900065e6c95b882911a2219c90187bd00be196c1768fb30106040c10081d5109e06f4914880f2122161c1d4869121e9017e0018055204a004c80f979b105e21e4297806500b200647e780e500223c34000809301a20d5402f8fb30c1213ba02fc083040207541d0405980323f3c02a902501ca00447868003204e081c32e948100af408443980590006004c80f8877105a5e6c7279169204e00647e78011240602fc05582e3008301047ae40558032013c7e7401980223c34009901f008600046f580551d8600642a0850b0cfa15ec81084d1099e40a402f902b00ae5f9202fc50b0a821dbc3b395192b1613b202bce4f000656da00cd0252042000c009901f0032393cbcd883311ea20a4468882d01c2017c02b80551d86000417f80771eba0b9c0d1803d042e060400e8fb301060214106820b204e407422d8374810b14bc000916b06aa03442a4902b010a1cec1ae900b1b92404c27a937c80ef14bc02b80470006004c80f80191c9e5e6c4148855105a038402f800128da409c33782ed06ea3ecc1aa8083041245aa023c0111e1a03fc0808090803301547618013203e000402384d5204240a4032846d0a5e006403b80d3097a0b7c2a4816f014e407442a80ad20261d6c1ad88ab064e4ff47d9820b018502b6001800101de216c7ae946d204d029e23680111e1a010c46488eb292a124480286ed05e237240739012803306c400080551d86011c810852f0026407c236806509aa40a40088f0d09ea02948c281d31f66020c0818019015a0834104902701663d72047c001008e0044786901f0086000c901807709ea02948c280a703a63ecc5ca810315b2122409b40578026407c001805910525e6c02b8e4e80b316e4009901f11a2480c81040578b7201547618013203e00447868003008e1354810902900ca11b4901852f00ee13d48c28fb30106040c05880191eba08342e8902680ab004c80f80111e1a01542dc80570362408426890250016036c27e92030a5e074c0ec91691f66) (ReplayFast.packedGroup 6 0x1478c8f17005e381200cc6150c86182c3cd8809284e072430a86430c1e010442587cd038200941ed865b0bea0064290872f064e00b400380231b2600ac1f8832900b304bc039402d805a0164792908921163b6c02181b880b301640028ef91e56041479440598086017c02c8f9d1f4206e475c40598202016202fd08d1dc606e484740598b86496ca248638805b42148438f231f1e1b6c841402b800e36c200cc6150c86182c3e68025252e004408d801921560efc01640198b3a28a41df97e10695003e000884b04ae03dc27882e9027900062f680190012190c30a865b004a0fc4015821900b2097402f87a10f32182cb9282fb26e6117c067837b00c2095c007842303a6000415f96110dba1dd436895db1d9641b4766818320cd016602c802a80bf086401280090c8618548ed825d0f421e643059725264e4c9417d937308be033c030842300bd0186126825106a5017e12b800f286e09dc74e8bec80b30864b73402b8032190c4048615295a20043d087990e921d2c30597250c6e54bc015927509d9006602c801900d219f4321956910122004a5687a100120fc430a860b2962018440486430c2a2004a5687a10c16152402f83552e4a0854004839125064c9c26c87312ad2009432d85f50bde095c007842303a63b2c00080631da241dc8379063058e1b2c29783a51986060c98740638002018c765865b00da3e0c7578f7f0a62020410980ba80db00040318ecb2506196c108806d1d9241b4b9c90611d9a41342988183190a330c33c930e80db084429d85c3148a5942034c2530295006617d82192dce086402c80610c86568c12e80250f425c949928069019e0dec2f7842304ae003c00081d30cfa3b2c0b3832700120fc4036801905064c5c4158837011a3b343688ed480db190cad180250846476c12e87a12e4a4c9c26584d50006026c1f88023086604b2034c643101205740684061a6e603dc32188090c2a52b440087a106e6182c2a4805e80b3190c404861500b2183c3058215131501662f7864300b2568c404880104ba1e84b92800907e20094211815d00c203c44d0837b0e1a000a030c67d00c1003e0f2800e80c3190c02c88091392033c99f950080b301142a480590ea1017e32189a102de0424b92405990121854511864329ce129202bc0092b350156328854923c1014e4c38c7480a30094aa4404f8bd20d42025c2312c7500de3868036809317ac023c025295d0116023880d008a15cc9eb846102a1011e3858723019220345f9864911350116391880d0cee06a2020d6c5168e4a9a01ec361202900de5e184ad02bd00a653a8400804f160416a4023af5e03f200cc3dd1ce5005e69d802504c90056b6191372c461832009c6370023190c12e837f2959002e92791e880070004b08822e800300042688e4f00223c3401a80190026408c81080032f4d000600c90210026408c0088f0d000640949b388db106600049a08e4e800300040e9800b1d8600547e7801704a2004c811801920424d9c4699129204a177c26584d5011e40a200bc0151f9e409400b802701c2008a013c01320460064810936711b620cc00a8fcf002e00447868003266a008e8a28e4e8003006400b9021002a3f3c009902300223c340018027204a00048608e4f006a03849ad4001802a3f3c00b82170002196c8658027204a004c81190210a6a008c7274027802a3f3c33e80151f9e005c10b800103460962011c0151f9e004c81180111e1a000c01a80e100d201c480f883311ea155c27a84f923163b0a00cc0190b7200547e780170022000417381a3022e045408e40198b7200547e78017042e004c81180111e1a000c0e980191c9e00d40d18047007a3ecc011866f0cfa409c812820d0bf20384a2b4023802a3f3c000825e803316e400a8fcf002e085c0098deb033e0604b6282931f6645142f697c5002a3f3c0099023000619bc26a9027205217e40038ade802f408400a8fcf00023d7400c80170b86409c10d81b122ad005e00b8f5d0026408c810936700223c340808013204611cc29a80030002234c46b88df21a613840b6946d22f65e7c1ed90271f6640742ed9325278500667ae90210026408c0088f0d0006393c01a801900464d9a00cc0271c9e005c7ae90210b72170c81380151f9e19bc10d80111e1a00d40099023204211cc29a8003003240940708071105220cc46888c711ea5d044dc84e1006e156200cd021002a3f3c00990230006431400c85f50a2a26e4761802911c1009e0088f0d1c9e00d400b8f5d0202004c81190210a6a00547e78003203e011401390270b7219bc0209025218a17d44dc926d11c1010600a8fcf0436004c811853500065e6c070882910664adc46388f50dea525cb8880378e6617d4b12902a803300547e7866f0436408400990230002150c862857b099e17d481489b911c2226c8b482df2e81005e0088f0d1eba04040099023204214d400a8fcf000600046f584f5002e409400c901f09f63b0c2688e4f008a409c2a186730c6a15ec01385b921860144ae740278086499c011c8d711b6434c41987f52d7900667ae8017098a409200bc4f50026408c00a8fcf000213e427b8ec3203e014c8c59147230a074c7d9801701c20ffa00bc20900223c340809021002a3f3c0099023002e215c42c8869062e06f41aa85f9204e)))) (q (q (ReplayFast.packedGroup 6 0x1ee40387c30f3210e422080610e4e509c5b2402d805a024c3e187c907e2009404d80650afe10cc58080951a3101963e18454805b028c049402781261f0c3e483f10f9a1f2c3da856f004e00b46d18cb3074e009403293b10d1a3712032cd87090612246e08b952b3500b601387c30f9615bc3e483f10f9a1e7c0168cab197632d4650862d00ca169c47b890d16163322032c4830912330c97f8cc9265a332a016c0630f861f241f880650d0e00b404983a7004e1f2c2b787b50c5a4a4c3e18067887201ea032c0930f86026caaa402d8126009c3e187cb0ade1f241f887b50f3e005c6e58d8b005a1a346ea402d874e4ec424184891ba64bfc6eb8dd50e665eda013c7c30f9615bc04987c907e21f343da80a700b2019401680171b96009c5f740658ade368c6598db9074e56bc44f93b111ee245424185a9023e04cc5c183672cc100b63e187c907e2029c02c80930f9a00b4bc740598d0e1a346ed402d81261f0c01287cb0ade486c484893d1286249c48883a7014e1f241f887b500c618b40339093233a171c2e4804709b2041c03284b700b200b4055872d2b3501663e18025100e56e4acd402d89ea024c3e187c907e21ed403f802d00b101fe03f87b513264ec2055d21b11fe24f44a183a709ea1bac38984cf09920164bf4931d077604cc04a8b9680b336d46d68db32bde10ac098826705220162053c79f011d028e3e587c329d502861d386870dda56bc8ba88f7078e16a204ac687074e486c21588ff078e4c72013ccbb127a486c48888ff0b52009cbc940938f861f240128c55012a07d404d80232b361f0c3e483f10f96009462f8c6f0f9a30343da809281371e7c04bc0610e1a5e1204ac0250f86566c40387c3004a31543e58c5f0f9a30343e483f10f6a1e7c7498c6f0d0e56e4bd69633075a308a049cc23075a15fc34390eb085637949d88c47051654b44a684a081230514092408d8a920232047c72926250236012817109e502263de81ae810f1a0c14d91d2810b35340128a368007000c0b340838f820594458890321f6582c2e440818c5a588202cc05921cd01e602c81de80ef016429c407580b246f2039c059222d01c602c911880df1c649f0406d843e0884ab44069adde09c41924063aab6009460b40618f861142028c7272e061a0a019c051259e520c47e890111d2219428184ff01b600940ed8089036e566c580829f2a5a0c9c4a28c690bde188402381f903f608ac08f8195031e00cc90f934a80bf001c3ee405d825e005a02cc02513d2270c21889bc80ab33442198025185101360128ba880870094a884041984a10c4608403f886610e4666403b804a303a018d55d183100b61f28da91b6100ae3e1880513b1006e40587270e2255e200cc4391831005660f807d2745004eaf884ec80231884511400f91fe486a005c7b102c1000e1558002800b23e4487802680071c1c405839d01ad00060a5800300021f244a8801317e2190c002800b00f2142c05a400b8002000c0a4874f0c86202444989510466087c4d440058002190c0a4874f1012224c30a860f043e000c4a889a880070094001800b001e055c2c88004801f003c00180010f922fc4002879b0f52159c168400f8016000c30a86432ece009400087c923c2183c02e81568017000c30a86430002202444987c900164994307400b800206acb70880900061f24002879b0f520b6c16840058002190c40488930f924994b924003800205243a7884b0aea009432188090002224c4a881492dc22fc412a92a11e92055a000c5ed0bde0004b70800310961f3400885748007000c00280012dc21854005837d0aea052c0e181f680170004b7084cf0002001432186150016177c00a800f043e07dc0a5400f8452070c0a5400b80060004b7081a1004a108c0008aff2dc1000e00096e10016190c40486152b46046c12e8801004a1e843059725043e17bc211800f0032000c00483f0803345341bd897501ea464a007c001099e5b82005c6430c2a15042a28462800b00142f3803e800b0004b7086430c2a00143d087990c1600942a0832b09da179c2f79562800b0004b7080110c8620243ff8005043e15d2002c0012dc209742a280110c86071c3218e9f0465000632188090c2a0004002825303c65c9430787a10022064c0094005800200940d5804c800300043e680050026052a002c001001e002c08d867d0c8620241ed86150cb614ac2a487491382183c305804103a607943cd84c909aa509c2908005064e0ae2002c019000a006c0158031031201d441790d3065e00b476e40319196455475b402d9dc25a0476b402b9bf237dc6f886db1bf9006e0028019005e02f404a883f11ea006c7408e251cf61b6c743400580320014017802a80330a0c00c8005005738247078dff1c1a041470540198076010c6fa400fa52e046c321884b0c2a09440e68254801717b401280010cfa4a5c08d864310121f3442583db0c2a196c2fa800f03a64ef40098253038214ac2a480550c1e182c02081e50f361674a13801910e20b0419390ad067a002c015802d09965dd4018805e8057001c011802b00b20fc202fc05f00c200bc76d8edf0db63ae2030ce7f1c521b6c742402f81aa4d1498b400b8cfa0f6c32d800500c2132c01783f50016001c15640618652364c016400b9e2a3c4c0058e10805f) (q (ReplayFast.packedGroup 6 0xb400f835f0042027c01385ff21fa4dc46bd4021805a00bc1f08020805f3cec96b8f40805b3f4c7e68fd100530d6c96b4027803e22341af80219ff64b5c7f2401f9fbe0e7c7f1401b9c66385471a8e2d2b2a38e200ac003002a006c71f8e2d0bf2390a00dc01b1cfa399c72c8e831d12038c29a975c802b0c9c001800700021d4c00a801f01ba00a40108027208241647bc905f1f720d7c1368039020e1e2a014c02920363ec42fc90188053009c816901106ae4b5a013c025003600c200fc01f00423f6c7d485f91fad008635d90db00721b2c130401f9fda3fac7e686cb010900563938327000600040128753002a5ee41a781f30042007c7ea86bb1fcd008601c80351e39007e0128031003640cc35d905a803718b402a8241158a007c566401582ae02941418ebb005e00c476c8ebf0c5a29aa005c00b02cd004e2f18052802317a402940098012059a006c71100a50026038839d0016014c2bb800900a1002e00d80528013014c3e19053100e2dd40e8836f04f2002487c95690ca6006c010876b01ea115a004c071100e014c3e1806b03a20dbc18d83c90ff24c9417d87270b3a004c307861b073a021a003c8070e8a001c0b38727229d001e413806f12fe158c9a4400180ca17b40128001004e118421f802c8003000403185ed001a136c01985df0092201c00880090ff618ac2fd891112625f8c0228007004a00a449693a300160052014c5730c921bac25840098bda0004031800d0066004440384db0bbe012402b97e309ea011400380250e621d2c3fc967f128623ec2b985ef12f600dc11d800908c202a402c802880170a3c230800a806717b401286d70e4e00ca029c02500a500361cc800c800f001c2494057800e015a014c00700510166003808a80a7001c1564049800e15ba01bc00714e900ce003959a805b001c5ef4027800e311a00ac00718a900360038d768017001c5f3400996f2001e0b3813b0066052c004805f12d624a44b1890f125e001c013800b0b22018c2c7857d02ce189400a828b001a002c3d4802705164b7cab9400d8012017c4b18941004e002c2c880630f521e943d0800d02ce1a24963830d00b600da00ad3a30d62120c15980150dbe10e408f85e7005900de2dd82cf00cd00b602a8d610c5a00da005c009004e052c0a6802702960164bb2811f028201242f385d9005a017c4b080252ae61a2403e8053078a10e402a87b9103e161c031828112f259c40054053800e017c4b1892f27b21a244b5892912d2208c006802702ce0c9c60c8075186226fc02982d703e901d602f896d118a25ac494886312c62504003824125da5f54713818f17961c742a9821100f201d4234407d80be258c4a0800712d2208c006892f004a052c01381672ae64f64b7b898303e90166003805f12c624bc241802527b255ca016c025004e01f4004805f12c624bc35893a3002a120c36f8439023e1104bb28b60804f00b4004400d801a009a016c025001a00b2027d31d0085008e0978042801b00340114047809e011a02bc8270ffe1ff41f8862b0e62244a010c0d10d4a591200fcad905322b6a00ec01f003a008402b83c10b420162029d4c70dc24a5429f835d00a500fe01f808c80f700fc0484071807e050a034c03f00d101ae01f806a80cf00fc09c4065807e1b72030c03f2159016601f87aa809f04a45a1812f162900de2fe95d90cc100360068009009d00362f5802529b600dc2f3800d004a00c2006c059001a018a02cc04f0bb2017c4b5892912c625044978007094600942fa8a2921e602e404e854d2ce2012404292ed0f6e353c1168d4a801b1f3403084a30132188c2ec800d0b220a5422e8059047a0b4c22d84110f4e0ef437384e704710186012872d14510166063817d0b2a16da02bc01f00421a82029d4c72faa014c1038070801f15fc007941680a7039c11f86648083062c023403f8f5a00fc3d982ac807f1ec4011c14b00460022019c0250e99009e01280268047008c09d81668047059c012802302ce00941bb874d005b001ca88826f004d008e0fa805f12d2208c00395110e9a0ed4895848300460a2c0908027807e0102011c05f12c624bc003801527464652008c7cd0012004401380010f861f2c2b787c907e2010c40480250f6a1e640168753006631bc6328c1f186e014c011843b175e015cbd682c5188d00ce004955500120fc402c8001004a1bb401983a7224e1224acd850d00ca365a02bd0ad029500ce004978e805b009c3cc80330a1a00b2019c0270f9a00243e180010022010c01680571bc237746e78d990336136c019405788c2009a016c7c3004a1f3402b4011804e011401287c316020044a438026802300b401387c3101200940308c1f17ea0044a9540618f86009c000802d0f9615bc3e483f10f9a1ed400080612f1e019634683a710fa24ec03393cc80c320240128baf002254b2016c7c3088d009e3e680090f861e7c049802d00f60194013807f0f861f2ca7587c30f920fc434683a70f6a1e7cb1984390906018494e8d6c80ff023c6ed402780ca009c03d80930f861f241f887cb0f6a02842bf94ea804f1f0c0128027160101ee04987c30f9a5e3a016c0930f861f343cf802d1956328403d8097198501ee3e587c30f9a32cc3e483f10d0e55dc47b80891911009e013807b012500b60138093005a) (ReplayFast.packedGroup 5 0x2e840308b12800b004400a8035004a01540218587000a306464895c1074e002601788f6800b00d401282bd002218b402190a128324e6c4828b17000a2e9421a803a800f004400d803500260054012800713de002402a8043186a3264a6f8d62801300540128019004a0904004804b13c9002601a8a48800f006c0098025001252bc02a8015006a009400680071831003600885870086005401a95c111ee23e44818925001a25dc64883a7005d003601a8015191642846954009802a009400c80090036004c01294af002200d40128241001a58ec492892711f2241c850843b08722e841728bfc801b090401284390022312461d97d5175224945ca88f92c11002600d803500260054012800d001252bc60c8007048210c460a80110c5a58ec493890721422ff40078bfa800f01545fc8033000d0026009801b001a00d400a843900aa002400880430c5a003c55794191915003e2448026801b00540128c67004a00343168172801b00441f68035004a0034a578c0518b200c4617400d80220fb401a843900aa2ae4a0c8c92801300240068025002e2a8c60c979d18ce10e46b08c910d12003a019c033184900d60068008802f005400880168067154461a40278aa24402004c009004d0076012801c806315fc7799104805f020c029402d80da014a015c2a900a500a616c8052804f265c0294021900a014a00fc7c300a50076a57801b8be2014a00ac5ed00a5003620d80528017017460c40098e2a014a003c5870101000e30d8062800300043e380528003001c0008807004a1d4c02980030f860024031801100260b2c03d801d03221d2c3a4803f005607fc16c806d13c600340348167064e002c2a687730be213442b484c52ee600c400a862b044e006c00f80211c9a394c7258e5501c60d5c0134021aee651540108e5f1cc2398c07180278a6a01ca010d773004238bc70d95951cc9008613680e300e60e348bb88a509ba45fc74291791cf1007e06e801f0042009c1af826d00521aec039838d22ee00e445284dd105a46ec7c5402981ba00a48dd83e1105a415418b905680533dec7b98f750a6a5d0a013c027274e40ea013c6bb21b600e482586cb20910086010900f201a00a48044021804e00840208f5a80430374017401f81ba007c0108027005a00be1c69719114a00e441691bb1ebd00b606e90171eb63ec480c90150316041c29a9336804f0d5c01e402181ba403c7d78f590072477200fc01f06ca0d7c1ac903a803f037400f8021207a3da481f853500ed008635d894b00723db200fc0dd23ea09b4928917f249a00e4452824103160e4c7b8401b8cc6249448789410036))) (q (ReplayFast.packedGroup 3 0x102a002c011004a000c00e8013000a0154021931d0afe23dc0b1802e800b009400980150a52004460c824102ca063c43088f9009d000e008800d000e007400a80250016047c002801b0026000c58d812b162e10c40234003802200840128003001e0154021803b0afe0eb401788f702ce01845118c252aee30ba007c011006a0094010801f0862304c60a80310c562244014802d03ed00360038025006a0bbc5fc40078022008c00e4005804a006ca5780070042004c00a8025000a0064120800d009610e40268061144d00360088241006a00940ba963b124a23e421d800d04e600ac5da400d806a009401084392772) (q (ReplayFast.packedGroup 1 0x10ca0b857f0011001601a84390561000e0088003003a00840098015006a009460c800518162fe45ff8bfd04824c7447c892508765f545d08bfb00c2) (ReplayFast.packedGroup 0 0x2004c00e8003000a10e400883a700aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37984 : (runProg 6 (evenMask 217) (s37984,get4 s37984 0) p37984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h84 h93 h96 h99 h100 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37984 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R Z3261 u125 125) 127),(R Z7469 u99 99),(R u1 Z3 1)⟩,⟨(R u7 Z707 7),(R Z4434 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1384,Z5319,Z1384,Z1384⟩,⟨(R (R Z2320 u46 46) u61 61),Z6735,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3489,(R Z7780 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z851 65),Z4784,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1706 u99 99),(R Z5425 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2500,Z6869,Z2500,Z2500⟩⟩,⟨⟨(R u1 Z389 1),Z3715,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1017 84),(R Z4924 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5555 u93 93) u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u100 Z2700 100),Z7073,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z544,Z3947,Z544,Z544⟩,⟨Z1182,Z5026,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z5719,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2926,(R (R Z7250 u28 28) u99 99),Z2926,Z2926⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3328,(R (R Z7590 u28 28) u99 99),(R u65 Z23 65)⟩,⟨(R u71 Z746 71),(R Z4462 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u84 Z1440 84),(R Z5337 u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2390 126),Z6756,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z293,Z3545,Z293,Z293⟩,⟨Z895,(R Z4818 u93 93),Z895,Z895⟩,⟨Z1746,Z5462,Z1746,Z1746⟩,⟨(R Z2556 u117 117),Z6895,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z441,Z3757,Z441,Z441⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z4946,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨Z1972,(R (R Z5581 u93 93) u117 117),Z1972,Z1972⟩,⟨(R (R Z2744 u54 54) u61 61),Z7147,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z578,(R Z4066 u93 93),Z578,Z578⟩,⟨(R u84 Z1227 84),Z5193,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2131,Z5758,Z2131,Z2131⟩,⟨(R u121 Z2956 121),Z7285,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3382,Z7640,(R u1 Z43 1)⟩,⟨Z777,Z4610,Z777,Z777⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5367,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2427 u63 63),Z6788,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),Z3611,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z932,(R Z4836 u96 96),Z932,Z932⟩,⟨(R Z1790 u36 36),Z5496,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2612,Z6941,Z2612,Z2612⟩⟩,⟨⟨Z473,Z3803,Z473,Z473⟩,⟨Z1109,(R Z4968 u93 93),Z1109,Z1109⟩,⟨(R u71 Z2007 71),(R (R Z5613 u96 96) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2849 u63 63),Z7194,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z625,(R Z4262 u96 96),Z625,Z625⟩,⟨(R Z1282 u93 93),(R Z5228 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2206,Z5805,Z2206,Z2206⟩,⟨(R u57 Z3034 57),Z7398,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3433,(R (R Z7734 u28 28) u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z810 u96 96),Z4735,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u30 Z1608 30),Z5391,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6822 u99 99),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z3665,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1000 84),Z4883,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1894,(R Z5532 u93 93),Z1894,Z1894⟩,⟨(R Z2660 u99 99),Z7028,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨Z499,Z3858,Z499,Z499⟩,⟨(R u7 Z1143 7),(R (R Z4987 u96 96) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,(R (R Z5634 u96 96) u117 117),Z2058,Z2058⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7220 u99 99),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u30 Z666 30),Z4350,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1358,Z5268,Z1358,Z1358⟩,⟨(R u108 Z2274 108),(R Z5869 u117 117),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3117 108),(R Z7424 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 (R u126 Z3293 126) 127),Z7567,(R u1 Z7 1)⟩,⟨(R u7 Z716 7),(R Z4442 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1389,(R Z5323 u117 117),Z1389,Z1389⟩,⟨Z2336,Z6740,Z2336,Z2336⟩⟩,⟨⟨Z247,Z3498,(R Z7821 u99 99),Z247⟩,⟨Z859,Z4789,Z859,Z859⟩,⟨Z1729,(R Z5429 u93 93),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z6881,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u1 Z402 1),Z3722,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1021 84),Z4931,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1953,(R Z5564 u93 93),Z1953,Z1953⟩,⟨(R u100 Z2704 100),Z7079,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z548,(R Z3994 u93 93),Z548,Z548⟩,⟨Z1202,Z5036,Z1202,Z1202⟩,⟨(R u57 Z2097 57),Z5732,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2930,(R Z7256 u28 28),Z2930,Z2930⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,(R Z7595 u28 28),(R u65 Z31 65)⟩,⟨Z754,Z4546,Z754,Z754⟩,⟨(R u30 Z1455 30),(R Z5343 u96 96),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2396,Z6762,Z2396,Z2396⟩⟩,⟨⟨(R Z297 u69 69),Z3550,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z902 84),(R (R Z4822 u93 93) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1753 100),Z5470,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6900,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z452,Z3762,Z452,Z452⟩,⟨Z1077,Z4950,Z1077,Z1077⟩,⟨Z1976,(R Z5599 u96 96),Z1976,Z1976⟩,⟨(R u126 Z2815 126),Z7165,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u108 Z582 108),Z4086,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u57 Z1242 57),Z5199,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5774,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z7294,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3388,(R Z7660 u99 99),(R u65 Z63 65)⟩,⟨Z783,Z4630,Z783,Z783⟩,⟨Z1554,Z5373,Z1554,Z1554⟩,⟨(R u127 Z2437 127),(R Z6799 u99 99),(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 Z329 71),Z3632,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z941 u20 20),Z4854,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5504 u117 117),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2620,(R Z6975 u99 99),Z2620,Z2620⟩⟩,⟨⟨Z482,Z3823,Z482,Z482⟩,⟨Z1121,(R Z4972 u93 93),Z1121,Z1121⟩,⟨(R u71 Z2019 71),(R Z5618 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2859 127),Z7199,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z4278,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5232 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2212 u44 44),Z5818,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7408,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3443,(R Z7746 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z819 1),Z4740,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5401,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2482,(R Z6839 u28 28),Z2482,Z2482⟩⟩,⟨⟨(R u71 Z361 71),Z3675,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1004 84),Z4889,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1908,(R (R Z5538 u93 93) u117 117),Z1908,Z1908⟩,⟨(R Z2664 u99 99),Z7040,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨Z514,Z3862,Z514,Z514⟩,⟨(R u7 Z1149 7),Z5006,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2068 100),(R (R Z5639 u96 96) u117 117),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2908,Z7227,Z2908,Z2908⟩⟩,⟨⟨Z683,(R (R Z4371 u93 93) u96 96),Z683,Z683⟩,⟨(R Z1363 u28 28),Z5279,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6298,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u126 Z3207 126),Z7439,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3318,Z7575,(R u1 Z14 1)⟩,⟨(R u7 Z723 7),(R Z4447 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1393,(R Z5329 u93 93),Z1393,Z1393⟩,⟨(R Z2346 u125 125),Z6746,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z270,Z3505,Z270,Z270⟩,⟨Z884,Z4794,Z884,Z884⟩,⟨(R Z1735 u36 36),(R Z5436 u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2522 57),Z6887,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u65 Z422 65),Z3737,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1038,Z4935,Z1038,Z1038⟩,⟨Z1959,(R Z5570 u93 93),Z1959,Z1959⟩,⟨(R u84 Z2710 84),Z7104,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4014,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1207 u20 20),Z5042,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2115 121),Z5741,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2945 57),(R Z7273 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨Z35,Z3357,(R Z7613 u99 99),Z35⟩,⟨Z765,Z4566,Z765,Z765⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5347 u96 96),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2406,Z6779,Z2406,Z2406⟩⟩,⟨⟨(R u7 Z306 7),Z3572,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z906 84),(R Z4828 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1757,(R Z5477 u117 117),Z1757,Z1757⟩,⟨(R (R Z2586 u54 54) u58 58),Z6909,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z458,Z3778,Z458,Z458⟩,⟨Z1082,Z4956,Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R (R Z5604 u96 96) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,(R Z7181 u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u108 Z590 108),Z4214,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u57 Z1251 57),(R Z5208 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2166 108),Z5781,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7321,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3415,(R Z7695 u28 28),(R u65 Z67 65)⟩,⟨Z797,(R Z4658 u117 117),Z797,Z797⟩,⟨Z1565,(R Z5378 u117 117),Z1565,Z1565⟩,⟨(R u127 Z2441 127),Z6810,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3642,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z947 84),Z4863,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R Z5512 u93 93) u96 96),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2632,(R Z6998 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z486,Z3830,Z486,Z486⟩,⟨(R Z1127 u94 94),(R Z4977 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2044,(R Z5622 u96 96),Z2044,Z2044⟩,⟨(R Z2874 u117 117),(R Z7208 u99 99),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z4317 u96 96),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R Z1336 u94 94),(R Z5238 u96 96),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u108 Z2222 108),Z5838,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 Z3059 121),Z7414,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3449,(R (R Z7752 u28 28) u99 99),(R Z163 u36 36)⟩,⟨(R u1 Z827 1),(R Z4747 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1668 1),Z5409,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2488,(R Z6846 u28 28),Z2488,Z2488⟩⟩,⟨⟨(R u71 Z365 71),Z3692,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1008 84),(R Z4894 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5543 u93 93),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2671,(R Z7046 u99 99),Z2671,Z2671⟩⟩,⟨⟨Z522,Z3868,Z522,Z522⟩,⟨(R u71 Z1163 71),Z5015,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2072,(R Z5644 u96 96),Z2072,Z2072⟩,⟨Z2913,Z7240,Z2913,Z2913⟩⟩,⟨⟨Z693,(R Z4402 u93 93),Z693,Z693⟩,⟨Z1369,Z5298,Z1369,Z1369⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6714,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3247 127),(R (R Z7446 u28 28) u99 99),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3323,Z7582,(R u1 Z18 1)⟩,⟨(R u71 Z739 71),(R (R Z4453 u96 96) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u84 Z1428 84),(R Z5333 u93 93),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2382 126),Z6751,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z288,Z3521,Z288,Z288⟩,⟨(R Z888 u20 20),(R Z4800 u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u100 Z1740 100),(R Z5440 u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2541 121),(R Z6891 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3752,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1049,Z4941,Z1049,Z1049⟩,⟨Z1966,(R Z5575 u93 93),Z1966,Z1966⟩,⟨Z2735,(R Z7132 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z574,Z4038,Z574,Z574⟩,⟨(R u84 Z1215 84),(R Z5047 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2123 121),Z5750,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2949 121),Z7278,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,Z7624,(R u1 Z39 1)⟩,⟨Z773,Z4590,Z773,Z773⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5363,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2422 u63 63),Z6784,(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨(R u7 Z316 7),Z3606,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z910,(R Z4832 u96 96),Z910,Z910⟩,⟨Z1782,(R Z5490 u117 117),Z1782,Z1782⟩,⟨Z2607,Z6915,Z2607,Z2607⟩⟩,⟨⟨Z465,Z3786,Z465,Z465⟩,⟨Z1103,Z4961,Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z5609 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2831,Z7189,Z2831,Z2831⟩⟩,⟨⟨Z609,Z4254,Z609,Z609⟩,⟨(R u121 Z1270 121),(R (R Z5222 u93 93) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z5794,Z2189,Z2189⟩,⟨(R u57 Z3021 57),Z7350,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3425,Z7709,(R u65 Z71 65)⟩,⟨Z806,Z4702,Z806,Z806⟩,⟨(R Z1579 u63 63),Z5384,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2449,Z6815,Z2449,Z2449⟩⟩,⟨⟨(R u7 Z337 7),Z3649,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z969,Z4870,Z969,Z969⟩,⟨Z1871,(R (R Z5516 u93 93) u96 96),Z1871,Z1871⟩,⟨Z2644,(R Z7019 u99 99),Z2644,Z2644⟩⟩,⟨⟨Z490,Z3839,Z490,Z490⟩,⟨(R u7 Z1135 7),(R Z4983 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u36 36),(R (R Z5628 u96 96) u117 117),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2888,Z7215,Z2888,Z2888⟩⟩,⟨⟨Z657,Z4334,Z657,Z657⟩,⟨(R Z1340 u94 94),(R (R Z5243 u96 96) u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5855,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7418,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3472,(R Z7761 u28 28),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u65 Z843 65),(R Z4770 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R Z5420 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2495,(R Z6863 u99 99),Z2495,Z2495⟩⟩,⟨⟨(R u71 Z369 71),Z3708,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1013 84),Z4901,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1928,(R Z5548 u93 93),Z1928,Z1928⟩,⟨(R u100 Z2695 100),Z7051,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z538,Z3915,Z538,Z538⟩,⟨(R u71 Z1171 71),Z5019,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2076,(R Z5650 u96 96),Z2076,Z2076⟩,⟨Z2921,Z7245,Z2921,Z2921⟩⟩,⟨⟨(R Z702 u94 94),(R Z4426 u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1375,(R Z5314 u96 96),Z1375,Z1375⟩,⟨Z2310,Z6725,Z2310,Z2310⟩,⟨(R u127 Z3257 127),(R Z7451 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R Z3263 u125 125) 127),Z7474,(R u1 Z4 1)⟩,⟨(R u7 Z710 7),(R Z4435 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1386,Z5320,Z1386,Z1386⟩,⟨Z2323,Z6737,Z2323,Z2323⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3491,(R Z7801 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z853 65),(R Z4785 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,(R Z5426 u93 93),Z1712,Z1712⟩,⟨Z2504,Z6871,Z2504,Z2504⟩⟩,⟨⟨(R u1 Z392 1),Z3716,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1018 84),Z4926,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5556 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u84 Z2701 84),Z7074,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z545,Z3967,Z545,Z545⟩,⟨Z1184,Z5027,Z1184,Z1184⟩,⟨(R u57 Z2091 57),Z5720,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2927,(R Z7252 u28 28),Z2927,Z2927⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3335,(R Z7591 u28 28),(R u65 Z25 65)⟩,⟨(R u71 Z748 71),Z4526,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1443 u96 96),(R Z5338 u93 93),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u126 Z2391 126),(R Z6757 u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R Z294 u69 69),Z3546,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z897,(R Z4819 u93 93),Z897,Z897⟩,⟨(R u100 Z1749 100),Z5467,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2560,Z6896,Z2560,Z2560⟩⟩,⟨⟨Z444,Z3758,Z444,Z444⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z4947,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z1973,(R (R Z5582 u93 93) u117 117),Z1973,Z1973⟩,⟨(R u126 Z2809 126),Z7150,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u108 Z579 108),(R Z4069 u96 96),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1232 u96 96),(R Z5194 u93 93),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2136,Z5759,Z2136,Z2136⟩,⟨(R u121 Z2957 121),Z7286,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3384,(R Z7647 u28 28),(R u1 Z44 1)⟩,⟨Z779,Z4614,Z779,Z779⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5368,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u127 Z2430 127),Z6790,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u71 Z322 71),Z3613,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z935,Z4849,Z935,Z935⟩,⟨Z1791,Z5497,Z1791,Z1791⟩,⟨Z2613,(R Z6961 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z476,Z3805,Z476,Z476⟩,⟨Z1112,(R Z4969 u93 93),Z1112,Z1112⟩,⟨(R u71 Z2012 71),(R Z5614 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2850 u63 63),(R Z7195 u99 99),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z629,(R Z4263 u96 96),Z629,Z629⟩,⟨Z1288,(R Z5229 u93 93),Z1288,Z1288⟩,⟨Z2207,Z5808,Z2207,Z2207⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7403,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3437,(R Z7738 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z811,Z4736,Z811,Z811⟩,⟨(R u30 Z1609 30),Z5392,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6823,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z3666,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1001 84),Z4884,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1897,(R Z5533 u93 93),Z1897,Z1897⟩,⟨Z2661,Z7034,Z2661,Z2661⟩⟩,⟨⟨Z500,Z3859,Z500,Z500⟩,⟨(R u7 Z1145 7),(R Z4988 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2061 100),(R Z5635 u96 96),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z2903 u64 64),Z7222,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z679,Z4358,Z679,Z679⟩,⟨Z1360,Z5271,Z1360,Z1360⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5958,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3119,Z7426,Z3119,Z3119⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u126 Z3301 126),(R Z7568 u28 28),(R u1 Z9 1)⟩,⟨(R u7 Z719 7),(R Z4443 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1390,Z5324,Z1390,Z1390⟩,⟨(R Z2342 u125 125),(R Z6741 u99 99),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z267,Z3500,(R Z7825 u99 99),Z267⟩,⟨Z864,Z4790,Z864,Z864⟩,⟨Z1730,(R Z5432 u96 96),Z1730,Z1730⟩,⟨(R u57 Z2516 57),Z6884,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u65 Z415 65),Z3724,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1022 84),Z4932,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1954,(R Z5566 u93 93),Z1954,Z1954⟩,⟨(R u84 Z2705 84),Z7080,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨Z551,(R Z3998 u96 96),Z551,Z551⟩,⟨(R Z1203 u20 20),Z5037,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2099 57),Z5736,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2939 57),Z7266,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3352,(R Z7596 u28 28),(R u65 Z32 65)⟩,⟨Z758,Z4554,Z758,Z758⟩,⟨Z1458,(R Z5344 u96 96),Z1458,Z1458⟩,⟨Z2401,Z6763,Z2401,Z2401⟩⟩,⟨⟨(R Z298 u69 69),Z3551,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z903 84),(R Z4823 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1754 100),Z5471,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6903,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z453,Z3763,Z453,Z453⟩,⟨(R u30 Z1078 30),(R Z4952 u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1977,(R Z5601 u96 96),Z1977,Z1977⟩,⟨(R u126 Z2816 126),Z7170,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u108 Z585 108),Z4094,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u57 Z1244 57),Z5203,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5776,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7300 u99 99),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3390,Z7665,(R u65 Z64 65)⟩,⟨Z788,Z4642,Z788,Z788⟩,⟨Z1555,Z5375,Z1555,Z1555⟩,⟨Z2438,Z6806,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z330 71),Z3633,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z942 u20 20),Z4857,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5506,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2623,(R Z6982 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z483,Z3824,Z483,Z483⟩,⟨(R Z1123 u94 94),(R Z4973 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2023 71),(R Z5619 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2860 127),Z7200,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R Z647 u69 69),Z4286,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1317,(R Z5233 u93 93),Z1317,Z1317⟩,⟨(R Z2213 u44 44),Z5821,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7409,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3445,(R Z7747 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z821 1),Z4742,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1659,Z5403,Z1659,Z1659⟩,⟨(R u108 Z2485 108),(R (R Z6841 u28 28) u99 99),(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u71 Z362 71),Z3689,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1005 84),(R Z4890 u117 117),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1919 u69 69),(R Z5539 u93 93),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2666,Z7042,Z2666,Z2666⟩⟩,⟨⟨Z515,Z3863,Z515,Z515⟩,⟨Z1151,Z5007,Z1151,Z1151⟩,⟨(R u100 Z2069 100),(R Z5640 u96 96),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2910,(R Z7228 u28 28),Z2910,Z2910⟩⟩,⟨⟨Z685,(R Z4382 u93 93),Z685,Z685⟩,⟨(R Z1364 u28 28),(R Z5281 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6410 u28 28),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),Z7441,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3319,(R Z7578 u28 28),(R u1 Z15 1)⟩,⟨(R u7 Z725 7),(R Z4449 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 Z1422 84),(R Z5330 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2347 u125 125),Z6747,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z271,Z3506,Z271,Z271⟩,⟨(R Z885 u20 20),(R Z4795 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1736 u36 36),(R Z5437 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u57 Z2524 57),Z6888,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u65 Z424 65),Z3738,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1041,Z4937,Z1041,Z1041⟩,⟨Z1960,(R Z5572 u93 93),Z1960,Z1960⟩,⟨(R u100 (R u84 Z2711 84) 100),Z7105,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4022,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1208 u20 20),(R Z5043 u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u121 Z2117 121),Z5744,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2946 57),(R Z7275 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3359,(R Z7615 u99 99),(R u1 Z36 1)⟩,⟨Z769,Z4570,Z769,Z769⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5348 u96 96) u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2408,Z6780,Z2408,Z2408⟩⟩,⟨⟨(R u7 Z308 7),Z3574,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z907,(R Z4829 u96 96),Z907,Z907⟩,⟨Z1758,Z5479,Z1758,Z1758⟩,⟨Z2592,(R Z6910 u99 99),Z2592,Z2592⟩⟩,⟨⟨Z459,Z3780,Z459,Z459⟩,⟨(R u30 Z1087 30),Z4957,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1987 7),(R Z5605 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2826,Z7182,Z2826,Z2826⟩⟩,⟨⟨(R u108 Z591 108),Z4218,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u57 Z1253 57),(R Z5209 u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2175 108),(R Z5784 u117 117),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3417,(R Z7696 u28 28),(R u65 Z68 65)⟩,⟨Z799,Z4662,Z799,Z799⟩,⟨Z1574,Z5379,Z1574,Z1574⟩,⟨(R u127 Z2443 127),(R Z6811 u99 99),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z334,Z3644,Z334,Z334⟩,⟨(R u84 Z948 84),(R Z4864 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z1863 100),(R (R Z5513 u93 93) u96 96),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2634,(R Z6999 u28 28),Z2634,Z2634⟩⟩,⟨⟨Z487,Z3833,Z487,Z487⟩,⟨(R Z1128 u94 94),(R Z4980 u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2045,(R Z5623 u96 96),Z2045,Z2045⟩,⟨Z2878,Z7210,Z2878,Z2878⟩⟩,⟨⟨Z652,(R Z4318 u96 96),Z652,Z652⟩,⟨(R Z1337 u94 94),(R Z5239 u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u108 Z2225 108),Z5841,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u121 Z3060 121),Z7415,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3469,(R (R Z7753 u28 28) u99 99),(R (R Z164 u20 20) u36 36)⟩,⟨(R u1 Z828 1),Z4748,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1672 1),Z5410,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,(R Z6847 u28 28),Z2489,Z2489⟩⟩,⟨⟨(R u71 Z366 71),Z3694,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1010 84),Z4895,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5545 u93 93),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2677,Z7047,Z2677,Z2677⟩⟩,⟨⟨Z525,Z3875,Z525,Z525⟩,⟨(R u71 Z1165 71),Z5016,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2073 100),(R Z5645 u96 96),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2914,(R Z7241 u99 99),Z2914,Z2914⟩⟩,⟨⟨Z696,(R Z4403 u93 93),Z696,Z696⟩,⟨Z1370,Z5304,Z1370,Z1370⟩,⟨(R u108 Z2291 108),Z6718,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3254 127),(R Z7447 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,Z7585,(R u65 Z19 65)⟩,⟨(R u71 Z740 71),(R (R Z4454 u96 96) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u84 Z1429 84),(R Z5334 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2384 126),Z6753,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z289,Z3524,Z289,Z289⟩,⟨(R u84 Z891 84),(R (R Z4813 u93 93) u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1741 100),(R Z5441 u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2542 121),Z6892,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3753,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1050,Z4942,Z1050,Z1050⟩,⟨Z1968,(R (R Z5577 u93 93) u117 117),Z1968,Z1968⟩,⟨Z2738,(R Z7135 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z575,Z4042,Z575,Z575⟩,⟨(R u84 Z1220 84),Z5048,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2125 121),Z5755,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2952 121),Z7280,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3376,Z7634,(R u1 Z40 1)⟩,⟨Z774,Z4594,Z774,Z774⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5364,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2423,Z6785,Z2423,Z2423⟩⟩,⟨⟨(R u7 Z317 7),Z3608,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z915,(R Z4833 u96 96),Z915,Z915⟩,⟨(R Z1787 u36 36),Z5492,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2608,(R Z6925 u99 99),Z2608,Z2608⟩⟩,⟨⟨Z467,Z3789,Z467,Z467⟩,⟨Z1105,(R Z4962 u117 117),Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R Z5610 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2832,Z7191,Z2832,Z2832⟩⟩,⟨⟨Z620,(R Z4258 u93 93),Z620,Z620⟩,⟨(R u121 Z1271 121),(R Z5224 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2200,Z5796,Z2200,Z2200⟩,⟨(R u57 Z3022 57),(R Z7360 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨Z87,Z3427,(R Z7715 u99 99),Z87⟩,⟨(R Z807 u96 96),(R Z4714 u117 117),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u127 Z1597 127),Z5385,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2454,Z6816,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z338 7),Z3651,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z997 84),(R Z4872 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1879,(R (R (R Z5517 u93 93) u96 96) u117 117),Z1879,Z1879⟩,⟨Z2646,(R Z7020 u99 99),Z2646,Z2646⟩⟩,⟨⟨Z491,Z3840,Z491,Z491⟩,⟨(R u7 Z1137 7),(R Z4984 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u36 36),(R Z5630 u96 96),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2897,Z7216,Z2897,Z2897⟩⟩,⟨⟨(R u30 Z660 30),Z4338,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1341,(R Z5244 u96 96),Z1341,Z1341⟩,⟨(R u108 Z2271 108),(R Z5858 u117 117),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7420,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3475,(R Z7766 u28 28),(R u84 Z184 84)⟩,⟨(R u65 Z845 65),(R Z4771 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),(R Z5421 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2497 108),(R Z6864 u99 99),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u71 Z370 71),Z3710,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1014 84),Z4921,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1931,(R Z5549 u93 93),Z1931,Z1931⟩,⟨(R u84 Z2696 84),(R Z7061 u99 99),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z540,(R Z3923 u96 96),Z540,Z540⟩,⟨(R u71 Z1172 71),Z5023,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2080,Z5708,Z2080,Z2080⟩,⟨Z2923,Z7246,Z2923,Z2923⟩⟩,⟨⟨(R Z703 u94 94),(R Z4429 u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1376,Z5316,Z1376,Z1376⟩,⟨(R (R Z2316 u46 46) u61 61),Z6726,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7453,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R u126 Z3291 126) 127),(R Z7491 u28 28),(R u1 Z5 1)⟩,⟨(R u7 Z713 7),(R Z4437 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1387,Z5321,Z1387,Z1387⟩,⟨Z2325,(R Z6738 u28 28),Z2325,Z2325⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3493,Z7806,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z854 65),(R Z4786 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1717,(R (R Z5427 u93 93) u117 117),Z1717,Z1717⟩,⟨Z2507,Z6872,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z395 1),Z3718,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u84 Z1019 84),Z4927,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1951,(R Z5557 u93 93),Z1951,Z1951⟩,⟨(R u100 (R u84 Z2702 84) 100),(R Z7075 u99 99),(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨Z546,Z3986,Z546,Z546⟩,⟨Z1191,Z5031,Z1191,Z1191⟩,⟨(R u57 Z2093 57),Z5722,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2928,(R Z7254 u28 28),Z2928,Z2928⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3337,(R Z7592 u28 28),(R u65 Z26 65)⟩,⟨(R u71 Z749 71),Z4529,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u30 Z1449 30),(R Z5341 u96 96),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 Z2393 126),Z6759,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R Z295 u69 69),Z3547,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z899,(R Z4820 u93 93),Z899,Z899⟩,⟨(R u100 Z1750 100),Z5468,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2570,Z6898,Z2570,Z2570⟩⟩,⟨⟨Z447,Z3759,Z447,Z447⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z4948 u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨Z1974,(R Z5584 u93 93),Z1974,Z1974⟩,⟨(R u126 Z2812 126),(R Z7156 u99 99),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z580,(R Z4070 u96 96),Z580,Z580⟩,⟨Z1235,(R Z5195 u96 96),Z1235,Z1235⟩,⟨Z2145,Z5766,Z2145,Z2145⟩,⟨(R u121 Z2961 121),Z7290,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3385,(R Z7650 u28 28),(R u1 Z45 1)⟩,⟨Z780,Z4615,Z780,Z780⟩,⟨(R u30 Z1521 30),Z5370,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u127 Z2433 127),Z6791,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u71 Z327 71),Z3619,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z938 u20 20),Z4850,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5499 u117 117),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2617,(R Z6964 u99 99),Z2617,Z2617⟩⟩,⟨⟨Z478,Z3806,Z478,Z478⟩,⟨Z1114,(R Z4970 u93 93),Z1114,Z1114⟩,⟨(R u71 Z2013 71),(R Z5615 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2856 127),Z7196,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z632,Z4269,Z632,Z632⟩,⟨(R u30 Z1293 30),(R Z5230 u93 93),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2209,(R Z5812 u117 117),Z2209,Z2209⟩,⟨(R u121 Z3046 121),(R Z7404 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3439,(R Z7739 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z814 1),(R Z4737 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1614,Z5395,Z1614,Z1614⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6830,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z3670,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1002 84),(R Z4885 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1899,(R Z5536 u93 93),Z1899,Z1899⟩,⟨(R Z2662 u99 99),Z7037,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨Z503,Z3860,Z503,Z503⟩,⟨(R u7 Z1146 7),(R Z4989 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2062 100),(R Z5636 u96 96),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7224,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z680,Z4362,Z680,Z680⟩,⟨Z1361,(R Z5273 u117 117),Z1361,Z1361⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6030,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u126 Z3201 126),Z7435,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 Z3304 126),Z7569,(R u1 Z12 1)⟩,⟨(R u7 Z720 7),(R Z4445 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1391,Z5325,Z1391,Z1391⟩,⟨(R Z2344 u125 125),Z6743,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z268,Z3501,Z7840,Z268⟩,⟨Z873,Z4792,Z873,Z873⟩,⟨Z1732,(R Z5433 u96 96),Z1732,Z1732⟩,⟨(R u57 Z2518 57),Z6885,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u65 Z418 65),Z3733,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1023,(R Z4933 u117 117),Z1023,Z1023⟩,⟨Z1956,(R (R Z5568 u93 93) u117 117),Z1956,Z1956⟩,⟨(R u100 (R u84 Z2708 84) 100),(R Z7097 u28 28),(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z557,Z4005,Z557,Z557⟩,⟨(R Z1205 u20 20),(R Z5038 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2102 57),Z5738,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2940 57),Z7267,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3353,Z7609,(R u65 Z33 65)⟩,⟨Z759,Z4558,Z759,Z759⟩,⟨Z1461,(R Z5345 u96 96),Z1461,Z1461⟩,⟨Z2402,Z6764,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z304 7),Z3555,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z904 84),(R Z4824 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1755,Z5475,Z1755,Z1755⟩,⟨(R Z2584 u58 58),Z6904,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z455,Z3775,Z455,Z455⟩,⟨Z1079,(R Z4953 u96 96),Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R Z5602 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2818 126),Z7175,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u108 Z587 108),Z4114,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u57 Z1248 57),Z5205,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5777,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7302,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3412,(R (R Z7690 u28 28) u99 99),(R u65 Z65 65)⟩,⟨Z791,Z4650,Z791,Z791⟩,⟨Z1558,Z5376,Z1558,Z1558⟩,⟨(R u127 Z2439 127),Z6807,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z331 71),Z3635,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z943,Z4859,Z943,Z943⟩,⟨(R u100 Z1860 100),(R (R Z5510 u93 93) u96 96),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2626,(R (R Z6994 u28 28) u99 99),Z2626,Z2626⟩⟩,⟨⟨Z484,Z3827,Z484,Z484⟩,⟨(R Z1124 u94 94),(R (R Z4975 u93 93) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2030,(R Z5620 u96 96),Z2030,Z2030⟩,⟨(R u127 Z2868 127),Z7201,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z4294,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1322,(R Z5236 u96 96),Z1322,Z1322⟩,⟨(R Z2214 u44 44),Z5826,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7412,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3446,(R (R Z7749 u28 28) u99 99),Z141⟩,⟨(R u1 Z823 1),Z4745,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),Z5405,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2486 108),(R Z6843 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u71 Z363 71),Z3690,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1006 84),Z4891,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5540 u93 93),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2667,(R Z7043 u28 28),Z2667,Z2667⟩⟩,⟨⟨Z517,Z3864,Z517,Z517⟩,⟨(R u71 Z1158 71),Z5009,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2070,(R Z5641 u96 96),Z2070,Z2070⟩,⟨Z2911,Z7230,Z2911,Z2911⟩⟩,⟨⟨Z689,(R Z4386 u93 93),Z689,Z689⟩,⟨(R Z1365 u28 28),Z5283,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6562 u28 28),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3245 127),Z7442,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3321,Z7579,(R u1 Z16 1)⟩,⟨(R u71 Z733 71),(R Z4450 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1423,(R Z5331 u93 93),Z1423,Z1423⟩,⟨(R u126 Z2377 126),Z6749,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z272,Z3517,Z272,Z272⟩,⟨(R Z886 u20 20),Z4796,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1738 u36 36),(R Z5438 u96 96),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u57 Z2525 57),Z6889,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3739,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1044,(R Z4938 u93 93),Z1044,Z1044⟩,⟨Z1963,(R (R Z5573 u93 93) u117 117),Z1963,Z1963⟩,⟨(R u100 (R u84 Z2712 84) 100),Z7116,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4026,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u84 Z1209 84),Z5044,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2119 121),Z5745,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2947 57),(R Z7276 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3372,(R Z7616 u99 99),(R u1 Z37 1)⟩,⟨Z770,Z4578,Z770,Z770⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5349 u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2412,Z6781,Z2412,Z2412⟩⟩,⟨⟨(R u7 Z314 7),Z3579,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z908,(R Z4830 u96 96),Z908,Z908⟩,⟨Z1763,Z5486,Z1763,Z1763⟩,⟨Z2596,Z6911,Z2596,Z2596⟩⟩,⟨⟨Z461,Z3782,Z461,Z461⟩,⟨Z1088,Z4959,Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z5606 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2828,Z7183,Z2828,Z2828⟩⟩,⟨⟨Z593,Z4226,Z593,Z593⟩,⟨Z1256,Z5212,Z1256,Z1256⟩,⟨(R u108 Z2177 108),Z5786,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3018,(R Z7325 u99 99),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3422,(R Z7698 u99 99),(R u65 Z69 65)⟩,⟨Z802,Z4666,Z802,Z802⟩,⟨(R Z1577 u63 63),Z5380,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2444 127),Z6812,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z335 7),Z3645,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z950 84),Z4865,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5514 u93 93) u96 96),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2635,(R Z7000 u28 28),Z2635,Z2635⟩⟩,⟨⟨Z488,Z3835,Z488,Z488⟩,⟨Z1129,(R Z4981 u96 96),Z1129,Z1129⟩,⟨Z2050,(R Z5626 u96 96),Z2050,Z2050⟩,⟨Z2884,Z7213,Z2884,Z2884⟩⟩,⟨⟨Z653,(R Z4319 u96 96),Z653,Z653⟩,⟨Z1338,(R Z5241 u96 96),Z1338,Z1338⟩,⟨Z2228,(R Z5848 u117 117),Z2228,Z2228⟩,⟨Z3071,(R Z7416 u99 99),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3470,(R Z7757 u28 28),(R (R Z165 u20 20) u36 36)⟩,⟨Z833,Z4749,Z833,Z833⟩,⟨(R u1 Z1675 1),Z5415,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u108 Z2491 108),Z6857,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u71 Z367 71),Z3696,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1011 84),Z4896,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1924,(R Z5546 u93 93),Z1924,Z1924⟩,⟨(R (R Z2689 u20 20) u36 36),Z7048,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z529,Z3881,Z529,Z529⟩,⟨(R u71 Z1167 71),(R Z5017 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2074 100),(R (R Z5647 u96 96) u117 117),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2916,Z7242,Z2916,Z2916⟩⟩,⟨⟨(R Z699 u94 94),(R Z4410 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1372,(R Z5308 u117 117),Z1372,Z1372⟩,⟨Z2295,Z6723,Z2295,Z2295⟩,⟨(R u127 Z3255 127),(R Z7448 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,(R Z7588 u28 28),(R u65 Z21 65)⟩,⟨(R u71 Z742 71),(R (R Z4455 u96 96) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u84 Z1434 84),(R Z5335 u93 93),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2386 126),(R Z6754 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z290,Z3525,Z290,Z290⟩,⟨(R u84 Z892 84),(R Z4815 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1743,Z5454,Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z6893,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z436,Z3754,Z436,Z436⟩,⟨(R (R Z1070 u69 69) u93 93),Z4943,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨Z1969,(R Z5578 u93 93),Z1969,Z1969⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7145 u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u108 Z576 108),Z4057,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u84 Z1221 84),(R Z5052 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2126 121),Z5756,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2953 121),Z7281,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3378,(R Z7636 u99 99),(R u1 Z41 1)⟩,⟨Z775,Z4598,Z775,Z775⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5365,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2425 u63 63),(R Z6786 u99 99),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 Z319 71),Z3609,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z917,(R (R Z4834 u96 96) u117 117),Z917,Z917⟩,⟨(R Z1788 u36 36),Z5494,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2610,Z6933,Z2610,Z2610⟩⟩,⟨⟨Z469,Z3799,Z469,Z469⟩,⟨Z1106,Z4963,Z1106,Z1106⟩,⟨(R u7 Z1996 7),(R Z5611 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2837,(R Z7192 u28 28),Z2837,Z2837⟩⟩,⟨⟨Z621,(R Z4259 u93 93),Z621,Z621⟩,⟨(R u121 Z1276 121),(R Z5225 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2202,Z5802,Z2202,Z2202⟩,⟨(R u57 Z3032 57),Z7375,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨Z88,Z3428,(R Z7716 u99 99),Z88⟩,⟨(R Z808 u96 96),Z4722,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u127 Z1598 127),Z5387,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2463,Z6817,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z339 7),Z3661,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z998 84),Z4874,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1885,(R (R Z5518 u93 93) u96 96),Z1885,Z1885⟩,⟨Z2652,Z7024,Z2652,Z2652⟩⟩,⟨⟨Z492,Z3841,Z492,Z492⟩,⟨(R u7 Z1139 7),(R Z4985 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2056 u36 36),(R Z5632 u96 96),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7217 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z663,Z4342,Z663,Z663⟩,⟨Z1352,(R Z5245 u96 96),Z1352,Z1352⟩,⟨(R u108 Z2272 108),Z5860,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7421,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3486,(R Z7767 u28 28),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u65 Z847 65),Z4774,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R Z5422 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2498 108),(R Z6866 u99 99),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z386,Z3712,Z386,Z386⟩,⟨(R u84 Z1015 84),Z4922,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1937,(R Z5551 u93 93),Z1937,Z1937⟩,⟨(R u100 Z2698 100),Z7069,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z541,Z3935,Z541,Z541⟩,⟨(R u71 Z1174 71),Z5024,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z5712,Z2083,Z2083⟩,⟨Z2924,Z7247,Z2924,Z2924⟩⟩,⟨⟨(R Z704 u94 94),(R Z4430 u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1379,Z5317,Z1379,Z1379⟩,⟨(R (R Z2318 u46 46) u61 61),Z6728,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7459,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 (R u126 Z3292 126) 127),(R Z7529 u28 28),(R u1 Z6 1)⟩,⟨(R u7 Z714 7),(R Z4438 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1388,Z5322,Z1388,Z1388⟩,⟨Z2334,Z6739,Z2334,Z2334⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3495,Z7815,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z856 65),Z4788,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1720,(R Z5428 u93 93),Z1720,Z1720⟩,⟨(R u57 Z2509 57),Z6875,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u1 Z398 1),Z3719,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1020 84),Z4928,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1952,(R Z5563 u93 93),Z1952,Z1952⟩,⟨Z2703,Z7077,Z2703,Z2703⟩⟩,⟨⟨Z547,Z3990,Z547,Z547⟩,⟨Z1197,Z5034,Z1197,Z1197⟩,⟨(R u57 Z2095 57),Z5723,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2929,(R Z7255 u28 28),Z2929,Z2929⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3339,(R Z7594 u28 28),(R u65 Z27 65)⟩,⟨(R u71 Z751 71),Z4534,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u30 Z1450 30),(R Z5342 u96 96),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2394 126),Z6761,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R Z296 u69 69),Z3548,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z901 84),(R Z4821 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1752 100),(R Z5469 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2576,Z6899,Z2576,Z2576⟩⟩,⟨⟨Z450,Z3760,Z450,Z450⟩,⟨Z1076,Z4949,Z1076,Z1076⟩,⟨Z1975,(R Z5598 u96 96),Z1975,Z1975⟩,⟨(R u126 Z2813 126),Z7158,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4071 u96 96),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u57 Z1239 57),Z5198,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5769,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z7292,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3386,(R Z7651 u28 28),(R u65 Z62 65)⟩,⟨Z782,Z4622,Z782,Z782⟩,⟨Z1553,Z5371,Z1553,Z1553⟩,⟨(R u127 Z2435 127),Z6793,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 Z328 71),Z3620,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z940 u20 20),Z4853,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1857 100),(R Z5503 u117 117),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2619,Z6968,Z2619,Z2619⟩⟩,⟨⟨Z480,Z3818,Z480,Z480⟩,⟨Z1118,(R Z4971 u93 93),Z1118,Z1118⟩,⟨(R u71 Z2018 71),(R Z5617 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2858,Z7197,Z2858,Z2858⟩⟩,⟨⟨Z638,Z4274,Z638,Z638⟩,⟨(R u30 Z1305 30),(R (R Z5231 u93 93) u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2210 u44 44),Z5814,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3048 121),Z7406,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3441,(R (R Z7741 u28 28) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z817 1),(R Z4738 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u30 Z1620 30),Z5397,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u108 Z2481 108),Z6836,(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u7 Z344 7),Z3672,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1003 84),Z4887,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1902,(R Z5537 u93 93),Z1902,Z1902⟩,⟨(R Z2663 u99 99),Z7038,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨Z512,Z3861,Z512,Z512⟩,⟨(R u7 Z1148 7),Z5003,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2067 100),(R Z5638 u96 96),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2907,Z7225,Z2907,Z2907⟩⟩,⟨⟨Z682,(R (R Z4370 u93 93) u96 96),Z682,Z682⟩,⟨(R Z1362 u28 28),Z5275,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z6206 u99 99),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u126 Z3202 126),(R Z7437 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3317,Z7570,(R u1 Z13 1)⟩,⟨(R u7 Z722 7),(R Z4446 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1392,(R (R Z5327 u93 93) u96 96),Z1392,Z1392⟩,⟨(R Z2345 u125 125),Z6745,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z269,Z3503,Z7846,Z269⟩,⟨Z882,Z4793,Z882,Z882⟩,⟨(R Z1734 u36 36),(R Z5434 u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2521 57),Z6886,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u65 Z421 65),Z3735,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1032,Z4934,Z1032,Z1032⟩,⟨Z1957,(R Z5569 u93 93),Z1957,Z1957⟩,⟨(R u100 Z2709 100),(R Z7100 u99 99),(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4010,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1206,Z5040,Z1206,Z1206⟩,⟨(R u121 Z2112 121),Z5740,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2941 57),Z7270,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3355,(R Z7612 u99 99),(R (R u65 Z34 65) u69 69)⟩,⟨Z764,Z4562,Z764,Z764⟩,⟨Z1464,(R Z5346 u96 96),Z1464,Z1464⟩,⟨Z2405,Z6768,Z2405,Z2405⟩⟩,⟨⟨(R u7 Z305 7),Z3564,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z905 84),(R Z4827 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1756,Z5476,Z1756,Z1756⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6907 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z456,Z3776,Z456,Z456⟩,⟨(R u30 Z1081 30),Z4955,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1984 7),(R Z5603 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2821 u117 117),(R Z7178 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4202 u96 96),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u57 Z1250 57),Z5206,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5780,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7320,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3413,(R Z7692 u28 28),(R u65 Z66 65)⟩,⟨Z795,Z4654,Z795,Z795⟩,⟨Z1564,Z5377,Z1564,Z1564⟩,⟨Z2440,(R Z6808 u28 28),Z2440,Z2440⟩⟩,⟨⟨(R u71 Z332 71),Z3641,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z945 84),Z4862,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z5511 u93 93) u96 96),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2629,(R Z6996 u28 28),Z2629,Z2629⟩⟩,⟨⟨Z485,Z3829,Z485,Z485⟩,⟨(R Z1126 u94 94),(R Z4976 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2038,(R (R Z5621 u96 96) u117 117),Z2038,Z2038⟩,⟨(R u127 Z2869 127),Z7202,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z4306,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1328,(R Z5237 u96 96),Z1328,Z1328⟩,⟨(R u108 Z2219 108),Z5835,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u121 Z3058 121),(R Z7413 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3447,(R (R Z7751 u28 28) u99 99),(R Z162 u20 20)⟩,⟨(R u1 Z825 1),Z4746,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1666 1),Z5406,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2487 108),(R Z6845 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u71 Z364 71),Z3691,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1007 84),Z4892,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5542 u93 93),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2668,Z7045,Z2668,Z2668⟩⟩,⟨⟨Z519,Z3866,Z519,Z519⟩,⟨(R u71 Z1161 71),Z5010,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,(R (R Z5643 u96 96) u117 117),Z2071,Z2071⟩,⟨Z2912,(R Z7231 u99 99),Z2912,Z2912⟩⟩,⟨⟨Z691,(R Z4398 u93 93),Z691,Z691⟩,⟨(R Z1366 u28 28),Z5296,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6713,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3246 127),(R Z7444 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3322,(R Z7581 u99 99),(R u1 Z17 1)⟩,⟨(R u71 Z736 71),(R Z4451 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1424,(R Z5332 u93 93),Z1424,Z1424⟩,⟨(R u126 Z2380 126),Z6750,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z287,Z3519,Z287,Z287⟩,⟨(R Z887 u20 20),Z4797,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1739 100),(R (R Z5439 u96 96) u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2535 121),Z6890,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3750,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1046,(R Z4939 u96 96),Z1046,Z1046⟩,⟨Z1965,(R Z5574 u93 93),Z1965,Z1965⟩,⟨Z2731,(R Z7131 u28 28),Z2731,Z2731⟩⟩,⟨⟨Z573,Z4030,Z573,Z573⟩,⟨Z1212,Z5045,Z1212,Z1212⟩,⟨(R u121 Z2121 121),(R Z5748 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7277 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3373,Z7620,(R u1 Z38 1)⟩,⟨Z771,Z4582,Z771,Z771⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5350 u96 96),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2414,(R Z6783 u28 28),Z2414,Z2414⟩⟩,⟨⟨(R u7 Z315 7),Z3602,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z909,(R Z4831 u96 96),Z909,Z909⟩,⟨Z1779,Z5488,Z1779,Z1779⟩,⟨Z2602,Z6912,Z2602,Z2602⟩⟩,⟨⟨Z462,Z3784,Z462,Z462⟩,⟨(R u30 Z1090 30),Z4960,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u7 Z1992 7),(R Z5608 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2829,Z7188,Z2829,Z2829⟩⟩,⟨⟨Z599,Z4246,Z599,Z599⟩,⟨(R u121 Z1265 121),(R Z5218 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2187,Z5790,Z2187,Z2187⟩,⟨(R u57 Z3020 57),Z7329,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3424,Z7699,(R u65 Z70 65)⟩,⟨(R Z805 u96 96),Z4686,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R Z1578 u63 63),Z5383,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u127 Z2446 127),Z6813,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z336 7),Z3647,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z952 84),Z4866,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u100 (R Z1867 u99 99) 100),(R (R Z5515 u93 93) u96 96),(R u100 (R Z1867 u99 99) 100),(R u100 (R Z1867 u99 99) 100)⟩,⟨Z2643,Z7013,Z2643,Z2643⟩⟩,⟨⟨Z489,Z3837,Z489,Z489⟩,⟨(R u7 Z1132 7),(R Z4982 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2052 u36 36),(R Z5627 u96 96),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2885,Z7214,Z2885,Z2885⟩⟩,⟨⟨Z654,Z4330,Z654,Z654⟩,⟨(R Z1339 u94 94),(R Z5242 u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2241 u99 99),Z5850,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7417,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3471,(R Z7760 u28 28),(R (R Z166 u20 20) u36 36)⟩,⟨(R u65 Z840 65),Z4768,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R (R Z5418 u93 93) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2493 108),Z6858,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u71 Z368 71),Z3707,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1012 84),(R Z4899 u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1925,(R (R Z5547 u93 93) u117 117),Z1925,Z1925⟩,⟨(R (R Z2691 u20 20) u36 36),Z7050,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z535,Z3895,Z535,Z535⟩,⟨(R u71 Z1169 71),Z5018,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2075 100),(R (R Z5648 u96 96) u117 117),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2920,Z7243,Z2920,Z2920⟩⟩,⟨⟨(R Z701 u94 94),(R Z4414 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1373,(R Z5313 u93 93),Z1373,Z1373⟩,⟨Z2308,(R Z6724 u99 99),Z2308,Z2308⟩,⟨(R u127 Z3256 127),(R Z7450 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R Z7589 u28 28),(R u65 Z22 65)⟩,⟨(R u71 Z745 71),(R Z4458 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u84 Z1435 84),(R (R Z5336 u93 93) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2388 126),Z6755,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z292,Z3538,Z292,Z292⟩,⟨(R u84 Z894 84),(R Z4816 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1744,(R Z5460 u117 117),Z1744,Z1744⟩,⟨(R u121 Z2548 121),(R Z6894 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z440,Z3756,Z440,Z440⟩,⟨(R (R Z1072 u69 69) u117 117),Z4945,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1971,(R Z5579 u93 93),Z1971,Z1971⟩,⟨(R (R Z2741 u54 54) u61 61),Z7146,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z577,Z4062,Z577,Z577⟩,⟨Z1224,Z5054,Z1224,Z1224⟩,⟨(R u121 Z2128 121),(R Z5757 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),Z7284,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3380,Z7637,(R u1 Z42 1)⟩,⟨Z776,Z4602,Z776,Z776⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5366,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2426 u63 63),Z6787,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),Z3610,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z930,(R Z4835 u96 96),Z930,Z930⟩,⟨(R Z1789 u36 36),(R Z5495 u117 117),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2611,(R Z6939 u99 99),Z2611,Z2611⟩⟩,⟨⟨Z472,Z3800,Z472,Z472⟩,⟨Z1108,(R (R Z4966 u93 93) u96 96),Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R Z5612 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2838,Z7193,Z2838,Z2838⟩⟩,⟨⟨Z623,(R Z4261 u96 96),Z623,Z623⟩,⟨(R u121 Z1277 121),(R Z5226 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,Z5804,Z2204,Z2204⟩,⟨(R u57 Z3033 57),(R Z7381 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3430,Z7720,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z809 u96 96),Z4734,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5388,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6818,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z3663,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z999 84),Z4881,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1893,(R (R Z5519 u93 93) u96 96),Z1893,Z1893⟩,⟨Z2657,Z7025,Z2657,Z2657⟩⟩,⟨⟨Z497,Z3854,Z497,Z497⟩,⟨(R u7 Z1141 7),(R Z4986 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2057 100),(R Z5633 u96 96),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7219,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u30 Z664 30),Z4346,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1355,Z5266,Z1355,Z1355⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5866,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u108 Z3114 108),Z7423,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3488,(R Z7768 u28 28),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u65 Z849 65),(R Z4780 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),(R Z5424 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2499 108),(R Z6867 u99 99),(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨Z387,Z3713,Z387,Z387⟩,⟨(R u84 Z1016 84),(R Z4923 u93 93),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5553 u93 93),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u84 Z2699 84),(R Z7072 u28 28),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z543,Z3939,Z543,Z543⟩,⟨(R u71 Z1175 71),(R Z5025 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z5715,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2925,(R Z7248 u28 28),Z2925,Z2925⟩⟩,⟨⟨Z705,(R Z4431 u96 96),Z705,Z705⟩,⟨Z1381,Z5318,Z1381,Z1381⟩,⟨(R (R Z2319 u46 46) u61 61),Z6731,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7463,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37984 ok37984)
