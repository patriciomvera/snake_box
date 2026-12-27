import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s16532 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 12685107373) (lf 131407411962027) (lf 8855464061865049227292)) (node (lf 1220755) (lf 58829040083011) (lf 2023603) (lf 7896125297933001785398)) (node (lf 11476983971) (lf 102762974726248130400632852) (lf 3359035) (lf 125358016593996)) (node (lf 12819226795) (lf 1843297) (lf 15301640199) (lf 9150666036628746534988))) (node (node (lf 13221798021) (lf 15235326147) (lf 7315693613) (lf 116559775957036)) (node (lf 14429708439) (lf 8117504253868195217548) (lf 16712130791) (lf 1026920777310224438)) (node (lf 11611185285) (lf 9076798002144061472918) (lf 3318163) (lf 126458199326806)) (node (lf 3959840803) (lf 7181459523) (lf 1080990363466727526) (lf 9150611997831264501844))) (node (node (lf 81605370723245044590002182) (lf 117111747289283) (lf 132507192090799) (lf 8634031084182186917932)) (node (lf 18143888236565) (lf 62128917192781) (lf 893021) (lf 128655343566906)) (node (lf 1441956) (lf 1843417) (lf 3482023) (lf 128658162139236)) (node (lf 11946721428) (lf 107598678076773038304280644) (lf 116558702215196) (lf 1026943867054456922))) (node (node (lf 14026940557) (lf 14430036163) (lf 1153054011731837104) (lf 9150666019036560490540)) (node (lf 12819095707) (lf 8855446076609906966672) (lf 2105593) (lf 1116994970223067194)) (node (lf 33538393350187) (lf 15101305045) (lf 3473789) (lf 8412679180088710447180)) (node (lf 9076653868811560468630) (lf 1108016365720846502) (lf 8412670146501176623132) (lf 8855473108646722584676)))) (node (node (node (lf 1597573) (lf 12684992669) (lf 1071986469458493610) (lf 8855491083462813499420)) (node (lf 1286293) (lf 113263389532354) (lf 135255098540210) (lf 8486421108292781178934)) (node (lf 1351717) (lf 990910679573217428) (lf 3547567) (lf 136353133035596)) (node (lf 16040583343) (lf 123710025212113) (lf 15436144742) (lf 9150548947436481200212))) (node (node (lf 1630343) (lf 14161633475) (lf 15906726093) (lf 125355869110316)) (node (lf 14563860629) (lf 8707854109071898083468) (lf 16577781975) (lf 8855446061760190873654)) (node (lf 1368103) (lf 66526426882133) (lf 3391845) (lf 15033172058)) (node (lf 1466531) (lf 15369789635) (lf 8633850931400998748188) (lf 9150639019429028773972))) (node (node (lf 1695889) (lf 15369609413) (lf 16175194287) (lf 1080958476085837868)) (node (lf 85837127663780156267462668) (lf 16174948559) (lf 2105565) (lf 918836584605384762)) (node (lf 58827831861283) (lf 104576584816600607743361050) (lf 3506547) (lf 131956831289446)) (node (lf 4228309043) (lf 129757741859012) (lf 125354795368476) (lf 1080989262411497562))) (node (node (lf 10134659219) (lf 15503909063) (lf 1153054011597390000) (lf 8855274924974350483510)) (node (lf 14966841503) (lf 6107619411) (lf 3162371) (lf 8634103149472806371386)) (node (lf 33538393350181) (lf 14832803997) (lf 10470088732) (lf 8412724216084984234060)) (node (lf 94905178124558541550665754) (lf 9076870067985174806694) (lf 9150539909450900865052) (lf 9150666049822886068324)))) (node (node (node (lf 1597603) (lf 12819325087) (lf 7584194667) (lf 7822239236948668891180)) (node (lf 1745045) (lf 44535388921925) (lf 2023543) (lf 8412670160794827784246)) (node (lf 11611185315) (lf 48934106587207) (lf 3424597) (lf 125358553464916)) (node (lf 16174686383) (lf 8302034753247350751392) (lf 16644104312) (lf 1117009263874228308))) (node (node (lf 42334217805837) (lf 55531042021443) (lf 16175177901) (lf 136350985551916)) (node (lf 14496825494) (lf 13893198023) (lf 8121147481) (lf 8855491097756464660534)) (node (lf 15503581351) (lf 14564384981) (lf 3408231) (lf 16107044954)) (node (lf 12282388627) (lf 15504007331) (lf 7822239228152575868956) (lf 8486511197877514797142))) (node (node (lf 1433759) (lf 15369543813) (lf 16040911055) (lf 8486529189186280128556)) (node (lf 8117414157133615939732) (lf 14027432081) (lf 1810621) (lf 954865381624414266)) (node (lf 129205167055019) (lf 6241869901) (lf 3408249) (lf 136355548954736)) (node (lf 3691307031) (lf 129757741613220) (lf 136349911810076) (lf 1080992560946430042))) (node (node (lf 12013723795) (lf 118761216065732) (lf 974931) (lf 12214550582)) (node (lf 15100813471) (lf 14295916739) (lf 3514795) (lf 8855473085556978401338)) (node (lf 8707709976289488486540) (lf 53332690034775) (lf 954863182198259723) (lf 8486529206778466173004)) (node (lf 855787295844221082) (lf 66528037642341) (lf 1026906483659063324) (lf 76974069186572)))) (node (node (node (lf 10000375941) (lf 5033730115) (lf 7584194661) (lf 8412553061706957799468)) (node (lf 1237015) (lf 100344827939109294114897932) (lf 7986798679) (lf 8412679167994082541622)) (node (lf 15369347237) (lf 9076798002144061571270) (lf 3359067) (lf 136353669906516)) (node (lf 16174686353) (lf 9445746396616225063072) (lf 131950455947354) (lf 8855446078252865290324))) (node (node (lf 918820095555379332) (lf 11953868503918561476612) (lf 8855504637150434525356) (lf 8633995055385167888428)) (node (lf 50031738724379) (lf 16040714439) (lf 16712122584) (lf 12482986042)) (node (lf 11812520100) (lf 1777879) (lf 3441003) (lf 128657893703776)) (node (lf 12013838485) (lf 59930430972003) (lf 102265050841116) (lf 8855464093750886432854))) (node (node (lf 1187857) (lf 125908377182341) (lf 13577312605488510992432) (lf 8634112148975479734316)) (node (lf 10805829783) (lf 16175079633) (lf 140753999085758) (lf 1008908577555562554)) (node (lf 1053944579064430763) (lf 6510321693) (lf 3375485) (lf 8486457149184428113996)) (node (lf 1107989974220161190) (lf 127008828350631) (lf 8412634117704157593628) (lf 9150612004428334268512))) (node (node (lf 7748434236364146507923) (lf 14497218758) (lf 811091) (lf 128655075131446)) (node (lf 15100813457) (lf 963886882651390098) (lf 3490077) (lf 9150666026733141884986)) (node (lf 11879702695) (lf 15101321375) (lf 14227767307) (lf 8855473095452583051340)) (node (lf 4094124077) (lf 109412288176133265261609002) (lf 8486511165991677591580) (lf 855766399552307222))))) (node (node (node (node (lf 1106053) (lf 12685107357) (lf 131407411765419) (lf 9150611967044938924060)) (node (lf 14295408787) (lf 58829979623499) (lf 1859795) (lf 918834385582129206)) (node (lf 12013887651) (lf 102762974726246480931749908) (lf 3440955) (lf 126457528238156)) (node (lf 16040452267) (lf 53332690018337) (lf 15301927012) (lf 8412679184486756958292))) (node (node (lf 73735) (lf 13624729795) (lf 7315497005) (lf 117659287601196)) (node (lf 14429905047) (lf 8707800064226900869260) (lf 2023655) (lf 1080963973643976758)) (node (lf 15369347237) (lf 9076798001593970114710) (lf 3490145) (lf 128657222615126)) (node (lf 3959840787) (lf 7181459491) (lf 1080992562489983082) (lf 8855473099850629562452))) (node (node (lf 1187975) (lf 125907840311491) (lf 16175194343) (lf 8855392013067104190508)) (node (lf 18143888187405) (lf 14027448525) (lf 761917) (lf 131953878499386)) (node (lf 1400875) (lf 2040025) (lf 3359091) (lf 131956697071716)) (node (lf 103366039732372) (lf 107598678076773038304280612) (lf 117658213859356) (lf 1080987063388209242))) (node (node (lf 11879587985) (lf 15503777987) (lf 1085498367919390896) (lf 102266795671606)) (node (lf 14966579355) (lf 1728595) (lf 2105585) (lf 8412724206189379584058)) (node (lf 26941055131661) (lf 15101305037) (lf 3506557) (lf 1008918473160212556)) (node (lf 2555958) (lf 1071983720075411622) (lf 8486457122796149047324) (lf 9150621013826612281444)))) (node (node (node (lf 1597575) (lf 1564735) (lf 1062978719843958954) (lf 9150666010240467468316)) (node (lf 14295474325) (lf 128656686547147) (lf 991349) (lf 7896161326730020814902)) (node (lf 55528357404707) (lf 972894631594852500) (lf 3178821) (lf 117661971955796)) (node (lf 1450033) (lf 141302345490641) (lf 15435874315) (lf 1008922871206723668))) (node (node (lf 1188959098322862084) (lf 15235375299) (lf 15906726061) (lf 126455380754476)) (node (lf 10738647188) (lf 14027448523) (lf 16577781943) (lf 8486529194683838267446)) (node (lf 12282290339) (lf 66526963769431) (lf 3424613) (lf 15301640282)) (node (lf 1466515) (lf 15369789603) (lf 8855211860285916020764) (lf 9150666041026793046100))) (node (node (lf 1302663) (lf 13758931077) (lf 16040943847) (lf 8412724198492798189612)) (node (lf 88521223397525) (lf 132506252353743) (lf 2105533) (lf 8265060181606887161914)) (node (lf 129204361732267) (lf 1810525) (lf 3539315) (lf 136354877866086)) (node (lf 3691405351) (lf 129757741858980) (lf 126454307012636) (lf 1117018059967332442))) (node (node (lf 10403094675) (lf 127008023044291) (lf 958563) (lf 112162400469046)) (node (lf 1318945) (lf 6107586627) (lf 3227907) (lf 8855464078357723643962)) (node (lf 90673421238057828838834188) (lf 14832738461) (lf 11543830572) (lf 8486511192379956658252)) (node (lf 94905178115550791936065562) (lf 62129454243941) (lf 8412679153700431380508) (lf 8855491124144743727206)))) (node (node (node (lf 873787397950718084) (lf 12819292335) (lf 7315742821) (lf 8412535047308448284716)) (node (lf 10537312389) (lf 59928551710789) (lf 8121147495) (lf 8486457137089800208438)) (node (lf 125905692565667) (lf 103367511405016791359471638) (lf 3473749) (lf 126458065109076)) (node (lf 11879686289) (lf 9445746397716005191840) (lf 1080976069815566412) (lf 8412724220483030745172))) (node (node (lf 81000834017446539126980612) (lf 55531042086981) (lf 15906676941) (lf 7822338316140471222316)) (node (lf 14496825492) (lf 14966972619) (lf 8121032793) (lf 112162668904506)) (node (lf 15503646887) (lf 14564384981) (lf 3309929) (lf 16643981402)) (node (lf 12550824099) (lf 15772442819) (lf 819740900128636956) (lf 8855446079352376918102))) (node (node (lf 1695903) (lf 125908377247941) (lf 16040911023) (lf 8634103141776224976940)) (node (lf 8117414155484147122316) (lf 132506252353741) (lf 140753327849660) (lf 8634031091878768312378)) (node (lf 129205167022243) (lf 6241869853) (lf 3449251) (lf 954875277229064268)) (node (lf 105015642841239) (lf 1892455) (lf 7822338307344378200092) (lf 1117024657037197402))) (node (node (lf 14161207443) (lf 118761216065732) (lf 974899) (lf 123157516910646)) (node (lf 10805813393) (lf 14295916691) (lf 3227913) (lf 9150620990736868098106)) (node (lf 8707709974640019669132) (lf 15101321431) (lf 13691314252) (lf 8634103159368411021388)) (node (lf 846779546229620890) (lf 1621357445551800420) (lf 1080949679992815644) (lf 118754235842568)))) (node (node (node (lf 11074117765) (lf 13356277955) (lf 7584194637) (lf 8633913990591875072044)) (node (lf 12282159251) (lf 114912724082829) (lf 7986798647) (lf 8486466144289054965814)) (node (lf 1351813) (lf 8191327264458147414166) (lf 3391835) (lf 14362034262)) (node (lf 1080961229026328720) (lf 6913040483) (lf 131948912263179) (lf 9150593983432754987092))) (node (node (lf 918828891648401540) (lf 13758931139) (lf 1957999) (lf 8855355984270085161004)) (node (lf 86871888846994) (lf 16040845519) (lf 1007723) (lf 123157785346106)) (node (lf 11812520100) (lf 15101272277) (lf 3457387) (lf 131956428636256)) (node (lf 12684927125) (lf 57731139264581) (lf 8412553052910864777244) (lf 9150611998930776129622))) (node (node (lf 1140957193) (lf 8412670172895966150788) (lf 13577312604388730732592) (lf 8855473077860397006892)) (node (lf 12819112095) (lf 15101206673) (lf 140753998954686) (lf 1026922976333479994)) (node (lf 1053944578930204834) (lf 6241820749) (lf 3391869) (lf 8634031101774372962380)) (node (lf 1107989974220161174) (lf 131407143297191) (lf 8855355975473992138780) (lf 9150621011627589025888))) (node (node (lf 1220629) (lf 14497218756) (lf 111830139851395718072385586) (lf 131953610063926)) (node (lf 1008894837821505680) (lf 48933972369477) (lf 3522845) (lf 116561923440716)) (node (lf 12819243183) (lf 14967038159) (lf 14362402902) (lf 9150621000632472748108)) (node (lf 4094124061) (lf 109412288167125515646877738) (lf 8634085118581622439964) (lf 855775195645329446))))) (node (node (node (node (lf 1204357) (lf 1548461) (lf 1071986469458690250) (lf 8855473069064303984668)) (node (lf 10537312403) (lf 129206375243971) (lf 1859763) (lf 8265060179407863906358)) (node (lf 15235113123) (lf 102762974726248130400518164) (lf 3506491) (lf 128656551526476)) (node (lf 12819226791) (lf 12986944728738600517712) (lf 15301640203) (lf 8486466160781729382484))) (node (node (lf 1237127) (lf 14161600707) (lf 16175177963) (lf 11543461932)) (node (lf 7896026205551422750854) (lf 8707854109071898132620) (lf 2023639) (lf 8412724203990356328502)) (node (lf 125905692565637) (lf 1777753) (lf 3514795) (lf 131955757547606)) (node (lf 1499315) (lf 15504023779) (lf 94568469331996) (lf 9150621005030519259220))) (node (node (lf 1302673) (lf 125908377182403) (lf 132507192058031) (lf 8412679162496524402732)) (node (lf 85837127663781805736280084) (lf 132505178595533) (lf 14020074998952721350716) (lf 136351925076026)) (node (lf 58827831877675) (lf 104576584825608357357961290) (lf 3391859) (lf 136354743648356)) (node (lf 12617810068) (lf 107598678076771388835266596) (lf 10469720092) (lf 1117015860944044122))) (node (node (lf 14027071633) (lf 14430101703) (lf 9445818464107209818288) (lf 7822257256844736544822)) (node (lf 12819095703) (lf 5839167571) (lf 2105569) (lf 9150593969139103825978)) (node (lf 33538124898341) (lf 15101304989) (lf 3539325) (lf 1080976068271882316)) (node (lf 1531963) (lf 1108012517094375590) (lf 8634031075386093895708) (lf 8855491123045232099428)))) (node (node (node (lf 1335443) (lf 12819325111) (lf 1071985919098699946) (lf 100067101294636)) (node (lf 1220741) (lf 128656686538946) (lf 958565) (lf 954863182601158710)) (node (lf 1351843) (lf 990909030104334484) (lf 3457357) (lf 14227816532)) (node (lf 11879702701) (lf 123710025113761) (lf 15704580202) (lf 1026937269984641108))) (node (node (lf 106507) (lf 8338874188302428700867) (lf 16175177957) (lf 128654404042796)) (node (lf 118757994446996) (lf 14966989007) (lf 16577650871) (lf 8634103147273783115830)) (node (lf 15503515811) (lf 66526963769429) (lf 3457381) (lf 15435874394)) (node (lf 12550856883) (lf 15772475619) (lf 100066027552796) (lf 1117010363385856086))) (node (node (lf 1433735) (lf 15369674949) (lf 16040943823) (lf 8634085127377715462188)) (node (lf 6936696433977169445004) (lf 15101206733) (lf 1941725) (lf 8633995063081749282874)) (node (lf 129205167038635) (lf 6510321755) (lf 3252619) (lf 131957099724906)) (node (lf 4228309031) (lf 125909249589412) (lf 128653330300956) (lf 1080990361923141722))) (node (node (lf 14161191059) (lf 8486466157489704943750) (lf 1007735) (lf 116560447045686)) (node (lf 10805829789) (lf 6107586579) (lf 3293443) (lf 9150611983537613340730)) (node (lf 97318390243469) (lf 1008927826794610844) (lf 12214919222) (lf 8634085144969901506636)) (node (lf 105015911276715) (lf 66527500755045) (lf 8855401011470265925660) (lf 9150639029324633423974)))) (node (node (node (lf 872488965) (lf 12819292319) (lf 7315742797) (lf 8633895976193365557292)) (node (lf 14295474325) (lf 59928551710733) (lf 8121147479) (lf 8855392018564662329398)) (node (lf 15369281699) (lf 122609976631495) (lf 3490133) (lf 128657088397396)) (node (lf 16174686381) (lf 9445746397716005126304) (lf 1080980467862077524) (lf 8486511196778003169364))) (node (node (lf 112711552966797) (lf 46734412128261) (lf 15906676909) (lf 8265060173910305767468)) (node (lf 32437673631771) (lf 16040714443) (lf 13872496543863466164312) (lf 116560715481146)) (node (lf 8486322024707295297670) (lf 15101272279) (lf 3359083) (lf 125359358771296)) (node (lf 12550824083) (lf 15772442787) (lf 8264961085922410414108) (lf 8486529212276024311894))) (node (node (lf 1695919) (lf 117111747289221) (lf 8855513644349823500462) (lf 8855464070661142249516)) (node (lf 8117414157133615890572) (lf 123709085556881) (lf 16577847487) (lf 9150539925943575281722)) (node (lf 837765199746654370) (lf 6510321749) (lf 3506553) (lf 8265096220299510841420)) (node (lf 135802505322647) (lf 108203214782563847118798918) (lf 918820091930968092) (lf 8634103170363527299168))) (node (node (lf 12013756563) (lf 13960265924) (lf 1007715) (lf 125356540198966)) (node (lf 15100813469) (lf 14430134467) (lf 3244301) (lf 8855491099955487916090)) (node (lf 8707709976289488437388) (lf 123710025162911) (lf 14227767303) (lf 8855464088253328293964)) (node (lf 855786745484361882) (lf 1925227) (lf 1116978477548650524) (lf 972854492306014220)))) (node (node (node (lf 13221601413) (lf 13624713411) (lf 7584194605) (lf 8855274919476792344620)) (node (lf 14429642899) (lf 114912724033677) (lf 7986667575) (lf 8855401025763917086774)) (node (lf 1876133) (lf 9076798002144061571222) (lf 3473755) (lf 123159664394326)) (node (lf 1466419) (lf 7181475939) (lf 1080989262411497479) (lf 8634103163766457532500))) (node (node (lf 918828892453732493) (lf 14295802051) (lf 62129856929895) (lf 9150503889449974857772)) (node (lf 102265185861787) (lf 8781650092566125297862) (lf 1007707) (lf 125356808634426)) (node (lf 1360036) (lf 15101272277) (lf 3408241) (lf 136354475212896)) (node (lf 12617924772) (lf 59930162520133) (lf 8633913981795782049820) (lf 9150621006130030886998))) (node (node (lf 10805715085) (lf 1630279) (lf 132507191877809) (lf 8855491092258906521644)) (node (lf 14966595743) (lf 16174948497) (lf 140753462083774) (lf 1053944574500356154)) (node (lf 1053944579064422562) (lf 6241820701) (lf 3416479) (lf 8855392030659290234956)) (node (lf 1107986125593821334) (lf 135805189808295) (lf 9150503880653881835548) (lf 9150639026026098540640))) (node (node (lf 46731190509587) (lf 1663051) (lf 2023651) (lf 136351656640566)) (node (lf 11208532131) (lf 46734814781461) (lf 3457325) (lf 13690945612)) (node (lf 16040468655) (lf 14967038111) (lf 1106010) (lf 8855491109851092566092)) (node (lf 4094009373) (lf 131407546245291) (lf 8855446047466539712540) (lf 972870984980430890))))) (node (node (node (node (lf 1335429) (lf 1548445) (lf 1071986469458690218) (lf 9150620974244193681436)) (node (lf 14295408787) (lf 129206509461699) (lf 1728691) (lf 8412634131997808754742)) (node (lf 8338730055520019054755) (lf 990910679573217476) (lf 3522875) (lf 131955086458956)) (node (lf 16040452263) (lf 12986944727638820388896) (lf 15435874311) (lf 8855401042256591503444))) (node (node (lf 1368199) (lf 15235342531) (lf 15906726117) (lf 123156845821996)) (node (lf 10805764245) (lf 8707854107422429315212) (lf 2023607) (lf 8486511180285328752694)) (node (lf 15369281669) (lf 53332287348821) (lf 3375461) (lf 136353804124246)) (node (lf 1532083) (lf 15772459235) (lf 8412490002516081475612) (lf 8855491114249139077204))) (node (node (lf 1433745) (lf 14295867589) (lf 16175194319) (lf 1026915279752085548)) (node (lf 85837127663781805736280076) (lf 15101206735) (lf 2105581) (lf 7822338323837052616762)) (node (lf 58827831894059) (lf 104576584825608357357961242) (lf 3424627) (lf 128658296356966)) (node (lf 1499191) (lf 107598678076773038304034852) (lf 123155772080156) (lf 1053967664244621402))) (node (node (lf 14027202705) (lf 15503843527) (lf 1153054011731607728) (lf 8264979114614571089974)) (node (lf 14966579351) (lf 6107603027) (lf 17248952545) (lf 8486529196882861523002)) (node (lf 24741897609229) (lf 14832804045) (lf 3383707) (lf 1117004865827717196)) (node (lf 94905178124558541550665770) (lf 1108016365720617126) (lf 8855392004271011168284) (lf 9150639028225121796196)))) (node (node (node (lf 1597587) (lf 12819325103) (lf 1941613) (lf 7527091331768779194412)) (node (lf 14295408773) (lf 1679437) (lf 958549) (lf 8265096208204882935862)) (node (lf 15369281699) (lf 990910679573102740) (lf 3391829) (lf 123159530176596)) (node (lf 132503030849709) (lf 9445746397716005191888) (lf 16107233392) (lf 1080980466318393428))) (node (node (lf 1155085) (lf 1613893) (lf 16175177933) (lf 131952938975276)) (node (lf 14496743572) (lf 16040730831) (lf 2039929) (lf 8855473083357955145782)) (node (lf 12282355879) (lf 123709622509781) (lf 3506533) (lf 15704342618)) (node (lf 12282388643) (lf 15504007363) (lf 7527091322972686172188) (lf 8412724221582542372950))) (node (node (lf 1695879) (lf 14295801989) (lf 16040943791) (lf 9150593961442522431532)) (node (lf 8117288054694580748428) (lf 16174948557) (lf 1941693) (lf 8855355991966666555450)) (node (lf 129204361715875) (lf 6241869909) (lf 3375481) (lf 136355146301546)) (node (lf 4228309015) (lf 1062975421309026468) (lf 131951865233436) (lf 1117019159478976602))) (node (node (lf 10403111059) (lf 14027382981) (lf 974947) (lf 117659958689846)) (node (lf 123705863954589) (lf 14430150867) (lf 3482023) (lf 8634112156672061128762)) (node (lf 8707709976289488486564) (lf 1826911) (lf 954863182198259719) (lf 9150593979034708475980)) (node (lf 855787295844221098) (lf 66528037642343) (lf 9150548916650155622428) (lf 9150666053121420951658)))) (node (node (node (lf 4630814725) (lf 860289795624386718) (lf 7315742765) (lf 102266124582956)) (node (lf 14295408773) (lf 59928820162629) (lf 8121147447) (lf 8265105215404137693238)) (node (lf 1417381) (lf 122609976533143) (lf 3424599) (lf 131955623329876)) (node (lf 132503030833297) (lf 9445746397715736690848) (lf 131948912263175) (lf 8634085149367948017748))) (node (node (lf 774704907479523460) (lf 55531042021381) (lf 15906480301) (lf 8412634126500250615852)) (node (lf 32437539397651) (lf 14966972615) (lf 17181909238) (lf 117660227125306)) (node (lf 11879637157) (lf 15101272279) (lf 3391851) (lf 126458870415456)) (node (lf 12685041829) (lf 8634112179769926238370) (lf 8412535038512355262492) (lf 8634103164865969160278))) (node (node (lf 927837191354318982) (lf 125907840311429) (lf 13577312605488510992464) (lf 9150611975841031946284)) (node (lf 10805829787) (lf 132505178579089) (lf 140753999085790) (lf 9150548933142830039098)) (node (lf 1053937981860438178) (lf 6510321741) (lf 3187075) (lf 8412670172889455689804)) (node (lf 855784546461073558) (lf 108203214782563847118798886) (lf 8265060165114212745244) (lf 8855464099248444571744))) (node (node (lf 14161240211) (lf 14497136836) (lf 1007699) (lf 126456051843126)) (node (lf 123705863938193) (lf 14430134419) (lf 3244303) (lf 9150639005135377612858)) (node (lf 11879702699) (lf 15101321423) (lf 14228185172) (lf 9150611993433217990732)) (node (lf 1548349) (lf 109412288176133265261609034) (lf 8412724189696705167388) (lf 747680008495218710)))) (node (node (node (lf 13221666949) (lf 14161584323) (lf 7315693645) (lf 112161729380396)) (node (lf 12282224791) (lf 8707854109071898132676) (lf 2040055) (lf 1008906378532306998)) (node (lf 15369281669) (lf 9076770979996205891734) (lf 3490139) (lf 125358687682646)) (node (lf 3959873587) (lf 7181492323) (lf 1080989262411497483) (lf 8855464092651374805076))) (node (node (lf 918828892453707908) (lf 15369543875) (lf 16175194347) (lf 8412670155297269645356)) (node (lf 102265185853586) (lf 1712209) (lf 1007675) (lf 126456320278586)) (node (lf 1441958) (lf 1777877) (lf 3457393) (lf 126459138850916)) (node (lf 12617924756) (lf 59930430971973) (lf 112160655638556) (lf 9150666042126304673878))) (node (node (lf 11879456909) (lf 13893165251) (lf 1153054011731837136) (lf 9150638997438796218412)) (node (lf 10671579287) (lf 132506252353681) (lf 135255903944894) (lf 1080966172667232314)) (node (lf 26941055131685) (lf 6241755165) (lf 3441021) (lf 9150539935839179931724)) (node (lf 1107989974220062870) (lf 1108016365720846534) (lf 8265096193911231774748) (lf 9150666047623862812768))) (node (node (lf 46731190509573) (lf 58829174317131) (lf 2023635) (lf 7822338321638029361206)) (node (lf 11476967587) (lf 102762974726248130400632900) (lf 3309881) (lf 123158993305676)) (node (lf 11745452199) (lf 1008928926440472734) (lf 15033491552) (lf 9150639015030982262860)) (node (lf 1548475) (lf 130307900137643) (lf 9150593952646429409308) (lf 1548475))))))
set_option maxRecDepth 524288 in
private def p16532 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x77e16081de8433086427fc4ff0001150e2a189058a2a0bfa1a2c2830689240e19f8308920309a413b48ff873a0f0a1fdc39d028a0a0c1fd48fd8a9614b41e048fb8a6a0fe244fc89f07f113ce25f850082cf1454180402d86e60e4a011c16703d5005600a802309e600b2278c4f10601228e451854891f322fc17f48f7891612d42a888f58a52142423a83c28a03105c0a285590a02079a081c103020a1222479c489020a07ca461c8c3041200e2478c08d038923be03188ed81b6015a06ec06301ba015a475c0ff02a9238606d88e091d3106446748e5804a2392473c39d07892396014831a91c70ae426b48e182f6085a291c5230abd237e0c0805691bb10a4203407580ea02fa46dc021002523661d784ab0911235e06f806f014923560d28207037d234e02f803a91a30dac01a80d4919f0e6c1e148cd85ca0c9c18048cb811206fa464c42509a5231e03082e08a73149429c48c58a9613bc22d48c380c200ea460c485079d22fe28a855e917b143c29483c108f20bfa45dc123038522e60d381be916f04740e048ab834a22aa45ac2ef061522ce126830e90c7139c43148b18a9614d41fd48af85de0c22456c1a503810c1e19d8306915712b405181da9153048c41448a789f2157a452c3ab0025228e288830091430eac1d48012913f14cc2ac485581d6215244ec20109a522361a7888c81ef112402b40ef81ee03bc02b489b8312115244cc0eb018d225e1378306912b0534203485190a212d2449c0ff02ad224604a81c4911f0b7c02b488d85ce0d22445c05d00ad0ab606e8065055922261d68404910f0d9406a439786820e461cb84c90721221619a838e89fb0ed427e4883894e135a113c227044a1222440c207037921fe22384d690fb06940de487b804a039402b486f894a13941b984da909310a4205483f889a135a40fc425087e1022401c02510dd159e07482168acb0d9c269456382f603a4432456186620bbc41f455d80d202920eac0e5004a207a0e9c1d503a612222a6c54d042d156e10d826c8aa7085c252854d8312135a2a3c4a509ad1506167846880e301c40df438580c2212210fc221043e1222175c4e5101108e627284a506e6135a0efc55f0a460e120ebc1d70902077a019c2eb047100b6016803287f712ec1fd43f989760fe21fbc4bb07ed0f1624683c4860b123c1824303891e0c0a180c48f0601079e25f81e6869312f41a44347897a0d1a0f5c4bf03d507a625f81e885ff123c17f453b9006173a1e3c48d078d0f0624683c0878712341e1452b8aa6151a28bc5530a2d14962a9852a8a1315742ad44eb8a9a13aa283c5090a0d13ee28484fa8a471494291451f8a4a147a28ac5250a2913e629284f88a6b150429d450d8a821432296c5410a5913b62b384ec8a67159c29a45218a4214ca27fc52109fd13162b284c48abf158c262455b8ab613122acc5590989152e2b084c48a93157c262447b8a9611ea2a1c54908f513b62a1847a800313b400044eb89d6000241bc369106d215e25e8856906307fc4184135804e04d2052c02501491ffe01387fe90f31394269481f8312211227ec3b30025033e2a084fc819b033c26880cc871b0e3440f426d805209b243bc43f09bb138c26e4875859e0a7a439c00f04b521c600680be90df036402b486d813601e2435c0a1063d21a6134831e90cf0d041cc486580ce0ab6156805690c70b641cc403d80c200f2430c061006d217e033802702f2015a00dc01b007d2176168805680670054019485b8306057400882b5051921660c1815c89eb13d41524545803a00da27ac21d051900ae2ae854508f5008e011802a89e713cc27a4857869a0ba41b8834690ab0c941c9484780be05b44234853820205fc0ae4851898a15442ae855a909f0cd41c944f189e2145228dc55d0a35143e2ae850e909b04bc0ec484b87da1ba2424c29d00752116157805689e7153427945018ace1402409c47b098a204c2a1452788f621142934847803600da27bc01d0075010627b8040908b159c2a1428b85360a2a29bc55d0a6d210e0c081588a7f01bc05f44ef89de14fa420c4e30886136241fc24706ce0c1a278c4f10aa920f605181dc818b02e4062483b840e022441cc1a5037d20de079808b01a120d6177833310670da404583089063069c04881be8a8f151c23d45118aa614422abc51f0a4a141228cc5670a31142e006800f076d13a6082818302ad13860c0815485db05fc0ab423985ce0bb411c80010a16155c27444b789c212da417c1f103e603fc416c18102ad0c86111832090570ac4111828c8ee31dc441583eb07e21dea415c78107da1de23b8c7770eea0fbc3b8482983fe069c0de404f809e004a413c48d078e2096262852b0aa6157a411c06d05f120861b182a4903f0ab425cc0dd06fd128625084b8903b087c11081b90911206e02880fa86430ac4144431b864211fc18d438b87160e242694819823a0f4240bc2ab0511049e17a82f7090e06f408ac127022a004a40ac36b09a5204e2b385589023060c0ac480f82020552406c5510a531574294480b898a13f42a0856090130d8c2694807897a0d4414183488f670b1c16d80568f0f1e1c3cc83290f651e1e195832d0f0d20162e781fb0d85200e0fe862e90030bc417980128fff04040bf8134868b0d3425e837105d20d1225ac48b0969) (ReplayFast.packedGroup 6 0x24f617382e50f5924b61ae892c87770eec409493b884218b249cc41f046623e249bc2e711f124d611988bc8ec70d3c1ad83550ec524ce20b862892332464297493186aa16d2452c3d10796095c452492f8956077247cc48f11f124b61aa85c69257066402b439585a60e52494c1990322015a493c4a904d20c62492c1010ba9248e167845e818f08a4063491f86520cb43d7480b8826202a3b9c7730842107c31c47738ca6108c3b9480b882e105431b45df901605aa2ebc70f06b217022e9c5d7123e174c1ab85de923f0d641af87548baf0d6c1aa835d0bad163e2c7891e924317a41af875e923f1bec1af85c0923b104c38045d9882a104c2ec49198a2a0c12115c22b076d245e10684a709b522fe45f8304921f12a41ef48ef89760e7420988e9904a0f0a473c4a50911234614682ab0551155e2ab81ea919b10f438948cb89060f7a461c2f5002522c60768056912f04cc14a488b89ca2452442c4a90631220e181887f8a2a14ba27cc05309f1215625183e8909f0bdc009482187de244a40ac48308fa0c62407c24912151fae0ed87cd81be01bc05d477b866a0c623bcc39b07d6106447e476585ee12222cbc5970d851d7619683048b47168c05846f184ae04941e746e7897622c229cc53907851b7e20887e88d9f154425a46b18822104c3cf46af8d5e104420987428d5f1d0420c874c8d471fbc20c87e68a1b0d7c286407180d201c22cac4130b290c4e24a8312818b07ec062469582f623ba016c4e5005915062178540860f0d8418346698826239a197c4a5065d182610388ca8c0b0fac47445f386aa23322f5c061118501de071807689d3138c48b4401880213a20bfc17f101d176e0c180568bab06b40ec442788320f021d3c3a7084e0f2a2d1c55d0165168627284da8b371ad40fd85c08b3307ec2e1458f869e163a2cbc3f107de1b9a2cac23311cd164e2c98595083610643b945958b261f9420f877c8b27104420a84130ee90c4e19482e50625163e1ae835b0ba9148e1b083088a0b019c03183908a070e941ef45018f4a08cc3bd40c586a60312176c3b10025040608082ec80ef01dc05f44f99106085a100c205040113ae21483b3050a101225bc0fd0269127e20f83c089230d9c1864473869e0b9c17f43878a460e1a233c3c909060c32231c4ed0a9d0fd61ce841307850f9e1d283ca87c7120c23e831e85ab0e6c1e0429587ce11f41f1428189460a02149c2e505fd082610488d0850300a4013844307cd09fe1038814846b127c25b4201886a048c46081bc83d3009c01281a503b9079e10081f083cb17ac19585f682e30024005801110020c2a0a4c4e310fd051e101881481df0bd4063c22b091102de23184c708cd010624984970916139448f886f04720dcc0c48041016e031c334821500b1031e48f8497018e21ba05bc34b06c60d9405b80c7841a19ea05bc43b0de21b3c36f88050896246437a404183ca010405b8365100902de48f80b590de08e40c4837309ca213c06d8059866a0e3c47287b28083247c437823903120dcc2728493008202d42d087eb089a02dc02c8604816f247c43782390312124c05a849700821a5410a85a10fd6113402b87cd0b2a082c1b984e508e61244238846d091602e40f485030a0a141c28884f90a3e13141a4840f04fa031c19787a3016e03bc3bc40c789261684238836106c61e8c0638778816b247c4378497092608e40208695042a16540c4820b06e611cc238846d0916114422587d10b4602d430480b903d2140c28285070a2213e428f84c50692051c1b083630f4e1df4063c2950526031c17f80eb064a1ecc1c8414784fa103c43782390312168c02b837309ca1244238832f0f4e02dc3be80ef85aa0e544458820816f0a5414980c710aa0bfa05ac86f04720624228844b0b460dcc272805986ca03bc4274041892e19ec2ca891f10de08e40c4843b04160dcc249847308e211b4237848b042a163c1b0836306ca1a8c2c985db0be6166422881710b2e166c3b28057082a016426285590abe141c299851503ce07a41fb8149028e02d405b828104fe0104275823500fe0c0a0b8c36306ca176c2c9847308da140435784d1099a0fd40f28919017207a402b8507098a104c3ba80f907220184033817102ea044c0ae45998f9a24643bc458f923e08e41b984e50b1e0abc442458f89ca247c43783730472062410a85950b1e16642f9838e8b33247c43782390312122c21d859300ae0dcc27280650be60e4a2c9c59312321662357c649123218ea351c78f12321d722f9c337123d176e2f989190bb5163e44282d50b1e015a34ac6af08961ac22cac91f047221bc1b98493092e12441a58595065f0dcc272832f071e0bbc44b83188b2b062427286a306a20d3c1a9875d0d2a16543d185e7042a1144077890f05aa015a351c18909ca1a8c3e685990f1e0854228835d06b6015c2f9891d0ec9247e24a8724923b0b5448dc0ef121d2466236846f050610542a5853507ed147629a851c922f110c48ac4a309ad244e24984b492230e741e0490f86ca0e52486c0db11bd0bf623c82fd078914360fe850c92170e941e4450d884600c414cc54b0a1a0a62043c1ab010e070a439c23f04a2004a002c00510e500fe00e803e921308bc185449b89360e7c4094841894621021fdc41507f5241e1cd848d1025)) (q (ReplayFast.packedGroup 6 0x136a4ffc4a308960f824fec43307a127ee22a82bb09b527e61b3830e93ef0e3c032839293eb123c1ae850893e7040c0aa49f182061382039c07301490ac6158822304d927be05180b093db02440e240b7816e085a4f5c9a9002602040df49e983fe070a4f3c11d074a06f426783ca93cb0fc420c848d11ee11bc23688e893c7024419f830a903310b408e810f10320f2c0e08221003e020400949e1812a23524efc2b3051127762438481063923ee3ff813a918f07ec28443f9873a14b429a83f907850a6e14d88c68367123447d406f804a06cc037801282b305640aa81050809018603082ab053600e40048288933b10fc230498d887e101a44ac3ad1129164611a859090af02e442b490386d2240a276c19d09d924b617284f189e212d21fcc3f90212050c0b7489588562252488c4e313191996103866490b7104c4ce43f988260fe21f2c36707c9175e49685d68de310dc37844038806216a45cc4131221044e21a8112893707fc45c432f86c20cba151c4bb09350a8615184cd054124fe246893e93b709a419c827893b3065408b814091eb123447a49d786a215224eac205022e06f24e9c4a308a613624e8c3370059273e1e4810f10e5134e10284d2939b02940d581be9397019442249c982120f1a4e3c33d0a4503de22380f6938b045c41449c382fa03724d7c0a3067202ba0d7c1af135d111604d81dc816f064422280b6848b0ea412283c88efb0d3c3be41b5836a03324e0c0a10161044e1d58113079526fe06d80cc937b0bd4116496d895a25b20c7c17302ea063c0ae49bb811603d419e8393019a01dc18448d9834a23624dcc0e301991d962548764936f132c06a476f8ede1e6c1ab875e8edf0d541ad876e936b10b41e5487190e205520bbc17702fa101a4d9c17702a903fe07f815a845308a414449b1890e06fa10dc21b135126be2568764935b0f2c24281bc8883102c22081549357021400949a9835206ac00941af835e26a21c2c01d070926a60d88012810f021c0e181a90025269e25682f703621222458c0d501a603b405f466581120712079c32d0cc9002e07988b08007000c005802904b609da4d2c2b704f1268e173834f068d26861308278933f235c068488f8596223a4cec39d07ed24ae274844310820b641bb80b7041e24aa4cdc983037926661a7872e92eb0b9c4ba48638682218a4cbc37309d126561b2833701ea00b224ec34f073a12721a3c3470ab1264e1a0827a932326441a783510ebd26463c8835b0ecd263e2938604931b083c22484d8931718143a5495b8a5a1812433c2cd10cd05861f5843d02c1201e107895b03dd147628e880693130cac3c14987869e1a7a481c08b1205255625d835112a921d6254848905db0ebc17643e5885e091c43a43b1876204b41f2494d929a004a4c2c24106192036209880c915f0cc44574983821a046c0094981895604cc1d7826307c9248e2178922907b12b441e465f8842104c32f48ff8a4e233a477c4e3088613a4230856308bd05961bd84d682c3108424681610a121564477853d0a6611640af83f882c3058429e85290a6e23fc0b283f8828f138c0a34925888e0dfa320c42108261902406c4b5101a23fa29cc5290a1e23fc29c8300828f10bc0a3429584d20a52479c1ad124914e603d8109038505a608481bc82c30e7422c816102d214e41fc46538ca6104420b84130ca90fe61ce83f8904b23cc416478f89762094488434d86aa0d343c7497f86aa0d343c647d1897a12ec3e847c7897a12ec3e348fb8a960e7447d497d848e254242ec37b04ca0c6a15ac2b306fd0a3615a80c705190b0e161885c92f70c0c43f891090170424414449d893a204a3b9c80b0ee525e6113826c92ef1234477497585ca1c6a4b9c4a309b125c608e882891cf0bd4473496f834e18221e6c11d079925b617a84888a3314444b68300868f14641a3496d80f606fa128c25107991e2e124829e8edb111c164845e8ec70e941e6475b84d2243a3aac7630ea518ce3198423082a1902319c75b082e18ca02ec0d101a6017401d47538eaa0d5c1a687528eab1d541a8878a8c9b11c447c46358c9a105420b86348c9b1db4211864c92d7047c1e8482184860f3a231c48b09260e7c231882092d3125c249869292cf0d541a787c48ebb0d543ae4965869a1e4241bc369011620dc27b80d292c70e7c21e83f8836b235c05541b383e206cc0da801292c3125c24a866e92bf12f425d872e92bb0d5c1a6868291a32344153495b8306136234bc495092e1a5a4acc4c709b1255e02a837e92ab156428c880683bf0d5c0ef46398c72105420b84110c75254e12689508cbb197420b84110cc11dfe3bf8415082e18f23bfc65f08461dfa4a8c36901160cfc1874937882a105c30f480f8866203a3f2c69f06a21a12250c1ad041a07c21a1c34309411df625e89368cbb1fbc20e865e8c7318e43be84230cb918e620d841d0c71194e3f2841d0832194a3f2c7e508421972065c0cb0175253e25e8850913b10c444e4925924a07ba4a6c4ab07621222416c1f3105a07c24a5c80d096925262e2834d0b8d21462458850928f0d4c1ac8728821f0eac08783ca928b12a42444933882624ca4a1c9430bba0d5c2ff494386be0d643b7494192821bfc1af85c692830d5c1ac85be9197232c18c493f88421422482c9050a5d) (ReplayFast.packedGroup 6 0x214a233c27d04590d9e219825306ce119a537c369061d0a4621e829108ad29b622489fe945b0854280499d81d224524b6c337145912b6265891485670acc11443e3895a0c7c1f18487035d2486246848f0f410c36400830c835f25b40d748fd81060c2a427c2e90e1917762ee837e8ff31c74194870e870707ec1c147df90d20bd442747bf86a61c3203cc48300f1177627284d8855f13942d08393055e0e3a1fbc4bd06a223f2193c7870fbe1efc19387aa852f081408b81c485230a5c14883f683a307443fc42bb92420d741ad85dc854b136415d84da80bf11a4152805f053d2466271899c824b10d4092811310e515161ad823312321cb214fc2a50a8a0a7a31ec63d0eee108c32b463d8842107c31e4a5385d202e452949c9867e2722535c325015929a620c89069347123420c88c6914712343c7405989a2133c02c438385ce02e425f89a311460e0c0624a61882a22fa51bc0a3146d2226225888894af036c5004a4b8996133c23446cb8b8e0cb42e0402d894a0dcc26d802d01b61532092c3c9114204941e8429986e6154a03cc07905d9030e06182988d8f1b1c19686ca91c71d0c209874c90a712042438a3e82070dec471408f890a1204243810310a621641f040838106023c0094a3b875a295a49ac41f12690abe03282ae90d312a443448ef91de21021cbc33f14c10e0616d839680830e04020491b89c6246a27ac4a909e926161ed8a3a85570d9c4c2429b85560a6a4c6c425131914fe2728a4a829312940a440df81be14fa2a1c48f0a8511062128440831f10c40c749bb86ca26ea0b0c4bb02c123be14088ee90cf0d8c433476d89c61db22edc40508160ae42ed40dd82f203723c5c36308660b343c54a5b87360fb41948a5a94cf13a45238840917b0d5c119832d117922be04888ae8c9b0d5432689ce90ff0e6c4b383eb10fe1cb2532c49307da10844284a5b94b60a4a531c27b0ab609e2530c08f049e0c2a52fc48f11452976039855d061120ce19e88328fd7129c25081ad041a1faa1a3c35301720d1a465c2691195046608c89fc926b0d6c49a42af855e23b252dc87f07810e5627383630729296652a87ff03dd24ee209893a94af112c444840d085605fa52ac1850269294e141851d07ed294604480b2949f0bec4094a4d897e067c0154967864e259a23dc39b093211ea525c4a306ee114426b45a58b4a07e42dc4a4983fa189a10dc029043522fe24788be948f06142b348c7897e231a2a6c54d09b525ee190881704e525360a28962918708cc4bd406d80da230a46cc36101220c2424382f105e6260c0e048a7834a23644a643cf9142048c1e740c583f6229c0624087840a048c0434a4580d602ea00cc019007121a619c8868948710fc4ffc4a509c613620adc01102aa056c0c184ea939f0cb4428496b867209da404c42f09ce202248dc43f09b11186271819108c1242e4e7810f114221cc4b548e5840a26a40e1472d8466127a12ac255092109461d282508afb069404681c08083010424a82390e3513d61d7826b07bd0f2e1e584cf10f90aa60d2883c80b313d415440418e5a110c020872908a6114424a871b09ca125c238846d06e60cbc437870d11ca19c410a857d0f66016448d84cd06960d8c48586fc91cb0dcc19288e50ce221bc1b9821500ae1ecc1cbc0f9072d242e20d89ff045e08cc485872a93ff0dcc27288f90ce2245c35c81fb0b8927e60d289d48e5b124c39648bb866a0c6a020c0410f850a2e155828a856b038c15a40fd804e03f2042c2050356021445d45df83fa108c018835f0bbd258e20889629393091c4fc43cf886a0f3a4cfc22f1391259e172823306b60bfa4b2c99f015525264a4835d06b21e6a438c96712ca1e6a430c4c9098e035e14f8861054d032e06b8871093601ac06549a3897a123c4d149e9886a04641f348ed831223b24dbc4c9136d26fe07089be908b069c4f440fd81fa236a1eec32b065a1c2a1ecc06710890c5e1d689fe83eb0c5c13641e787b20f74244410183ce04040fa4a4189ae11f4202484582fa211251fc10302b928f6266846884db0ae4136480380c6200a51dc1870572115246dc21f11b5027e04f81da947306640a048f3894e138c10681ff09b210fc47946dd89761b720d9c145036513ce0fc819f09e528662188195143128de19c80b0946b1cd41968710896f12dc0a04a338c42189c19686309463028405746dd897a12fc36e450189c6280202dc5010fc5005602d8014945f026c0574a2d81e20e42515c0f10725255620a895490c70d9407a886293fb09244fe4a2985ca0ca41804a2786ca21e2491c4e312452896240848507bd288e099813e9387128c1d689c2914b10cc4524a2188660f2250fc1170cc92876041809d066602ba2bfc4bb082a0d7c28445698afe0d642b4494b929622e24a4c5e906aa17fa2f0c35906aa17824a3c9471291286e0b9805f00712866102811702dd285e0fe83590a1128561c784cd08bd284e19c80b2942308cc45c4129825204e2507c1950a81149e29383c0941b04d409c48fd88320e6c47e478f88261e3a0a4c37b0291282e1f587a488c3112423047a38f3e0fb43d1412f832204bc09f4a0985b6281e07c8398940b10ac1d68406940703a41bf43f983160fe245ec8bd0d9d270e22583de835f06bc00942bb8576270a500c4a506fa))) (q (q (ReplayFast.packedGroup 6 0x138c106891701ce223a289c8f90f0908c611b87130e8e1c841aa84bb05ca078438189671272144c0fb852d0b2a042443e41e189c6078210cc35506ae1d620e3c973034205240e341e38c5607e435f41c7867204bc00589ee83470ac413a41a18c2e08c439a82310b9225cc32c85cb092608c42f084e30e221d04196839f07c61c7c17289a7097627e431485810b0a071c24588f30b4a1af447c881314be05140d181e3034201fc10c86e6934f10544998a0f0e0119664eb8231912e0fb411887368b97109427f42318c2e08c22c5c50b134d161e21084130cb113fe25384e3087e246c4dd845e846f0cac1968784846325cc1f1889707da162c0e3848b0b0e1c4c2e585d7065a1c8424a82e513f223cc31585a50d7e108425f88f91336078c11882370346068427f49d7912e1cfa494c24704f5185e19f8171812224a411e81708b4b16940fd81fd0c2d1ba625f86e893970cfc13c49bf86b61e4a4ddc21504260b224dbc25d06250b2616482dd00ad26264c48792935b139c28282df147a27da44bc973112e210410a89191445217619a80a310de0dcc11c885d13de0e04476474987da1d221f1c0a3067215f4494894504c20f8a4d5c23d0025266e1ae899a92e725cc1f683f113061d224d4c52d0dba152a13fc4bf04fd266e1728024931f0dcc1574957843e263a494c9450afa255c4948012931f089c13b4929810202ba453c34109ca24d43d989288be312ac09981b10afa229a222c35d069e17c20d8c1b108890abe27282ae8eaf0d5c1aa875692e7260c4b946e989761ba244bc26708a2225a4c1c981095604cc0d281dd12af15f44ab49738e860fbc39f4957928a026c00949458256043409e457d823615f22fbc5e106ba17da49fc06d1289243617a887491b30a144304577845e0b0428644d3867a2362141c2e70aed09fe0fc893e83c310bc13f41ad86c6134a080c1450505039e0d680e701c604040f04891840e22420acc4e3087e10940ac891a8aaf13a4486884086930dfc2a642b5887e1094521891b10ee120423e82b503e10a0e14182e90172155c1a4493586f228aa28ec8db0381118e28e83fa82b30564231492b93f61362494ca0700ad0abe15784d6924b0244456490d81d2255c10b4121831a064c02b4111840a27b40df81210222121c15589109037011c40d483386d20c2417988b0872702cc05780ed01490a7614e88b101da132c2a6417d833605ec0be84de853b26dc2a689bf09b50336072832280ef24140df401d86d226ec419808b067a03d453783990726007414e807701990c3627483791219000e001830c87c7000c1f14079800601e2157c003055d06be00181ae91fb000c47e47df80061f7a152c0030549037600180dc8107000c0414125800604922edc0030bb52466001892891b3000c46c40878006021a472c00311c90f3e00183ce80db000c03642ed80060bb243ac00310e9229e00188a691b7000c46d43d980060f62476c00311d9228600188a0922b000c4e5481980062062488c00313d503de00180f69217000c485400b8006002a486c0031255241600189a88587000c16148df8006260a452c003114921ce0018872917b000c48648958006237a34ac0030d290ab600182ac90cb000c432411580060452093c003024d015e00180568f67000c3d940138006004a400c0031001223e27184a7041a245c49284d8907f1094477481f800612940a4837310de0cdc4888211111e015c07c83908ff70ecc47344d3886e134a2a1c2e50652146224cc10907e90efe0ce81c0877b0e6c24c898e87731254172819f077a009601283b9077e150a1dec49505ca214425a85510a1e29341de8292884f0fc426182330bd611bc2388905084d1fde0448208893f0d6c119802708de11c4482849e8bd724d436745918212163603d88ac8b13120424281a90b07246c270898c8af70e742b1418182ba21640c084d88aef29341de847287f313bc20c83f908b108a608481c082b306040ac822913e1118e40f84631319158e0cf84970a550c860018425087e138c22f845d148210142b1847d12350ace4e18317064228ea114c47f04520acc41f45738946112c4ac88888adb0a042b5c10900f6211227ec00309f915a604084d48a8b112c44a44d58006266a15ac2b50809118e1d989de88bb109448c4455889624521ddc07b05010e9e1d6844b080e131c48a42a38006024c4d5428188da11dc278420b824610d44d641e9824605d20ebc1fb068d074622a84d6839b04741d340cd81a217ac066404d897a275a025c4170545010e25d8462805313944b94027883e22f2012c3bb11f1000e001804d0086009c012813f022e066a001c00305021622012c0270279000e001856d094e07a2001c025009a012c01381c7027a00a40e681d1042e248c2b9811d093620c42c1807b0aee000c1cd83250a8900a622e8590804b164401380250052082c0eb856d027a073422ec3ed08b907360138025039e07343fb4029805215b4012802703ae13540f440298b22009c01483ed027a117608e85828053071c026804b0052009c0e88217087e04fc22e827904ea08bc2c68027027e06542b58417027a164408e834106720cfc4b785830ad215ec52d857683a3009c01281d10ff514e6209853894e707fc40449f3891a1de20c1c4050816060c4f94a718302) (ReplayFast.packedGroup 6 0x1fe00480e70cf501f62c98653040a275414b81a9011a21ac488402580121c5c0048251057e009413485fd0c4a25ac11780090dce179c03e832d0e7501f624588bf0e8601ec38382970a1a18ba012c00904a2179c3c385188003122c2a4851100120b942a18a29033a01f403f8813004a0e8c1d0859f0b3a0fcc29080008a330024073867b0fa2039c27b848b0a921d0c392899b05ca0ee40ce85190bf307fc3614251881e164c3298205022e27144ea8297090e12140d481ab011e0234009817304c608ec14d822c823f047c128457786560c9424589db04f617e43db8761097615da129c43304a517e6325832b0c89179e00485d30bf2179c40783f10bc117e62f383ef0d4a0d541ae85f88d4b1e541ac85e28d3b1a941ac85b68c2f1aa4195869c8bfb12a430b45ed8bda17f41a987c28bdb0cac1ac85ec8c6b1f5c19587b88c2f09a44b583b10476092c009809d0fbd179e30b85e706b21e6230bc35506ba17f218dc86f113608e216dc69106521a620eac2db04d221bc1b98239066a075418d455b8f3e0ca43dc4547892a125c34c44f7892a125c34e4069816601a405844e98f0e0fc447e447f810606fa1c6c24f053b0cfc13d423786fa151a00ec27904f6098c12d400981ce002421888ef0ff10026004823712de0074024876d099e10bc4a8808b067e20ca00ec01d05ba13a4004823712a220d42ad89ca803b039c2748009046e0da44a8801d106a022c19f890312fa13dc4b7847f05e6298c14e838d13720dfa11bc00909d208dc1978230846f002411b80490c2908de07384e9046e00220f1c4a503c508de41882370c2912de522882487db06641d5c4b7027d08de16e833f0c6a298a0f1c05710f60df418e40099032002207bc4e3140203dc4ff404b8c2e1a42004c00910c613a40048237075625bc0f187570095078e0f183ed0b01012e3b980e70dde122c2af851500960fb439b87210e06259c38943ab83c200221c8c97f0e6908de274800912de039c31a400989d20024118819185b20dcc0a48239066a21bc4d688ed0721002627480e70012064431a88fd07da08dc1d58794801313a40738009032307fc0d3849b105220bc0868a59027e06443ce884b8422291234dc2110f39002627480e7001218d448b468988e2125c24989690d361a22377c4bf0976212c37749178ba61dcc2d2891f07da1c0c48b82330e25247e2e985a501ce122c025c71f0cea1c4439f87410c521af4172819f009518d627184a50292242c48c854d027e291c53684b68013175c217876d09c6150448c8199124610ec16784e91216002401b82a1045e16943c9891707da1c443c9848b0dba1d0431486350d79245e24586ef0e42152428882930e25242e19c8a57138123f648f89888a030844280469b92721aaa136c4930d350026004826d049609d247dc33913411d5e10c83ed0ead1d66044889703691d5e3ab89bf0ed11a9e3ac85c883470b3c2b081a28d271a9c1968692903310b448581ab103120ce27b883291ab07e435d48a1812a081c4a8889f837e2276127823d12090a8e48182f30725024e049811b021a0a8a33fc67306ae0d5433f4869814221a2274c4e901ce25bc35648978112284a049c2071102071404989048547081c15148938016284a151c905054606fa447c66303f21832435c23b04c609d242ec4a904d221aa420c5ad06ba19b232cc6590d1e0d642d844e981ce23bc26784e9108203a435681a71052126c522882e8d5b13a442080e914ce085c0bdc17b027d1856048833f016602bc06c80fa8c271ab430984130c291ab620b84210d591e760d381ff0f3a20a2286c2330a191e7644981ee8f2724ec4998740861b12a41778269143a0e5c4b583b1135502de42084e901d20b6418680b68c83190431f84170f390a8616782a1105609d22fbc5f70cfe0d7c2d845f786ba0d6c2d745e18bc217dc3c9403f843e096a01ec03d007d082e102820a8ff3286408b819511f51bbe25f84bb0ddd1a6e24a84970d351ec60cf8145017207aa3bec11d0cc91a0e1af83530d051dae3148741028a1af23acc1fd0c511bd631781f90d851b9e25f84bb0de904060cf81008cb30d74498463583f2051447c8479113d18ce0fe877c89e718a43a086bd09e61722315c117138a286404781bc8c4b069c414849b021a046c04082ed127d13ce1ae84f28c2f0d3c35043c985da0f82073c3c901cd172e25f84bb0c3516161218a208327064c0a04483914e0ddc15743e59472015a1e5c0a311750f2608e857d115a0f2c04088a087570ca43d8438586521c921b3c4cf1215086610c876b06b61e520f4c43503d1021e0418086856f18940fe85c4849b093419f82b685af0f743fc42b98c6a0cb431942b7848a0f2424183ab11f9094e122825306ce0f241d5808284070b5c1628056838f012402980fa81ab129c10a837909b500761b084e7011603d419e801d14de0e64101889d070a0352073c97301ce225c0e38230807f00fc13d423185b2139c1a0827904f6156c15b82b91429071e42e80e6834308cc45f40e781ce1cd444b80e707da1cda073c1a113c2039a0d1c3e5048e068a073c231034225cc2e584e30e221d0419683550976269c0e380e70e3e1af4172858503f227e4314458594be01ec46a45818c5207e435e4231834225cc2e5889707da071c11840e7894e)) (q (ReplayFast.packedGroup 6 0x5760c6815c852b13644ce8216826304c412dc18d0275095610f801f04b5036649a805701f2168a060c0c104aa12ac09980d90afa06c422183c884ab02ec35680d883ab121c17982f111be070203bc077060d05f62218a67052903664c1800b000203640be84f703aa095425a85510a5200043a1871706ba173c332810907ea1d3212ac3850e2d075626984f70ca600040ea8743096a154429482550b9e099e332899f12a109561ac873a83ab02441a58325061217b4243860882fb0364005862503aa0d2c457825481b3036405dc1a70c1202ea06cc6530016099c14e84d309ee00043738851064a156c000848b09461d344bb878f021208bc06c814113260e24282817c853b13dc000829d0f0e214425d86e70f4e0eec24d429d89ee000424588310dce152442886170c6a1cc43a686c30e4a0ba42bd41d590de13941b9829903aa25b2137c73b065a1c5a133c00b0c4a1b9c329848b0a9614b4000826912d61d0c3a6822f117109561a6873a849f0ebc473424d84d60fa2125c79706b2179211ec4990cc9079e2db83530d4106ce0d4808304aa241200ac2bf1189002e4c18015040e194c00084a312de022433286090dba042424281ab02f60e4c19281b30696024c13183df08a2114c0058964836721444f2854682f718242428487067209a44ed8897121e249c22982ac82db0d544c3416b89ca00b20b1c69113ea16da00ac0bb002903fe38589f50b8502ee0d381c9001e0ebc13181ff034e20a441784a307be02ec229869a807b2144238849702d5005600a803d06960366272853f114e04c40bd89d280cb213c385403d802a036432980010916139429f83410dba142429e8065057e264c13c803d04c620ac1b18867049603e414f84cf01bb24141c3406589ca128c22d8457031610ec09f816d111500f600284a3007a007408d801f028204f4059806301ba05f201ec2bf04de116c22b83b1031610ec0a08a2511b5005606c85d701b2194c000848b0dba142429e803d00ca07941178015064a25844284015851e000413d82bf05a2116c0c58141023603fc01b82d70fe61fd43fe816300290196251833913b60afc22d8457031610ec09f88cb02620df4161403d8dba03643298001007a0c9419c8851092a125c34b868b0d02127c34c403d81b2194c000848b007a0024284853d03660794117827b04ee099c170804500ca168a0f2c48b0a921494284855105ae12d42378471092a0f0447c87828367276c48082bf08b6115c0c5843b028213d408d825a82db291c26c416b837a06fc084807b13ca297c34840d99142134c039c091067e02bc05980d90c2a018c0328a23027e0e3414e89db139601cc10d81e680ff0cec166892880ef093c11e80831002271a004c4bf0976172c3f885bd00621b32000c009000207dc08e816d037900260b580770002002450f807e80ef0004004807682d70fc4000816b143e01f20b5c3f1000200bc4e286a6819f033c2dd81fd0c31033e0fc81fb0b4d00be01786bc80ff25bc37a407d92de160203bc53b138a2012017c1fb0b9100960d9824c800300041f881cf0f8e073c0128077005e00041f88009091602444e4859300fa1cd4380871f0e560dc40ef407d804a02444e481cf00ee0cfc017800107e2039c24580af0166228414b80d9038e206c07d880303ca01941d585770faa1ebc3b487c110620ba44aa80b90dc501de177839713c60244457823d09a201da017c4d3004b073c00083f10f8e01f418681cf00020fc403f83910002073c012808907e2039c245854b019e1824332849b0212287c04986290ed6098c0b58a25005e114c228800b0eb101f6186834100fa03d4528430d8002073c11fc3ef07e21cfa0d9c33f012213344594001801200040e781b3143e194a0d9c1cf000208fc00480890c12287c450809309361b9c04c8263144a10ec39d87430e2e1b0c317874d06aa06ca000c23f01ce073c1d08001067e024430a80af01660c34022806300ca01cc052813f04f206ac0f343a1839e002404c43879222003426a436786ca274211fc23f065e0d9c07a8897047d0d9e004807d039e0262189c27b11f6096a11fc0e7047e0a4e1a0808906ca094607a820701a2235c057423f839e0024269807d0131073e08e816d038206f4040836682db12140d481ab10e60f32061c16d11a502663a4874280fb030403f81cf01860fc403e84450e2101f61a083f10f8e00240e7807d0916152428885170e220fc425980990e3d073e0ea89da8187002403f83410fa201f4061871706ba173a0e4c1ff0ad2126a061c48b0a92144428b80c2823f168c07280b0818712cc00487250e2e0266514829300f608bc0578277013226da03ec593059a01f203fc07f01830e9408f83cd13ce08fc482407f80020fc42e48001004a0fc42f3807f04d2276c2fe862512d60afc374822f0966122c2a485110e221cd4380875d01860e1a03fc001004a002427483f10bce1d0438883f101ce122c25d85490a22145c03f82bf0cea1c7c39a82930be608bc03d8275052e126c12e84f3039e0c4a03fc48b0a92144426285070cea1c7c39a85f3070e01ec060829709361dac27986bd039207aa012c00904a201f2000c0090b9e179c004802513b61e1c38b800900fa276c00487d100121d34073800909ee0f4c245807f0e861c9400083b90bf1) (ReplayFast.packedGroup 6 0x1f20f2c48b0a1204b41ad86fe80fb12ec24b800103ca1e4c11e87350e020d5c428807d0d4d08f624b8001047a250414d82950b4a0bbc406834702120a740488844847b125c11e41e5892e000450f89410536287c021800103ca00be4e2802e83cb125c25a8551101a042412b882903c9095e1998256847b000425a85510a5208f214dc4bb091612d4428855105e2176212ec0f50fed095e102848b01220dd414d42518486095c00941ed890221640f684d884930d8419e809104a1072e1a0880f04921e2c16682b0822724642324043839e010a045c34f0b89010e04584bb092e000419f81130e3e172438882e5065200541ae873f074a1d0c208804310a206744ea86a6831708142188297138a045c0ca89d5101202340ba8197007104a6287848b05ca28a4015807b077d044e19f81130116125c000848b074a04a40e5818b0aa212d419485c30c461c9400a835d02c21c820c5c39d082612ec0c580ff05ca07dc0ff8a4d13ea16e20e5c39d0826125c000848b0e161c5c31080150e26058421e858f06820b3416185310aa20f541eb84b504ba0c440e58273045e0c12161c5290a6e0fd4405839082530e7420984bb0002122c102812901fe154425a83290b8627144ea835d0586067452788a281ff104c25d852902d20fd4172810901fe20a41614129840a0e74209800109161c5c00a81170e2610f41d785310a7a0f5c0948458875f01940b443a5822600541184169873a12ec294802b07ea06740b442b1856209ca032c97500c90cfe2698112861b0cf429180b3015e0bcc07880a4860b12ec1ce8526824b143c1028123040220a40de81c5045e06ac0d4807b011a004c18282430b82166c2bf86fa8227022c24b81cf09760004245807105ae175c25a85510a9e0cfc0928793061a044a092c00105ae12d42a885d7024a1c7c39285c3138a268c35b4125800212d42a8850f0bae12ec24581250822142414b89c500f628a42cd433f800201c416b84b50aa2175c25d848b067e2764089433f800212d42a785510976122c4ec8793061b14240fb830d0d4d01c6048833f0c2a02bc0228a5d014a134403842f1897614242bf891c85370e7425d8529005622e4171890881170a4c045411585360454178408b892e022c1d284bb0002122c387871d05ca022410381bf038a005414b877d033a042439b87930e6a0e7c47f43a581160b5c24b8001096a154429483a50112073c25d8497075204b414b893287531c44103849903890e963be849701160b5c00084b50aa214a4044823d07490a8e46a86268117022c1d4832505450d163678951045e14a428d88b906890ea60458497000212d42a8851b067e29bc117894b068b25f44a987010e6a1c7c1a2872a874b0a5c03e40878246021a1d1c10902460fd433a43a1920a06f20cbc431008e065c429816e872f1834339866d0cee19d41aa8a64872700543fc43918c421c5c389894d0d690e3609686fe8713187c0fc86b2870f0a4438b4385894a069c28084b686eb06740de42ad882e10543074259823a27f2122c1790269062e17480fe8253062c09441258976000424587170e76238c09281f7025904962a7855109761c5c39d8355055a1d0a042c0850249013634185af009a16ca089c6230b861c7420b8a16810f10d4122811307a2096404341b3890e06ca0e4c1a703910d662728934869b12944c74347865a127a178c29b11490aae1ba896c8207129408140d589ca035214dc3a90b0909a6245892083db07b4538422d85e20aaa0c9c4bf068d05ce196864c818b12fc0624131883e230a096c355139d02ee246847a811f023c0fe81f90b79023e30d81fb0b51005600a808f064a04b405d85a51076182404481ab02f60e4a05dc015011e02ec096c32503ee045c50f89c513aa27b42cd848706520504161826913b621741ec8a24811f0054000808f025a169414f877d107619942c0888f0212125c406412d811e005426181f70002069c31288311052126c30489e7021201ec12686a707ea20342978471092a125c28a83010fd61a2a047c01503ee27a408b8a1f138a04b414b89d513da166c0178805011a121c2428427032610dc06e81310476098c0478275045a0a6c0b94167901a14bc2388166867718840fc86b4861b0ab414e43078b5a07f430642ef9492171a174c62303fa170a156c39d05590b8633181fb0b590b462e381fb0d750b0e2cc86b6855b0b942768538853f18b40fc86c0853b18840fe85c0852b16fc0fe861e849b18b40fe85cc83cb064c2f5859a83271acc0fd85be81831b040fd85cc80332754243889d060d00560608205052e023400c80dd002a09ac11d896a802b030409689e90d5e00040608a1f13f2081408b89ed003204b421b82eb138a175c14b808d01ba27a4245829d0282098c11d86dd0316005413a41318682098c11d8276803303044f489d5090e0a5c0468205022e27b400c814104d20ce442e801d0262219444240d9866e13944378373053203944ee4019818204b44f4859313aa120414b89c5040a045c4f68a1f13f20004245858f01b20a740a081930dba04c4047813d031600640f288c502e608bc15f84c704ea261414a40d9818227e450f8205022e275414b89c509ca14fc1a081930262023c00c8173099a0362096c2050c55041e0968106831b12a4242824d1209)))) (q (q (q (ReplayFast.packedGroup 6 0x42446b8a6b1019021612e80ee80eb19ac508866c806b0094048832f061900960058025006a01d412986590c1206ac08a4075804a002c03a8043031501d601a800b010a05b403a4085806a009400580010ac202440b4822d12fa1a7440681b3045100d6012800b006a094c0c5808481a7047446088b6810b009401a81190016021425d80010c1a105c4288493024500d625d8173006a002c088818b002a0e5a03ac00b0cd900d60058673001600940b98001006a19b4102832d0cea12ec209897710a2042423881c500f6297a01ac66d0ce60cb433a803505c220a424d8109074601ec0b34035840a00d4044836b04121824069849b01da01d20b9c0430049044607783068063105c30640258016044400580250316000400581c3097600c415688510926002c091c0150ced00c60058031004a070c25d8205024608040e2822f00f605cc3478a610d0905ce100822f0016000425d866b0cda10540b941c38062002c042c085060e22a41704085810a03ba0c5c673065a19b20b4c01504d900960128031801600c4088c95d0fc900c6005800100620442043c68910a100c60058001006205a441880870976122c060854b0a6a19ac33a860d0cc60fec3384169822220c417041118ce619ac33a83470cd900c60058001006103be4b7888e806319ac01886748183104c20a8686806319cc1a3866d106a19bc4b0832b0689002e0e7800a805f092c1aa835d0bf5002e0058741005e1e4c0188497000203041b180430e2a03bc12685cd06ba044436e8851064a0ca41a687228223125c021871506ba0d8c0008111016a1c8a088c2e5065213c42b588f681df002c01880430e2a25bc04482071332002c36e802f053e125c0008851065206fc06c87228183002c3a0802f0f2618b424b80010e7203bc38a8355065a12d42a8827f0d8225bc12680c081df002c3a0802f0f2600c4021c091139100c60058705005e125c000848b0062134c38a835b046617ac1948723132a093400a8747008626a416a4043905204244af8826806318b424b800109161ce41ab80270e2a0244418829f0dba1b04262854b10a213ec296832b04ce1c8c2e68a130e5e00c405c8898805f00bc1028169005e10dc10282eb001600bc50f84970002122c3a087390086271436e86c101de1c54196812d096a1544397850f050503be048811081830cb4096856d11e9010e4e280c0805f082c50f800b0b9a1c141af8741005e010c1978715046600544e2818b0e8e1b7406089f30e99010e017800b0e0a1d0420f8a1f0b9a0d7c39180190e2a08cc52d80150e8d00be00587050e82125c0008739004e021c38a400b80160964005802f06c602d4021402f838600bc3c980430016158425d8497000212bc2eb80ef0b4a090c0f28851146609bc0b080150e6e0cb438941e5892e12ec2d282430bae0792121c711025a1cd20f2c4bb10a2228c192822f059e09ea077c1c30086002c01781ff034e07940de849b094a02340d381ff105e00540e480ef103a2184403884b125507960e1802f008607fc0e4849b05ea0e120e1c20700160224021896f0c1212140d5809306d60ce411d826104e626f414588b0805f002c102802f02d3048c0b4808d01020f3c12183a082d3048c21b81c302d2121441041698246070c47284850de100be0058437040a0bac017408b86ba022a017c0010086002c50f85610976125c2eb839302d21d0c51a802f082221420b4c0010086002c1c98561086e287c2eb81e50976104c1ce816909160cb439d8015138a1cdc16886bb13e6152417d856282d3104c1028497091612d44068551021205a42a882e71052095a0f2c2050976000424587110e2e1ac40f2854b002a23341fc42578b8a231c35c4127866e01f61b1834c8017010c03e829b132a0cdc252837309ca0abc268800b0143049c252831d01421f342a681a71049002e021807d05360ae44ca82c304ca08e421d84e506e6129431c832f066e12ec000848b0a9614b4277825708ae002c15f831b0556040c2a68815034e239c0e44265894a0cdc1b982af09a208e44378189065e00042d2829d052a0adc10882e705221a9c1c0805704ca049c3bd42b980fa0ae402142c3865e163a15cc4e705b20aac2528373103e153214dc07d0086271406c89d48523126c03d813084af1c5c3a18a110e0d08f61af83510b8901f6000807d047a095c14d8941126e0ae414886ff0e1e12ec24585490a4a28440e78a34852301f415c823d126e095c4a0800100860a6c19284bb09160cb4284854b0df6073c29e8535146a00541ce88a312ee1c4c117810905221c5c271814904f6242c09e885f02810ae6021807d064a0244158c8af116a134444f429b8b4a0bbc19688310539095e03e823d12de010c41a82570572000414d870f0dfe0d6c12b84bb0916152429286651422047451a429b8976122c19686fb01120d5c2a48525039e0ea212bc33b065a0a8a11ec23d143e081403e84bb092e00042458941010e1b2c1058a3505e2104c1ce88a312ee14f42a58549021214d40de819d0a560bec37d801513b20e1c389423d943e01f404381e5065a271416841e5938a166a043c091052d01f625d8497000201f4043893703ca250442889710b4907963be807c824b21440f28752810f01f4043823d1282125c000848b096a04942a8423d810a) (ReplayFast.packedGroup 6 0x12c4257848b0bae16942a48525051e037c51980f3033e005c096873b0e6e1ca41738a68802f1c342ba85790e260b544678907002e00ca079c6b5025a1aea06fc001094a0a3c2d2848b0d260b54467810901be132c485854d06de03cc085812d05f61a7c0eb85b48217005c34685b10c2215c42b781930067042c01940f381e6199a0c3c1f30b4a02542eb827e82cf059c20c84210c39059e30c841d0dd5057e00084af0386169400f81230ba6009c0c384b309621b2c51a8a3302ce08fc005832d02be067c336400b8e761cdc00589f282bf122c26285070a921494196870d0e261c5c05c88cf058207ac0af88c4847f0e3437d416789161ae436386bf0d86059c35a41878ba602540434027897a12fc23681730da2165c36480270db1026625f846d0b2e1ad435985eb0d79025611f8098803f00040e18283040e0da404a889112a206fc00f8186850700040e1807101a3024419988af09a2071408680d084ff214424984970ced09be25e84bf0d71099e21284e3087e117422f89b30022205a132c00103fe07940e1424b8946112c125425d897a11dc18086d082b3138c21f815909ad07e60fc82a30b020cec1a3838883cb10a417541c383fe07940e1420f83fe079615a8211041e10fc21284e303c9070e0d3860904b9025e1d984a30896089c1ef408383fe025c04184290385097612e8307093601ec24b86a70a760fc426181a705de072441887fb053a0f7449682e884bb126c03d88290212069c0f98947039220c43fd896105ae09944f288f704ba0262132c9610e861c7c38882e509e20fbc39f825d84c6270a0f9c1f3083a10843a141f38c5e106431441e983d218c2082c1ef020a055e4168157148907be0f981ef1489055e028815703dd095e3a781610c6108ce11988830e59094e13088ba849b1d2c38482330ef1092e1d688dd02fe0f820f7c1ef01c207ca0fcc6f507e21602088c1110cc2106432b408b83f218c200ec01d0115092619c8a13146203ea122c11d136a12140e0424384120702120c34109a2132c5044077812e01da0bbc1770335051637681450cad086e20c84210b5502ae05280aa8187089c0278978817f02fc4584047910e00ee06180470075061e0dc811700bb06ac4588187017e01720fcc1f90d8902fe01d8045017d011e02383aa83cf079c10d87e8847b152c45f88f90a5a0bf20b1c0930766056e0ad816283670ecc0d9422981f202c20aec0cb01b6047a010c201022e046421a816f13aa06a4240848702ba008210ec72106521c4a10dc419083e1e020b7ca1b02dd022e1a082d9062608c200ec34105b2007203ec07d0f220d4c2f4402b811600aa105c7a30f5508260d481fc82f305040bc813c8403046c47841fd8282091409e41f788fa06ca06fc1c5037a02342438481090a0304214818281a306fc2428481090e0c2406884cd01be060a0f8c53b0d4e0a54213829c83d307f42e841e7883610643bb419780a201140cb4077900201da0f2c2c908bd05e60bc819a830f069c482815b030d072e24688e88387090446c856483671094220840483430144022819a832f066c506418f927a297a0b2c4a5089a05920c5c4bd097e1b8201ec03d13ca12f4140878c830f12140b1890482e712f425f86da82db19a442d822f08cd023e2e983270f561fa43c081a10cc207f4305402f805e023a0b4c2631449059e11983f68197069c0f781f102a2235c06580b081d317a43c886d50ebe294c3c440cd8902121c07480cc82c70a1442441318766103208ac781022a1fa4094c2330f5500be2f0880d005d048e091841d0836106431b41238246195421187748247107c210863a822b182c3d586330fa5044620e84210fd103fe113831e811f023c42840ef864602a418c40ed803e086a067c765121a004a047c08f101a033a06fc01f043a241423f40d193620c2a060c28501b902b627e8406814309b44284021886a0082042c9cd015d00e605481dc804307140468829023207a40b78039008e28fa00fc01f0042071203ec35d069e17d201ac0350e21012e38d83290e1900d6194871e806308f437e83530b7d00ae3df85c0804b180405c87c880171bfc119870e8003002c33c8031000200ac012820b066e13941a6837309a20282018c02501ea0d9c000c0350056009400580010096072c2fb4001806a12ec0058001009605a403e8307006203ba03ec20b005501360cb8039031d012e149802480570094015804b001601344ca88408097002c012802b009a21040058025005601340258207004a00040b480ec809b0d2c26084c30002122c19e8091061e08bc03e81e7117214944e4804c80fb0cbc1244075830e1362015c00b0cea0094015833700fa0004042848b082612ec2a5852d006a002c03a4085804a00ac19b803500fa0094005800103ee19b4335808505c20a441738670810b0cdc07a8365011202b4068849b01bd00ae01a84bb001600042458169010a1a6434882db05ca005425a86ab0aa20e7c0158129033a045c3048613060e058a042c0c102d200d425d800b0002104c04280ef90a219b4194866e810b05a4012800b0002122c0fb80850cda19bc07f83290d9d03060058675001603040b48035004a12ec000848b01de152c296807481df07dc07682e10cda126c337866b00f60b9409840ed81ea0d94044866501a2)) (q (ReplayFast.packedGroup 6 0x12e402f4075826a295403a40a186420564133809b88fa2632018c1e90c62174433e87090e4e1b14018873302021d3a04cc379042d021e25f84bb0ded01a63a8874504ae1d2a030c8111086136202fc54d01b6136a029c31b10de0dcc029855280ab1ccc38c83830e79014621f84e308ca0184202404f89c62322020c4bd08ea11dc3b387cb04661e42017c745049a1c62013c15509c2100402880550bba137a00ec9f108061362003c0bd01c2038c26d4001800e27e408b82050002007422581bd052e009c275808d1209009e00389f9000200742a282b2803b001c4fc8205022e08240de4015850e1134202400b89ca21bc19a816503c500262b384d6800f073c0058007107e0052003c007001623cc004401b885e0b3c02f4009800e002400d88ab001605242718a370d2a150200dc00b0012068c0058009000e006c1188325107615f4167827b128a298c11d81c700d2013a00dc00b0462001c073800b128a0024167883b0b4a10bc04381a5094e1db44bc8275045e08ec1db848905c6175c00d864105fe14542aa84b5122612542c387b48037039c0138551096a244c23684950a25002600384a70012021c0d2857d012220e445684d1021a000a004c007013200240058a2d025e046c19c82c906250026003883b010e001c0738099003600242538109034a002c00e802f064a255c020401d82360072017c5a50ee6174c017846f092a124c0e587b48133001c005812f0132052451683e4813304f4003800b02560694456808110fa129c2be80c304aa133c0a0876d04ee22b425381a50152076c10a8918812b13f40ad8012810f002c21284ff000d00f6212846111d5001e003800b000210fc27182370292246422e4007800e002c000842509c610fc08d845f002e07fc24d81c301020e2c16582df015a13741088894802f10fc21284e308be04340128159002e11f40d9826713190096271843f05a60b14012898d08fa246c50184d6804b23ac270805106fe21da00bc159102e07da003c00b0002109421f8829002e001c0068011076a02b4202814f1246138c4ef828909f2137200bc829084a10fc00b81c1011a020405689b308b9005e24084850b05002e0058025002e0c940b840258016009401e407783fe01be414849b021a055a020c10d0afa037400981bb145d00f6005857d034a011c253803d002e0c940208011021a04ac06e88ad107a07740ec84cb09a204e405380e50336019c024839906fe0742020c00b002e0c94253804b0afa0694009821f008101ae3d98270809702045174047894e084c426403d8016069400b803d03fe20a424d810d0236129c10684a10baa076c03580fd00de01061138046807b005c00581a50afa00f408680410376020402587fb09a9012e00580170afa00f408680410102069425380c311b6011e19282768083129c19281a51072133c517802a807b15f425381a5115a21f404084cf007a0aa4095802a807b129c01ac4fd005612240088822805713f400980c7080a102c2278154802f005c418802a8007075400184890a161472015c02b02360434005801713c20694048883909a200b625388010006236c04d886d03b6085405e402b8016249400bc00b1076002c00b81ff0fd5005e0058017004b04cc18b8014802f002c2be80e7007a00ac091816706c6005c2a88046802f048c207850f0a36005c01a841d0f3e1f24012802c806b18fc32385a708e602e4117888d04fa035a00bc51b0a1e103c20c8421002e190c324802d911a11cc13e822f01ad00ae015803d0b4a002c073848b122612d4237846d08e21254020802d06a60d3c2f1402d8a921494288802d115a21f403d84d1060202d43c2402b8b4a002c073848b0aa200ac01a403d8b4a002c0f9803c808f244c02387e1083a1942023c4190842196a01ec5d701ce069424580350aa2244c25a846f08da11c424a85490a4a144401e807b038204241e189af0f6900f62eb83010e2500d6294850f0a1211d425f81730786164412e402d82120f0c39f402781ce122c294850908ea12fc25d86e907861b4c084858d0501005e10d8419084202e4324400b802e069c30480171052043424d800b00ee009c00b81a71052000424d807b02120994091848b03921fec04b80950b1e087402584bd005a152c14a86a7053a0e6c4ba8232805b14b44678034804f005c414810d0016126c03b801704ca07c44148001093601ec0848123034e07fc0e487fb012e09b404a858f007a253c39840178016000406f8017040e079400fc2070112199407a8201008d005e00584d3003e0c940058001002e009c01a401789ca005a013c5a5003e07cc245800b0002037c137802b0a9214942588095043a0e6c467810909161524192804b00ca204c0ce81c1037a01ec26883590b4603ac0138563018a16b2013c6b506521ada00fc00b09a6002c00080df04de07cc04a85a50056021c09380a0802f036401687fb09a2080406e400b8002070c00f801702c6048c0fc80f3012a02640138a350eaa122c2a48525001619941968109119e1c4a04cc0950132021c33f8219092e244c092855081e7128c22583ad0066024c1f48011044604c42708572802f00040e1801701bf128c22583ad07c200ce1d6844b094605fc1d38407148e256200bc0010386007c0af826f012a07cc0c382d7146a) (ReplayFast.packedGroup 6 0x8403580410046011630387bd0f9e215c3ed40418c061f2c3dd88570fb100fe4e48002804f152c2968026804718143a840218de61bb430286f8801300040e78021001201ec3a8807d04d2062c2d286310ba21d1433e874b0e4e1b1438c89750e66067c05d80b9077a13ec2838023019100f62f485ef0be617fa01dc7ad0be61f12017c7890f22215c3cd402d8daa1b5c2f986e480130004010807d039e09a40c581110b4a152c29680090212009e3a8898b0e89002600481c50382132c24081a90356017c0cb80aa8013000c1b184e5059a0d04004838e8043010c001401f831615242888719127a0c0a00ec003086622dc06981a90356094200ac1610fb9003e12c8002801b08e443783730892085c06d8394800b0d8c0b54003800625bc002400b84d2063c2a587a50f42256c3d54009934a298a002c003143e08d4001883b001600040458009001a0424086811d001e129400a876f000a138c0a480751216246409f4015801e20d4001400f801a046c08e810d0212002c00080090116000c3048089090e1204481876f000a138c03a803b027e06d447082a4801b1994001400b800620ec00640098006287c00180890006081c00481bf0356071408d800b099a12942648487090a060c00e80ad089e024c00a88928013000c004800f0b1200f4440400f817a2752004c1cd001e00240008235005d003e0018365040e289c21580890015003600f80028017081c0df81c502360172004c8a10007000c414810d0936046c00481a713aa07fc0ab87fb01b9002611a800900160db42668003105204340d389d5093607fc0ab81ef0fd607241a0815d0766032c2ae85a3002a08a445e40098016000c0d389d5000207a40ff849b03de050c414810d02ae01ec08e8109009e003400484bd00821f4a004c269057618f4004854b0abe023c02d852d0a2a1814015400d800620a408681a713aa126c0ff815703de054443c83ff07fa0724453825f058e0ddc15e400b9062000a004c2690c7a009c3bb86030bbe195a001c009000627e44ea81a9090e0a5c1028117094a023406e826101de0dec1be812102721ffc03a84c702dd0026007800d00060024005814909c60ce4046890b0626246416e82c9027e061407b400f800600240a4800f034a011c516883912320b24525400f801e000c0048a130492206c1f6400f80120644001400d81220034001400b829204742168a3908c2043c07b8057042a07f2004c235001600240008943039e01a2006c3310561002e00485a50002002c2e981cd046a003a005c0d10005002600184e506e60024029831b02060f2a004c00310de08e40c4837309ca059400480d50702015a004c00310de08e40c4837309ca0a6402280e5016a0cd4129800b09a2277417b84d4800708d4004800301220234000800d13f2045c10289d5004206a4026802f090213940f6807502de133412d806a801b000c0488081011a00b400681a5094e2514061881904aa09dc13a80a91376076a016c0010006024401f80030122023400681a5094e011c06a81cf068201ac3d9825504e6134411380dc801b026c004c003011a00344fc8117040a2754215848102de052c004823500590026271843f0012246a016c00301220004016803f839e00ba016c00d0856275424281a9000602040468013002a27e408b820502de1ffc2408341027204840788379023e1682006c235001900ae3dd87a10be61f62006c00301220004040808d039a00340d284a7008e056401a84cd00d600ba006c0a1001a000c04881cd005500360018091039a09a4000863d03160aec2d2807b04621d140068109005a016c1cd81cb00b61dc41f58128805b062c15d85a5004f157c2a585150a5a0f1423c839b06061e92006c23109ca0204046800d037a12040d480750279003626784d104820034056844f089a229a006c7ff09fa009a002c269010e1dcc2ac854b0a6614b400280a700b618143f787810b2a1eaa002c7e70fd21f8c0258962800700b441c84d1099e22b408681a5116e15f402384a7000a000c006876d12f2021401f8274810b129c4dd809f0591003601684a7034a011c41c84d10002001414b823500d615f4456810d0006132c08488b70b4a003419280b3038e12e40e8406b8682120a001c8b70005012e0a287e6805b001406c402b800200ba002c005052e00b441c84cf115a0434084804b046a129c0ac857d039a06942d28001001a0c94015400d831609a42e98123001a01ac3ec87cb06e21eea025c297000a129c41c84cf115a04342be81a5068200ae025802a805b20e426888ad021a15f40d2802c800b08d4002405f838e017a002c00101c607340028017005d01ae3bb86ed0fd21f6425f81de805f1d443a2874b0e121c9c39e887f0e31003e0c5802e801b18f4134854b0a5a003c006860500b5009e0bb8138801f18f4062400d84d2152c29683c7047a282c105400581c6073414b8341016602bc07c80f1010a029426784d1001a003c002897b00d611f401382af08120ddc22788a680d7176c202844f00d5005e14b8589002e0702071c4d300e1036611a8297013700040184049808a01241a4403d82b200f404d405389ca014a062c1150cc100be134802f0ea101064c884bd00821f3c1f587ca817b06542188a1908ba118442940a7878a19a41cd87ec80bf))) (q (q (ReplayFast.packedGroup 5 0x279c3b184cf045e03b40e2850300f610ec00f848f08d603a43d44003846a00140d389d5000600140ff8009028e069c03780050012000c539820e801300244b78004801300144e28009000a069c0ff81c9037e1fec08288e6801300144b78005034e2754004400b8d46104c36f4009801200140d38076801300140d38609000a27140018005034e07fc0de8109037e01ec0008009022207a40f2800d129209a439984bd0016157c2a583270a2a14b44c5802a801b000c00281ff034e091c007800d029a07ba007c845045a124417988de801b07fc0d3808302a607ba004c971000b001450f8001001a000c00281e10012003c38c8733069e01a2006c0050006287c0b14009800625f4002c003000a138c2178009022e08144ea8a19032a120424281a9030201440ba40098006001421784e300120694023800d145a052400a82a9002e04dc1018468802b10bc271843f0406044a006c00509c60024253800d000600540d28081011a005c08680c30a820b3c09b803904f1005e25381a509c621f42688016802b069402384a71236085400d400d801206940238003000a20e44568245021a046c0068a2d0036162c00a401b885e138c21f820308bd003600488ad021a20e42688005094e069400184e3001a005e491828d0035004e46880c7054d003621784e3087e0082004c003000a138c00484a5001a150449182cf0672242c0cc827911f603ec2a681f501610026009800100120014001801700f6096449182690e8a10fc32f801c802f00142718003002e150449182cf088e090c086811b108e0a8402c823b12210086012845e802708c40024009800a068c001400580060014102843705d6000c14b807b0002046402182690e8a007420c8750800b00242528005034a0aa42be80a3025626bc040806d00260ce407f401589a2133c0d78013012a08ac11080d6800b000400180090ac2001400a81cf022209a403d801d803a252402a85d0803b00043624015800600242b08001000a25242d2801d022209a400a81090316009a00ac4a5038207140d484cb00ea092450980630271001619b8004801300240d28047094e169400180010316008c03d809100fa073c08882690a96157c296851f002a0424010800b005a01040228605064d00b61b1806a802b00040c58023012200242538081039e09a42d2807d0222157c28f85490a2201ec2be81a5008e21f4267802d007e0104022803d005e00ec0c78383064e193c01a8014807f21f426881a5008e129c035402d89a201ec035802c804700040c58009034a011c25385a5107222b445b84d10212044401f826900fa152c2af852d0a3e) (ReplayFast.packedGroup 4 0x62c00c865d000a1d1413485490a960074292853500f600240098201038a0424482801f890a121c0b48263087605b43a740138012003400185570946132c0db804902f100260048001001e00340018557003219740028269003a01ec38c8745003621c4251818b037e070426784cb09a2042408d804900be00dc0598325047a08bc00940058006203c002401981be000a007c091052e003c103897d0c1225441b48201035602fc41b400f80e20036001800d0266069449784ab03b2134c0d8800f0a7e011c41d89e713f2000431885d10e8a1b14399874f00ca02e400c84630e1100661b188a6802b260417c400f875a112c0e98855044a0be2006c003001a203c007897d04d2000427281ad0496021c04580b702221d1433e87270d8a1ccc3a780650e32067c24e400f801a000c27281ad0002203c007807d04d2092c043808b016e044426285070c62174433e86c50e661ec43a7400f80fe00360068a1f09ca000c251800d13aa06a400a8181052e01ec10281170002003c100816f099a006400dc5d103f61b1200cc0b713d20aec0c581e70e3214fc0c7832506b2005e0908140802b13942258a0508aa00a40a58098801f0064006c003016e037c0048207144e1df421c40098002000c06f8030800b000415d877f0116000c251811d07ce)) (q (ReplayFast.packedGroup 3 0x40028a1310360004509800313b6001c243848510d224543ad40078006000425481bf049e070426580090236237c003809d00f1002600181c10eca237a002c2970002000c4cb823910de139414c80e50342038400281ab019a09ac1ed88df0275001600181c1021a046c03c80ce8003000c1a180030946000409981b1000a00542f84005800220ec006807300050006000818b001a000c2ab800f10e2001450f860901e61df4332808b0cba09a408485490a961d142928535003e024a002c00f001a000c2ab8001000a081414b89e9040201ec134801d081e079c00580c111110016000801b001a003c43880030aae) (q (ReplayFast.packedGroup 2 0xf8c00040058002000c0bd8003000212a4002808d000e045c10289d5090e037413580ef06f60df400b4007800600040be8005000e00240dc89db02f2019c0a040098006023404082ed000212a4127893f11be037408384cb00c1001e040808d0002000c1d6844b006621540c6887504d60c5425680dc800b) (ReplayFast.packedGroup 0 0x600040d381ff138a0724304849b0022025c0ab4001800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16532 : (runProg 6 (evenMask 217) (s16532,get4 s16532 0) p16532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h84 h90 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s16532 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u126 Z1535 126),Z2758,Z5044⟩,⟨(R u90 (R u76 Z469 76) 90),Z1877,(R u121 Z2957 121),Z5455⟩,⟨(R u65 Z849 65),Z2159,Z3589,(R (R Z5602 u32 32) u96 96)⟩,⟨(R u71 Z1169 71),Z2454,(R (R Z4445 u32 32) u96 96),Z5750⟩⟩,⟨⟨(R u65 Z71 65),(R u65 Z1695 65),(R u62 Z2790 62),(R (R Z5237 u32 32) u96 96)⟩,⟨(R u76 Z526 76),Z1972,(R u121 Z3046 121),(R Z5482 u109 109)⟩,⟨(R u90 Z907 90),Z2240,Z3756,(R (R Z5620 u32 32) u96 96)⟩,⟨(R u57 Z1253 57),(R u57 Z2524 57),Z4698,Z5777⟩⟩,⟨⟨(R u7 Z317 7),Z1743,Z2855,Z5273⟩,⟨Z653,Z2044,(R u62 Z3191 62),(R (R Z5517 u32 32) u96 96)⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R u100 (R u76 Z2286 76) 100),Z3830,(R (R Z5639 u32 32) u96 96)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z2581,(R (R Z4981 u32 32) u96 96),(R Z5817 u109 109)⟩⟩,⟨⟨(R u71 Z364 71),(R u100 Z1793 100),(R Z2926 u116 116),Z5310⟩,⟨(R u71 Z745 71),Z2080,(R u127 (R u126 Z3291 126) 127),(R Z5564 u109 109)⟩,⟨Z1078,(R u126 Z2386 126),Z3877,Z5719⟩,⟨Z1393,(R Z2661 u116 116),Z5015,Z5854⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u126 Z1546 126),(R Z2769 u125 125),Z5051⟩,⟨(R u90 (R u76 Z478 76) 90),(R (R Z1919 u69 69) u109 109),(R (R (R u121 Z2964 121) u122 122) u125 125),Z5459⟩,⟨Z864,(R Z2185 u122 122),Z3620,(R (R Z5606 u32 32) u96 96)⟩,⟨(R u71 Z1175 71),Z2482,(R (R Z4450 u32 32) u96 96),Z5759⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u65 Z1703 65),(R u126 Z2806 126),(R (R Z5241 u32 32) u96 96)⟩,⟨(R u76 Z576 76),Z1976,(R u121 Z3058 121),Z5491⟩,⟨Z917,Z2245,Z3776,(R (R (R Z5625 u32 32) u96 96) u109 109)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u121 Z2541 121),Z4933,Z5784⟩⟩,⟨⟨(R u71 Z322 71),(R u100 Z1750 100),(R u127 Z2860 127),(R Z5289 u109 109)⟩,⟨Z677,(R u100 Z2062 100),(R u126 Z3202 126),(R Z5534 u109 109)⟩,⟨Z1041,Z2320,Z3840,(R (R Z5644 u32 32) u96 96)⟩,⟨(R u28 Z1342 28),(R (R Z2607 u116 116) u122 122),(R (R Z4985 u32 32) u96 96),(R Z5825 u109 109)⟩⟩,⟨⟨(R u65 Z415 65),(R u100 Z1799 100),(R Z2930 u116 116),Z5428⟩,⟨(R u71 Z751 71),(R u57 Z2095 57),Z3317,Z5573⟩,⟨Z1087,(R u126 Z2393 126),(R (R Z4070 u32 32) u96 96),Z5732⟩,⟨Z1470,Z2665,Z5019,Z5860⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u127 Z1595 127),(R u62 Z2774 62),Z5212⟩,⟨(R u90 (R u76 Z482 76) 90),Z1925,Z3018,Z5467⟩,⟨(R u90 Z895 90),Z2191,Z3710,(R (R Z5611 u32 32) u96 96)⟩,⟨(R u84 Z1215 84),Z2502,(R (R Z4462 u32 32) u96 96),(R Z5766 u109 109)⟩⟩,⟨⟨Z267,Z1720,(R u126 Z2813 126),(R (R Z5245 u32 32) u96 96)⟩,⟨(R (R u76 (R Z597 u68 68) 76) u92 92),(R u71 Z2016 71),(R u28 Z3081 28),Z5503⟩,⟨(R u84 Z950 84),(R u100 Z2270 100),Z3786,(R (R (R Z5629 u32 32) u96 96) u109 109)⟩,⟨(R u121 Z1277 121),(R u121 Z2548 121),Z4956,Z5797⟩⟩,⟨⟨(R u71 Z330 71),(R u100 Z1754 100),(R u127 Z2868 127),Z5298⟩,⟨Z701,(R u100 Z2069 100),(R u126 Z3209 126),(R Z5543 u109 109)⟩,⟨Z1064,(R u62 Z2356 62),Z3859,(R (R Z5650 u32 32) u96 96)⟩,⟨(R u28 Z1349 28),(R (R Z2612 u116 116) u122 122),(R (R Z4989 u32 32) u96 96),(R Z5832 u109 109)⟩⟩,⟨⟨(R u65 Z427 65),(R (R u100 Z1865 100) u116 116),(R u57 Z2940 57),(R (R (R Z5435 u32 32) u96 96) u109 109)⟩,⟨(R u76 Z791 76),(R u121 Z2117 121),Z3337,Z5578⟩,⟨Z1126,Z2402,Z4331,Z5738⟩,⟨(R Z1496 u125 125),Z2677,(R Z5030 u109 109),(R Z6095 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u1 Z1666 1),(R u62 Z2783 62),Z5229⟩,⟨Z493,Z1950,(R u57 Z3032 57),Z5475⟩,⟨(R u84 Z903 84),Z2236,Z3733,(R (R Z5615 u32 32) u96 96)⟩,⟨(R u84 Z1227 84),Z2506,(R Z4638 u109 109),Z5771⟩⟩,⟨⟨(R Z295 u69 69),(R Z1734 u36 36),Z2821,Z5264⟩,⟨Z609,(R u71 Z2022 71),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z5513 u32 32) u96 96) u109 109)⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),(R u100 (R u76 Z2277 76) 100),Z3805,(R (R Z5634 u32 32) u96 96)⟩,⟨(R u90 Z1322 90),Z2561,(R (R Z4966 u32 32) u96 96),Z5804⟩⟩,⟨⟨Z334,Z1758,(R Z2900 u64 64),Z5303⟩,⟨(R u71 Z736 71),(R u100 Z2073 100),(R u127 (R Z3259 u125 125) 127),(R Z5559 u109 109)⟩,⟨(R Z1073 u69 69),(R u62 Z2364 62),Z3873,Z5712⟩,⟨(R Z1389 u92 92),Z2655,Z5006,Z5841⟩⟩,⟨⟨Z436,(R (R u100 (R Z1869 u68 68) 100) u116 116),(R u57 Z2945 57),(R (R Z5439 u32 32) u96 96)⟩,⟨(R u76 Z802 76),(R Z2131 u109 109),Z3456,Z5584⟩,⟨(R u71 Z1161 71),(R u127 Z2437 127),(R (R Z4431 u32 32) u96 96),Z5744⟩,⟨(R u62 Z1509 62),Z2741,Z5037,(R Z7263 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 Z1536 126),Z2761,Z5045⟩,⟨(R u76 Z470 76),Z1879,(R u121 Z2961 121),(R Z5456 u109 109)⟩,⟨(R u65 Z854 65),Z2161,Z3593,(R (R Z5603 u32 32) u96 96)⟩,⟨(R u71 Z1171 71),Z2461,(R (R Z4446 u32 32) u96 96),Z5755⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u65 Z1698 65),(R u62 Z2792 62),(R (R Z5238 u32 32) u96 96)⟩,⟨(R u76 Z529 76),Z1973,(R u127 (R u121 Z3055 121) 127),(R Z5485 u109 109)⟩,⟨(R u90 Z908 90),Z2241,Z3762,(R (R Z5621 u32 32) u96 96)⟩,⟨(R u57 Z1254 57),(R u57 Z2525 57),Z4710,Z5780⟩⟩,⟨⟨(R u71 Z319 71),Z1744,(R u127 Z2856 127),Z5274⟩,⟨Z663,(R u100 Z2057 100),(R u62 Z3193 62),(R (R Z5518 u32 32) u96 96)⟩,⟨Z1023,(R u100 (R u76 Z2288 76) 100),Z3833,(R (R Z5640 u32 32) u96 96)⟩,⟨(R (R u90 Z1339 90) u122 122),Z2582,(R (R Z4982 u32 32) u96 96),(R Z5820 u109 109)⟩⟩,⟨⟨(R u71 Z368 71),(R u100 Z1794 100),(R Z2927 u116 116),(R (R Z5418 u32 32) u96 96)⟩,⟨(R u71 Z746 71),Z2083,(R u127 (R u126 Z3292 126) 127),Z5566⟩,⟨Z1079,(R u126 Z2388 126),Z3878,(R Z5725 u109 109)⟩,⟨(R (R u28 (R (R (R Z1415 u12 12) u20 20) u26 26) 28) u32 32),(R Z2662 u116 116),Z5016,Z5855⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1553,(R Z2770 u125 125),Z5054⟩,⟨(R u76 Z479 76),(R (R Z1921 u69 69) u109 109),(R u62 (R u57 Z2966 57) 62),Z5464⟩,⟨Z871,(R Z2186 u122 122),Z3632,(R (R Z5608 u32 32) u96 96)⟩,⟨Z1182,Z2488,(R (R Z4451 u32 32) u96 96),(R Z5761 u109 109)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u65 Z1704 65),(R u126 Z2807 126),(R (R Z5242 u32 32) u96 96)⟩,⟨(R (R u76 (R Z593 u68 68) 76) u92 92),(R u71 Z2007 71),(R u121 Z3059 121),Z5494⟩,⟨(R u84 Z945 84),Z2248,Z3778,(R (R (R Z5626 u32 32) u96 96) u109 109)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u121 Z2542 121),Z4934,Z5786⟩⟩,⟨⟨(R u71 Z327 71),(R u100 Z1751 100),(R u127 Z2862 127),Z5292⟩,⟨Z679,Z2064,(R u126 Z3203 126),Z5535⟩,⟨Z1053,Z2348,Z3841,(R (R Z5645 u32 32) u96 96)⟩,⟨(R u28 Z1343 28),(R (R Z2608 u116 116) u122 122),(R (R Z4986 u32 32) u96 96),(R Z5826 u109 109)⟩⟩,⟨⟨(R u65 Z418 65),Z1805,(R u57 Z2935 57),(R (R Z5432 u32 32) u96 96)⟩,⟨Z758,(R u57 Z2100 57),Z3321,Z5574⟩,⟨Z1101,(R u126 Z2394 126),(R (R Z4202 u32 32) u96 96),Z5733⟩,⟨Z1472,Z2667,Z5023,Z5863⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u127 Z1597 127),(R u62 Z2777 62),Z5216⟩,⟨(R u90 Z483 90),Z1930,(R u57 Z3020 57),Z5468⟩,⟨Z897,Z2213,Z3712,(R (R Z5612 u32 32) u96 96)⟩,⟨(R u84 Z1220 84),Z2503,Z4542,Z5768⟩⟩,⟨⟨Z270,Z1729,(R u126 Z2815 126),Z5258⟩,⟨(R (R u76 (R Z598 u68 68) 76) u92 92),(R u71 Z2018 71),(R u28 Z3091 28),(R (R Z5510 u32 32) u96 96)⟩,⟨(R u84 Z952 84),(R u76 Z2272 76),Z3799,(R (R (R Z5630 u32 32) u96 96) u109 109)⟩,⟨(R u121 Z1279 121),(R u121 Z2550 121),(R Z4958 u109 109),Z5799⟩⟩,⟨⟨(R u71 Z331 71),Z1755,(R u127 Z2869 127),Z5299⟩,⟨Z703,Z2070,(R u126 (R (R Z3210 u122 122) u125 125) 126),Z5547⟩,⟨Z1067,(R u62 Z2358 62),Z3861,(R Z5709 u109 109)⟩,⟨Z1379,Z2613,Z5002,(R Z5835 u109 109)⟩⟩,⟨⟨(R u65 Z428 65),(R u100 (R Z1866 u68 68) 100),(R u57 Z2941 57),(R (R Z5436 u32 32) u96 96)⟩,⟨(R u76 Z795 76),(R u121 Z2119 121),Z3353,Z5579⟩,⟨Z1127,(R u127 Z2433 127),(R (R Z4426 u32 32) u96 96),Z5739⟩,⟨(R Z1498 u125 125),(R (R Z2689 u20 20) u36 36),(R Z5033 u109 109),(R (R Z6879 u68 68) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u65 Z1689 65),(R u62 Z2786 62),Z5231⟩,⟨(R u76 Z522 76),Z1954,(R u57 Z3033 57),Z5476⟩,⟨(R u90 (R u84 Z904 84) 90),Z2237,Z3735,(R (R (R Z5617 u32 32) u96 96) u109 109)⟩,⟨(R Z1232 u96 96),(R u57 Z2509 57),(R Z4639 u109 109),Z5772⟩⟩,⟨⟨(R Z296 u69 69),(R u100 Z1739 100),Z2825,Z5265⟩,⟨(R (R Z647 u69 69) u109 109),(R u71 Z2023 71),(R u62 (R u57 Z3129 57) 62),(R (R Z5514 u32 32) u96 96)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R u100 Z2279 100),Z3806,(R (R Z5635 u32 32) u96 96)⟩,⟨(R u90 Z1331 90),Z2563,Z4973,Z5805⟩⟩,⟨⟨(R u7 Z335 7),Z1763,(R Z2904 u64 64),Z5304⟩,⟨(R u71 Z739 71),(R u100 Z2074 100),(R u127 (R Z3260 u125 125) 127),(R Z5560 u109 109)⟩,⟨(R Z1074 u69 69),(R u62 Z2365 62),Z3874,Z5713⟩,⟨(R Z1390 u92 92),Z2658,Z5009,Z5845⟩⟩,⟨⟨Z440,(R (R u100 (R Z1870 u68 68) 100) u116 116),(R u57 Z2948 57),(R (R Z5440 u32 32) u96 96)⟩,⟨(R Z808 u96 96),Z2138,Z3458,(R (R Z5598 u32 32) u96 96)⟩,⟨(R u71 Z1163 71),(R u127 Z2444 127),(R (R Z4434 u32 32) u96 96),Z5745⟩,⟨(R u62 Z1510 62),Z2744,Z5038,(R Z7603 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 (R u90 Z1544 90) 126),(R Z2766 u125 125),Z5048⟩,⟨(R u90 Z472 90),Z1903,(R u121 Z2962 121),Z5457⟩,⟨(R u65 Z856 65),Z2162,Z3595,(R (R Z5604 u32 32) u96 96)⟩,⟨(R u71 Z1172 71),(R Z2475 u64 64),(R (R Z4447 u32 32) u96 96),Z5756⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u65 Z1700 65),(R u126 Z2800 126),(R (R (R Z5239 u32 32) u96 96) u109 109)⟩,⟨Z545,Z1974,(R u127 (R u121 Z3056 121) 127),Z5488⟩,⟨Z909,Z2242,Z3763,(R (R Z5622 u32 32) u96 96)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u121 Z2535 121),(R (R Z4924 u32 32) u96 96),Z5781⟩⟩,⟨⟨(R u71 Z320 71),Z1746,Z2858,Z5279⟩,⟨Z675,Z2059,(R (R u62 Z3194 62) u64 64),(R (R Z5519 u32 32) u96 96)⟩,⟨Z1032,Z2316,Z3835,(R (R Z5641 u32 32) u96 96)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),Z2585,(R (R (R Z4983 u32 32) u96 96) u109 109),(R Z5821 u109 109)⟩⟩,⟨⟨(R u71 Z369 71),(R u100 Z1796 100),Z2928,Z5421⟩,⟨(R u71 Z748 71),(R u57 Z2086 57),(R u127 (R u126 Z3293 126) 127),Z5570⟩,⟨Z1081,(R u126 Z2390 126),Z3879,(R Z5729 u109 109)⟩,⟨Z1447,(R Z2663 u116 116),Z5017,Z5857⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z1592 127),(R Z2771 u125 125),(R (R Z5209 u32 32) u96 96)⟩,⟨(R u90 (R u76 Z480 76) 90),(R (R Z1923 u69 69) u109 109),(R u62 (R u57 Z2970 57) 62),(R Z5465 u109 109)⟩,⟨(R u90 (R u84 Z892 84) 90),(R Z2187 u122 122),Z3675,(R (R (R Z5609 u32 32) u96 96) u109 109)⟩,⟨(R u84 Z1209 84),Z2489,(R (R Z4454 u32 32) u96 96),(R Z5762 u109 109)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1706,(R u126 Z2809 126),(R (R Z5243 u32 32) u96 96)⟩,⟨(R (R u76 Z595 76) u92 92),(R u71 Z2012 71),(R u121 Z3060 121),Z5495⟩,⟨(R u84 Z947 84),Z2254,Z3780,(R (R (R Z5627 u32 32) u96 96) u109 109)⟩,⟨(R u121 Z1274 121),(R u121 Z2544 121),(R (R Z4953 u32 32) u96 96),(R Z5794 u109 109)⟩⟩,⟨⟨(R u71 Z328 71),(R u100 Z1752 100),(R u127 Z2865 127),Z5294⟩,⟨Z699,(R u100 Z2067 100),(R u126 Z3207 126),Z5538⟩,⟨Z1058,(R u62 Z2351 62),Z3854,(R (R Z5647 u32 32) u96 96)⟩,⟨(R u28 Z1346 28),(R (R Z2610 u116 116) u122 122),(R (R Z4987 u32 32) u96 96),(R Z5829 u109 109)⟩⟩,⟨⟨(R u65 Z422 65),Z1817,(R u57 Z2938 57),(R (R Z5433 u32 32) u96 96)⟩,⟨(R u76 Z785 76),(R u57 Z2102 57),Z3325,Z5575⟩,⟨Z1114,(R Z2396 u109 109),(R (R Z4318 u32 32) u96 96),Z5734⟩,⟨Z1484,Z2668,Z5026,Z5864⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z1598 127),(R u62 Z2780 62),Z5218⟩,⟨(R u90 Z485 90),Z1934,(R u57 Z3021 57),Z5470⟩,⟨(R u90 Z899 90),Z2226,Z3713,(R (R Z5613 u32 32) u96 96)⟩,⟨(R u84 Z1221 84),Z2504,Z4578,Z5769⟩⟩,⟨⟨Z293,Z1730,(R u126 Z2816 126),Z5261⟩,⟨Z602,(R u71 Z2019 71),(R Z3092 u64 64),(R (R Z5511 u32 32) u96 96)⟩,⟨Z969,(R u100 Z2273 100),Z3801,(R (R Z5632 u32 32) u96 96)⟩,⟨(R u121 Z1280 121),(R u121 Z2551 121),Z4959,Z5802⟩⟩,⟨⟨(R u71 Z332 71),Z1756,Z2874,Z5300⟩,⟨Z704,Z2071,(R u127 Z3255 127),Z5549⟩,⟨(R Z1070 u69 69),(R u62 Z2360 62),Z3863,Z5710⟩,⟨Z1386,Z2634,(R Z5004 u109 109),Z5839⟩⟩,⟨⟨(R u65 Z430 65),(R (R u100 (R Z1867 u68 68) 100) u116 116),(R u57 Z2942 57),(R (R Z5437 u32 32) u96 96)⟩,⟨(R u76 Z797 76),(R u121 Z2123 121),Z3375,Z5581⟩,⟨Z1128,Z2434,(R (R Z4429 u32 32) u96 96),Z5740⟩,⟨(R Z1499 u125 125),Z2719,(R Z5034 u109 109),(R Z7032 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u65 Z1692 65),(R u62 Z2787 62),Z5232⟩,⟨(R u76 Z523 76),Z1963,(R u57 Z3034 57),Z5478⟩,⟨(R u90 (R u84 Z905 84) 90),Z2238,Z3738,(R (R Z5618 u32 32) u96 96)⟩,⟨Z1235,(R u57 Z2512 57),Z4681,Z5775⟩⟩,⟨⟨(R Z297 u69 69),(R u100 Z1740 100),Z2826,Z5266⟩,⟨(R (R Z649 u69 69) u109 109),Z2024,(R u62 (R u57 Z3130 57) 62),(R (R Z5515 u32 32) u96 96)⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R u76 Z2281 76),Z3827,(R (R Z5636 u32 32) u96 96)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),Z2566,Z4975,Z5809⟩⟩,⟨⟨(R u71 Z362 71),Z1765,Z2914,Z5307⟩,⟨(R u71 Z740 71),(R u100 Z2075 100),(R u127 (R Z3261 u125 125) 127),(R Z5562 u109 109)⟩,⟨(R Z1075 u69 69),(R u62 Z2367 62),Z3875,Z5714⟩,⟨(R Z1391 u92 92),Z2659,Z5010,Z5848⟩⟩,⟨⟨Z447,Z1871,(R u121 Z2955 121),(R (R Z5441 u32 32) u96 96)⟩,⟨(R u65 Z840 65),Z2145,Z3531,(R (R (R Z5600 u32 32) u96 96) u109 109)⟩,⟨(R u71 Z1165 71),(R u127 Z2446 127),(R (R (R Z4438 u32 32) u96 96) u109 109),Z5747⟩,⟨(R u62 Z1520 62),Z2749,Z5039,(R Z7683 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 (R u90 Z1545 90) 126),(R Z2767 u125 125),Z5049⟩,⟨(R u90 Z476 90),Z1909,(R u121 Z2963 121),Z5458⟩,⟨Z859,(R Z2183 u122 122),Z3596,(R (R Z5605 u32 32) u96 96)⟩,⟨(R u71 Z1174 71),(R Z2480 u64 64),(R (R Z4449 u32 32) u96 96),Z5758⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u65 Z1701 65),(R u126 Z2803 126),(R (R Z5240 u32 32) u96 96)⟩,⟨(R u76 Z573 76),Z1975,(R u127 (R u121 Z3057 121) 127),Z5489⟩,⟨(R u90 Z910 90),Z2243,Z3775,(R (R Z5623 u32 32) u96 96)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u121 Z2538 121),Z4931,Z5783⟩⟩,⟨⟨(R u71 Z321 71),(R u100 Z1749 100),(R u127 Z2859 127),(R Z5286 u109 109)⟩,⟨Z676,(R u100 Z2061 100),(R u126 Z3201 126),Z5532⟩,⟨Z1038,Z2318,Z3837,(R (R Z5643 u32 32) u96 96)⟩,⟨Z1341,Z2586,(R (R Z4984 u32 32) u96 96),(R Z5824 u109 109)⟩⟩,⟨⟨(R u71 Z370 71),(R u100 Z1797 100),(R Z2929 u116 116),Z5424⟩,⟨(R u71 Z749 71),(R u57 Z2089 57),(R u126 Z3304 126),Z5572⟩,⟨Z1082,(R u126 Z2391 126),Z3881,(R Z5730 u109 109)⟩,⟨Z1469,(R Z2664 u116 116),Z5018,Z5858⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z1594 127),Z2772,Z5211⟩,⟨(R u76 Z481 76),Z1924,(R u62 (R u57 Z2971 57) 62),Z5466⟩,⟨(R u84 Z894 84),(R Z2188 u122 122),Z3708,(R (R Z5610 u32 32) u96 96)⟩,⟨Z1212,Z2501,(R (R Z4458 u32 32) u96 96),(R Z5765 u109 109)⟩⟩,⟨⟨Z247,Z1712,(R u126 Z2812 126),(R (R Z5244 u32 32) u96 96)⟩,⟨(R (R u76 (R Z596 u68 68) 76) u92 92),(R u71 Z2013 71),Z3071,Z5500⟩,⟨(R u84 Z948 84),Z2269,Z3782,(R (R (R Z5628 u32 32) u96 96) u109 109)⟩,⟨(R u121 Z1276 121),(R u121 Z2547 121),Z4955,Z5796⟩⟩,⟨⟨(R u71 Z329 71),(R u100 Z1753 100),(R u127 Z2866 127),Z5296⟩,⟨Z700,(R u100 Z2068 100),(R u126 Z3208 126),Z5539⟩,⟨Z1062,(R u62 Z2354 62),Z3858,(R (R Z5648 u32 32) u96 96)⟩,⟨(R u28 Z1347 28),(R Z2611 u122 122),(R (R Z4988 u32 32) u96 96),(R Z5830 u109 109)⟩⟩,⟨⟨(R u65 Z424 65),(R u100 Z1845 100),(R u57 Z2939 57),(R (R Z5434 u32 32) u96 96)⟩,⟨Z788,(R u121 Z2112 121),Z3335,Z5577⟩,⟨Z1124,Z2401,Z4329,Z5736⟩,⟨(R Z1495 u125 125),Z2671,Z5027,Z5869⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1600 u96 96),(R u62 Z2781 62),(R (R Z5222 u32 32) u96 96)⟩,⟨(R u90 Z486 90),Z1936,(R u57 Z3022 57),Z5474⟩,⟨(R u90 (R u84 Z901 84) 90),Z2233,Z3719,(R (R Z5614 u32 32) u96 96)⟩,⟨Z1224,Z2505,(R Z4637 u109 109),Z5770⟩⟩,⟨⟨(R Z294 u69 69),Z1732,(R u126 Z2818 126),Z5262⟩,⟨Z605,(R u71 Z2021 71),(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R Z5512 u32 32) u96 96)⟩,⟨(R u84 Z997 84),(R u76 Z2275 76),Z3803,(R (R Z5633 u32 32) u96 96)⟩,⟨(R u90 Z1319 90),Z2556,Z4960,Z5803⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1757,(R Z2899 u64 64),Z5301⟩,⟨(R u71 Z733 71),Z2072,(R u127 (R Z3258 u125 125) 127),Z5557⟩,⟨(R Z1072 u69 69),(R u62 Z2362 62),Z3866,Z5711⟩,⟨(R Z1388 u92 92),Z2635,Z5005,Z5840⟩⟩,⟨⟨(R u65 Z431 65),(R (R u100 (R Z1868 u68 68) 100) u116 116),(R u57 Z2943 57),(R (R Z5438 u32 32) u96 96)⟩,⟨Z799,(R u121 Z2125 121),Z3385,Z5582⟩,⟨(R u71 Z1158 71),(R u127 Z2435 127),(R (R Z4430 u32 32) u96 96),Z5741⟩,⟨Z1500,Z2740,Z5036,(R Z7225 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u65 Z1694 65),(R u62 Z2789 62),(R (R Z5236 u32 32) u96 96)⟩,⟨(R u76 Z525 76),Z1971,(R u127 (R u121 Z3045 121) 127),(R Z5481 u109 109)⟩,⟨(R u84 Z906 84),Z2239,Z3739,(R (R Z5619 u32 32) u96 96)⟩,⟨(R u57 Z1248 57),(R u57 Z2518 57),Z4683,Z5776⟩⟩,⟨⟨(R Z298 u69 69),(R u100 Z1741 100),(R u127 Z2853 127),Z5271⟩,⟨(R (R Z651 u69 69) u109 109),Z2030,(R u62 (R u57 Z3131 57) 62),(R (R Z5516 u32 32) u96 96)⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R u100 (R u76 Z2283 76) 100),Z3829,(R (R Z5638 u32 32) u96 96)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),Z2572,(R (R Z4980 u32 32) u96 96),Z5814⟩⟩,⟨⟨(R u71 Z363 71),(R u100 Z1792 100),(R Z2925 u116 116),Z5308⟩,⟨(R u71 Z742 71),Z2076,(R u127 (R Z3263 u125 125) 127),(R Z5563 u109 109)⟩,⟨Z1077,(R u62 Z2368 62),Z3876,Z5715⟩,⟨(R Z1392 u92 92),(R Z2660 u116 116),Z5014,Z5850⟩⟩,⟨⟨Z458,Z1874,(R u121 Z2956 121),Z5454⟩,⟨(R u65 Z843 65),Z2157,Z3586,(R (R Z5601 u32 32) u96 96)⟩,⟨(R u71 Z1167 71),(R Z2449 u109 109),(R (R Z4442 u32 32) u96 96),Z5748⟩,⟨(R u126 (R u90 Z1533 90) 126),Z2755,Z5040,(R u126 (R u90 Z1533 90) 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16532 ok16532)
