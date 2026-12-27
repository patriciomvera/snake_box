import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s40323 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 57349) (lf 57349)) (node (lf 15235113123) (lf 85768349745180) (lf 15235113123) (lf 15235113123)) (node (lf 46734412161093) (lf 8634112164368642523208) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442819) (lf 6789140484234552836104) (lf 15772442819) (lf 15772442819))) (node (node (lf 1155211) (lf 3457381) (lf 1155211) (lf 1155211)) (node (lf 32438747488291) (lf 100062001020968) (lf 32438747488291) (lf 32438747488291)) (node (lf 113813212455107) (lf 1053962168028708954) (lf 113813212455107) (lf 113813212455107)) (node (lf 9224444022773874507946) (lf 7453313345080875483148) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14161191059) (lf 981896878281670732) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 819749698637578284) (lf 12282405043) (lf 12282405043)) (node (lf 14430134467) (lf 1130507970007253012) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 882790196339834906) (lf 2056371) (lf 2056371))) (node (node (lf 8043618171440365453450) (lf 12483035194) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1414164371814629418) (lf 918834385984782390) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136354006204616) (lf 1130525563669954602) (lf 136354006204616) (lf 136354006204616)) (node (lf 3383707) (lf 7010591507102250238000) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335429) (lf 3277119) (lf 1335429) (lf 1335429)) (node (lf 1026919682631049378) (lf 7527091322972686172188) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111478853765) (lf 8486529206778466173004) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099008066820014244) (lf 8191147077034557440008) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 7526974222789667537028) (lf 3391859) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 1035937872303685672) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 136347898544224) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856929839) (lf 6125057704176870785044) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 117108525670533) (lf 119857237147676) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387139475112755220) (lf 8855392013067104190508) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 121510599237781) (lf 1130491477735243802) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130775) (lf 8191102056431446442020) (lf 16712130775) (lf 16712130775))) (node (node (lf 121506840682637) (lf 131955086458956) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685107373) (lf 8634112154473037873206) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 1130522266477199422) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260687) (lf 882806689014251576) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 8855401011470265925660) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503909059) (lf 1117009263874277460) (lf 15503909059) (lf 15503909059)) (node (lf 62129454243913) (lf 972852293282758664) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1187979) (lf 1138784) (lf 1187979) (lf 1187979)) (node (lf 130303739076749) (lf 1080983764853276712) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 1130496974085505032) (lf 6375989323) (lf 6375989323)) (node (lf 131957436268750) (lf 7969786154746709934100) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 118208171532435) (lf 1032232) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957927) (lf 9150666019036560490540) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384919) (lf 1130504672277626912) (lf 14564384919) (lf 14564384919)) (node (lf 2056427) (lf 8191264186018032074788) (lf 2056427) (lf 2056427))) (node (node (lf 6375858207) (lf 136353804124246) (lf 6375858207) (lf 6375858207)) (node (lf 12819325111) (lf 981886979791339578) (lf 12819325111) (lf 12819325111)) (node (lf 69825364451407) (lf 5682227753418909384712) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277083) (lf 1071978764487688286) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122313) (lf 3277145) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 900814488306286632) (lf 31339370061861) (lf 31339370061861)) (node (lf 57730333745161) (lf 1117010363385905238) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205487591464) (lf 666609717644263436) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 270353) (lf 837764098019508268) (lf 270353) (lf 270353)) (node (lf 7449600047) (lf 1080992560946429992) (lf 7449600047) (lf 7449600047)) (node (lf 12396644405983100600336) (lf 1130494775330652172) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 974899) (lf 8191102048734865047574) (lf 974899) (lf 974899))) (node (node (lf 85232590831888008332066826) (lf 128654940913716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651826838) (lf 1116991671688233012) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 1130534359360454692) (lf 66526963769429) (lf 66526963769429)) (node (lf 1040497) (lf 8191183122324250886182) (lf 1040497) (lf 1040497))) (node (node (lf 1297089471455674384) (lf 15301853284) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 104466222612640) (lf 954873078608461896) (lf 104466222612640) (lf 104466222612640)) (node (lf 794719) (lf 5682272789415183171592) (lf 794719) (lf 794719)) (lf 3457321)))) (node (node (node (node (lf 548869) (lf 3359031) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 85770363011100) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926090784102505085681668) (lf 9150666034429723279432) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 8781388844198808289288) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1155085) (lf 3408231) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 100064014286888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 1080989262411497568) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726061) (lf 7969876222341210996748) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013756563) (lf 1117012563684425818) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 8043618180232095678508) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 1130488178931875862) (lf 1744981) (lf 1744981)) (node (lf 9224480056518695862450) (lf 8191093047033168429088) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888236557) (lf 112163608428616) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399583387) (lf 954863183003811894) (lf 103916399583387) (lf 103916399583387)) (node (lf 1558297154224275482) (lf 1130507971886301232) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260681) (lf 7969876242132420296752) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3178821) (lf 1597579) (lf 1597579)) (node (lf 1026919682631049348) (lf 8633895967397272535068) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125907840311429) (lf 9150621000632472748108) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911075) (lf 7453313342881852227592) (lf 16040911075) (lf 16040911075))) (node (node (lf 139275) (lf 3539315) (lf 139275) (lf 139275)) (node (lf 1351104630041640972) (lf 954875276826345512) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121509793800333) (lf 1080989263351119972) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438324327) (lf 7010501419716539875348) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 954848892909928580) (lf 131951865233436) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101716973625493) (lf 8486466138791496826924) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 1130500273828397082) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577650871) (lf 6789194542823244169252) (lf 16577650871) (lf 16577650871))) (node (node (lf 8117414155484147122316) (lf 14227865684) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548445) (lf 1053942376819408950) (lf 1548445) (lf 1548445)) (node (lf 14832853149) (lf 1130514570298343492) (lf 14832853149) (lf 14832853149)) (node (lf 3195157) (lf 999900279326097464) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000343173) (lf 3293521) (lf 10000343173) (lf 10000343173)) (node (lf 15436529831) (lf 1116978477548699676) (lf 15436529831) (lf 15436529831)) (node (lf 126458200129730) (lf 1035944470984310868) (lf 126458200129730) (lf 126458200129730)) (node (lf 57731273269289) (lf 5682263784414951669772) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1695883) (lf 774704907143184412) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486540) (lf 126450683084840) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972619) (lf 1130511267736879112) (lf 14966972619) (lf 14966972619)) (node (lf 7584211049) (lf 828743702276407316) (lf 7584211049) (lf 7584211049))) (node (node (lf 117658348609682) (lf 116559775957036) (lf 117658348609682) (lf 117658348609682)) (node (lf 135802102669479) (lf 8412535051706494795828) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967038103) (lf 137999447556128) (lf 14967038103) (lf 14967038103)) (node (lf 2056413) (lf 1071946878650482724) (lf 2056413) (lf 2056413))) (node (node (lf 14966595743) (lf 126458467762266) (lf 14966595743) (lf 14966595743)) (node (lf 105015844192414) (lf 102263037886522) (lf 105015844192414) (lf 105015844192414)) (node (lf 105785658228184424395685918) (lf 7969624018563054534664) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3178785))) (node (node (node (lf 9740205152082650513412) (lf 3473755) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 57728185999397) (lf 981879282806915112) (lf 57728185999397) (lf 57728185999397)) (node (lf 119310502109321) (lf 1080981566769725526) (lf 119310502109321) (lf 119310502109321)) (node (lf 1630363545429098570) (lf 7969687071156861091852) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11879456909) (lf 1116987274916986924) (lf 11879456909) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 131949851967528) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396716473472743178256) (lf 1130507969470382092) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 1666396739890462770) (lf 8781478923887937257494) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 87421711769747) (lf 112162400469046) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524279136309) (lf 7379535399074901999670) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900403601495457864) (lf 1130504672680280102) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 925793) (lf 855775195645329446) (lf 925793) (lf 925793))) (node (node (lf 1335331) (lf 131957099724906) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 9150548940839411433544) (lf 1597507) (lf 1597507)) (node (lf 794657) (lf 5903651732698609958920) (lf 794657) (lf 794657)) (lf 3260715)))) (node (node (node (node (lf 155659) (lf 3277113) (lf 155659) (lf 155659)) (node (lf 99517413499043) (lf 8043555121041219354652) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907571876035) (lf 963882476886474828) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603336999258325028) (lf 7231871349203642138632) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81000833945388945089052676) (lf 3441003) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167022243) (lf 1053944574500093992) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058124478159274122) (lf 1080990361923141728) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906676941) (lf 6051207677487115059220) (lf 15906676941) (lf 15906676941))) (node (node (lf 46732801187861) (lf 136347495694347) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 8855337969871575646252) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522515988) (lf 1130496975025029142) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007221) (lf 747685506053357600) (lf 2007221) (lf 2007221))) (node (node (lf 88521223397525) (lf 13422559304) (lf 88521223397525) (lf 88521223397525)) (node (lf 102816351084699) (lf 8486484158687564480566) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733373595) (lf 1130534360165761072) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 8781623053369664536624) (lf 3195149) (lf 3195149)))) (node (node (node (lf 873787397950750852) (lf 3342661) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 56628003282983) (lf 8043618171436002656284) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412670170696942895236) (lf 963886874932985940) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 855758702970912776) (lf 16040911015) (lf 16040911015))) (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 130304007577771) (lf 116554675683368) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062962225558880396) (lf 1117024657439916144) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826438291535) (lf 738671709728833556) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954862087519248516) (lf 12080021544) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002857885867424645268) (lf 9150566939844758159404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1130514567479771162) (lf 1761367) (lf 1761367)) (node (lf 8121032761) (lf 828752498369429540) (lf 8121032761) (lf 8121032761))) (node (node (lf 2214846487) (lf 131955623329876) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 7896125300132025040954) (lf 1564735) (lf 1564735)) (node (lf 995415378645057692) (lf 138002266128458) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3211543) (lf 909834883848290372) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3473749) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 1035913684658733084) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973286981) (lf 1117009264277127252) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738633) (lf 6272559594774731063308) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1140957193) (lf 1053928084040663068) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 8456503336) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 137997836943368) (lf 16040845519) (lf 16040845519)) (node (lf 7584161841) (lf 972858890352525332) (lf 7584161841) (lf 7584161841))) (node (node (lf 1269787) (lf 126455380754476) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 8043744285419708792884) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 1130500274499485732) (lf 1777753) (lf 1777753)) (node (lf 1941693) (lf 7969786164642314584102) (lf 1941693) (lf 1941693))) (node (node (lf 12819095703) (lf 15301640288) (lf 12819095703) (lf 12819095703)) (node (lf 12819308721) (lf 1035930177333149754) (lf 12819308721) (lf 12819308721)) (node (lf 122610177982670) (lf 6051198663690790535176) (lf 122610177982670) (lf 122610177982670)) (lf 3326241))) (node (node (node (lf 109960827576452) (lf 3244383) (lf 109960827576452) (lf 109960827576452)) (node (lf 57727649128457) (lf 1053936877918584872) (lf 57727649128457) (lf 57727649128457)) (node (lf 58829040083011) (lf 1080983764853325914) (lf 58829040083011) (lf 58829040083011)) (node (lf 131407411962059) (lf 7969732107153134878732) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 792721505079361672) (lf 981884783653765174) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11879686289) (lf 7379508371979579588652) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 1130534357749841932) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 6051252716781923729434) (lf 2007251) (lf 2007251))) (node (node (lf 120407060603027) (lf 12214599734) (lf 120407060603027) (lf 120407060603027)) (node (lf 1405189058262908968) (lf 837769592691966006) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 136903762043093) (lf 137999850209318) (lf 136903762043093) (lf 136903762043093)) (node (lf 3219847) (lf 972868785957175334) (lf 3219847) (lf 3219847))) (node (node (lf 11208532131) (lf 16107159664) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 1026930672914923592) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 693629116385280008) (lf 7181492323) (lf 7181492323)) (lf 3178801)))) (node (node (node (node (lf 548899) (lf 3522875) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 810733701276532764) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 1035940071327137868) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099008066820260036) (lf 8781397851398063046664) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 112711552868493) (lf 3309935) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913990596238000266) (lf 918844280247222312) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 42336231399437) (lf 1117021358502264928) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 693635713455046676) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 94568469331996) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387139475112869924) (lf 9150503889449974857772) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311307530389) (lf 1130514567211335702) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798679) (lf 999887085186564128) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506572230805) (lf 117661435084876) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224218816401005428890) (lf 1035927976699232310) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 120410684874907) (lf 138001058168888) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 855785091249979448) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483101701) (lf 3260747) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 954848889352650780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503794371) (lf 8855419056655101018196) (lf 15503794371) (lf 15503794371)) (node (lf 66527500755045) (lf 882780300735184904) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385055) (lf 327691) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 1117010363385823272) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1130488177992351752) (lf 1695823) (lf 1695823)) (node (lf 110621361574202983892762670) (lf 8191102047635353419796) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10256777044238822162438) (lf 15301640232) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 31339772698647) (lf 1026915281496997932) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 1130493677161185312) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905708437688) (lf 7969876235535350530084) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 4228112411) (lf 14362083414) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705567) (lf 918836587021303866) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690034719) (lf 138003608305758) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326231) (lf 8191327257303536304202) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128487) (lf 1116978477951549468) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 8855419057754612645974) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 7231790286609372577804) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2214731785) (lf 100059182333963) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 1053968763756265512) (lf 4228243499) (lf 4228243499)) (node (lf 6510190665) (lf 1130485979237498892) (lf 6510190665) (lf 6510190665)) (node (lf 132507124990128) (lf 8191048005539336503318) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 50031738724379) (lf 100067638165556) (lf 50031738724379) (lf 50031738724379)) (node (lf 7010591510958326464662) (lf 8634058110177997701172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 1130514568150859812) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523735103) (lf 7010591501604692099110) (lf 8523735103) (lf 8523735103))) (node (node (lf 1318945) (lf 16643981408) (lf 1318945) (lf 1318945)) (node (lf 12685090977) (lf 918844281589432392) (lf 12685090977) (lf 12685090977)) (node (lf 122609909481630) (lf 7010429355525432049672) (lf 122609909481630) (lf 122609909481630)) (lf 3260711))) (node (node (node (lf 106507) (lf 3514795) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 98964502642728) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 8634112174264247173210) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224444023324234498250) (lf 7969759128750899150860) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1812127763) (lf 102263910301754) (lf 1812127763) (lf 1812127763)) (node (lf 131953275011216) (lf 8043600165833586163756) (lf 131953275011216) (lf 131953275011216)) (node (lf 14698586323) (lf 1130493676355878932) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 7969732114849716273178) (lf 2023635) (lf 2023635))) (node (node (lf 120409073868947) (lf 131953610063926) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622837) (lf 837769594705231926) (lf 16711622837) (lf 16711622837)) (node (lf 119311374647496) (lf 1130507971483648042) (lf 119311374647496) (lf 119311374647496)) (node (lf 3285391) (lf 828755796904312874) (lf 3285391) (lf 3285391))) (node (node (lf 11476983971) (lf 837755296490520604) (lf 11476983971) (lf 11476983971)) (node (lf 1859779) (lf 8486529204579442917448) (lf 1859779) (lf 1859779)) (node (lf 15369789603) (lf 8191075019440519381000) (lf 15369789603) (lf 15369789603)) (lf 3309873))))) (node (node (node (node (node (lf 90117) (lf 3473717) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 1026906483658653724) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 9150620998433449492552) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442787) (lf 7969732104954111623176) (lf 15772442787) (lf 15772442787))) (node (node (lf 1269899) (lf 3506533) (lf 1269899) (lf 1269899)) (node (lf 58827831894059) (lf 1026920777309929512) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416455883) (lf 1080983765792981082) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177963) (lf 8191183108030599725068) (lf 16175177963) (lf 16175177963))) (node (node (lf 10403111059) (lf 112159514951756) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 7379535393577343860780) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 1130514567077117972) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 972862188887408666) (lf 1859795) (lf 1859795))) (node (node (lf 8043618172539877081226) (lf 128655343566906) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414164371814629402) (lf 8486421108292781178934) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1794139) (lf 138000118644778) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 828759095439196208) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597573) (lf 3309887) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 7822239228152575868956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907571875973) (lf 8855464088253328293964) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 792708308187611144) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 3424627) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 1080973869248479272) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 9150621013826612281444) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574823) (lf 6272631656766815633428) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136348821) (lf 10469769244) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973740197) (lf 954857687458938924) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307415701) (lf 1130493676758532122) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130743) (lf 747687705076613156) (lf 16712130743) (lf 16712130743))) (node (node (lf 6936696433977169445004) (lf 136353133035596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107357) (lf 8855473083357955145782) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956382669815962) (lf 1130525565012131902) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293455) (lf 8191264197013148352568) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 4630683653) (lf 4630683653)) (node (lf 12215181474) (lf 963856090620674076) (lf 12215181474) (lf 12215181474)) (node (lf 15503909071) (lf 116556689047636) (lf 15503909071) (lf 15503909071)) (node (lf 62129454243881) (lf 999873891047030792) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1302673) (lf 1032199) (lf 1302673) (lf 1302673)) (node (lf 6936768500368374268044) (lf 1117012562409111592) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 1130500272620437512) (lf 7449731147) (lf 7449731147)) (node (lf 131957436235982) (lf 792714905257377812) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 118209782145171) (lf 98967589650476) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 1080958477025542188) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967038163) (lf 1130507970812559392) (lf 14967038163) (lf 14967038163)) (node (lf 2056411) (lf 8191327236412815376420) (lf 2056411) (lf 2056411))) (node (node (lf 10805829787) (lf 14362329174) (lf 10805829787) (lf 10805829787)) (node (lf 12819325087) (lf 8634058113476532584506) (lf 12819325087) (lf 12819325087)) (node (lf 69825364451359) (lf 5903588682303826657288) (lf 69825364451359) (lf 69825364451359)) (lf 3293467))) (node (node (node (lf 9740061023700435124228) (lf 3342681) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786647049) (lf 918828887084204072) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564270277) (lf 117656200675414) (lf 14564270277) (lf 14564270277)) (node (lf 108807751488355205353373736) (lf 8781316788803793485836) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 401425) (lf 981879282806915079) (lf 401425) (lf 401425)) (node (lf 1450033) (lf 1117021358502264872) (lf 1450033) (lf 1450033)) (node (lf 12396716463577138528272) (lf 1130496974353940492) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 811091) (lf 747680008495218710) (lf 811091) (lf 811091))) (node (node (lf 85232590957989897477251082) (lf 131953475846196) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9076653868811560468630) (lf 98964503003188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 1130496976098770982) (lf 66526426865737) (lf 66526426865737)) (node (lf 1040481) (lf 828753597881057318) (lf 1040481) (lf 1040481))) (node (node (lf 10805829789) (lf 128658296356966) (lf 10805829789) (lf 10805829789)) (node (lf 104466222547104) (lf 954873080621727816) (lf 104466222547104) (lf 104466222547104)) (node (lf 6510338081) (lf 5903633718300100444168) (lf 6510338081) (lf 6510338081)) (lf 3162411)))) (node (node (node (node (lf 155655) (lf 3408183) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 6641602571436743295004) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681079912863791333380) (lf 1080973870188331080) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603338648727339076) (lf 6494001586253917896712) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 24740152582149) (lf 3228009) (lf 24740152582149) (lf 24740152582149)) (node (lf 90068884532267570048622602) (lf 963872580610506792) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634004080183119200394) (lf 1117018059967332448) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175177957) (lf 882782499758440460) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161240211) (lf 119856096591962) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 8412553061706957799468) (lf 12282388643) (lf 12282388643)) (node (lf 46734814781461) (lf 1130491477466808342) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040053) (lf 738678306798600224) (lf 2040053) (lf 2040053))) (node (node (lf 15944730714125) (lf 116561655005256) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276715) (lf 954863185017077814) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558295504352788506) (lf 1130514568956166192) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 7969903263730184568880) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 819740902544556060) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 9150666036628746534988) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526567) (lf 8191183105831576469512) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 139271) (lf 3252619) (lf 139271) (lf 139271)) (node (lf 1351106279510409228) (lf 1026932871938015272) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886822541) (lf 1117018060370149476) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076833871) (lf 7231862348601457147924) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 954862087519248530) (lf 136349911810076) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002857885867424759972) (lf 981879283209945132) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9002984002601856041108) (lf 1130504671874973722) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1117028512710705334) (lf 7969786163542802956324) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 8117414157133615890572) (lf 125358553464916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685058221) (lf 1080963974583681078) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 1130534361507938372) (lf 14832804045) (lf 14832804045)) (node (lf 3227925) (lf 8781650079365475319864) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074084997) (lf 3342673) (lf 11074084997) (lf 11074084997)) (node (lf 126456052375714) (lf 85770363469852) (lf 126456052375714) (lf 126456052375714)) (node (lf 126458200178888) (lf 8855491114249139077204) (lf 126458200178888) (lf 126458200178888)) (node (lf 66528037642341) (lf 5903624713299868942348) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695903) (lf 837755301926486044) (lf 1695903) (lf 1695903)) (node (lf 8707709974640019669132) (lf 128649974775848) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714443) (lf 1130514566271811592) (lf 16040714443) (lf 16040714443)) (node (lf 62129856913457) (lf 8781478922788425629716) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117659959222418) (lf 119858310889516) (lf 117659959222418) (lf 117659959222418)) (node (lf 105015642841255) (lf 819754096684089396) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068439) (lf 1130534359092019232) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056381) (lf 6789167522324991524902) (lf 2056381) (lf 2056381))) (node (node (lf 10671579287) (lf 128657491050586) (lf 10671579287) (lf 10671579287)) (node (lf 12819341497) (lf 1026922978078392378) (lf 12819341497) (lf 12819341497)) (node (lf 105785658223678075989245982) (lf 630578721601978376) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211553))) (node (node (node (lf 9740205152083120300038) (lf 3490139) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 57727112224777) (lf 94564442800168) (lf 57727112224777) (lf 57727112224777)) (node (lf 118760746287240) (lf 1026940568519573594) (lf 118760746287240) (lf 118760746287240)) (node (lf 1630363545429098538) (lf 6051252709085342334988) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10805715081) (lf 837769590141796359) (lf 10805715081) (lf 10805715081)) (node (lf 91882494582086001678942224) (lf 136347898544168) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728595) (lf 1130514566540247052) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 8191210135125922136086) (lf 2023669) (lf 2023669))) (node (node (lf 102815008792731) (lf 116560447045686) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279136297) (lf 7527109351664846848054) (lf 66524279136297) (lf 66524279136297)) (node (lf 12691900407449987498056) (lf 1130507971215212582) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3162371) (lf 7969876236634862157862) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 136355146301546) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 963880279876485192) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 6789095448238279049224) (lf 1859683) (lf 1859683)) (lf 3309867)))) (node (node (node (node (lf 286731) (lf 3359035) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 8412490002516081475612) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289283) (lf 963882478899740748) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727093284) (lf 7969741112153366380552) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 81000834017446539126980612) (lf 3457387) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837764100167843978) (lf 1080966172666970152) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1679437) (lf 1117019159478976608) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 6051225691885624573972) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182836931262867980292) (lf 136348770959456) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 6863008549520194945170) (lf 9150485875051465343020) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531270608053633044) (lf 1130500273559961622) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023543) (lf 828750299346173984) (lf 2023543) (lf 2023543))) (node (node (lf 88521223397517) (lf 131954818023496) (lf 88521223397517) (lf 88521223397517)) (node (lf 9224227824150620029098) (lf 8634058111277509328950) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245066955) (lf 1130507972423172152) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 7231979461982978293816) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3162443) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 8855274910680699322396) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412670172895966150788) (lf 8855401042256591503444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 7453367386077380771848) (lf 16577781927) (lf 16577781927))) (node (node (lf 253963) (lf 3416479) (lf 253963) (lf 253963)) (node (lf 103915460059301) (lf 1026937269984591912) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062970472097464460) (lf 1130480481410842632) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110620845065368920025317422) (lf 6494001592850987663380) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1237015) (lf 12482723880) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 1026915279752134700) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 1130525562596212762) (lf 52232775720983) (lf 52232775720983)) (node (lf 66527500640313) (lf 7969849213937586257956) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4228128799) (lf 136353669906516) (lf 4228128799) (lf 4228128799)) (node (lf 34638576148527) (lf 8043699252721969889338) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 1130534361910591562) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 8191327254005001420868) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221601413) (lf 3490133) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 8855491083462813499420) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047028805) (lf 981902372954128470) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738601) (lf 6493920523659648335884) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214731789) (lf 94560953106439) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 1035953265466703912) (lf 4228259887) (lf 4228259887)) (node (lf 5302231113) (lf 1130534357481406472) (lf 5302231113) (lf 5302231113)) (node (lf 132507192107185) (lf 999880488116797460) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 32437673631771) (lf 128654404042796) (lf 32437673631771) (lf 32437673631771)) (node (lf 135802505322663) (lf 963869282746941492) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 1130504672546062372) (lf 53332287348821) (lf 53332287348821)) (node (lf 1810621) (lf 8191147093527231856678) (lf 1810621) (lf 1810621))) (node (node (lf 14966579351) (lf 15435874400) (lf 14966579351) (lf 14966579351)) (node (lf 12819308705) (lf 8855491099955487916090) (lf 12819308705) (lf 12819308705)) (node (lf 1004422578034032798) (lf 6124985639985762959368) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3178789))) (node (node (node (lf 13422895236) (lf 3277151) (lf 13422895236) (lf 13422895236)) (node (lf 57728185999369) (lf 1080958476085461032) (lf 57728185999369) (lf 57728185999369)) (node (lf 58829979623499) (lf 1117012562409160794) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962027) (lf 6494001588452941152268) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1204243) (lf 1053942377691824182) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 8043591158634331406380) (lf 16174686381) (lf 16174686381)) (node (lf 6107586627) (lf 1130485979774369812) (lf 6107586627) (lf 6107586627)) (node (lf 2007219) (lf 6125039693076896153626) (lf 2007219) (lf 2007219))) (node (node (lf 120409073885339) (lf 125356540198966) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639157) (lf 8486340043499488362550) (lf 12416639157) (lf 12416639157)) (node (lf 136903762043081) (lf 1130534359494672422) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227907) (lf 999890383721447462) (lf 3227907) (lf 3227907))) (node (node (lf 11476967587) (lf 16644030584) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 1080973869248675912) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 6051252706886319079432) (lf 15504023779) (lf 15504023779)) (lf 3211569)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162431) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 8412526031313100505116) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840344261) (lf 1080976068271931468) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099008066820260004) (lf 6789194527430081380360) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 95118293049477) (lf 3342703) (lf 95118293049477) (lf 95118293049477)) (node (lf 1053944578863022218) (lf 954873077803057192) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5167947789) (lf 128651317035104) (lf 5167947789) (lf 5167947789)) (node (lf 62129856929895) (lf 6051252713483388846100) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117108525670547) (lf 100066027552796) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387139475112869908) (lf 7896161321232462676012) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 121510330785989) (lf 1130525562327777302) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986798647) (lf 6494001601647080685604) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223348365) (lf 13690994764) (lf 88521223348365) (lf 88521223348365)) (node (lf 9224227823600260169882) (lf 1116992771199860790) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 1130534360702631992) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162383) (lf 8781505964177399201848) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 8855392004271011168284) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503843529) (lf 1035944469373648980) (lf 15503843529) (lf 15503843529)) (node (lf 57731273498697) (lf 7969903241739952013320) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647199) (lf 14227767303) (lf 647199) (lf 647199)) (node (lf 130304007577765) (lf 117656200593448) (lf 130304007577765) (lf 130304007577765)) (node (lf 647243) (lf 1130491476527284232) (lf 647243) (lf 647243)) (node (lf 132507192090855) (lf 747678908983590932) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10256777044239291965446) (lf 15704342568) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638307581975) (lf 8855473077860397006892) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967054551) (lf 1130494776672829472) (lf 14967054551) (lf 14967054551)) (node (lf 1121531563521802424) (lf 8191237164420267802660) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6375596059) (lf 125358687682646) (lf 6375596059) (lf 6375596059)) (node (lf 11732412989545260630046) (lf 8043744288718243676218) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 69825498701911) (lf 1130534363252768862) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162395) (lf 999910174930747466) (lf 3162395) (lf 3162395)))) (node (node (node (lf 73735) (lf 3178841) (lf 73735) (lf 73735)) (node (lf 31338833174537) (lf 810742494416699432) (lf 31338833174537) (lf 31338833174537)) (node (lf 7047159881) (lf 1026938369496318038) (lf 7047159881) (lf 7047159881)) (node (lf 62129453998121) (lf 7453151215494289850380) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3288473609) (lf 131948911853575) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 1080990361923141672) (lf 7449468971) (lf 7449468971)) (node (lf 7583932489) (lf 1130488178260787212) (lf 7583932489) (lf 7583932489)) (node (lf 16175186096) (lf 7010483406417541988374) (lf 16175186096) (lf 16175186096))) (node (node (lf 50031738740763) (lf 12080382004) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925158) (lf 8855419039062914973748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 1130522264732368932) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826438225983) (lf 7231952430489609371686) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1297054836638056464) (lf 1032288) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12685025441) (lf 8412634141893413404744) (lf 12685025441) (lf 12685025441)) (node (lf 1004422578034032798) (lf 7969660047360073564168) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3309863))) (node (node (node (lf 221195) (lf 3375461) (lf 221195) (lf 221195)) (node (lf 32438747504683) (lf 837769590141796392) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291179273090748661770) (lf 8855473103149164445786) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234498218) (lf 7969786150348663422988) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10134659219) (lf 1053944576715079738) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 819749696624312364) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 1130494775867523092) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 6789149501329412243482) (lf 2023603) (lf 2023603))) (node (node (lf 6862900449933387776138) (lf 12214845494) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136351858475188) (lf 900819987475267638) (lf 136351858475188) (lf 136351858475188)) (node (lf 136354006221012) (lf 1130511270018580522) (lf 136354006221012) (lf 136354006221012)) (node (lf 3318163) (lf 8781478934883053535274) (lf 3318163) (lf 3318163))) (node (node (lf 12013854883) (lf 918820090991149084) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 8855464086054305038408) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 720650714149552136) (lf 15772475619) (lf 15772475619)) (lf 3326257))))) (node (node (node (node (node (lf 155653) (lf 3506485) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 1080949679992406044) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 1035937873914544200) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 8191093033839028895752) (lf 1876069) (lf 1876069))) (node (node (lf 1400971) (lf 3539301) (lf 1400971) (lf 1400971)) (node (lf 58827831861283) (lf 1053942375476805672) (lf 58827831861283) (lf 58827831861283)) (node (lf 129207314800843) (lf 1117012562812010586) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726117) (lf 828739304229896204) (lf 15906726117) (lf 15906726117))) (node (node (lf 12013723795) (lf 112159515197516) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 7527109346167288709164) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 1130525562193559572) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 6125057710773940551712) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 131953878499386) (lf 1286173) (lf 1286173)) (node (lf 1414162721943142426) (lf 8855355989767643299894) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 1130534359763107882) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 8781478938181588418608) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 1026919682161262724) (lf 7896026204447548293148) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377247941) (lf 9150611993433217990732) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 7010591485112017682440) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7527046286980976582794) (lf 3473779) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 1117002666804314152) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 9150639028225121796196) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856897103) (lf 6493992585651732906004) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 117110136283269) (lf 125354795368476) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740181) (lf 963864884700430380) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 1130494776270176282) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 8781397866791225835556) (lf 16577781975) (lf 16577781975))) (node (node (lf 8117414157133615939732) (lf 13691240524) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548469) (lf 1035927978309894198) (lf 1548469) (lf 1548469)) (node (lf 14832853205) (lf 138001460822078) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 909828286778523704) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 4630814725) (lf 4630814725)) (node (lf 15436406946) (lf 8634058096983858167836) (lf 15436406946) (lf 15436406946)) (node (lf 117661570236610) (lf 8634112170965712289876) (lf 117661570236610) (lf 117661570236610)) (node (lf 66527500755017) (lf 1071931485487693832) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695889) (lf 1032203) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 119855223881768) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449862223) (lf 1130504670667014152) (lf 7449862223) (lf 7449862223)) (node (lf 131407344877774) (lf 7010591491709087449108) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 118209782210711) (lf 100067101294636) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091735) (lf 6863008549512073887796) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134423) (lf 1130514567882424352) (lf 14430134423) (lf 14430134423)) (node (lf 2056379) (lf 972867686445547556) (lf 2056379) (lf 2056379))) (node (node (lf 10805829783) (lf 14630518874) (lf 10805829783) (lf 10805829783)) (node (lf 12819292319) (lf 8855419042361449857082) (lf 12819292319) (lf 12819292319)) (node (lf 105784551419033653416149022) (lf 6124949611188743929864) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326235))) (node (node (node (lf 9740205138888510980100) (lf 3359067) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 57727649128485) (lf 954857684640038952) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490495625) (lf 1026938371241181270) (lf 13490495625) (lf 13490495625)) (node (lf 1925227) (lf 6051225687487578062860) (lf 1925227) (lf 1925227))) (node (node (lf 9731940489) (lf 981879286095626284) (lf 9731940489) (lf 9731940489)) (node (lf 26941189365801) (lf 128651317035048) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396716473472877428752) (lf 1130500272888872972) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 811059) (lf 8191183113528157863958) (lf 811059) (lf 811059))) (node (node (lf 85232590957988797898440714) (lf 12080627764) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515577) (lf 8634112153373526245428) (lf 1515577) (lf 1515577)) (node (lf 66526963769417) (lf 1130500274633703462) (lf 66526963769417) (lf 66526963769417)) (node (lf 991345) (lf 8781478932684030279718) (lf 991345) (lf 991345))) (node (node (lf 10805813393) (lf 131956831289446) (lf 10805813393) (lf 10805813393)) (node (lf 104465954111648) (lf 8043744296414825070664) (lf 104465954111648) (lf 104465954111648)) (node (lf 794713) (lf 6124994647185017716744) (lf 794713) (lf 794713)) (lf 3195179)))) (node (node (node (node (lf 286727) (lf 3424567) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 6862963500321660567580) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943860034904068) (lf 1117002667207360584) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1603338648727339044) (lf 6789149491433807593480) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 42334217805837) (lf 3309929) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 102261024309288) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478226456714) (lf 125352782102624) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175177933) (lf 8191327223218675843084) (lf 16175177933) (lf 16175177933))) (node (node (lf 7748434236364146507923) (lf 126450683084811) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 8633913990591875072044) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 1130493676490096662) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007269) (lf 6789149504627947126816) (lf 2007269) (lf 2007269))) (node (node (lf 18143888187405) (lf 117661166649416) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276699) (lf 963870382258569270) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350219) (lf 1130525564072607792) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326217) (lf 8191327243009885143088) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 7527109337371195686940) (lf 30239321546787) (lf 30239321546787)) (node (lf 7822338331541218279556) (lf 1080976069211586636) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007335) (lf 828737105206640648) (lf 15504007335) (lf 15504007335))) (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 1117004865827602472) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472097464516) (lf 1117019159881777254) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826438324303) (lf 7969732111551181389844) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 954862087049461892) (lf 10470015004) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424759956) (lf 8634058105779951190060) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 1130507970409906202) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2039929) (lf 792723701350400036) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 126458065109076) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 1116992771602710582) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 1130522267282505802) (lf 14832803997) (lf 14832803997)) (node (lf 3277077) (lf 1071957873766760504) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 8855464061865049227292) (lf 26940786663461) (lf 26940786663461)) (node (lf 126458200178882) (lf 1053958869493825620) (lf 126458200178882) (lf 126458200178882)) (node (lf 62129454227529) (lf 6051198665889813790732) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 113260302041226) (lf 981870490002604060) (lf 113260302041226) (lf 113260302041226)) (node (lf 8707709976289488437388) (lf 131948912312360) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1827023) (lf 1130522262853320712) (lf 1827023) (lf 1827023)) (node (lf 7584210993) (lf 855765300040679444) (lf 7584210993) (lf 7584210993))) (node (node (lf 117659959279767) (lf 11543511084) (lf 117659959279767) (lf 117659959279767)) (node (lf 105015642841239) (lf 954862083492184116) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577650839) (lf 1130494776941264932) (lf 16577650839) (lf 16577650839)) (node (lf 2007277) (lf 6789194543922755797030) (lf 2007277) (lf 2007277))) (node (node (lf 12819095707) (lf 131956025983066) (lf 12819095707) (lf 12819095707)) (node (lf 12819341489) (lf 8634112156672061128762) (lf 12819341489) (lf 12819341489)) (node (lf 122610245099727) (lf 5682263782215928414216) (lf 122610245099727) (lf 122610245099727)) (lf 3244321))) (node (node (node (lf 9664798852) (lf 3162463) (lf 9664798852) (lf 9664798852)) (node (lf 31339370061833) (lf 1026915279751708712) (lf 31339370061833) (lf 31339370061833)) (node (lf 1663051) (lf 1035947767908532314) (lf 1663051) (lf 1663051)) (node (lf 1630361895557480490) (lf 6125039685380314759180) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879456905) (lf 837769595577647158) (lf 11879456905) (lf 11879456905)) (node (lf 11216124826914795126800) (lf 6715425585324827770924) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839167571) (lf 1130525561656688652) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 855766399552307222) (lf 2056437) (lf 2056437))) (node (node (lf 120407194837147) (lf 117659958689846) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279119913) (lf 7822257256844736544822) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900407449987481672) (lf 1130514568285077542) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3187075) (lf 7969903258232626429990) (lf 3187075) (lf 3187075))) (node (node (lf 2885984291) (lf 15704506474) (lf 2885984291) (lf 2885984291)) (node (lf 1614019) (lf 981894676372734024) (lf 1614019) (lf 1614019)) (node (lf 6913040483) (lf 7231817306008113594376) (lf 6913040483) (lf 6913040483)) (lf 3457325)))) (node (node (node (node (lf 286739) (lf 3391803) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 774704906270769180) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 981896875395989580) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909316706469) (lf 8191102041038283653128) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 95118293082253) (lf 3162479) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053936882281627786) (lf 1116994970222805032) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5167996997) (lf 126452293746784) (lf 5167996997) (lf 5167996997)) (node (lf 15906480301) (lf 6125012668180596998164) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182981046450943836164) (lf 126452293746699) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1482805) (lf 8043699245025388494892) (lf 1482805) (lf 1482805)) (node (lf 1531272257522401300) (lf 1130504671606538262) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121147447) (lf 8781478929385495396384) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506840682651) (lf 136352864600136) (lf 121506840682651) (lf 121506840682651)) (node (lf 9224227824150620029082) (lf 8855419040162426601526) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245066907) (lf 1130514569493037112) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 7453340390867895566392) (lf 3260685) (lf 3260685)))) (node (node (node (lf 872488965) (lf 3195211) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 918820092333621276) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172896167501956) (lf 963886876946251860) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108016365720846502) (lf 7969876220142187741192) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 385035) (lf 3383707) (lf 385035) (lf 385035)) (node (lf 95119232770189) (lf 116556688949288) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 1130484879457419272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361578709332567638062) (lf 6789149498030877360148) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10256632915856606773254) (lf 14362001448) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638441930791) (lf 1035922479141093420) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104422856315822162) (lf 137999044902938) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 136905775325369) (lf 855774096133701668) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375612447) (lf 14228111444) (lf 6375612447) (lf 6375612447)) (node (lf 69823216705591) (lf 8486421110491804434490) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034775) (lf 1130525566756962392) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 972885278631592004) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3539285) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061863) (lf 1053928083168247836) (lf 31339370061863) (lf 31339370061863)) (node (lf 4899512329) (lf 8412697199984778100822) (lf 4899512329) (lf 4899512329)) (node (lf 57731139051561) (lf 6789068428839538032652) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 3288473613) (lf 94560953106443) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 1080989262411497512) (lf 7449485359) (lf 7449485359)) (node (lf 6510207049) (lf 1103463281961631756) (lf 6510207049) (lf 6510207049)) (node (lf 16175186156) (lf 5903651740395191353366) (lf 16175186156) (lf 16175186156))) (node (node (lf 50029859676187) (lf 131952938975276) (lf 50029859676187) (lf 50029859676187)) (node (lf 135802505322647) (lf 963869284760207412) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106603593) (lf 1130507971080994852) (lf 48934106603593) (lf 48934106603593)) (node (lf 1126034063100707004) (lf 792724800862027814) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 14966841503) (lf 15704342624) (lf 14966841503) (lf 14966841503)) (node (lf 12819243169) (lf 1053944575842664506) (lf 12819243169) (lf 12819243169)) (node (lf 122610177982622) (lf 6272559592575707807752) (lf 122610177982622) (lf 122610177982622)) (lf 3162407))) (node (node (node (lf 13422952585) (lf 3318163) (lf 13422952585) (lf 13422952585)) (node (lf 89464347826477860678582308) (lf 94566456066088) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 58829979639883) (lf 119855223930970) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411765419) (lf 6789149493632830849036) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1543675923) (lf 918836587893719098) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 810742499382820908) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586579) (lf 1130488178797658132) (lf 6107586579) (lf 6107586579)) (node (lf 2056439) (lf 7010483408616565243930) (lf 2056439) (lf 2056439))) (node (node (lf 120407194820755) (lf 126456051843126) (lf 120407194820755) (lf 120407194820755)) (node (lf 136901614297269) (lf 8633913996089433210934) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762026697) (lf 1130500274902138922) (lf 136903762026697) (lf 136903762026697)) (node (lf 3252619) (lf 1071947978162110502) (lf 3252619) (lf 3252619))) (node (node (lf 12013838499) (lf 774704900767809564) (lf 12013838499) (lf 12013838499)) (node (lf 1663171) (lf 1117002666804510792) (lf 1663171) (lf 1663171)) (node (lf 15772459235) (lf 6125039683181291503624) (lf 15772459235) (lf 15772459235)) (lf 3244337)))) (node (node (node (node (lf 1138821) (lf 3211583) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 810733703289798684) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713432342661) (lf 1117004865827766348) (lf 112713432342661) (lf 112713432342661)) (node (lf 1099004218327990436) (lf 7010555456314998652936) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112711552966797) (lf 3482023) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 109957605818408) (lf 1417261) (lf 1417261)) (node (lf 1495237412451287052) (lf 1117024657037197408) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826572574827) (lf 6125039689778361270292) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117110136283283) (lf 116558702215196) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363446580124630417428) (lf 954857685445673004) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 117112149942421) (lf 137998776467478) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 6789149506826970382372) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506840682645) (lf 125358016593996) (lf 121506840682645) (lf 121506840682645)) (node (lf 1548475) (lf 100064014630966) (lf 1548475) (lf 1548475)) (node (lf 9224371956933029675162) (lf 1130511271360757822) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211535) (lf 7453367412465659838520) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3375437) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952419553286) (lf 954848891365916700) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15503909065) (lf 1053958868151566420) (lf 15503909065) (lf 15503909065)) (node (lf 57731273498665) (lf 909801898499457032) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 647215) (lf 786439) (lf 647215) (lf 647215)) (node (lf 130304007577741) (lf 119853210615848) (lf 130304007577741) (lf 130304007577741)) (node (lf 778319) (lf 1130493675550572552) (lf 778319) (lf 778319)) (node (lf 132507192058063) (lf 6494019607249497178132) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84023517546408279781031942) (lf 16107044904) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93696104730989123407855654) (lf 8855491092258906521644) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881943) (lf 1130496975696117792) (lf 122610110881943) (lf 122610110881943)) (node (lf 1121531563521802424) (lf 882795693897973796) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4228112407) (lf 126458199326806) (lf 4228112407) (lf 4228112407)) (node (lf 11732696719070832476190) (lf 8412679170193105797178) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 69825498701855) (lf 138004682096744) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195163) (lf 999917871512141912) (lf 3195163) (lf 3195163)))) (node (node (node (lf 188423) (lf 3211609) (lf 188423) (lf 188423)) (node (lf 57728185999399) (lf 819749693805658152) (lf 57728185999399) (lf 57728185999399)) (node (lf 5973286921) (lf 1035945568885276758) (lf 5973286921) (lf 5973286921)) (node (lf 66527500509225) (lf 7969660049559096819724) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 139273) (lf 131948911853579) (lf 139273) (lf 139273)) (node (lf 4228243495) (lf 1117019159478976552) (lf 4228243495) (lf 4228243495)) (node (lf 7584096333) (lf 1130491476795719692) (lf 7584096333) (lf 7584096333)) (node (lf 16175169712) (lf 7969732112650693017622) (lf 16175169712) (lf 16175169712))) (node (node (lf 50031738707987) (lf 125356405981236) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651925142) (lf 981883683269722164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882121) (lf 1130525563267301412) (lf 66526426882121) (lf 66526426882121)) (node (lf 14093884494345342271550) (lf 7453313359374526644262) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10625756950164884652048) (lf 126459138850916) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12416589985) (lf 8855355999663247949896) (lf 12416589985) (lf 12416589985)) (node (lf 6510338137) (lf 8191020976244990836744) (lf 6510338137) (lf 6510338137)) (lf 3326247))) (node (node (node (lf 352267) (lf 3391845) (lf 352267) (lf 352267)) (node (lf 58827026571307) (lf 918834384642424872) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233317385855918090) (lf 1035947769519194202) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224444023324234301610) (lf 792710507210866700) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403094675) (lf 102263910547514) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 8412535047308448284716) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 1130496974890811412) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 7231952423892539605018) (lf 2056419) (lf 2056419))) (node (node (lf 8043492070650799079562) (lf 112162668904506) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1531963) (lf 900819989488533558) (lf 1531963) (lf 1531963)) (node (lf 1117012018962530504) (lf 1130514568553513002) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3350935) (lf 972870984980430890) (lf 3350935) (lf 3350935))) (node (node (lf 15235080355) (lf 963856087935942684) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 9150611991234194735176) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 6125057697579801018376) (lf 15504007363) (lf 15504007363)) (lf 3375413))))) (node (node (node (node (node (lf 286725) (lf 3522869) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 1116978477548240924) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042086981) (lf 1053952272424058952) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139264581) (lf 738665112659066888) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1663115) (lf 3359079) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 1116992771199516712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314768067) (lf 1035953265466703968) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906726093) (lf 8781478918390379118604) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161207443) (lf 119856096346202) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 7822257251347178405932) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 1130534358286712852) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 7969732118148251156512) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236565) (lf 12483280954) (lf 18143888236565) (lf 18143888236565)) (node (lf 105016045559979) (lf 918834387998048310) (lf 105016045559979) (lf 105016045559979)) (node (lf 1558297154224275530) (lf 1130504673351368752) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227913) (lf 855780693203468336) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 819740900531290140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 8855473095452583051340) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400242012188368994) (lf 7231952413996934955016) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 7527046286980775231620) (lf 3506547) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351106279510458404) (lf 109959619084328) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886871693) (lf 9150666049822886068324) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574767) (lf 6789140490831622602772) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 810733704834072708) (lf 126454307012636) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 99517816152213) (lf 8412679162496524402732) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 1130496975293464602) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781943) (lf 7969759141945038684196) (lf 16577781943) (lf 16577781943))) (node (node (lf 8117414157133615939724) (lf 117661971955796) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548461) (lf 8855491097756464660534) (lf 1548461) (lf 1548461)) (node (lf 14832853197) (lf 1130534361105285182) (lf 14832853197) (lf 14832853197)) (node (lf 3178773) (lf 972878681561825336) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9463472261) (lf 3260753) (lf 9463472261) (lf 9463472261)) (node (lf 126456052375714) (lf 8855419025868775440412) (lf 126456052375714) (lf 126456052375714)) (node (lf 126457663258818) (lf 8855473099850629562452) (lf 126457663258818) (lf 126457663258818)) (node (lf 66527500754985) (lf 5534689831825006821388) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1302667) (lf 1138814) (lf 1302667) (lf 1302667)) (node (lf 8707655931444491223180) (lf 125351037239336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695947) (lf 1130507969201946632) (lf 1695947) (lf 1695947)) (node (lf 1974385) (lf 8191183112428646236180) (lf 1974385) (lf 1974385))) (node (node (lf 100066162565266) (lf 102266124582956) (lf 100066162565266) (lf 100066162565266)) (node (lf 101717107859607) (lf 819754094670823476) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577716439) (lf 1130525562998865952) (lf 16577716439) (lf 16577716439)) (node (lf 2056429) (lf 999889284209819684) (lf 2056429) (lf 2056429))) (node (node (lf 12819112095) (lf 125358956118106) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309471) (lf 981886981804605498) (lf 105015911309471) (lf 105015911309471)) (node (lf 105785658228184424664121374) (lf 6493884492663606050824) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3375389))) (node (node (node (lf 79791760605864921497911300) (lf 3440987) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 963864884028997672) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564270217) (lf 1035945570495938646) (lf 14564270217) (lf 14564270217)) (node (lf 61030076604459) (lf 6125012663782550487052) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715085) (lf 1080958477897957420) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672361) (lf 1117024657037197352) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716473472877395984) (lf 1130504670935449612) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 679987) (lf 828744801788035094) (lf 679987) (lf 679987))) (node (node (lf 85232590957989897410068490) (lf 102266795671606) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 31339772813353) (lf 1116991672091082804) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691792317210438565960) (lf 1103483074916057126) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 991329) (lf 8191210143922015158310) (lf 991329) (lf 991329))) (node (node (lf 88521290514576) (lf 15436071014) (lf 88521290514576) (lf 88521290514576)) (node (lf 103366442483872) (lf 963880277863219272) (lf 103366442483872) (lf 103366442483872)) (node (lf 6510288929) (lf 7969669054559328321544) (lf 6510288929) (lf 6510288929)) (lf 3244331)))) (node (node (node (node (lf 548871) (lf 3178809) (lf 548871) (lf 548871)) (node (lf 88255274378863047984037892) (lf 7527046286976412385308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111478853827) (lf 954875277631717452) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134550210374361710628) (lf 7010510420318724866056) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 80999653353768227677749252) (lf 3342697) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167038635) (lf 1035930175722176552) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058123378647646346) (lf 1053968763756265568) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175177901) (lf 972854492306014220) (lf 16175177901) (lf 16175177901))) (node (node (lf 1220629) (lf 136347495694343) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 8855274919476792344620) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522516036) (lf 1130494776001740822) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007253) (lf 8191102054232423186464) (lf 2007253) (lf 2007253))) (node (node (lf 1279039888305635340) (lf 119860189937736) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015911211163) (lf 981884780768084022) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350171) (lf 138000521297968) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178765) (lf 972874283515314224) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3260741) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 7896044218846057807900) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 1117004866230616140) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 8781478916191355863048) (lf 16577847527) (lf 16577847527))) (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (node (lf 97318390292621) (lf 963886874261880872) (lf 97318390292621) (lf 97318390292621)) (node (lf 990904631520952460) (lf 1080992561886003306) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438324271) (lf 8191093040436098662420) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7822230220957683957892) (lf 11543085096) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857884217955877012) (lf 8855419034664868462636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834291348) (lf 1130511268944838682) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121032793) (lf 7010591500505180471332) (lf 8121032793) (lf 8121032793))) (node (node (lf 2214846491) (lf 128657088397396) (lf 2214846491) (lf 2214846491)) (node (lf 12684992669) (lf 8043681238323460374586) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 1130525565817438282) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 972881980096708670) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174565) (lf 8634112140179386712092) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 1080980467258097748) (lf 1646665) (lf 1646665)) (node (lf 62129454227497) (lf 6124985642184786214924) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1187857) (lf 1053928081825431559) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 136347495694376) (lf 3288719403) (lf 3288719403)) (node (lf 1958095) (lf 1130525561388253192) (lf 1958095) (lf 1958095)) (node (lf 7584210993) (lf 8191327227616722354196) (lf 7584210993) (lf 7584210993))) (node (node (lf 963870386419851410) (lf 125355869110316) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 100617327796375) (lf 8412670159695316156468) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 1130496975964553252) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1941725) (lf 7010555472807673069606) (lf 1941725) (lf 1941725))) (node (node (lf 14966579355) (lf 14630764634) (lf 14966579355) (lf 14966579355)) (node (lf 12819341473) (lf 8855473085556978401338) (lf 12819341473) (lf 12819341473)) (node (lf 122610245099679) (lf 5903624711100845686792) (lf 122610245099679) (lf 122610245099679)) (lf 3277089))) (node (node (node (lf 109960827576452) (lf 3211615) (lf 109960827576452) (lf 109960827576452)) (node (lf 57728186064937) (lf 1035922479140667432) (lf 57728186064937) (lf 57728186064937)) (node (lf 50032947060803) (lf 1053962166686449754) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407546245323) (lf 7969714092754625363980) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 11879587985) (lf 918834388870463542) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795094032) (lf 6862999537914772619308) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107603027) (lf 137998105378828) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 972859989864153110) (lf 2007267) (lf 2007267))) (node (node (lf 102814874558611) (lf 119858981978166) (lf 102814874558611) (lf 102814874558611)) (node (lf 1405154423445291048) (lf 8043618185729653817398) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 119311441764553) (lf 1130525563401519142) (lf 119311441764553) (lf 119311441764553)) (node (lf 3195139) (lf 8191327237512327004198) (lf 3195139) (lf 3195139))) (node (node (lf 2886000675) (lf 136355548954736) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 981894678385999944) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 7969687068957837836296) (lf 7181475939) (lf 7181475939)) (lf 3522861)))) (node (node (node (node (lf 548883) (lf 3440955) (lf 548883) (lf 548883)) (node (lf 99517413499013) (lf 6715425576528734748700) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182403) (lf 981896877409255500) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497435301) (lf 747672311913824264) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (node (lf 1053944578930204810) (lf 102263037575208) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 5167996941) (lf 1080992560946430048) (lf 5167996941) (lf 5167996941)) (node (lf 8855504637150434525356) (lf 7969687075554907602964) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10182981059645083369476) (lf 136348771008632) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339638464533) (lf 8855355984270085161004) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530437) (lf 1130507970141470742) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800631) (lf 972865487422292000) (lf 8523800631) (lf 8523800631))) (node (node (lf 86322065875085) (lf 13422805064) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150619963546) (lf 981884782781349942) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245001371) (lf 1130525564609478712) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 8191210153817619808312) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 1409359877) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 8633995046589074866204) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893181635) (lf 981901273442500692) (lf 13893181635) (lf 13893181635)) (node (lf 62129454243941) (lf 8191237149027105013768) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 253959) (lf 3539327) (lf 253959) (lf 253959)) (node (lf 130303739125925) (lf 117654187327528) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097415308) (lf 1130485978969063432) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 110621361578709332299202606) (lf 7969741118750436147220) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10256777031044682629126) (lf 786472) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638441930775) (lf 94566456492076) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384979) (lf 1130534358689366042) (lf 14564384979) (lf 14564384979)) (node (lf 136905708437720) (lf 7453367401470543560740) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2080595991) (lf 119861129461846) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705583) (lf 8633995063081749282874) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701915) (lf 1130534362850115672) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 999906876395864132) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 1080949680932519964) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933166948361) (lf 8486484176279750525014) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642313) (lf 7010429357724455305228) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 139277) (lf 94567328481320) (lf 139277) (lf 139277)) (node (lf 3154468903) (lf 1117018059967332392) (lf 3154468903) (lf 3154468903)) (node (lf 7583948873) (lf 1130484879725854732) (lf 7583948873) (lf 7583948873)) (node (lf 132507124990128) (lf 7010456384819777716246) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 50029725442067) (lf 11543756844) (lf 50029725442067) (lf 50029725442067)) (node (lf 135801968320663) (lf 981883681256456244) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882133) (lf 1130511269615927332) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523735135) (lf 8781442903887011250214) (lf 8523735135) (lf 8523735135))) (node (node (lf 8191210140627843104918) (lf 16107044960) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685090993) (lf 1080966173606936634) (lf 12685090993) (lf 12685090993)) (node (lf 122610177917086) (lf 6493920521460625080328) (lf 122610177917086) (lf 122610177917086)) (lf 3227943))) (node (node (node (lf 1138699) (lf 3342687) (lf 1138699) (lf 1138699)) (node (lf 89464347826474012186542088) (lf 819754091852234792) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 58829979607107) (lf 1026940570264436826) (lf 58829979607107) (lf 58829979607107)) (node (lf 129207851638955) (lf 747674510937079820) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812111379) (lf 981886982677020730) (lf 1812111379) (lf 1812111379)) (node (lf 16174686353) (lf 7822239236948668891180) (lf 16174686353) (lf 16174686353)) (node (lf 14430150867) (lf 1130491477332590612) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 7969714100451206758426) (lf 2023651) (lf 2023651))) (node (node (lf 120409073901723) (lf 128655075131446) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622839) (lf 8855274924974350483510) (lf 16711622839) (lf 16711622839)) (node (lf 1117012018962530504) (lf 1130504672948715562) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3260675) (lf 7969786166841337839658) (lf 3260675) (lf 3260675))) (node (node (lf 15235063971) (lf 810733698323644444) (lf 15235063971) (lf 15235063971)) (node (lf 1728707) (lf 109959619280968) (lf 1728707) (lf 1728707)) (node (lf 15369789635) (lf 7969714090555602108424) (lf 15369789635) (lf 15369789635)) (lf 3260721)))) (node (node (node (node (lf 1204357) (lf 3244351) (lf 1204357) (lf 1204357)) (node (lf 810742502000967812) (lf 6863008536317934354460) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377215173) (lf 112158642536524) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074083391570215076) (lf 7969786148149640167432) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 6346382602072256233604) (lf 3359091) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 1026930672914726952) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849541) (lf 131949851967584) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856929871) (lf 7969714097152671875092) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 99516339626117) (lf 117658213859356) (lf 99516339626117) (lf 99516339626117)) (node (lf 1387137825643986964) (lf 8412670155297269645356) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510599237829) (lf 1130534358420930582) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130791) (lf 7969741127546529169444) (lf 16712130791) (lf 16712130791))) (node (node (lf 103914654638221) (lf 126457528238156) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107381) (lf 8855464076158700388406) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 1130514569895690302) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 8191237175415384080440) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 963856088607408156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503843523) (lf 1080980466318442580) (lf 15503843523) (lf 15503843523)) (node (lf 66528037642343) (lf 8191327221019652587528) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81605370723245044590002182) (lf 786443) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 1053962166686400552) (lf 103915460010125) (lf 103915460010125)) (node (lf 909391) (lf 1130494775062216712) (lf 909391) (lf 909391)) (node (lf 131957436268774) (lf 765693307493105684) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 100615985488019) (lf 16643981352) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091763) (lf 9150638997438796218412) (lf 105015777091763) (lf 105015777091763)) (node (lf 16577667287) (lf 1130500274231050272) (lf 16577667287) (lf 16577667287)) (node (lf 136905573990584) (lf 7969903257133114802212) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 6375596055) (lf 131955757547606) (lf 6375596055) (lf 6375596055)) (node (lf 11732696719070564040734) (lf 8855401027962940342330) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825364451415) (lf 5460866824533992112136) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244315) (lf 1071975465952804952) (lf 3244315) (lf 3244315)))) (node (node (node (lf 319495) (lf 3227993) (lf 319495) (lf 319495)) (node (lf 57727112241161) (lf 837764092583575592) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047028745) (lf 1080981565830070358) (lf 7047028745) (lf 7047028745)) (node (lf 108807456308923179341512744) (lf 8191020978444014092300) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3288604689) (lf 837764092583575559) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 126452293746728) (lf 7449468967) (lf 7449468967)) (node (lf 7584096329) (lf 1130493675819008012) (lf 7584096329) (lf 7584096329)) (node (lf 974931) (lf 6789149499130388987926) (lf 974931) (lf 974931))) (node (node (lf 85231410240267290920763402) (lf 126455917625396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076626847213796245654) (lf 1053941275965521972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 137999715991588) (lf 53332287332425) (lf 53332287332425)) (node (lf 1040505) (lf 7969822193439333613606) (lf 1040505) (lf 1040505))) (node (node (lf 10625756950164884652048) (lf 131956697071716) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 104466222612656) (lf 918844283602698312) (lf 104466222612656) (lf 104466222612656)) (node (lf 53332690018337) (lf 666607518621007880) (lf 53332690018337) (lf 53332690018337)) (lf 3408169))) (node (node (node (lf 614411) (lf 3424613) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 981884780365135912) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 8855491117547673960538) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224435015574619766954) (lf 7231952416195958210572) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 12013707411) (lf 109957605818379) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 8855256905078282829868) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 1130500273425743892) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 8191210137324945391642) (lf 2056403) (lf 2056403))) (node (node (lf 8043618172539944263818) (lf 119859250413626) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638576050203) (lf 8043699250522946633782) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354006221000) (lf 1130522265135022122) (lf 136354006221000) (lf 136354006221000)) (node (lf 3416479) (lf 999892582744703018) (lf 3416479) (lf 3416479))) (node (node (lf 12013887651) (lf 981870486713860124) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 1026930674659786824) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 6493992579054663139336) (lf 15504007331) (lf 15504007331)) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p40323 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15411181f11ae6095412d8cd31fb63642059d05101652396025806c81671d0c47288e3016641fc6c28741018607540e881cd038e36ec68f8d3701f241345885081916a227a83fc7450e8241f60428296a0b303cc07c90589fef021c7fb507b8f6e07bc83cc23720eb1dec3ed50518e861d0482840b78e861d0453480b720a307540e68dbb1a6e2bce2c28b10850b011c03640b7a0a20a1468f874114e21d1452f88d71672361414188d30166239c3a587430e021bb45798d9b016e0f2419990750306007c01580fd0446341c1968d61062e296a83acd4b030a34dc07c81350f5e1db43e4905781c2076a828c8d70e8a297c3a18a6913ea05fc8284af38e8229c43a28a5f11ae2ce46c2828311a6235405983d307a2352c6c880df20ca12e482b42858e8229c43a28a5f11ae2ce46c28283050a234c46a874314d202cc3a5874903a2419c69b815915e627d46a581a7034a03ec83a83e720ef0d140a3507583a21d1407483c9019a0ccc1a884b91ae608dc07090718fb602fc3bd87a2a0cf1d143a1906695e7235c59c8af31b092ce63a28741052d2bce3a28a5f0e8229c414180b684531d0c2eb40b791a6235405983d520ba3642059c745016e02e40d680b31a6e06dc68f822920e20f243f8833306a21db46b987d5046e41ac0f48d8511ae0a4a114d06f1a9602cc69b81b71a3e0f4c6cd81ad11ce2ce483a8229028e0d446b9824f04b6358466980551fc908a63a587010dda2bcc1968221844200841144af38e961d143a187010dda2bca83ac1b71a3e1d2c3a287430e021bb400f802b01f6088c579cd61065e082c579815b15dd02ce8378d4b035a02cc05688e716721d143a1808302fe060c0c881850326007c01580f31a0e33c401e808f0f221e4c3b887750fe61eac83882231ac2082c089507388d201ca838d06f1a9602e405683d505d23642837c1ad0e8a1d0c0d781b11a6e347c836c08320cd41ae05c80b720d307bc11b50678206060a832c2e920c702fc830c7f120bf22bc3cd505d8e861d0407182e90fe21db43cd80bf09762c4282bc74301be0ba43f8876d0f3602fc58985d71b75413669b8d4b16822c4c03d87450e861d042c28b2d16120a0c0b087bd0ee21e7407080be968306140c381891a0e33c459fc04f013d2c4e3a1874109822c466128db294c31d7c53a48e791ce2cbc5308cd3125e2c4c6cd83d11b22095c1318b109663299c6b04a6194c201b2597c7451633030c1e44b1384ce096c588cd611ae6299e0f8824291cf1d1c37e86ed14ce239c6698a6100e611a430c48e791ce1bd43768dbd0e720d0c6b9825f125d29863a386fd0dda012c026861e91d3013403848e794ce1d1c37e86ed0c3223a45898a610daa239a530cdbd0dda1d1c37e861908c62982473c7430e822c444738b3d165e106c208904d162d2c4e6de865d125d23a637e86ed0e8e186c30c805911d22c4c6de87470daa117c5a08cd30da23f7c6c848e991d21d0c5988741167e106c2088b1894cf1bd43768db714ce415c39b8dbd08b62c4a82dc023005e087a82cd0551a6d415e3a387430e821bf437a86ed0c321cdc20d8411167e2cc44748b199632413624784731b65299e6db8a67068a413282ac7450e86413e041818294cf413c6db87430dfe1bf437a8d1f1b7a18d4533854f20a70754594c4cd0bad299e3a18a670a6636ec0ea84cd0bb5299e594864714cd41460ac8d36a09f36dc1a1904d9b361ccc6de504b8dfa1bd431a44198e1e10642d58526a07b40f4409504983f607f438450478e1615d439b47ff91661ffa822c71106020cb2821c7230e160ddc39d50419ff600c281fc0510445202645a8808a07b22d43fe48a389de1442432c8a30dd1213e456884e8f8f219445a87c6a077042438450398e161ce23c0c78110ca161a81bc055044540d64269033916a2192818c70b0e6d40be3748867115a228a42bc535109a22d442b502d8e8a0e541cb830f05292ce65998763167120064568800a0570bdc066502989e21622813c2010529409637e86ef1fa51dae1d4875489eb13bc27a8409003620a4457876aa0471c3430c874f0a4d298632b865914c14086276850e9f13007c016842c9d133a241528f88a03f07d40f99010a03b404480dc08503e60a52159c1f305660a4a614c4cd185140662a4854302193f6e076806c98570fd47ed4c298a763fb2612c087098e0fd42484c219842309431b864b185130966158639184d30866128c230c7e308280bc1270056089280ac2eb20271f5445787f087331d141d08398a0231d141cc500f899a074c806c5490ba5206e457881aa0170e9c3aa5009818a032c0f35007888e1c94222500581d601ba801c8970f6940061cf830306553ffe0e485d69ffb03240184ffb83ea07dc3844ff9898e11127fbc4c909213fd639085d09fe70ca40934ff18e6e1c7c390844c9fdf13440664fed8392174a39ec71f0e793fae25d84e49fd303ac7f3c1c503cd3f96075806c9fc703ac234806e90db22bc4364fe181f604a239fc70b0e7d3f7e07680709fbb22bc4204fdb810e131c2444fd99996161466745d58392079a2e8c5d5019617427ebc21d042a00c27eac5af075e1d527e9c3a91fa316bc3aa4fcf83f20a4a43ec8b310f93f36239858a9f9718c47e24fc9821605f27e3c4fb09fa00c27e2c1f904953f0e2da84f10b0d) (ReplayFast.packedGroup 6 0x43141e48333046e1f5c455879f019a12e405f50c5816642ac1578d8505ae01f402f81d503a236ec68f8b13017e1e7c3ba87d720d20ce41e88d9aa17742ac84a8d9107aa352c0b280d921730a14669509582a635cc855808101660a743a587470e8a1d0417182c5053600ac8478d3700f64254071908aa12b42ac040816509722c4c06681d51b75422e168805f20c9054e855816501660a7415a82b900a236146c8807d059e054c0d681d503a2071c6dd8d1f1a962c4c02e80df212a35cc8459064a12b054c0d690ab01660ad46c2807d0572364416781d51b762c4c0e88d1f00ba071c6a580df017e1e7c3ba87b3039a34dc07c81f104860ccc09a4153a15602cc15c8d91056a3614167807d053a1d1484a8185213a34dc862815307920d4468f805d036e41720a9c15321720f4c6a550b9a15602cc15c8d91056a36146b9805f218a0b3c03e829d20de41720a9cd9b215602cc15c8d912172334c15a8d851ae607bc02f90c5212a0a740a9504da09a1f520a9c185213a34dc167807d21761db43f1828702a64172862d0ab01660ae46c8805102ca43146b9908b84ae422a862d0ab01660ae46c881f104860d0c6cd826d2172334a861c1b70269425685590951a96430469b9093066602cc15c8d912172334c06d805b056a3614167807d0102059414e83d31b3609b485d80cd0eda12e43ea906520d206dc6b983511a3d43060c9909ca17709b406d90baa17f00dc03150b9a156014485c50b7866642da85ec7d50eda42ee3f882e8a173059403650b785d2404c11b50b3915e1f5284ac1d9215602cc15c8d91056a361402881650e960f9c84a908aa15742ac06390b6a15733c405990b107aa352c06980790e961d248598d85215642dc0ea81d1039a36ec68f8d37034e062407c805d162641bc3a09079017e0b5c6b98243066604d43d787b10eda1dc43e487bd03ba05840af85b70506295285bc0b321620f546a58cf1053a42dc0c28189213a34da85bc0d320de01e40ed87cb0ee21e440478033006a3f6c66950ab8e961d1c05990b30596361467890b107aa352c069906f00f2059401581f1211e35cc69b805f05ae06248538cf1016642c41ea8d4b0056423c69b8189216636143a58747059607c46b982d700be00bc069906f00f21d0c3a080cb03aa07442488dbb1a3e36cc58980f90b0a42aa85ac8b10f7942ce05990b10e8a1d04156829b004200ac0fc8d73211e358405990b107aa1d2c38086ed07a2366c195824f19e2352c3a587491a6e069c0c489f7062e049c68350b18e961d1c84fc7450e820b24166827b810a09ea0b2c0b30e961d1c3a2874101820bc40b282c920af0b3413dc1f30535059605982f11b222cbc06280c1053a1d2c3a187410132039c072848d1a960f9c6698db320de0d0c02d807f1ae60b4412b905c816741fc6c280b304f60f546c882a119e2039c83f8d8504f60f546c880b3054233c4040829f1ac2014404f81931a6e0614059907f1b0a09ec1ea8d91054233c4040829f1ac2014404f819b1a0e0b3c03e80f7213e059468f805d036e415c09a87b30eea1e7c05f90afa15a12ec6d94165816641fc6c2827b07aa36441508cf101020a7c6b08051013e028c0b290ad1b6616146dd85490e861742856c7430e8230920b2c7430e82059458850ab82c225fe05f88398f7a1de6458879c82cb36441508cf10336341c07b849300fa1d0c3a084bb12fe20e43bc87c102ca09fc4e5497f80fa1d143a1847d04fe25fa854c1610f7a1f043b887790f3a20e405f800f08f1427e13d83d501c6364282bc27b038e1d1419983c884f702cc83f8d851a9641bc82b80c303aa07440e68dbb1a3e34dc5898b4101c209ea84bc7c1112e20e213dc0f900ba01f43a287430e8241e405f827b04fa2f540af8bc30f7616dc3b690898f92077283cc0f900ba425a82bcd4b21121d2c82b909f07cd416683c87a2a0af41fc6c290892126415c1a88d7305ae07bc02f83331a9641bc6cd874b20b2033c1f381db01da1f24669876d04b61f5411b5059a0fe361405988cb2126415c1a88d7305ae017c6a5906f00fa416485348cb8e961d243a287410102020c0d388d104fe232a853c0cd097242960ed90a3817e428682f87c8a0b303846a55057a112424c1998d4b20de1d2c68f805d07ce416409a87af0eda1f2482b909f830a427469b8b41031203a4678509d8e8a1d0c84dc08302fd2d065a08189010233c2849c745079142261e9908907a23642844d07f1b0a02cc14f8d61054233c40288081059e1d143a18d4b20de424c6699095030a027c0618b2f02fe0ccc1a283431a6e347c6b980f903de422284ac05b01be41bc167807d212a07540e881cd1b76347c69b8b13213303e405f90978f361e743cf876d0ee21dd43e487bd0f6607740b085b5026d4256167807d0e8a0f241a184d71ae5424e028909181ca01b2847c1cd20a9423607d814689af095c06f906f00be076c3e487cd0f9e1db43ba87790f361e1c3fb80bf00d6135c177508b80da334a844c05f04ae04d411b90878f6a225c3ec508581b6420e09a806320a31ebc826c8af0f05239e3e580b791621ea2059c7450166413405b8373079102de82683d11b2202cc05b88e70e8a08846b0824d1ae60d0c1e4504d816e239c6cd904d044235841348dbca09b366c05b88e70e961c04376832b065a)) (q (ReplayFast.packedGroup 6 0x1d2c38086ed20aa42740c8801f005606140f2832d00da087c6c38cbd04da24ba6c3c0d5007e42ac04782e90f22205645887f2862f02cc16d807d02ca1204858874b0e8a1c043768ce520de071c1e4833306a2344c6c38d8d218e131415188151aa234a40f89055213a064400f83169b0f344c02e82db00fa1d1c3a186d901ae12fc6c38d2921a203e405f879f0eea1ecc09e90db8a6217426c3cd870e961c043769055213a064400f802b03ca0cb4036821f1986354413390daa18f344c6c382db00fa1d2c38086ed1b1a131440a8d2920aa42740c8801f00560794196806d043e330c6a88267125d20560df805d01f2205486350e3809201b2863c1bf165b017409a48158f661dd43cf80d7017d1206858907f0e961d243a287430e820d0c1e98b2f0792090c06380cb035a07540e68021005e07a40f881a70922120440a8d3f1a5233946a88d751b1a362c0c485850546284240ac05d20a62054596829f0542337a40ac05d1ab2431c40a50538e961d240d3874319c6353c6938d3d1afa360415281890b0a2842240c1d1018e41fc8298d1082cb05940f8877f0e961204870c1c707cd437e86c80be8fc71f8c05f50dd91561eca86dc741127624f434e8940a1b31ecc865c8ab0f3d1f8e3d0900302691206547816503e20144040815301661d2c3a283c9019a0f9c1a890c109020a743b887e3048a432c86c8d871b1e10ec13980711985436625c843b00e242e402e90d785aa038c86ac0bf0d9e0bb63d182ed0ef71dec3fc50d39a5634a4136806d1971432e868806d217206dc695826d197142e668a826d196d1f8e3a387450e861d043f190cf21a233fc26486d9217206dc68c86cf0cce2f4c0ad8c7ea1731d0469886cf0cce2b8267fca851a6606fc6844a85836e06ec68d47e38e861d043f18d291aea30942668d8b219636323f1c7710972038c006c2d50e861d0417490650fe2003402e876d1a221f8c612828914b7199c68c477180f601f4693448183e201443a587010dda421418bc32d043d0596040815301661d2c3a387450e021bb41628165150a0f24199834306a20cac54783e7019a430485c90850ee2120452d8cff062e35dc68a8d871a560b6c8694cff99fe33cc67a82d521a706dc03d84b900ba203e07190648903348c40784808ee31d1c86986d90ee1434e40790cf053e434669481b71a25433e69381b71a21203e68681b71a451dc63a58747058a0f9c84287010dda0cac40787711a46120603d8480901f34a46a88d131b0e33fc07c880ea10b02040cd8b3e901f017418b836f026a4314407477181020a7c6938d111aee017407c8771013e00cc023908519811dc63a0819b19fa0c5c4b089630d3a2592240c4b90e961d1c16280810e021bfc6a88d0d1a46353c02e80f9219e028c04f8493033604347fe83e9090204d46ac87b10cce1dc441a847aa19f01740198047210a32f2862c8af0f5d42e63a283c90686431402390b8a19b34ac1308d28a197199c2c28abea133017484c50c980ba00e406c909780c6417e05f905f0f052a160b28a84a0df1d2c1f34a85838e1d2c1f3877f8686090a0b2c74b0e8e02040a982c501661d0c3a08021005600bc847877f218a030c06581ad03aa071c051809f0922124c0c2816503a22a120b2c02b211e07a4010874b0e8e054c162807d05b641bc02e8165218e34a46c68d8b01f213142c2866708fa425c0b047c1912e1f02863c263053e2cb40368cca965b0b6c03e87430e82130c3338b2d05121f943b8879d017e037c69085851a8d05966a88d231a7235746ac80f901be0592862c74507920d0c547806d217342ac6a88d5304da32f2855d0ab1986099c6c350ab84c60984662506f8e961d1c0a982c50e8a414c1e4834306a2345468982611a19414e015908f005e1d0c3a080cb03aa07442488d131a1a342468c8d1b053e199c2c28b2c950b414c688477f80421d2c3a3808102a60b1405987010dda1dfc1a182410656238c5428a6f1a9e35dc547809f07ce066c67e831712612a3e3a580e707cd2a163a3874115b22b9435186d915c129be3a2827f152e1aa454748e38e8229c453a86a914dd1dfe015908f005e00843a587470102054c162822b0e8a1d0c3a083b1165e0f24051809f019606b40ea81d1038e124c0c2849107ce0d943bf8d131a22342c68d8d0d1a12346416a807d01be13142c2829f11c641923bfc74b0e8e0b143a0805d20a62054333877f1509205616d807d1b1635646a28daf053e037c26290648eff1d143a187410cce29c45488abf15ca0bfc38b833d10161dfc40a83830b0a357414f8d8ca0a734f46ba8d271b0235f406f82d500f603e40b2c4c50b0a42a20a9c7450e82414a059c74b0e8e1d143a080b3215602040a9909502ca0b14829c1f90535059684a90ab010202cc3a287430e82059482983c905e6032c0ea81cd048636ec69b802f092236cc2c28ac10ec22b12829d09507aa352c83783511a3e0ccc02e90b9026a1ebc3b687c901c21d0c0f085e320a636ea85dc18503b542e607980f9211e34da0b2c15307a2366c6b090ab02ca099c85c509582a6358485581651ae6425412890b8a12b054c6b08d7303d6017c059829d0e8a425405680b9035a41bc6a583d51b2242dc1e4509582a635846b981eb00be42ac040816501661d1484a8d91055e361403e82d72176) (q (ReplayFast.packedGroup 6 0x29a4538910908ea43f285ec025005a1d0c3a080cb092200ac168822b00be1c0437f81690ee2043408c821f226e29a4538910908ea42f246ac02d004a00ac3bc83d3222641ac168822b00be41fc3a187410e8a0f241b9821f226e29a453888d520ca12e423a86c50d82124431186c7217b43f46be506b87a60b4483f874b0e921d0c3a281ad015a238c1e48333068a0dcc744808320aa05fc015801f01fa06ac10f9091226e42f483547798eda06b43bc911120aa007c7f2876d0ef244440d6905501fa007c04187430e8a05fc3a58749221d44666a281b11a3144460d69111003e0f4c83b8e88a2233f947448345165e01b2887d09103551de63a0877914e22cee12b91448ef31db40d680b305a208ac02f907f0e861d043a283d311c6199c59d8e8920aa00ac00f83c906e6087c89b87789d13444468481af1a152cee3b681ad0e8a449a471c1ad1a7a06bc0d88d27167a34423bcc8e314ea188c34e8c2521f91db6171876c8d63017c3d087d9017e1ac411f4775817e1de43f2476d8166439c02f82d52266037c3ba84bf223201fc05f879b0eda1fc44208b3a9ab744d48878ce29677037c87380b305aa05943a386fd0dea1bb46ad806d00e62cbc072846521621b6431a86190d9e0dcc83f8b3b05de088489a824d19bd356e02390b1009a012c06f816501661d1c37e86f50d9e1b648a5844f08ce139c27186350bce125459d8e891ab5452e01181650dfa1bd403a80c50c6a111a88cc775226602cc873805f05aa05943a18741184a452c03a807301ca012c675911900f2361a8a5c7410e86309437e86f508ce18d46d88dad04b218942f38ac8917307542eb4775816612fc05990e722661dd406f88b9198201f4537914584b2334245cc7450e82021414b829b053a42c415a802b226e423c845807b19711dd612b874111721dd44a086ad1275450e3a18741184a35f23bac25701be017c16a8741017e1e6c3cf876d0eea1e0c3eb8063128224ec00386a9047129be02f82d5017e1e7c3ba87d70f361db43f8874121d6422c3118a6f228544ce87380b30e861d0489983d3222632ec12b9145229330946a2514580be0b5403f84c3017e1e6c3cf876d0eea1fc43eb91451a7a451e04287450e820a5c14e908aa28b017c16a87410cce43ac8a1cae50d460bba8a0c0bf219641a289fc8ab0fad44f609a8d10a277036c06a8cb2a23344646ac51398dfa1bd431a88e2a26f093412b8cbca26b0a941508d4ea2670f4c02f82d5226601b407290b119ba41fc03c8d87054234f2899c74b0e92007c023804b0092423c8588cdd034e34e467b8d2103160a9412689f4a2631f34897c8ab0f0d44b63a18741184a332a895c05f04ae42fa873c74521ce44a60e89127868a0f22873c16500ee447c6879127036244aa03bc7450e8201dc03d807d1a4a358c0e690e6a23f033c88f5127a24e0594687805d0166449416a80bf0f361e7c3b687750f921ecc8948d63222e44ae1e98d3aa22f445c02e87430e8204dc29881e10ba235bc2da85bb190230943338d6ca2531d143a08085052e0a6c858802103e635341319091197d449e0b28d0f00ba02cc89282d50e8a1d048948d63010a0a5c14d910d053a00ac69d908f01be06c4692807b224e4422894c1651a1e0174059912505aa01f41e98d3b01be06c405f879b0eda1fc417791278d9635c2892c7430e82130c891cc251ad9448602e80bf21b204f288fc0db01aa32fc1428ce0a22f03cc07c9116a23b038c05f511b916a204a88cc29d053e41fc6be5117a11e349288ac0cb0791444e06f80db197544460d881b71a4120563f2881505d5443e14f8cde974f1d045d48ba70d462e82886c7450e021bd40e383d306be0f22885c8b10f21442683182eaa20f0ccc83450818dd2420443d51058eae3202881c051013d440645887e4a197432c3eb50ff80be43aa874c4cd21d143f66b68ccb21d6036c80a50fb835e062487cc0bf012243de3cd88af0f1d2f460408047013d2f363a2874117a21a745e650f58e961d24023804903511df605f877d0f4943ce3cf80bea1e3074459e874507920ccc17787f10eda1e6c3ea80bf047a056c69250ef8992176a876c1e9053543ae0f78238a1d31d0c80650e7a0aa433e015829aa157430469f50678e861d042618b43984a362a59ec08320cd2cee3a08b3b167a1aa45a1448180fa0a8406a800c862f125c4d0416582ca42c483f80b30e961d1438086ed09020c5c6ba8ce31aee0b5403c80d520de071c1e4833306a2344454984bf0fc6433c82a909d032242ac00f802b065a0a9410f8d4e8fc701743f14a9381e603e48478d26862f02cc0b284810e960c5c1f34955984a34c236bc0f90fc50c5e18b80b302ca120485887470e8a1d040e383c906a21b5c6738955053e337c36c86cf21ca32cc1368ae104fe2a4a872c0eb11c9435e02e80db04da02fc3cd879f0eda1dd43c187b321ab018c00281349b0f038c25f90d485db0bb405f49558e8e1b6436789548daf1d1c3a082a11b0e1b5c68a90b904c203ac4728d0c9b0f0a8416d807d00ba361c0db90d3897e435a866c7750f6604d2863c06d0092012c67c4d878e961c0437690c71a56415484e8191003e00ac0c281e5065a01b410f8d871aa5431e85590c704da433465c8d2301d6012c86950c78e8e1d0436bca7114ea1a7436b8a72a157) (ReplayFast.packedGroup 6 0x1e8c14387eb90ea1faa13dc7410e8a354413d8d74a30f461c69b516d83e645b28c3c37f1b0946162488d8a905b22ac416518381f62cea8c0c0810e821d141578296a2ff43dc05f517d83e6087a8bdc79d017d20e61bf80bf1072057a7eec0bf09ce3f743cd51798b82044a829c0d901a234ec8298ce0a2ef03dc07a8d25167a343a8bacd7506fe36228b9c08502a545c62088fd6a2df06140c48b6519cd45b63a08745010a0ab414c516ba262076a3bfc1f10efd45a602d80d1011e01948b3d12f0f25459607c8134a2c70dfc14351618ece2fda2c4c4f10b6a16228afc5b51919457603e8286a2a31af43a386d4a23f020c3a587490e861d1400f805500a206040c181c30355272e3a587470e821d1414d82ca902705fc40989ca96b3016c06c81b103b604d44f5d0dd0f99272e37a86ed0e8227b43af89ea92c305fc8a8874b16b234a44e58961197209b412b8d2b1a4a0d0c1f1496196b234a44b08cf50e8e1d0488f8d370db21b3c4f449cb92c233d44e58cb9194b01247f249cb96b234a44e5915096b3258467a914d22a232e45ac83d1194943c629885d11a652d660bf87010dea1d045ac835d06ee260a5acd15116b205fc8a883471949424e42588250f31329669582731a691e5e3f588750f2d2d9604080e90572440a5afc3d51a511df63be884a96b3349412f8d3492c305fc4b0881386ee204a4c1d0f113d925860bf810f1306454437686f50e8234ac4b0836d13d71ce44f549618e8225824c1c74b0dda1c041b9832c8fc3200c44e87e0870706ac0c0417f8706260c0bf49cb84e234d24c1c74112ee0ed44f648178186438a3aec2631a450e0e3a28741130505fe3a0874513061d044bb83830e961bb43a187010e8a05fc40b8d2d1b260f8404181c30eba060c07e832c916f071c1e44819838e0f543a586ed0e0241ac84790c1065a00ac00f90b1043d205e84981cd03a234ac684833914ce34920bfc74502fe0f240bf81cd03aa272c699417f902e0e0c69688b71b120f745ac80830e861d140c1881902fd2d660e789cb1b4520663a587490056007c07e8819043d22de041874b0e861d1c3a0874505c60f8c0e18183218200ac00f821f05360b2240cc2b90355205e1bc8813a2ba1d04878480da1ce35921c1d1510e961bb4380838306560cbc406906b07a2348c69482651a692036380874b0dda0cbc8a887430e8a34b46aa808301fa060482a811f018601b4663826b1b490e0e1c1875da2a21d041b389608707457438b82ff22a21bb437e87470e821d7c3ae83831026205c45a88ad0ffa203418c833d0416094c12688190c36329240cc6ed0dea1ce46d283d11b1d1d768ae871705fe454437e86f50e820e0c40b8819115a209c40688b7067a08ac1198b5916ca1d7434c863496b31d0c3a08b590b6e2d7a8aec74113d9272e3a1874113da272c2db89d4a2a31d048a88ae4a2b71e8c05f51599a5a2cf468b515787aa42c28aacd0920d633ca8a9cd15167a34aa8a8c7631595453e17e831aa29b03b4871514b853635e28a2c6cf17a544e602f87410e8a41a411b90ed1a4d44d617e8318a267367c2618da69673020c59c50f18ebe27aa870c1cd079142160f48298a0a7070c8604b3d83962cf2469c0830e861d1446948d781061d0c3a28035006e33a468088d381fa065c0c047a981ce42122e0c7a911621e12130c2e304c202cc0b285c122711de669386671a611706171826102ca170412a826f1ae11706171826102ca1de46b482591b3109863bc82e3226617041308d69049a095c6a988d319890986171825504c209b46a68cbf11a7012c829480f9fb232e22e0d07f21c21bd4380874507921de4899835f167a1dc4888874b05c60f9c3a1874114ea297c53488d711a6203c36286c1019a188c36380cf03ca43c44fa85d70b820564699480f8972134440785c382b6170c699513385c61d1c3a086310dba1afa894c7470e82134453850e18ef20b8c3a590e0a2230b3c1688d62967f13442eb477985c61de4873892f222244a459f8343223e32fc1388d70a23f01248294b3f8ef20b8c873892f222244a41e991271d1241fc3b887430e821d141e480cb03aa1b043638b3f1a1e358c88f8d6f00ba0b3c17691238982448a59fc2e3048600840f89053167e33441318d5ea2530f4c3a587490e8a06948948343165e0f2412180c70042027c46a8918a2531d2c3a481a51a76349467d81871231449e3a29128a2230b8c8738745039a423c1e4802b003e0d0c1b99053197e087c85ec2631a9941de0728bd0a0d703f48474b3f84ca09c465f8cbd03e2443a4a5c0c3018e2cfa46ac8d51296335c0c38cda929706340c48cf491ab33dc690818b19b91de646a877905c6414c00f908f125e09344a550538e8e1d0403680c514e31b74360494b8e8a251c3a1894b009643d4691815912312356835877907a641fc3a587492226235400f908f0ee2414c5388257226e32ec0288055034e32cc65a818d12312cee0e8907691ab41fc46a908f0ee21de41e9911320d6414c59d8a70a0a7330412b892e94e30b4402f8741211612e436286c10c461b1c80a90ea91ab1de41e9911320d60b44115805f20fe1d0c38087410dfe00ac012802d11aa030c06581d103aa1b1436084910c461b1c85e81cd013e1dc4086910f226e29c4829510f8652087a538c7430e82)))) (q (q (ReplayFast.packedGroup 6 0x47146b18b3905360a74015802f030212440c28d6d00fe470482981db16b21f3c8bb889719f61e54469808f19c133de8b991cd21da12f467b50ed80fa01fc8a14cf7a2e6070c0e681ad00b633dc6bc8d3d01b243b48c680bea1db45cc065874105c243b46c2518da352070c8b98d3d01b2092c8e94cf781ba092c8d481cd035a016c67b800511ae04d416c90de99ef037412591a9039a06b4063805b0e861d1467b8181005603cc09a87b5112e1e8405f82d905b609143188da6a23f0b641678d8899ef07340d680cb00b61d0488f80dd19ee02fc16c82db21da369a67bc24b2352070c0d6805b0f361e7c45788ab0f921ecc09a80f5232a33744698cf6a23f06140a88813038607340d6805b0e961d2404480d10356475414e827d054602fc3cd88af0f9246341f081f1223e443a8eac0d1049646a40e681ad0196016c04791690f261e4422788ab11621ecc3ce813b017e14c416c82db1b4e18c422551cda2e6092c8d481c3039e07340d6805b1b46351c6c080d900fa0b648e680bf23a71e6c3cf88af11561f243d99194a39b073c3a18741239d092e8d484710386073c0e681ad0e861d04199824b1ade368c6a391731b0201f416c8a671aba473486491cfa39e47466128daea39f032c3a084c321da36ea8e6c24b039e0ccc2388d6f14ce35741358db8a397199c6d7424b88e2070c0e681ad0196031c02d87430e821d1412590531ad634ec89191c1238a358c59c829b053a00ac01781f3030212446a681851ada01fc8e388b10f22023c67091811aca0b4c8e4c26320c9471e3e581daa38b11c48e09123039a35ac82981ad00b601f416c80bf0f3622bc3c18d712387117c03251c1806a00dc67088d319f546fe02d803b08b20192891c7430e82448a125c4bd049546f61708d84a377037405f51b19af20cdc6bb424b8666092c8d88a6723731d0c3a08c251ab146de8b98a671a9d46c612591b0a36b1d0c3a091b3984a367a8d8d173066646a40e181cd035a032c06387430e82090c01784911a8a367c6be807d05b243241358db0849745cc19991a902a2204c0e181cd035a01fc12586671af234f41708a672357353c864826b1b05092e19991ab2362092c3188b3186662cc2125c0cb0e82092c36281f11ac146c603f91732352070c0e681ad01961d048768da71a96361416c90c8a357090c12481f10c6235841358dbca35311c40a88813167a343c8b98d11215a34643338d1f233b032c8c7c74121db18c436250bb8bc6139a53fc1ad235111c60a888130386073c0e68b3d035a032c063805b0e861c0437a87410e8a08ac1b190bb14fe342c68b8d1b01b20b748cc91ab233a463c05f8cd90f361e743cf8035115e22c4455878f0ede1f5c87682511a1a45b468881ef08e208fc0c08623030a1b140478d1f04fe1d6c5bc50ed818e1d043a29069046e43b468851ab839a070c8c5c74b07c529fe0e1806114fe462c06c91131a7d462e53f90bb02a2204c0e181cf035a032c02d91ab04ae094469f827b2316225c3da87cf232946ae85d81ad23560b7484151ad818e1d043a29069046e465e8768d3ca107016c86a88750fb608dc00a8007210529fe85d81cf035a031c02d87410e8a465c8d582dd235a29fc86a88750fb641a411b91afa1da360286ac05b0f161edc86a51ada32e46ac16e90bb038606b402d80d901a23374469918119ee34f407a9069210e04d253fd19723560b7485d81ad0196016c3a08a7f112e1e843ec8237047a004c31180bf0d8a2a262628b1294ff465c8d590bb167a073438086f504560d8c53f91ad235e2a22865d0cb047946be85d8b3d039a1c0437a822b06c6070c06587410eb616fc2db8d4b0d8a352422f8b8d087a2dea53fd19721762cf40e687010dea08ac1b1874314fd46ae85d8b3d039a1c0437a822b06c6070c0e781ad018e016c3a1874511ae350c6d180d900c61e0c3c38789115e22ac44b87af0f9a46b409a813b172e03cc2dd91aaa35b1f3c3da81ad018e016c3a18745026a04ec07985b5235706040c281dca32f070c128825f2342465c8d38d5ea3531d6c1df51a7a2da360a8d2c0bf077e1e848d1c897104134e669e916d1a71468606c8d48a32f42ec0a888130386073c0d680cb00b6462c44b87b50f9e35248cac1ad018e016c3a18745026a076c0799196a177073485d833b232a467e12f8da4a14302fc85081e0a177070c0e6874b07c62cf48c78cd9006a073c68d9199039a345c16e81c31a1603640d6805b233a02fc3ce88b10ede1e6c45787c90f061e3c0a88813018e1d0c3a28063045a11c485d818088e32cf40e18d0b0196031c3a18741005a03cc07e8491003633cc68c8471031a02428c7cb3d039e346c8cc81cd1a2e0b740e18d0b01b206b402d919d017e1e6c45787c90f06234c679803700c60944686918f16c9467603e80791a22466e8c08cd8a3331d0c3a084c1184a34628cac1c3039a031c02d87430e821d1419d88d71a86036403187830f0a22bc458879b0f22465405a82d105ae36246bc8b3923020a6c14e8ce90056023c8cbc185030146560e681c31a8603640e78da3035a016c3a18741184a367c03f84c1017d464e25e80bea323362419d8d12a31f06140e18b3d035a076c685518d835a076c69c518b85ae07bc03e87410f421f6405f823f0c461aac3628b131b7546263a290e09aa3) (q (ReplayFast.packedGroup 6 0x45924b3cda3221a351a3c3c25f1b71135e19d82dd09ad1dce14e828689af072407c81ad00b61d0c2e88531027a1ed444b87d9235a135612f8d4888e334cc0e48d2084771d145bc85b716e108b603b8d3b039235bc8918133221a35ac1258d2500f606b406580c700b61d043a2822d1ae61b04363823b1ac60a5c14e82f31aca036c16982ec8477092c692813300ee34ec8868d6b06fe0b640658741045a35cc36086c7039235bc89187010dea0d8c3a281e3047635941ee8d69066e259a11dc24b1a4a01ec0d680c3018e016c06d82ed053a0a8414f8ce122063532116c0771a7607246b78133221a35ac1258d250e8a1d6c1168d6306fe261a116c0771a7607246b78133221a35ac3ad82e122461c0437a83630496349403d81ad0196031c02d87430e821d1414d8297005e07cc14e84911a9a35b42c28b97066e35a41ee8d6501b6472203bc24b035a032c063805b0e961d243a187410e8a076406c8b9503aa08b46928d6f224608ec1e88d6908e235cc03b8d63053646048b6802f19c2069c6a684910312099c6b6858513fd01de03b82db017e1e6c3cf88af11561f243d9911688e335bc06580c70e821d1436082f31ae20a5c1398d630bc629ac546827f159508ee5ca822d03b2032c3a387411aca41bc53890e6845b075406c824b035a032c063805b0e861d0411d847120f213543e687cf1156225c3b987870f661f5c3d087f709ae018c12b822f045a34a46c6807b01f202fc00d84c107d2461226bc0d9035a016c0018005026e135c12b822f2326363226bc53101b2032c02d806b089e135c13d82d721d61a96311844a89af00d40038003006603640d680cb00b61d041688cfb05de02fc11c81850d8e1a9436084d689ab11c40ea80d9035a016c0f081db030a13543d787b5115e225c3c187f10f421f6467a80630066000c003803519f6178c6c64cfb835a032c06180c70e820b4417482ef017e08e414e86c70d4a027c3608cf099eb095c562c25f1b1d13560d680d903c211c40ea824b00b61d0c26a82571a52363407c81370b6a16ec4e744d5835a03640ed818503c241e43a581d908e20f9c0ea824b00b633d403d80f919f604dc3fa87f9158a22ac43a8d8d0f0e1e8c168806b09aa02fa67acd231a662b1409b80f301ea33d47f9c0551fe541e63a2847101b2092c0d680c700b61d041288ce70f061e1c45788ab0f5e1f343fa81e103b633ec69482d105d20a7414f82971a4d33ee0c281d5035a03e40c38189026e2b146c68ced1a0a0b44174829d12952b163a185b50b762b12238c23b0672075406c81ad07a2365c2388d5319ce1e1c45587cd11a7178c0f04471849634ac03d80d9035a016c8b6916f1aee41e416b91928477036412581ad21da11c411d8d291a4645b469382d72106096c1e88d2a88e306b487680d900b601ec07c916516b21ebc3da8185031222bc44b87830f421f6467388d307a211c2673c05b04a200e4031447181b206b42388cdf19ce45b412d8ce305ae420a238cb6508e2096c6a94b9581b2092c0d6805b22ee33ec8768b951a5a362407c916516b21ebc0c28189115e46a4674878300ca2d9401c8d54972b06b48bb8cfb01b20764063805b0e961d043a282dd2106094412f8b95052e473407c916516b21ecc0c281891156207c1f183bb06fe338c5b28d4ea39b092c69a4b9599f606b48bb80d905ba420c12890ed02661c0437a83630496032c3a18741172a204c6948d2322da0bcc3608d37238b30943bc4b95835a036416e908304a20764065805b0e961d0c3a0807b01f245945ac87b50f66225c45587a1103e0f8c17980bf07761b041bf815919ee2e4c34f8b9499f745dc0ec81330496075c06c81ad00b634946b580f922ca47145ac87b319c206140c388ab19f6207c4a591d51ac60b648cac37f077545de0ec81330496075c06c805b22ee34946b591c519c247340c291952315475614e805b23020ad46b28d4d05a6098c01c82e900c6474e89787f4a39b4714670824b1a4a03640d680c700b61d043a281db231a1f3c1d9837f112e358c3fb829b052e46040f9829d1aca353413182e8a38b092c692807b01b206b4063805b0e821d140c481db231a1f3c1bf88971ac61e5414b829d006a023a8cac07b035a032c3a0918116ca358c6a682d906fe07b48c6818719f6252c14e82f3050e1b043f28d73116244948bd518d81f201ec8ca815ea2ef0764099824b03ae03640d6805b0e860cec69680f922ee06148c681daa2ef092c19d8d2d00f6036409981ad0186031c02d91a922ee00cc01a8039007633a46aa8d9d013e02845b2829d094646446cf825705a212ec8325177849634b407c81d90266075c06c81ad00b61d0c0328783115e1ebc8bb514b818e1d043a281e903de452a8d4c1d90266092c0eb845d235214ec6d0518da31a1f328d4c44f019611546ce83ed088946563a187bf231b22ac3d99177a1b604da829c03520a508ee06c824b035a032c02d874104a207ac84190d505be21d469b87db047543b606c825705a2420a11dc23b20cf188c36250538312023a67bcd8522da3582469c1ad01961d0413d81ef05ae02fc11f90670c461b146c8447181b206b4065805b0e82420c03182d105ae0b7c003803904f608ec8c086230d8a3612125c1ad0196031c3a187410e8a073c0e184712352092c67b8d6f1a76) (ReplayFast.packedGroup 6 0x450c26090969a3b12f43584af3a0c20bba03bc07704760714125825704a2097c6a48d351b1e1d043a187451abe30948b685e31b62360c2c28acb86fe2f0203bca7b01961d0410786c50c4608ec0e281d1045a01dc0d6805b22b2350c8a58da300f6036425e919f0d6129ee11d81c503a208b403b824b0e961d2456582dd05a20b5c8ac8d431b4635e46c491811b4a069c674825f14f52b2e11d81c503a208b4125874b0e92349469d8d6b1ade0b641698d631aca46048b68d71034e33846a6826b14f706242f18a00841f08ec0e8820f0fa71f4c16f82e11ad51f4e6b982dd1b4d083e06e823b038a0744116824b035a031c02d87410e8a29ec6b98d371a96369c6dd8b1300f602fc3cd88af0f061f4c5658d8505360a5c0f481f3053a358412880390d62019c107863b1b792b2e1258d3700f606b402d8b13017e1e7445887e50f7a030c3a1874106fe07bc143829d16822bcc0b14a7b81ba08ec0e8822d04961d0c3a08a7b1ade368c6998acb1b020dfc68e84c323a134765658d8103de092c699807b035a016c3a18741017e1e7445887e5051a33d633391d09597092c699807b035a032c063805b0e861d043a2829b005e07a40f984911aba36bc128803909862b2a53dc23b038a07443a583e3098a037412587430e8229ec4098d25238a092c0d680cb018e016c3a08745053646048b6802f03d2336c6918079006a0944565c0bf151b1ac43cd8623115e1e0c5654a7b898a037411d81c503a206b4063805b0e821d1403d80bf0f3e1e8445588970fae21cc53d8a8d19ea34ec6a18d451a7a34e43ad8585053609442e5802b235a14c4199814a99eb131406e81ad00b601ec05f8a7b151a1e8444b88730f3622bc3c7823b03a2031c3a087451a3a1d6c67a85851afa0a5c8c0829d20a633aa68ec07b018e1d043a28d79052e460414e905319d133d60d68abd8bc6171a546c0cb018e1d0c3a0874508da1244017829b228529ee06e87430e8208ec0e884c5035a016c03d80bf0f42225c4108c25035a1d0c3a08a7b09ae367a53dc75b06fe0ef2240c667178508ee1168077049606b4063805b0e821d146848d0f1a3601ec24091990476344414d81f31a1a094453d8d1f05be2a3435880db01a2466c6894a8d8c4a347253dc077049634241168d1b018e032c3a187410e8a08ec688829b005e124468c85851a1e07cc68682512332120403d81ad00b61b1431180dd0d620b7468b910d1a16178c55e46b1a0e208e211dc077045a346c8cc8d0f0902092c684807b035a032c02d874105ae1ac468f86c50c4608ec11c87db10ea1e8c8dd46b180ee08b468d824b1a121d0c3a090ad1a32135e2c284d58cce4412116c07703a6343c116823b84be3472116c07703a6343c240824b1a1201ec0ea8d1705ba072468580d9035a032c02d87430e8208ec11c862309aa1b146898d1f184a346426180bf0f361e7445788b10f1e1f941168d1106fe199c14644d58e960b8c1f14481818e1d043a281e903de0a6c688423b83a601dc0e48d0b01b2092c684807b1a1e075468b82dd035a016c3ed88750f4602fc3a18741184a12ec68c422d8496074c684807b0392342c06c80c70e821d1414b9181053a414c66c40778e021bd40998077045a12041d8833b06c613543588a7b151a034426b833b05ba0ec4099824b035a016c0eb823b1b1a33b48c0916520f6360211dc0f906760b74063805b0e821d1411d837f19ea08dc0f481eb053609ec6a78ce303c62d9267ac1ad0e861f6c3eb887511561edc40f813d077e16ec2df8b8e951b0cec26a82dd035a420a53ec7430e82130c8a44a7b80ee08b4240833b02661c0437a83b106c6135435882dd00b6036c53e8a8d09ae29ec6dd44d78676135426b86b094f701ec16e874519ea36041bf8a7a99eb06b406580c70e861d043a2829b052e00bc14e849120ca130c6d74a8d80b60b7419d84d501b629f4358807b049606b4063823b151a1d6c26291a4951b1d043a2905d230e0a7414b4a7d81961d0436286c10c461b1c546823c8d630b7412580c708e244e43ed88750f461e2c12581ad00b634d406e84bd08be02fc001806689ab092c12f8d3504be094412b833b05ba06b4065805b0e821d1403d84d51a7e468469c81ef06fe2de41dd881f104222ac44b87d70d6208fc8338d4a89ab094412b825b067607243c3823b06fe09ec1ee8d7722da354a11dc7430e8a08ec5b74481845a13548cf824b09aa34b403b8d43045a04cc38086f506c62e544b38a7d0672364c1258d2d00f6452c0d680c3018e016c3a0874503c60f748c880db05a233d46d384c520ca0a7414b8d7909020a7c67491031aa933d616880cb0e821b1436086230d8e08e4546d01305dd13560998077172a259c11680cb0e82443426a8a8d05a20b5c16f8d3f1a7a352c83f82f30d812a361258d2100f606b406580c700b61d043a28a8d067235041e88d3f01b633d46a586c50d82188c36382ef0fea22ac3eb823921d6465a67dc29b1a7933d669f84c5228e29bc69e4b95839207546a14acb888e113c03348b38c4a3692450c8b311421ba253ed14b01f206b402d87430e8229f411b87db10ea1edc09e8c251b3e16145cb85bb171d29f606580c70e921d0c3a387410e8a0b4416b8d891af20a6c8c0802f19d212442598d9f092e29f2546c05b035a46b43ed88750f6e))) (q (ReplayFast.packedGroup 6 0x1ecc3ce88b1106a1e6c45787830ee600340c48d0d20f214c488290671b2a33ac5b28d151ab14416065805b07d20024222844f00c9440e0c2824b00ee45cc3b881ad1a7a34446bb818919c62d9468a8d4e957b1e7445888350fca1ef43b881ad0e861d04881816302c2005c55e837f1b4e30948338d9e957b1e8444b88731af234f46c08d850eb62af2881c1ad0186031c3a18741030a42645a091031a8630940c381891b3e34046748667009e11f424980a0a2071d0c3a0874506fe2f1c5e18c250eb6472a5a0cd4b1b4e2d041bf829d02ce005414350998e8635e46c08d850eb6273a3d2c7a5017d1dce125807722e61dc40d680cb00b61d0c3a08773038e072489c90612246461405f87a1112e20848a48c2514b60dfc26b83bd1b5d135e1bf87410e8a135a67acd1b0b0a346252dcdbb0b0a2c423b9c077035a032c3a1874119ea07540e9877320c2296c84c8c25231e439e899837f21ce347c2618d18a1cf016c8c65099a2e6463c6795061a0c20b6416d918f1b4d41868b98d79231e3f7252dc77319ea074c125807722e61dc40d680cb00b61d0c3a080bf0f3a22c43de87e5184a463c829906102be005407c828d14b6347a830ccf50ee6414c3cf88ab0f6607542d981ad0e8605741bf9104a0a71e6c45787c900ee45cc83047738ee6452425f90ae99e7450c2618d848ee733d40ea807722e645243b98cdd9fba445a3b9ccf503a645240ac8185049601dc8b98771035a030c063805b0e861d0405f879d0f3e22c445587bd0fca20d43d98d05184a1dcc6a58b951a8a11c4333847b0516124c046829d014a33723b9c15702b206140e9800d049601dc8b98771035a1d0c0c38189220633cc66c8b650ee53416125807722e61dc40d6805b017e1e6c45787c9001a34f4688905316ca46aa67ac24b00ee45cc3b881ad00b6448c8c28cf503ae452405982db017e1e6c45787c91a0a42640ed8d46a133341403b91732246092c67a81d7229202cc16d91850ee206b43a187410b0a30946a290991a313416125807722e61dc48c281ad00b6448c67a81d7229202cc16d80bf0f3a22c43f287430e8206140ac8d0502b20614125807722e61dc40069185035a016c8918cf503ae452405982db017e1e7445887e50e861d042c28c251a8a061c0c48d0319d62d944a5829d21cd33d603b918522e6448c1258771035a016c3a1874103a244e41bf82d9017e45dc3ce88b10f7a1f948a4815f002a0a348b78cf51b7545be125807722e61dc40d6805b017e1e8444b882122dd461606587430e82463c54491cea2ef061403b91732246074489c82d906fe092c3b881ad00b61d0c3a080bf0f3a1e8445888970fca20848a491771b7634166a38c25030e06246d78d0519da199c4a5829d051545de89c82d906fe45be2c28b11077b1d6c1de4b118e861d045885149a33a01da89cc7430e82368c61285851b3d448e8a185851b01445e6bc82db1b4d441653d9103a1b641e268ac2672191343602d8d1519b22d94686803904ce018a876c0cb0186031c3a487430e8e1d0404f80a50046014c24884aca1cf092c03b91730ee20a1c14581ed1ac2199c8dc5061a0c234f283dcd3d030e33f23b9cd1119b234344a581ed0ee541e602d8136a0e301dc8b9824b20df204c3bc8d36a0cf199c23f5061835a076a829c07722e634f41258d27035a338c0c481da9fbb0b648de4d8f825223526a9c33304852cc62988b1381f204da579c5e31fb929f61ee8d928ebb44bc422400d80ee032c006875d1b12463c0b2475d80ee45cc0068d75049634a41bf80cb0e861d043a28c251b16463c6c884d78cce1d645ea447185b20dfc00b801902ce11dc146400d81961d1c3a08a7115e6092c03b91730e861d040b2800d172a34b46d38d791b46135c8da400d80ee45cc0b2822d15e61d2c5898471001a0f8a238c4c314f900360e48af300ee05948b9822d1626092c3b881ad00b602fc3cd87a1115e225c3f88821001a1d6c2388d8106fe0eec1998a671aa63572006c24b00ee45cc3b88165045a06b402d80bf0f42225c41083bf06660ef43cd88af0f0607145798b13001a46dc01c826300c50036125807722e61dc40d6837f102609fc533875d00192c4e125807722e61dc40d6805b1a9636148c381c91b762c4c05f879b0f4222bc44b87f110420eec5988d5384c60a7c1744a7d8e861d0453e84c50392474267dc0f921992bce3a581d900ee032c3a0823b0d8205941f14a7b9b46074c68b47878f3602fa11dc7470db908b688f82d31af1083e57980be80ef08ec0e280771a7603641258d2500f629ec0d6805b045a35bc89180bf0f3622bc42080cb0e82083c36086c71ae2178c22f84e680ef29ec0658741041e1b14311823b038a08b4125805b00ee34cc6a3807b01b21e1c67d87410e8634fe61284bb1b5d1e1e03b822d0f0d33ee0d680bf0f3e22ac3eb80c70e821d1435890eb235d01de53d80cb0e82083c36286230476071412581ad018e016c3a1874500ee33ec69080d912aa347414d802f03d21244358807f1a6134763b88d2703de1ac24aac7430e8213044aa4cfb80ee29ec0658741041e1b14311823b038a06b402d874300f6347467d80dd0d6213048a44cfb818e1d043a281e903de33ea68ec07b00ee29ec0658741041e1b1431181ad018e016c3a280d91a3a07a400381ef0536) (q (ReplayFast.packedGroup 6 0x23f601a809282bb295c52a869b14a1056e2c280dd02aa36cc54481bb00f6003402d874502b60ef46be82db017e1e7c3d088ab112e1ecc3eb882102ba23f46cf83c906662d0247ecdb30e8e1d141bf875b11fa033454280ef0db2362c3678bd6950b1d146a285e31791057616d800d0e8a35b40ae8d9f07920ccc54243bd80b61d043a2808502a60a6c6b6802f03d207cc16f8d59017e094401c8a8c82b7161406e81551b662a240dd807b001a016c3a2815b1afa0b6c05f879f0f4222ac44b87b30fae20841de913907920ccc5428b411ad92a1602d906904b6095c6ca83d11b150ef62c28db302bb0dfc0dd82db0779056e06481550b0a36cc54481bb00f6003402d87410e8a054c14d8d6d005607a40f982df1ab202fc128879f11561f5c11b8333028e0f2467a833b1b3d05563a18741184a05746d784bb01ba003402d87410e8a133c36086c702aa36040ad80b903722a140d78da31a8e0f241ea833306a236346b789f984ae0bbc809906882b71d04362862302ba36bc25d80dd00f6016c8c78d6f1b720b5c0f7825f0d6105563a086c10d8e057406e815b00f6003402d874b0e8e1d140428153052e0a6c6b7829d03e603346ae82f504a2363416682d1221202540aa89f896830d448b28cf48d43016c3a0874502a60a6c6b781f305ba1a846ae4a8f81b60344672424b849602fa3fcc84109c5057600687490e861d1c3a084cf0d820574043848d0ff212420aec741099e1b040ad815d0b0a00343a28d9f04760f548158d4511f3178c47c4a01a0561b723fcc3ef140203320aec00d0e921d0c3a3874102ba0b643fc80870996123424880cd0d820fbc500d071096d1fe62c281bb00f6016c3a080dd097a02fc3cf88ab0fae133c3628623231e35b46d8825f21d505762c281bb00f60574686914282bb1d043a28d7d010a054c14d81e903e62d020adc15b02b205745008a8f1a3601ec00687410e8a422c6d183c906662d646a3896707aa0f4c8b98d8d1b2e360406d826d059e435486b887509721fe436086c705dd2a3e3a38741151e021c3a184cb091a1d2424883ef20f612da68ac29f04c12a3e68a8585140205740ac815b00f600343a28cf51b3e0f2425e833316b2351488683d507a645cc6c58d951afa0b3c86b4a0182b2056c00687451402422c6d1912707920d446b78d9704b600343a283c90666016c3a487430e8e1d0406e90af151e36ba857c07b097642bc6c082d7228142be25d846d00f605443a587490e8e451c6c6918107aa33b425981a7092e27ea845c07b0e821d141bf8d81010a054c686829b1ade36bc0f481f305ba3574128805b0e82037425d86b120b3188c26786c49403345489c800d224e16140ad807b0e921d0c3a3874114024164547c0870996123424880cd0d820fbc17b8a8f096d416625e9058940334542c2815902b612f4500507b801a1b04066907181d21b7282cc00d00b61d146cf912701ba0f246ca833306a235b416b905383de096c82c80be940300343a487430e8e1d0450080870996123468684911af20fbc89384b7019a03a45474a0180f605443a587490e8e1d043a28d7d1b3e02140a98297224e03746b6829d1b2a096c8458d8b23020bcc1ea81a70966281450084dd13f534562c2815b00f61d043a2837f224602140a9829b03d207cc5a08d0d8e8a02143a0829b005e1d0c26584909683016c3a08d6d1ab2133c06e84bd05ba094436286230d611dce07380cc8d4302fc128803904971e7c8978066801b03740064077977616ec5e0400d80ee032c3a18741001a30948c79070801b0034125807722e61dc40d680cb00b61dcc35081c5038e07248309185017e1e743d088b1112e1ef43f288351042463c3a08743184a2d044a58a9301f2059c1bf8d059b4633ce26a8d9e9297347c4a58da6968335e46888d811b0a1d6c1df83dd2361252e07c837f02cd1a863b9824b00ee45cc3b881ad0196016c3a187410d4207540e990612292252c6128b4119e61ef4458879d21ce02fa679c16102c603e41bf8d169683032c03b81d520c2092c8b98771035a016c6799053017d252e8a486a103aa1dcc3a187410e8a06144a58b41184a44cc1bf8bc717861ab48574b41830a252c8a480cb00ee1a840ea906103a61dcc12591730ee206b4061805b0e861d0405f879b0f3a22bc45887830f7a1f9441a8b41184a2a4c07c816706fe350c6cf91a920ce2af600480649527345c68c847120cd252e8a480cb00ee1a840ea906103a645cc6798d048d431dcc125807722e61dc40d680cb22922af483081d101660b6c69e8d1115261a840b087bd1162471a350c07722e62af48a480cb20c202cc16d8d3d001a0f446bb9143230a1dcc12587710186031c02d8743030a41ec0c48ce316ca013c4a58d4f014200e4133849300c61e0c457883308fa1a8435782f319052af68a48077001a46143b9824b22e61dc40d6805b0e861d0405f879d11621ef441a8abd07a207440598d0d02c2005c07c8d11184a3452686c24b00ee45cc3b881ad00b602fc3ce88b1106a1dcc00687430e82440c6128d0d002e03e468ad0671a3134363a08743184a0034881824b00ee45cc3b881ad00b602fc3cf88ab0f661e7445888350f3622bc3c187731a1a342c6a29067026e14c48824d0d8e821d0c6128185049601dc8b98771035a016c05f879f1156) (ReplayFast.packedGroup 6 0x178c63a8c6f0d5231b26d0d0cb017d35fe0dd81af1a8d34fe16b906899df234c69e4bbb85e60a5a5d7c6fd0dea0fa455ec63508991356458883480330064006874309aa175a546c0850199252e043848c8d430dfc47b44d5899a00660aa807b00b61d0c3a084d5077a00646d18d6b037630946cf86a10fa6294405f879b0f3a1e7c45788b111561e0c41a87b3222e0fa400b8db5089e11742228da10a62150409b8d168d4300343a086c10d8a1b1c8a086231b4a35e422f82d71b310ef63a18741097a34fa00cc1b909aa055403d800d00b61d0c35087d3017e1e8444b8873003235bc6b9875b1216171c2f18d3b01de033200cc7410e86309403d81b900b602fc3ce88b1106a05543a283bd08ba0064546837f178e2eec0dc807b02aa1e7445887bd06fe059c079800d129636dc2a08148951b1e8444b88730f3a22c441a81b902aa01ec8818a8c8033113c03d81b900b602fc3cf88ab0fae1e7445887bd02aa1d0c1f480170032111c0b38623047e0ed44e743bd8e821d0c612879d116220d43de879b115e1e0c0dc815500f6016c3a28abd077a0dfc5e38167000a019c12d8baf1777419c8824baf95960f746cd43bd8e821d0c61287a1112e21cc3ce88b1106a06e40aa807b001a2a34857875b0b8e2fbc2ee8baf077a450423c84dd19052ebe8a18d7f08f2118c24a8d7a8d4306e40aa807b001a016c3a187410e8a1b043628c250d8e188c8a086a119de35bc6b88d6308be0b641bf80bf178e2ebc3cd843d115e2eec42085bb09cd33be0dc815500f6003402d87430e8a0b7405f879d116220d46cc845f1b62360c23c849706fe33bc47b80e90199366602d80bf0f3622bc420912704be096c6dc8d9921760f746a4512780b602fc3cd88af0f06019c00386b08d4306e403d805b002e1a846b78d7108be358c89382d9017d45063a08745010a0a5c17ac2f50199449e0aa807b001a1e6c3ce88af116221043de90bb02c234ec0c28d5f81de079a350c019037201ec02d82dd017e1ac43ce825f04a222c46d88d5f0f7a1f9423891a689ab055403d805b0e861d0406484b90d42368c0dd8c25099e367c3e98a51017e1e6c3ce88af11621e3c41a91170012449c26a8d78a24f1d043a29181052e33a414e84970125445e83384791af2125c8c08ce89b6b016c004919f00cd1a8625c815500f6016c3a187410e8a06e426787d3017e1e743d088b1112e20d44398c250d42058c6da910306fe419c5e391058eb636ba881c7490e861d1c857875b0b8e136423c8c172286460425950af9b5e360423c9181092e33b26dac05b02aa133c25c807b03721f4c05f8163001a1e7445887bd0f42225c439874322061a8422e844f0f4621d444c879f11561f5c1f480170032059c1bf8db50a621124311823f076a1adc26f8c749b6b06e425c80c90e821d140ad85cb1a3636046da829b0a8242ba0b1c79d11621f943de81b900f62c44546847102c5440e0dc84b91ade17846b946a18e821d0c61287a1112e21cc3ce88b1106a06e425c8155157a058c35085e18eb617842e346a1837212e4064815500f61a820b1c79d116220d43de81b909720314064815500f62c44546847906fe124c24a849702c636ac678818500a60282350c6a11b5e419c6c045cb8eb6172a55ec79b115e1e0c55e50eb9ac646046704acb82aa1d0c3a28dbb1a962a342f18aca957b016c55e50e799d246046bc50af80560522845c497182941ee05f90d9026d2f560a88745035e3a246a1835107912f4e3a18741179f021c2484ae195b62b843548ae8979b2f345ea86a317a52f363a28bcd179d2ee616a82df1ac92ede3a487470112125c2598bb58e821d145db8bb90d522ed2838c33b0cce2dd2829cd85230233c2538c7470e8212fc5388b10a02711542704da780d6365689881e09a1b1d0c00684cd0bb614c402d8b1321d2347a0adc1b900f6056a67bd16701252f5e00682289663003402d874321d213346878b310bb52f2614c829d05d12d0602d91910276344a0aac155001a2ca63a18b2895230b8403d81b9001a1d0c6b190e9099a34442ed80f9067614c48904a8d8f3e22ac3eb8d85010a054c6b983b10fa6003402d87410e8a33dc12881eb053608dc01583330676051c68f4a6f801a170a3eac33b21051b5e16982dd1ac91b363a3874114e1170e3a18b3e82b703e419d912082ab1d0c3a08c2502a9055e8b28d1a82ab03740aa815b1b7636bc261807b02a2003402d874502ae368c1078d8105b6199c2e18d6f07920ccc1a88cff0dae33d22e1c15502b636ec1078d8105b601ec0a887410e8a11bc6c6825715ca29bc2e18a9088df01ec006805b0e8a0f541e48d4706660f440d790531b2d083e03d800d00b61d043a2808502a641fc6b7829b07920a7416f81e903e60ccc6ae8251046e1f6c3ea8875115e1e8c3f880bf05d206bc6c683d51a8d055e0aa815b1b76055c8b984d71b01055e0aa815b1b76130c03d81b900b60b8405f879d11621f946b781571b02199c1bf81ef0519055e0ad8d6f02aa36ec261807b0372016c17080bf02ae363412b86cd05c2083a0abc0850f3a22c43b7879b115e1e3c0ad807b00b61d043a29181052e0a6c676829d03d200d447e808f08de055c00d4a5787de03a425b415b8e821d0c612815a949f1d0434e86a3179a05645274a518166369a0aec74102b9))))) (q (q (q (ReplayFast.packedGroup 6 0x640068741099e1b1436086230d8e45048a18d631b0601fc25d82dd08be2ca439c8d98906b006400687430e821d146988d7d101b433c0c14739837a070468d8b3d1a65006606e80188bc3016c4fc45cb85422c22238c7430e82474213dc4b90d99006600c84bf09760ef45378b1082ab0dfc19d8b6e82a71d0c3a08b42803300640aa87430e8e2f5436c815302ca425413d86cf158209b412b880d1ad109ee00c8bd502a6059484a890100f60544006805b1aca09ec05f81bb21a243a46c6427b801a016c3a087450f3e22ac3eb84711aea021414d83c904f607a41998251046d11c63a08743184a362c0aa8667158a2afa0a9c0190e8e2f5436c815500f6003402d87430e8a054c2f0873922e6337458981b9017e1e7c45587b308e21b3c2e58bc509020dfc48585da88e32f5439c917319ba01ec02d815500321d1c36c8153162606e405f879d116220d43f287bd0f3622bc3c181510e861d1423847398bc200343a188a1037206dc39c48a197aa1f4c0a980190e8e1b640aa807b00b61d043a288a114a235ac58986cf1772095c042862322121ac414e908491432f543e9807b00b602fc3cf88ab0f661e6c45787f102a600643a386d902aa228436785cb05de095c5988d6e914322840428bd50fa601ec02d80bf0f3622bc3c181530bc22c446b982571522019c227845d08aa36dc6d583ed088a14c42a0815b1a3d2a4603d805b017e1e7445888350f7a05540198009000a00d423c816115e633c42498185053a029a450cbd50fa601ec02d80bf0f3e22ac3d9879d116220d43f287bd0e821d0c0aa8153184a178400688a10bb62cc46868a910a9214c40ad8a928bc3054c00c874717aa1b640aa8b4122e6337458981b90bc12c4e3a1874114a235e43678c251625178603d805b017e1e8444b88730f3a22c441a87e50f7a1e6c457878322e600643a38bd50db205540a887430e8a133424085e108e12d0626683b70e821d0c0aa8bd500321d1c36c8153184a1f4c064807b00b61d145a08a511ad6367c367825718fe4424333829d052e35e25a0c15517aa00643a386d9099a03243a0874511420a5c14e8af31ae6172c6b74af380f62b2e02d825720c9228603d805b017e1e7445888350fca1ef43cd88af0f0600643a38bd50db205540a887430e8a12042e58471962236148c3847115e62f1426d84788b971d0c367875b1905054e00c874717aa1b640aa807b00b61d0c3a08d891b222b2c0dc8c2505c202140a98d8b017e35943cf88ab0f6633bc5a08d8d0eb622842e54b41801a1d0c2ed85490a622d022e5c1b900f6016c17080bf0f4621d444c87a1112e21cc3ce88b1106a2f540aa85cb0eb614c42e386b709ba2ebc23c4cef803202140a98d6504f20b840dc815500f6016c3a187410e8a133414d827b1b1a07a4128875b0d622286640869b1905222631388a1111131ee26787410d812f5600c8bc7899e1b325dcc6cf13d52bce00c87470dba2bca589cd9f0cce31fa579c15500f6016c3a1874502ce2f14002801500ce0b9c1434acb8e861d043a291751b222f0c5e3869d178927ae3a18741190631fc3548c7a92031f4c5dc909482c7444416b8d6480330034107801882af1d0c3a2837f0eb62f1a00cc019001a1d0c0b18157037206dc5ea83d50e730edc8068d1682af058c00c9173001a1d0c3a2890107920ccc1a88739231e02cc2eb807b00b636040ab82db21bd1ce64808019001a1d141e4835106660f541d8816322e61ce48c78a509203058c00c800d1202463c4f58b291b4527ae8b98155001a1d0c2eb8480921714c402d854916263442240c7430e821d146c08dbb184a0dfc2408dae920301ec02d81630032418405f917302aa1d0c3a0890b120235e45288c2519e5242e0b1918f003124060b1801922e605540a8800d0e861d1448080ef019a23dc485875b230d24063d0889710e616cc00c917302aa1d0c3a28acb0eb62f1c2e3837f0bc634f2357c497120108a61148af282c700648b9807b001a016c3a2816307620f541e48bd506660d4426780b30e721abc16d80bf0f3e22ac3d984cd02af016c0ab473980f6016c4f582db017e1e6c3cf88af11561f243d991650e7127ae02d8cef1a2233ec3e6490993d6078239cc8d31a1501de3a1874500ee2f1a0b1c163099a0eda0b1c01922e6133c0aa87430e82058c6bc8a51184a13346824163803245cc2678cdd00f6016c05f87a1112e21cc0aa87430e8e1d043a281630bc21abc1bf8bc3178e1a7436a8bc48d5f13346c043b7837206ec6d1406b80b601aa114c5e30e861d043a28bc118ea31bc14183b71af100660068019041f12e411483bc80331abc00c800d07aa05543a187410452083c69d8d6f0bc631d4637890720561b04638869d0165083e1ea8d7f001a0f441d881550dda1d0c37a8741041e2944360902b0e72242c3af890888df1e6c3cf88af11561e0c3eb805b08dd1abe00c800d07aa1abc5948d7e8d5f006426780b30dea1c043a2800d07a20f241af83d502aa01ec02d87430e8234e469d90e91ade178c63a8c6f03c21abc8514d39801a2ca4107446f84b6018c0038236841f0b7c03d805b017e1e7c45587d71a72419c237820f1b0134e6006874507920ccc1e883d500b6350412d823720d207ac69c506780f6016c16f80bf0f3622bc3e488d29b6b34ec3a187411ade) (ReplayFast.packedGroup 6 0x228454980c5097201f485380bf120a342a107c15302c600343a283c906a20d0c1999173003234c456287711a5634241078d2911ae435a107c00d02a61d141e483330032016c3a183d51a4212ec05f879b0f3e22bc45587c90f66078409d85e321e1058e0a987010dea058c1078b3d0ef20ee68c483d106bd083e06d80d902a600645af8d2082c7054c00687430e021bd43a08745041e0f2419983b901062cf484e8183221a0d7c0c2802b01e60f4414d816315250ee605a80191a62349416882d71a52349c8b6918120fe348c66d829d0072339c24b8cf6841f00343a187410e8a0ee4041818300560a6c237820f02a60064409805b00c21d1436680b31596130c89286ab0d3e1ab48a18257152e09fc87e46cd88de12e410786cc88df0ee43a18745010600340c180f3005642740c28b3d02a6016c3a083c9221a0a6c1998a9300fa02fc3cd879f115e22ac3e487b303b604d468543b9841e00646948d311a4a0ee425c84c117ae34ca1dcc257003234c403f8153001a016c3a280bf228e1e7c69388ab0fae441c1e4420f82a60064006805b0e021bd43a283c907a20ccc1af8133167a454c6988d2500fe11bc10780be82a71d0c3a08153236600640a991591a5a1d0c3a28083001a060c079802b07721de4409807f0f5e35ac8b98d79045a199c52888d714e206fc8948da294e3016c48280be91af12e48c747af80fe00640a991591a5a1d0c3a28083001a060c07e8d01213a06141dc877911ae3624895878511621e443d781b11a864304674849701211ebe1dc81531b1200648ac8d2d0e861d14041800d030603f4680877922561e0c45787af0f360b4403f80f300b602fc09b84b9098214c42ed8da2901b1b3c271448d89961b320a9c7410e86309400c8813091a054c8b98ac5167a2a44246815322e62b143a18745010600340c180f300560ee43bc8b3d1fba016c4068d191afa01f448280bf097229c2482c05b15e52036246815322e62b143a18745010600340c180fd01e600ac1dc8779167a00644098acb1fba016c03f880d097602fa406c019102645cc02d879f11561ecc40686671aa644f2406c79b115e1e0c02d8d07006e018c1388dbc82a712341dc800d0e921d1c3e98b11167a054c0de81b31a26347c68c8d0b21821b642598cd90d9e0c5a0a9c3b9091a1f4c5888779167a24144068152920b12343e983b916222b0425d8b39053a01fc3a18745010600340c180f3213a06143bc8b3d00b602fc3cd879f115e22ac3c787830f66241454791c1011e338403182b521792a3e03f8a8e920b016c68989051ac92b063a18745010600340c180f3167a2c4c5604b118032003469b8ac51a5234c4692807f09862c44598c1bd0e7243a46844b1181b6016c05f879b115e1e0c3f8825701b602143a08745162200ac5e44b11810a006402d8ce700c6348c019803b03e600c41f68d2e93f327e468f4acb9b1635d43338d90951f0a745654a57837a1f52406cd6d1a32095c3ea4779801a036406d90ab151d12463a18745010600340c180fd1aea33f48958d62891b133c1dc86cc845b447c1168d748773006440987430e820ee42468a510922199c8d94491901a12361dc800d0e921d0c3a387410ef22c448b988a1158a021c246849114ae0332588c7430e8230941dc87d30ef200344508b109583016c68f8d851ae606f419d8ac10f6a225c3ec906904be36f2589c7430e8a020c006818301e62cf400c881300b601fc26186671ac6344419d81350f6a225c3d080bf01b2034469e90c119c52c4600c8813001a016c69b8d251a622b1403f84c322da46048a08b291a46336c39c8d3303d60944068875b0d621a6c57448a18e961d243a1874511412b1600c906e952734445ac8d3c8ef303241dc8019001a1d0c3a08745099a1ce454991731fba1de40c1802b01fa09146128ac495e7090c3cf833321992b1631191731fba006439c80dd0972204c02d843b158a01f405f879b0f4622bc43a878311322bcc33384711b621d6c36486b695e7037402d8d071b7a00dc8e14ac58e8e1b546c28d811b061d6c364845f18152a4e00c84cd0e720ee43e980dd019200343a187410e8a1de459e8183005603cc14d8c2509720064409805b152601f405f879f11561ecc56086671ada241468c4ac180b6347c4828d72952712e4064805b106a358c688807f067602fc86c913c8ef3037425c80c90032204c02d87430e821d1469b8c250ef234c48b69181052e01fc6918cdb053a02fc01c849721ee024a548c1bd1a3e34644fcc6671a21241619d813487730ee400c890b0e82133c48286c092171d243a18747010602040438cdb09661abc6984905801a40aa480c2dd1ac50ee600c800d0e961d243a187450772242c69648a1810642740c180fd12010ee6267918f0e82037426786c50c46228416c82790032204c02d87490e861d1c3a28c2513f2020c0408d251a6234d425984bb08e6097c47a8905077234724fcc7410e8603742678c250d821b1c362862311420b6403e8019001a016c59480cd0e720ef407780bf0f3622bc42089f91ada36c422f8d9893f31b1c06e8019102611cc7f584e308be36e42f18d4891430064006874b0e921d0c3a288a122e6349c485c083213a060c07e84cf1203033407480ef0355203600c800d0e861d043a28d2d1af2020c40648a181ba)) (q (ReplayFast.packedGroup 6 0x1dde01f90fa80df01bc00687b5197101be037800d0f6a331a037c07b0eee1d140378741010a0a5c14e918122da06e43da881282b71d1c36a874909661dc441a87b302b60cec4f586c91ae11ece3d98ba70d521a6c5d548359ae60cec3a1905314b6125c5bf4813801a176c66547b580de02143a287410f5b1eb414d45db801a334c2618cbf00be176a3d9c7430e822e445d0847317051eb607686cc8eef01bc267874122821b023b8c7470e9212cc3a1874519ea336424b8bb3182e0ed45bf46cd804201b22edc00d197e32f465982dd090300fc24b80d702a745fc049406f80de054c5988d2c82a706e40db83b7011743a468b406f80321dc43a187010dea01bc1b1815320de204c0458d9f1ad6294468b866709020ce46c983dd0bb6175c350d1390f59176e26686a0890303e40f7805f0e861d045c99139099a176c298813d0f6a225c3ec88b3047d022e38086f506c600643a187410e8a0dfc0458d6d1a3236cc02f81ef01f20cec5bc8b750eb61aa46d7823f099a176c3ed853110ea1edc09e408b8e021bd41b1801906fe2064076808b106a0cec26b8d1e88ef056c240815707ba1b320adc58519ea0cec6b7408b86fe1d0c3a0874511d623b45b78b7508ea16144fc866708ee03e46b98dbb099a07bc2ed853102b604f43da87b3112e22ac3bb87e90f7e006c143815f0066022c14e8185013e33c2450c33707ba35a241ac4d71ae5206600687410e8a32fc65b907119a5204e0a9906f0e021bd403783631af2358c6888d8506762ca434f47af895a1abe23280708d3f1d0c6c0912308e31d6c5cb41538e021bd40378363001a1d243a3847112c234b46988cb91a4a3424076833b099e03340408153121511c60378471099e2ca438086f506c61d243a1874702aa03b4066808109661a7c6cf91390d5e33a234fc7430e821d141bf88ed11ee23ec47a8cf508e60cec6b641558e021bd41b1800d0e861d1465f8cb7198e203c0aa44718e021bd41b1800d0e921d0c3a38741198235e46be8d631a2203b419d84cf019a020447988f102a712cc23988ee80df054c037906f08de1a7c0a9806f20de43a42388d9f2272294433387ad9b46350c356c7430e82178c6374471a1d241bc1bf87ad09ae1ab423847ada1d2296c248c4911b751a7e38086f50d3d1de63338bcc8d9b35cc19a8d9a8d431a846cf8daf1b660dfc356c75b15091a863508da30d57135c6dd46a18e861d042c284911a8629442f1866718dd12463a1874506fe055c5e085e31a9511be00687430e821d146638ccb19a60dfc3338bc321d2203a037c153001a1d0423780ef099e1b1406690e9003a01bc3508cb880df03bc248843d00dd1a8600687430e8a203c3508cc68d3f0f741ad848d891a051a248c149091b007c7f2446f801a1d243a3846f12c234c465c8d2101da133c06690e90102242c69984b308e6178c481446f82a6003426790e908de333c07680cd003a00340368cce88df43a4006874508de203c89c858501da0dfc6a288f9019911be006874308de0dfc6638d4301da178c48380cc88df00343a1874511ee2f0403b80cd0a8203b42ee8ccc850703846a2427d81c2350a107c00d01c232ea0b1c6c91745054e6be81531a4e43a46c085852131054e0068cc101da1d0426786c5019a0074012806f087a052209ac0472121006600c82d905ae35aa00cc9011af100363a2800d02a604d400c83c906660d44107816307aa3a2414184c91141058e107801902c6054a107c153003200343a283c9068645cc3a5820f04fa0f9c86090b108de098440c8d5a88df00640a9827d02ca00341078083213a1d143a583c906860f9c0f280cd09a20d4409a8d13037e363213ec20f02a60064006874507920d44199917307aa2284246828309a202ca107c153003200343a283c906a245cc09a8e8919fe2b141ea912880331d043a18c25001a1d0c3a0874504fa020c0c1802b05361d0c3a2827d010600340c1801f00562cf410781530032204c23780b31596123486090b104c2356c10f83150922199c1508cea89231d0c3a28083001a060c079909d030a054c835820f026a02b467e8491006e45e22f0c8970f59123609a80191026238c333911888df054c0068b3d0e8a0f24886833314de0a0e3a18745010600340c180f3213a061459e813505062d640df8d468507342c0da8d1a84fb083c09a80ad0172054c00c800d00b61d043a28d251a52095c13e808520fe0a6c14e83c903d242da13ec019026a02b405c8153001a1d043a28ac51a4e0f2419985e10d8e133c360420f826a054c00c800d0e021bd43a283d507920f441af8b3d1a4206d48748d3282c712340b24135a15a03740a98163001a1d141e4835122e604d41078bc702c9083e3a18745041e020c006818301e642740c2815320d60f24199801910261d2c3a483d5152606ac141827d128e0274179897d130a13744c0420f8e8a003400c88130e822b1469382cf050609f469484cf0d8240ac17988e0826b054c0b1800d0e8a0f241a1805b0e961d0c1078083213a060c079846f07ce079406684b9026a02fc03e807f106904d60a9800d0e8a0f24199805b0f361e7c45788ab0f061ecc09a8153001a1d141e483510686006402d806122aa344c85c90be88df1d0c3a28083001a060c079802b213a06140a983c906a20ccc8b9805b07aa) (q (ReplayFast.packedGroup 6 0x1b5c0dc807b0e961d0c3a387410e8a0b2424082290542035458488df161a161423a8d6f017e07bc6a84481801a1d0c3a2880f0b9632ca1dec7a1017d01be00c806f00ee170c13e42838976447213ec15d02c7011c7f2415d8e961d243a382c9096605741bf816304531d2c3a382c90e861d146728ced0b0a055c58441638e861d1424b8b0517660a842c28d8c82bb1d2c3a382c90e8635d46718d810b0a125c58a8157a1ca356a03bc019231501be36b81b900f6003465f8cc11986017c07184bb06fe07bc05f879d11621ef43f28287053a0a8414f8cb3197a0204028806f0f52039c65a809f01ee06140af406f86fe1d0c59f88b280331d043a2806f018e06b400c8d2d1a62349403f805f05ba01dc8378d3722da460414b84c31a46336c14e848080ef349416e805f1a6201fc0d680cb018e1d043a286c51a6a188c25d807722da460414d8d2319b607a40b140779a6212ec06587410d8a188c69a8d25001a32e40d6807701ae057466d407785ba017c0068cb91a3a094c0ad8d22803301bc0d6807b00ee35ac02f914b00321f4c528913302ae35e4873916d1aaa3694312816384a6035c358415780de01dc6b58d9f0032294433381570e021bd41b18163172a072489987d32296017c0068cc700f606b406580c3018e1d2437e874704fa02fc3ce88b10fca0a2414e8229008e028c256863507da119422342299b3e1d2c3a487470e8233a425981a7092e062451b41639a2e1d0c3a081d722722e4c19c8a7c82af07140e986a0803301dc6b58d9f001a331c03780c3018e1d2437686fd0e8e1d043a28da5003209e48b691810536439c6aa861b0966008424b825300e22aac23286091b39006603b8d9f097601bc06587410d8a188c6d28d6b2296017c0068cc700f606b400c8157039209f435882531aaa056e0258fda82af006403b81571a2e03e403780cb0e821b143118da51ad6367c0068cc72272056c674815d808e3f6a0adc4bb2296017c0068cc700f606b406180d7092e1ac485482530316431a0abc0771b3e12ec03780cb0e821b043638da51ad601ec3a587490e8e04cc0e281d314f6350c13e913902ae09e48b6918121ce355425981a7092e062412989fa82af35ac02f800d198e06b40618229089e114c4748d9c80ef01bc06387010dfa1bd403b81571ada36cc0ad83631a320cec0ae86351b6218941de816282bb36cc37e86f50e821d141bf8b7916ea1aa431a8b7282b701dc0ab8db3001a332c03780c70e821d140e281d31b5e1d6c0ad837f0f5a35f20adca851b5d055e3a2806f0e82031c141829b005e00ac0108297053a1d2c3a4815b039246040d3916d04f21c0437a815706c601dc03d81ad01961bb437e87470dfe176c25986d50c6a186c223846708ca1cdc29384910f66057440f833b176e43aa0aec74b0e92069c1da8d8f02b912463a386d519e236f424b8c20850701bc0ad87010dea055c1b18077050511de40b88d485071ed40e486fd0dea1d1c3a087450eee1b5431a88a106fe1de437e86f50c6a1d1c36a87490e8a35cc68f8dbd06762dcc41a8b77095a19042328b6882b71c0437a815706c601dc03781d7050609e48c0815a88e300343a18cbf196e334c4078ccf067611c20adc6fd0dea18d40ad428389220dfc23b8282892336146b18d1106761a7a141c7430e821d145ba8b6f0cce296a0abc06f03a6071403b80c70e821d143b882830f5a204c355858502ae1242141c0cb018605141414771801a1d0c669880f199e32ec3ad85e318e90a0e37e86f500da008c55e407780f601bc0d680cb018e1d0436286c10c461b1c03b8d6d1b62017c16e82831a320cec40c83bd8e821d145dd8d7c850706b406581c503a635141418daf077a02fc3cd88af108242ec227845308b636a46d683ed0a82111203bc06f01961d0436080c70e8a2eec38086f500ee0d8c037807b035a030c063800d0e921d1c00c877103921ddc450837f0f46343c65f8d3b00ba03e402384bb01c202fc3ce88b10f7a057c0c287af01411e8e0e480c3001a1e8c19d8285196d1e8e0f7805f01961d043628623035a1d243a187470e8a20d45ba8b6f047e12b423a87db00a621d43d180bf041e11947ef48a1818600341428cc08eef1d2c3a487470e8a12cc0d3877706fe20d440f833b1a76235c670481f8e8a342c46b8cd88eef34f46b18ce31a22125c0c4833b14411dc638086f500ee0d8c03781d70ee2032c3a086c103c60bcc87647718e921d1c3b884b30eee0dfc41a833b11411dde3a18d6319c6448c24b833b16fd01de03787410186031c3a281c503a601dc8b6918105360084036807b001a32fc6598ccf1976083c65e805f05ba130424b877680ef01bc0e981c5103e01dc409837f1166030c14248138e861d1469e91231b02178c5c78c75076a2f0203bc1d30e92071406587410d8a030c3a587470966069c409837f116623842c2807711c710f403a48e18e8a33b46a388d78312125c51648b3801a1d0c3a2880f199e32ec2f18bc0906b1d0c3a0874516ea2dbc2398b6a903f006403781d30e92071406587410d8a188c0d680c30e8e0ccc0a28835050a12cc40f88131ade0dfc2c28076906b00344078ccf19820dfc03b481f80be1d243a384b3102620660f7823f0fae22ac40f919490271d0c69e8ce3224636042f1908a8f6b0034660837f1031) (ReplayFast.packedGroup 6 0x334c0d38cb3045b1b040c482f3119623220c1c3d1003105fe0068cbb12c21d2c3a487430e82069c65981891489057645787ba817f056c165406f801a32fc66082d70cce01bc66940778e921d1c259401980ee0064041800d0e861d1405f81c30306007c7f28ccb198e01fc0e1909d032206148608b3d001a330c65b913b196632d4169805d037a00f40ae808f0f2222c43ce828282bb003414e82a11672330205fc74b07c601de0ae8019167a020c3a187010dea1d1403b81c3030600ac12183dd06b901de00c800d052e057400c8151017e05fc121802100564154061806d02ba45cc0068ccb198201dc3338cd2817f006411680be841f11d46c040bf82ba00640068ccb00ee334c00691731982130c16c8b3d196e017465d81b300fe083c05f87a1112e208416c800d197606cc19983bf0eb6333c0e78b2887071d043a2829a82bb1d0c3a28019010605740e18183003e03bc59e87010dea0d8c006838300da331a1c1c7430e8a020c0e18183003e03bc860815102fe2cf4036800d0e921d0c3a38cbf199632dc19d896f08e612cc4b4415d803205740068297845a331a142c4ad0145057600c8b3d0e021bd41b1815d045b03b4041874b0e921d0c3a2806d050a007c02483828453017402f8d0e82bb05440bf8b3d010600343a187410e8a32fc6658cbb196e017c16e807f03660cec0378cd30986199c6608b3922da460414d829d197a32cc01580d3007e054c82a8473039e2e5c3ad8cce80df01fc02f800d0e821d1410784bb017e1e7c45587d700de08fc0f481ef05363302037c74120b1006600c917300de01dc837406f82ba006403782291b12003466380eb22e635e46cf874b0e921d1c872806d1aaa0b14024804721ea013414f8d0119d2172c6ce4229801a331c07584d282bb01bc24080eb0bb60dfc00c9173052e08b40dc874b0dda1c043a3874507be439403a806d058a012402390f5065e08a434f8333232a2074458815d1b16340c6758d5b031628320aec4d71b2235840f6815c8d3f1bb437a837b08ce1cda320c1c5068e051a240c297003245cc114800d1986332c3a38cd30db212022edc297003245cc037800d198203ac6be8d750e961d243a390e500da0b14024804721ea013467e8ce31ab635ec2e5c4b50316126450744d3850a0f7407791730e961c0437a874721ca0b2c17c84d300420074121824506ba45442e1c1c50199134e077806c80df1d2c03783e288e307c4111406f852e0064114800d00de331a14bc297001a332c00c822900dd0a5e00c8229052e01be3a386d500dd0a5e8b9800d19a6135c660427d8eea0a32114c01900ef133c8c7406f8e96056c07691730e8e0be414282ca803301bc03b8019045241bc006827d197108a63a18296803301dc0378d3100fe00646968d250dae34b439c8d2900be34cc4aa800d19724394691824d09a604d466d408b8c463472037c01900f601bc6cf8d6b1b1201dc2388a51226608a40e480e30d9e170c0db808a8b87003466390e51aaa0934168805f22120a7c13e8d7888e31d0c114829783922cfa114cd6b1b4616146c4800d198e43946aa824d04fa36246aa874b0e861d1c6bc82c5053e29a20aac04b00e101be03d801903721b5c037807702aa35b46c58db300be12fc07186cf017e1e6c45787f11b16003466582ef21ca09346ac4155803201bc03b81550dae06e403d8297098611c411485cb026a439407580850e961d1c3a087450b85172e042800d0e821d1465f80e300be02fc36790d30f360a7445782990fe207cc89b82ee88e301ec0dc86d70e960a5c3a386d90e8a11c424090e5058a172c6b18d4d06fe0a7c3678b0e8b97120487281b900f604d402f8d5b1b0d120600687410e8a33041bf8667228911c60e4800d0e821d146618acb22ea03ac47d846f899a033214bc00d19a636446b990e50976038c6b0846f090233c414f82971b0909f607580850e821d14872827d00d9055603b806f00321b5c0dc807b001a05546658d6d1b1636bc872805f1512356412684d3026a33aa0aac01900ee01bc0aa84710476058c006880f199e1d6c3a189ce8b870b34366829889a70a9406a906489231a6c63e447184521b5c0dc807b001a334c6dd90e5151211bc09a8cf088df358406a82a5090108a6042800d0e821d1466180eb21ca08a413ec021008e272c14c4229801a01b46614155845200643a5807700de1c0437a8747018607140f1836302aa11c487282c517a108a603780770e021bd4114827d06c6058c238427d80ee01bc00c849104fa11ba248c00d09a508a600c80770922003411484d384fa3302248c00d04fa330a240cd731ac2017c126906488eb199c6dd429780be02143a08745052e0a7415a905d049a3582143d0e311a908ee042874b0e8e1d043a29057052d05761bf807b0fca135c14382a119e101be03780190e82032c11d86c080df1d1c3a580190e8201bc0428745052e0a6c0f982cd00ee039c0abc4cf019901be3a0806f01961b0400c823a82ab00640ab815d02a9055e3a5874705921c0437a8363001a1d0c6608d751ac6360468885850676055c57c406f80321b5c0dc807b001a01bc6658d6d1afa017c0f7837f2316058c6be8d8b001a332c3a587490e8e1d141648ceb0542035414387e511621e7405f84b3160a134c24d8b0308ca36a2114c37f0032)))) (q (q (ReplayFast.packedGroup 6 0x4f209bc05d026d04e602e81388277017409d447980fe11e223ec07f08f9024603c8090851b01f4146447f80fe11fa145c07d051508b6385822c90c322b44324859915a216242fc8ad10fd214e455888a909722ac42f47ab91561eaa3c3c8af0f0d20ce4578894904f22bc4194807904e201a3f7c8270fdd20fe43c886a907721e44294835913a224a418c89d107d20ae44e88808edf22d43b74825916a221a411c82511352086412888e903f209443b481d904a218a40cc8251095204e4128830902321d444c47ed90ea22323f2c89710e51f6e44b88608faf225c40847cf912e1f3a00dc8b100351f4e458882a8dd322a437447bd914e1ba23ddc8a50dd11dbe44f86e880371dbc00d47b586fe06e416c83ba8f67017c69f47af81f201748614491835e12423d6c085204d1cf6385873c856702141594489810e1222053c081014d028e04080a28c371c3430d432f8e220cba245c0870915123e043848e8cf71d0433d429b810a0a6a149c08505250a5604282948f4702147e74299810a0a621cac745072914a638785288b3b1d0c2ce467f8e8219fa2cfc7430b3d16863a185a08b371d0c2cd40a18102028204fc081013d029604080a48c331c3430c46218e1a188230ec70d0c39187e386861e8a5f1c3c297452b8e1e14aa293c70f0a4d14b6387852c8cfb1d0433e46818e821a0233cc7410cf10cb6388832c86631c44198432b8e220caa39dc70b0e750e6e3a2839a872f1d141cb43938e8a0e4a3d0c0831f9105f6041817c82f7020c0bd4181810606022d1c7430b4501be236806e870702141c1479f801a44b23cec71f20611e6e38890008f230fd47fc477980963f7a3bbc04d1fc51dd60068cce8ee300346664739801a332a39bc00d19911bb60068cc48daf003466146ad801a3302355c00d197d1a860068cbc8d3f003465d4601801a32da2edc00d1969172e0068cb289af003465c44d3801a334215fc2bf0ea912b60e2908c892301ec07b818702bd12362f3845d1b4d1206300803088ef1a1c3aa4475913a1fb21dfc6830db90ee61d382c4850f1a443aa4285838a051a0d1c3a9034508b62b9822c850714344b5422d8e421cda107c1c50919060e3b481e082ff1f240f040bf8bae176427f85a0816721d4411408b81b6420a03bc339210501be00c87010dea01bc59e83b880df00641ea874b0e921d043a280bf0792032c037918120fe069c17986c10166412c03b822d12c101de00c80bf0e8a0f24065874100de41fc17986c1209602cc3a1847500321d1405f83c901961d04037907f05e61b04059874b0e920f548c081a722da07540e883d108e601dc8258bb50f66022c6928d09067234aa045c159030501be05f806f011605fc00c83d10e8a0f240e887430e822e4c141804703aa2cbc1ea8071157e083c059904b18f208cc6da4283801a32dc6628339197d05fe037896100321d1405f83c903a207541e8874119ea16146b78d97067225da045c06f12c200643a280bf079207541e883d50e961d243a18741034e022c0bf8477148905fe00c8745079207540e883b10e8233d42c28d6f1b2e0a0c19c8a2881170034407817e80df00641ea80bf07a21d141e480c7035a074403781350115083e02380190e8a0f2406580c7165e1d243a387410d8211941798284811700643a280bf0792074411481d5035a032c1e883d50e82083c6928d211a66349c8378cdb1a560b5c4aa8d350d8a034c12e808a841f02fc3a5874900320f540d3820f07a21d141e480c7035a074403780cb0e861d041438667212a1b041798477146209fc5084287877e34f2141c967031233b2107c0190e8a0f240ea81d107a20ec43a4874708e633d42c289671ade365c6768339031212cc510406f801a32dc6628cbf067201ba05fc28301da02fc04286cd0705060e2c284731ade365c6ae824f13f502fe14180190dea1c040c1835f03a204d405f90e9041d08b63a18741045a0a1c3a0815914aa293c52942878e821d145e6420f8e961d241ea81a701da1d04871820f11aa2342116cc8113d61a8c63c420f87aa25846bf874b0e92069c07681d100fe1d0c3a090e311aa291446785851ade351c6c08ced05ae034c85340bf80321bd4380818306be0744874874b0e9200641ea81a7050603b43a380bf1a4234cc66d84b30bc6125c1438a34817f1d2c3a4801907aa069c14180ed0e8602fc107822d1a8d083e3a58749034e03b43a1820f045b161414388cc841f03243a08d81041e08b467640bf80320f5414180ed0dea1c040c1835f03a2033405f8d3d0cce133c84a4297904a20ea05fc01905061bd4380818306be074414b80be88eb27ac34e8490817f00640c1828301da1d2c3a483d5034e1d0c3a38745077e438c46a8a3104fe02fc50843bf8e86358c6bb8ce3031227fc12e8d82852f03b406684b900fe16142398d6f1b0233b402f82d701a643ec019806c8507006437a870103060d7c0e883d5001a1d2c3a487431972331465d8cbf050602148b6918120fe32f40d38cb3052e0bcc178824f0312033450489ff140a203c34e84d119a50a0e00c83d50dea1c040c1835f03a20ccc1418b29003200341ea880f001a333c3568cba852f00641ea800d197632e43a587490e8e1d040d38cb3031212cc24b8a36850700346608cb9197606bc3a587490e8201bc33380810192) (q (ReplayFast.packedGroup 6 0x1b8c28586109a971d443a781a7034a013c0514d498be618625dac61b0c3201645da4d47860e04741974d45875e1a5404e82c89a87104421180309a833d2c7ae86671ec92e9e2f7860d174e221269fc081010a1a4c10c82ca94a329440334d3d874a0caa2b9c5731a1d34ee38f90389a733e5c77583391ecd34de17c83e69a6b1c8481c4d338d161d52698c5af096534be41588029a5b0bec18d4d2b8d6e20448ad4d299d3606247264d278bde09fc33548c791821d8c4634d258ae2348639090309a3f144468ec31b1a37201c42a4d199056182a68bc2091791344e06082f897071c445c14d11806a01948b3880e9a1f1c8439d4d0d831639ba685c1f90489342622c826b0c122a7a683d1bf1a0b41445964aa980a6028a54dcab31552100c54d4d0383fe08043844d0180fa0b3c8ad4cff83e2091267ec0f9197533ee2458bcf0b4e2f0a67bc07f09821e1a67ac27104aa3d8a679c2dd038243ca678c34d028d33be0278cec8b9317742e44ced81d20abc0514ceb839a0e3c0bd4ce981de33960e380cc99c703bc670c1c901993376267844a99b70ab40f9829284ab0954711825b1ea90956137825504da385a66cc7650ebe302a5b9c4ff16e5334e2f7861099a3125c24a8e58999f1a04343848894f7199c53d4ccd806a125c048479785421e5a665c05502591e5e047879722b933263188246998f1f043ca8090998b1d742714cc3a2ce023a660c0dd097632ea467c043119d32fe6128c2b0d0e19ea2e0c4570a1a17040324cbd81ea03e472445c18b82045200dc01b0f0932ee02e907a997301640184cb78bfa32d63938708996703143604c81848a00840384c7f8a8231e60e58103029d31be29d84cd08952456263891498430e3c14942bd857a305e07480a297af0f840ce875497ab0f04184839297a316bc04e81aa979b154c7b74bc98bda18325e3c4ed0aa61442412c82510f52f0e27f859c826303f40bd412b8262007c0954bc189f210625ddc4f90a4d2ee63418754922b0fd4223490d922a1d8c4864bb78dea40c221ac68b0db9084e2fc82130c3510ae215802308692ed61f7842c976740c45d7c6f70c352e9e403831897471c1430f4ba18b4a13e42944b97860640425cac4f90a592e4e27b852a87e31c0c30d861900b20fc42164b9189ee14a25c1c3a50ea92dfe1d2832c96f317d433c4b758b522dce0b9859c96df107c8114b6b8bf200c25b4c5f90bee00c25afc4f90b352d6617983e2968717d430d438585fa0e125a0c5ef0cd92cc6277858a96530e3c8704b1580fe130c3c3477381021dca589c01f043d2c462d385a0961f0fb42318444928f076c4a3808e961b014c0504b09961a06dc5844b0d961a3b5c0df8efe961b06f40dc81c11db12c260dd81b91dd52c1626681c30a8616542e94b03a18a1e3a57cc5fb0cf12bce02380a09597173427f859a958b072c081817a958316543d04abd818a1b0c2fd86c0952f023c4a381dc95270424181817a952303f40e1819102f52a3e11083ad0442088c182832c95130fb42a488f2950b035c020849b012529f622d87330cc123f634288fc94f70a7c0f688148c0714cc09e44818c061202537c53114d3160c2e84967805a03fc080844d0f5318a4317870887b70f6c1ee80ef0f52066c02782bd057202844b385ab0e1e291252dc5ad0ea929561fc83f70e1120e603e82d91071294e1d6832a84fb01f416c837f04f929468268238949f0cec07a87b3210e2cb2522c3db0ea928d6180832a9463119c0384a29899a1132510c4bd0f0d28460e880cc941f00ac0934a0d87ae1d524ffc03508aa126c03289fba2ce02424fcc1d3028d27ae343867e9397431484449858bea18624bec2db21e525de0ea8fee92cf04a409880ff0655258636186c10bf619fa4aac56f09ee10624a3d10b0f95242e1f98430920f0ce43d7490589a21b0a481c355069a1c22480c2d10c4a1b2c35948fd8bea19fa47dc7ab0f2523e6843823c91ef1a0c33f48f588ba179c035913103b923ce2668444858f0b1c3d948f182ba0582450c03501a22282477c2fd070123b624d809091d7179c0ee48e187da10b246fc02f085d235e385875491a30b4431286cb202a08e23fcc7870ff1233e2868114919b407c10f48cb87da1132464c37d079122d61be815e916716ac3aa48b1a09a1eca457d12f00cd22b626783ed088d225e06d845d112d22ae36782ee858f1f643eb836e85870b1c3a882c2902b0b3c40a82889153210427048a788361a448128618914b45ac03248a1811e1e5c144489f8f161dec174419f833e06843aa43f387e60fc4384489d80a20b0425580a2857f0b0415f489b83761e1a44cc06320a21eba44bc6cf097e138a44ac8090ff9224e2d6888f8752069a1b0c1490e520d6a1acc3590df60d82446c73306e1123602d848c82a701e40a946b180be1ac227ac05f1b4113ce27984f48117095c045488b83624322443c07d22c5220606e901290ff12f485d487985a60bba43bc07922d121d63858ff090e7015480b486b836241e2407c07911f90036006880e90cb01548874863801a3f62033c05b00cd018e02d806280d3016c034406580b601920afc07b02bd08de02f8236812701e4049428980fa0a220b0c07b02c1059e03d8166811f01e4047447b80fe11ea11fc05f047d08e602f8238847b017c11e413d80ba) (ReplayFast.packedGroup 6 0x292e3b38a4a995730743b18c2e991732ac3b18c8aa1db0e7418483c1072943ae1068c06a1d30e8c0b990e7825a06a2870c02b0529437e02880a0912b0cf444a8d2ca10f1a6436a4b67a10e29663b1876718a1292652c876314912d865b3876316c105e628381790b392f261058bc88a17142c28750d9880e408286bc3f5098e122a5acc3a716b142ee06290ba95a719743228ad2a1a716fc2c34c558b76315261fd0d30ec21d8c61f50d3989e1da462150d1a196433e86687610ebe3272866d0cb193e1d9465050cb8ec61da43b38cb0a1931d8c863c76913e1325e64b8caf8ec61da465750c38eae161a860c02d004604b285fc0230449220e41d8882a17b0a6c100c20103e6186a85dc29b005e2f3a85cc41b1a9140d60e5810302f9312e7e19035178d311662586a3188942de34e86a91921311e34e86a9188d42be088892ca15b00c418890ab8a061c22598c4ef166240d4287503d8b7e31723fcc0e30ff13b2e37587549d8f0bcc36e46d989961b621c2c385207a44d2624c69b18913b167628ecb0eb63b1a854c8611121429e0e180cc991332343b08c88a14b1c2c8054c9799361d8464b50a385e20b3284ec111124542667448514a12b1c842bc509183f20a6a846c0fd025d2fa62af85610aa62fa2845c55f0aa62632844c55b134d421e620875f1885292e3af8a4aa10b1d7c5b1415f85a6057a67ac06119e92a5e0698a96907306e441c48f581ba23d213ec1b904f9123606e848c822f010c08b4a1b8996286a841c0eb00e901de12d8076906f0fac41b507b81c622aa679c05f19e541e606c81dc8b9312f42e44a4f837a293a4b3c4cf12cd234612c88d081170b44045500d81024032787c03f1e1d364612d8d909af306ec6bc4603837e180a476c0d711d941ce0e485d8a0e31a3436e49ff81ae27fa443c2d9110d21fe070887e90f3037c43c4877806a21da82bc5a920ad405e0fd9016974712ec5d14a0b839e282a837c1cf070d3d9e01e8f669b7716bc6dd5069838a0522833c63717912dce2d48b7296871a2c5a1480f81a2203a830c7430e8a060401687412136032c5e781cd003121f6181887c96f31a145bc4595839e165269fc3ab1a7d2b060e78ac08f5b19cc3d6505da09a028c82cc0210529415e0b9859ea0ab05cc2ce87072021414e03d807d070941360628295005e122a825c4cd0a762c3a154c20d0551409e2b78526a04b149c68bc6f9206121f61cf83928fbf18f468b427784ee2f2443e87de822f143408b501f8056007c11250178682091a77bc5f50d0a186a667cccf0cf539a6181839f072935be26888b89a1b07bc6b74c07880e334a32bce691a1a3bda326c64d0cad30066008c050d36301a600c6a30d3a300280ac7290a920d7a809c65717fa196454f46578cb6195c56b4a99880e101454c440b806a102a2cac10b0b2940360728feea003421c09d4af381ca2bca7fcc1f304453fc627c859c8263073c0984feb81ae12fc0a94fe38e120fcc661c5ff00612e8e1f5849508f12cee1e4839d2021286e33a8cfa942707e414a440b81a2330c0314045808a114c304840a941713242ebc5970bad280e0818b3a93ef0eac5d149f593ea27dc505820b142527de1038209143527d64fa8a03041a27da7efc1f1048d3f7603a8073018a3f6601184449fa316ac2964fcf832602826c5c4ef0a1d34060f58d8a870f165c0be42b3870e0aca3f5d15d0fd634027e4c18d128f034c4a34e69831a061c7344f97974210b252bc25705a2295a7b3c18d01a6024247dc03d01a623ea794c6190e0614b2787c2a501253bfe3458d489dd7171440f87b88efb1df42724ed9874605f2744c855100e0c82737c0db04ae0b443c38cbb0f0600140314e2383de1ac270fcd2f0c2537fe16b90fe9b1709346c54df98362078268acd150d5901be03787389b9f17cc30d4da19b42385a6e1c2dd0fa90f2e1e587549b8316ac5c848fb831a23ea6ded0c5165936ee34a809d096d33f60db8cfc9b7336e46e78dbf031237326dccdb91b86062c6f44db9831a061c6e04db7841a184a47dc09111f604526dac801063136ce34586189b6300ec032840b0fa61e126d7c5ed0c1536b61d382f307cd36ae3918377207136a634987549b4f09341288e1e85d7474c1754da585f6082c2f68bc90e3642026d1c7d3081104f611f9087027936861268e2297a30ebc5e84d9f84b237fa6cecf0f1bf2097c78c4d9b873a0f8a6cccea51d6209c46e84d978b521d526c9cec31bae097c7594d9184ae09447944ba38d2608645d1832a9b1f01b46c6c0210485362e16886b087430e841ca4d898b5206aa6c3c1eb05be08e26c2c5ad0a4d22be45788449adb011c6b64d83809a41ca6c0c023005200bc7e3852a906f12ec24a8479081220b441b4d7f899e111a6bec3ef09111f0e0d990a48b2b16548274797a092090a0afc37f05421f0c0af8005002a1e5a3e1c7c30f821fac3ca8887000e023a6bdc3a31fa135e62c281668f2f0b3c3cb4d77836e03e409e4d7580ba06fc8ad4d7387a60f641c94d718b2e30aa6b7c2d7047d35b607280709ad71c246b2c4cb0ce20ff42454d63906a21a26b0c14906c52f561ce8bd49abb2574492811113551f1e12280270199063e3e3818e9ab71d141ce87549aab1ca43844d51809201ca370c5ef0c151b7e36f86e11a3d35360e38a8c8a17))) (q (ReplayFast.packedGroup 6 0x1d8c4f84c2d8c32016410f47ad8e8a1eb252cd02514b230fc5b3830f192529663b487670ec628746168cb1061e2962616d05706061da43b18a1d204a0e8c3a2837919260cac196822d203a043c0cc9129185a31a46418caf08e6312a82bca1d209932ae655898a8aab15544c8504d87460c0c0b9901d0f364044734870d2099306e06285d8812f409404b8201074605cc8b185a90e1a1d1482b872109fe173438485a10622306a82bc5a90e8a0e8c46b81732172176406480c5099240b46a585a107a61be481c504d8b5205cc3a283c307a6356c6a580c5209a02fc82b50958d1645a2280c5011fad3276083814a861f0e8c1818c611932450c345830f1b66327430d50598992252a64ec16f22e121a6239840122ea2cc4434856316ba20d464e90fe995b40741954c9d8be61c3439287090a0232722aac555137132ae2ac89a6993b10b47eb861c9933047c10e832e99270de4620d039212a1cfa60dc48b00462eb60968c4097370bec89243f18d161c7c77f83f11b9d2b3e17d820720b1245e62080530351244e6a1861890631624609917518691c568b1868b1492438430d45eb98e2306c64884730d51179634d8c9486d3307c8ba8c748403080486885a907461d14699431b8992122a04bc1730b52025c2cf420196c20804642875f0ece31d2100ca1d10620c6c100430f8d1645a4524830f0622350a100d02507462d9c4c18cab09de11cc1b487632196245c3458c99175a0bec2f583ff08461044100913b202205442f28b308bd71a2c77f85eb0e3632b21b4c983195611cc8128b6709de0e8c4898ca10ec232743458c9917360bec38b8c930bd6373c2118411040a080489d901102a22b3c8bb83671b6a219a18dc7670ebe409450e883107462d9c4c190cd166e307c277868b08e632645ce82fb0e2a0da42f583ff063612742ab85f118c610f464a45eb949218640a885eb205e3f3264cc20117a931ce2f9861c985f1a2c6e7483196c228744188a598ec61d9c617483d8ece32aa418d16d143a29648128831173645746398c9905f642a224ec76f10c21ff441e889106321274151866ca15330742398bf508020e8c65087170ec23274345916516ba324c77f8dcf0e4a0fc602c83f1225a087a649cc93215243fa8b2c68b08e6143c598885102a220d487f8eff1b9e438602c88cc90631d7c8708c7486370e8c6c58b3110a221540a88831100e458c24e831b06320224087820503521d3c30d50e189de1d7c4c18b9d17ee459c86682fb0e2a0da42b18d8b0d16213442a876f100e17c418c90e11929296650e9165204a29644c18c85195643b4239815122b22cc42008994a2ef30748ae8c731f9a3262620c1a50352039c0514a5994b231028b2ca1d21da05448b6875f13061d9c63a9167183e45942398b30a2eb13bc7e6516f804200bc216516da04a2d9a8b4d163203a186a65ac70d0be632d28b3cc1f08022fda8a1c5f90bee450a8b2c56313211596621856517c5458e38285f922192c7655882071639457663984ef188145664ec89950abe26ca85cc0c72171455626485d8a2a7020404384b28403080414a4c319e2e178c7de4be9a2760e4a5aecb5d17d2156c4d94b5d9862454c5ae4c31986231042ae8be0a2a7155c2b18be6a297265c3af899498c3020c013910c96bb2fd42aa8c6096ab0c0c091837906592d465a88b5d0b6a2d525a8c5bb0b6e2d428a4c0e905f1451e05181aaa28b0e541cb8085227526360418085072d156e2ad85651319450e1d1913b006205bc8865141932215744dc513d818a174a89dc30f062200c289cc083010206a2660c07f198144ce06282f892df16244b750a98be242a23d6c3930f5a1c22699c70d1a6544b63868745061e17e438450258b5a0e8c3868745143a1d54345912d204a107c89c841f2265409686685ad204a44cc89cc769185a136460550258aea4092899cc9f183e136c5fb512d8e1a0e8c3a285ad0eaa1a2c3b08fa38ec6275a617cc2f09b23032741cfa31f3e1264741512b83ca0f8a894c68b11ad358637c851720610c261e083091ac144961038318949318645248620a24718d488fc4cf088942e60ea902ca0ab1a4485c4a1d8e1a1a446bd40978b52415450e8691012d3f8e3a28031061e3f8a88ec3ef091d4466027809ea22f1d3c36a4c558b6e3152842c20d2109321663987631909443e0168023024d443614a901098b716fc62d51039002217c18f91030c21441e3928708a20b05e4669510387fe043c29650ff99421aa464950fd80b2015429650fb8d161b52559c207156543de41587dea1e31a3c36a50c38df640e282cc367063135ee3a28d7a96c341645b04d1d80b210c23ddc76316562bec59984ef05f61c5c2f787bb10c220d443390c30cd105de0bb8c24968326d43b189a884f309e45a04b6b9a3a145253ac20b14e9284e1848bd507821c8c1bb8a1306b505de0bb868d21ad10a6310861b08522daa873c2fb063105e66978320812f0e8c2d38179090605cc82a859d0e061c1c80e83950c3e128c21481a7012e3532524c70520391bc65258a48812f025c8734177a1ae120c04385a71ab61bc42ce8177205641c2563c207158d43a61b29038a0ab16a41d19054a1c308146e75085841629aa82ec70b1ab51aa62f886a90cd141663b39084943b438482c905d21d1286650e87631431) (q (ReplayFast.packedGroup 6 0x5c4603831b0b41301e2d48a650b3a122c0b88ffc82db05b42ce46d98db2252a5facfd717022fd2602c727169a1c225fac11906592f6601b8064954f30143238aa6975b0fb45c04afb95f638046c88f1c8ab7156c8a04275840e09d25cec20722692e6e1af81070e112e3e39490aa971b186c382832a971304640184b878bea19fc8be861a97030c141838030969b0c2c5c04afb969a2bea5c0c30d00612df636286da96eb3e1c71882571ed12dce5b98f5304e238525b9c25904be38825b8c05f1cdd2d566a3832f060a00c25a6c263049a383259bc12306612cc67168f8304ae3d8a2b2c7290a060c3438445638b5a3f1c018811b0a51157e2af85630ac92cae04e8d308abf3034628855f1941158e2b1856117ed213642689c50b7e26e2592d08b19552c764e78b118b6a270a57dcf4d1b22386a12ac25504e609bc12e8e0a956303fc080870894eb1a243a08754943b28747a6825f1c3529962d4859a94930bf417d8b7084fb07bc13e4a1d84b209c47064a138e4a18d218cce1f063127b640c84e2919b0a9420548918d9e1df243dc3ed0891192e32886530c962a8a430c20b14c9213e6068761181120fe26a88429063420483347eb8b5a14a23decd631f991eee0f9903e8f0329d418c4757a0560f9a2e6c5fd1985155e3af89da812f025c3af855713b516263298ad08b0f0164217802f0445155e3b38097812e276404b85358ec627ca277d09309c1120e16787ea84f3155c4dc40bf82ee274204bc0bf012e274405f809702ef1d8c4f040bf817e349429a89d5017e120c2e883a3142617342d68535012e1d142f785eb126205dc4e2895b04f213ac37384f1164a318c608820d08e6440c44886690eae292213cc27917022bec5ce8b8d08e608342df8a4884f317bc17d82790f7a20fc4dc899b13b611cc86942798e2e1c7463140bf8a6a275404b82791306162405f8535142617ac116842b138a256c4d4899b08e62ac410687bb166d09e629a89d5142614d42c48279017e20c442784ef17022bec5a38b8d171211cc203820d0b7e13c43c08cd289df284c29a858904f202fc42788310e2e17bc4ad82fb135213bc3b7886110f6219c2c38b2521d630422c3c4ef0b7e161c239899a909f17bc5958c53186e2e3c5ab8a1d0e3a13b4466483198c6326c63a8b63188613c42f78c63166e2e7460f871d041a0bec8408c0684f3162429a83a306060de465681730e7e15444ea89c5135209e44cd45898e8a0e8c2d787ef0bd614d629a8d250a6a17342d6876314260e8c3a28483219224c44b289cf106227b43b18589170e13645be45898bde1d8c17d858909b226922c4c76317be16245f54831a08e15d437c873f0a4e14a41b283ff021e20c488289ec9063083441844838b9a02fc27c84828a6b0e8c3a28535219224c4116876319611c5689580cc8a6b284c1d187450a6a432449887150ec627b44bd8763139e17bc4b282fb134a270c2c4c473109d14d63b183a30e8a0c0c1bc8cad06560cb40a88173040a043c2c4893120721cfc3898551139e14d44f645898ed21d8c2c48c82956313bc203847319a621ec81985870b6605dc203847304423cda53acd2f19a52966203840517b129261108f40909f1c74278884e8f031e0443d45cd87462d5205fc70b012e1d140b985a91ab61a5c38a8b730b9a173c86b80be943b2d5c8758c14936f0ef43f285c48bcb42dc2f28c9e8e2b0e8c0b987150e0e443427c85a90e8a24c45d649838e4221661bc9038909f40bc7e1483194ea2bd229ac83110ce217c42c884f09e216d429a484f9826301c61a458993861624433884f178e26d2498c5af0fdd0dd639183752071233617d908090d316dc2dd8c58909b16dc2dd89b68fdf1a3446b47158b5205cc1d18b750b4242e48aa46a98fde2212241c17307462c445ba84832172176224ec20912610fc607581aa861f0834873427988e6101c6c58b3110a2054441a82792021080652a844c8333101c6c588830c25025e1d18745204a287404b81990402260c181904d18c232641f8815102de433c187849d16ce1aa43af8c1d10d22fd2354cc1f10d22fda24ecc750ebe32121f8d09521a1066604b8a1d204a284c426871502e6066424e8c3f187a303c5c48c3718862d341f8847305f630ec3548ab1163a22441b38db4893b066438a8173109a284c04b8a1d204a17ac1f8895b138a13bc4ea899b13b625c44a689371322274c239871705f60d9c20085f10939066638a8097204a066238ac3a3012e32b438a85ea909b284c04b8a1d204a23340a88173033217ac4d489c513aa266c239884d06ca1cfc81c85510dee2cc41ff8db2909b13bc7e688671002256c4b8894d173624da2f5c9d706d31d844ed419982e6054450e83a30e8a0c0c1bc832d0e7e40e408781990aa21c7c8948c97187e347c277851110a2213441a903306d21d842f548cd8746458c6568a590e9e292430d8423119929661d18cad175a443452c90c2975b00840158bac94b30e8c886831114b20f4c14a83969a3f31d43b08c70995b0c0c1bc8cac995f0bec2778d1e94b306940d3804f0259025e52c8a1d012e08043b19025195e32c64d284d9132d32be5098763143a0e8c11690c90e2a05446578cb110ce20c44f64cb18ec620044b2897b05f632c41b3894099630c644ab8207128132be3b189ce9897) (ReplayFast.packedGroup 6 0x224a25ac5ab084a12d27eac01d004e0892778c68d0da93ace12f82711d650a8e15182a11d493a6e34a8fd49a5334a47494e6b9cd63bc40c58e9a9e37097c138826b1e3539b60c58e6ca39b39343048e589b3f367c6fe4b97831207721cbc39d072d0e7e0428083073e2e5a214c6910851472e017802d062547263488618a38f1a3c46b4d47874a351a38ac3af0e29471616591c381d202828e0c79b1936015414851b58e1a1c448da46a985561aa430851bd82b60f9a4acc95912d6044448d51bb838e079a8dcc4cf0b8546de3b38936a10b03d40df8136966707c48064ac7a10a2b1c59951b58572088238acf530e2946ce8858f66a36315248964fcd837a314258ec0dd1f1114d629a89d8909b213458e89da9abf038c7e643638e4e0d8a148c28f0522088a560cf631dce0cec7cc47e18386357a13ac7e104e91eb61c88ac10f59296e38783af14b546be29d879087f70fec2c98bcea35b2ac401848df8042237a8d5c04f014d46a6182832aa34f1a4c30d51a581d6079a7aac4d119c53cb6386819f09561a4c5544da19e5a36847034f2d9eaa095c1288f2c9eab3c8c1318f549eaf0b6c16b82cf1ead378e0db81af1bc5451606d82710da245120efc5e303bd468602d80db059e0ef28cfc74f0ea2069a44fd16904c6227a865c70f0e8616943aa4db58e9e1d4c1644b0b8b5a432a577c0471b69297e5858aef0416297a8cecbd307de00628cdc0570a4d215e81084ed10ad466626886c0995b17ec65651978d2218828cac0fd020216728c9c5ad0a59409e27b9026a3231aec57c4e67831a061c733518f85ba08f274fc5510e661cfc5564e9d81a2019a57dc25515f53a5e2d5852e95fb2bf47274e95804601c25a4ce5d1d2e062474f4afd9d2a062474e4aed95da2d241038afc95db082c1048aec994f19546534e7784ae39da8b4c03922d14636138806aa31700e40325189865221ca8c3c029085d461601a808e93c31d7c4f0518181f204da8bfc0f902c145e66818292a2ef13242cb8d7ca2eb13246be5171836222928b6c58302f9428616990a09daf06cc76b516984c6018a8b3d06109ad45961bc873ea2c70b743c3515d806a0192875c1cf02f5418e02c8031082e43aa7e6c2d520c63f328acc92b0eca24a28aac1b112122cb28a2c2cf05dd204e4098798a287012c112821f0d261862475c0e111d545060fc8242970f040c5c3513d809204b2896c4c707ea1132410c6251b0e1f74410865ea25309ac6e9431b87de0c6a35cc4c50d710ee634783b8a24b03ec0a5510583a20532881c1111a590bae06d82eb00cd43fe25d84e2a1d701641134bafa1860cac3a88baea1c30e7c19743fd8e0616742d083fd0635434e2648488a19f1d0434388d6a19b17ec31a50cb9f8e149a5d7cbaf207128d61d28a34a1730dcc8224a3586e628d285bc05918c140b61d183950de60e5c0428d7b0d0e1a54816480d81c62032125c05b049542ae10f8c9b052534c601b80f7030e03640b08d3100c9011624a8044a153405c2268201005e0d2412350a38672096c3d95095837e14cc628508f8bbe06d483c45c1806e1702845c1b7026d0f3e1e78754a10314342044ff18b4a3fc283fcbc7229d41ee6968bc79a362f1a82bc0db00cd41361058780a07f1e24032503385ba0eea817c6750915229606c88a48ed716b43b54ee1866e0cd4770401b8036019a812c68b083e3522806c63104893f3616a907a81170ce40454cad8d0632b27e1c1d520193c3e06a8f0e84271a4c1094c9b873e326a5ddc5a51775305607d906897af1d1460a4a7f85c229fa258c3a917ad12be258874f095d3e2e0d88c509f13115401d80648fb31f643c48f7780c6001c11c4cfd80f633f27b6c04b20813d4e17880cc9e83015c7c481289e6f01240384e7b8222453a73cc3ab0ea939be36286d49c430a6c1654e1f812a428a25ac081010e12d270dc6f90df604326dac0e5014536462fb84170c31057e06a815e959716a45654c37986e18826b1c3d50031355638286f706b934c685a8784959729942d08acb1a3f073c0664d1589f213f48274cd38386413a661c057025905be018816f228932c67a28e4104a23dc25fac9410ec624da2e5c21d17e90a9e13f82a684c31b5c13085ca995b1aec33d4c61810e318260ec743183932ae6558f771cf60a8c7954cab99560a7c1528e78995739c41508f26983b2d346554adf8dae006460e86a08c8b19743228ade995713fc6aa4a13942611121c0c27f070132860268072970f072c0a446ad8bea186c63a8b8684c341fc13082a10d5923b602088ec985b1c140fa8c2c99370c0c1964c99a1da0f4c734837a93e732644ed876713e532663af876313b1325e0e6904e962700ac5894c859eda38ec12b8f8a98eb016430c4c63834e06ac0418c1501fa41ac02b801918c30fbc018436d86da259262cc13718a700443c34c5181ea04da621c2f3059930f63af876713b50db61b6894098771c343aa86fd0c3530de21685f70c35307e179829b0589157e2af875f22b130763a0907d1a290a263338288982b00bc0158743209e423c0658bd397a60062609c3fb0911301e1af835b03a20522280c70d180e1c345c785009823030c89e4bf5875a2fd2607c4cd088d05a60b481a5038a0432606c1d30219301e1808d5492670dfc499436186c20d620b8c5a90a0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x180e14f80eb23f609144718aba86b31b4478242c3809a03ac357429f9c9e3984075829f1cc60b0c729815b00ea01b4726844f009a094c8e686c910410b0e73086cb04b203ac03a90e5089e119472691cd10410a7e7278e6101d60d6472982590c06394403a90e508ca39348e682c3053e29b436886210d1629ca5eec0eb150d0d660758359150f119c03a43599c9e231c0758a8707ba0f548dc8358950f397473083dd0e7e0f5472a8e57066a09743998a868cc739845ee86631ca92f761a18d8d1fc9198e07581c7118e03342678e630d92131c72d84cd1cbe12e41ea8e530db609bc07186631cba1ddc2338e59095e33442298bdc8cc71ccc22d85dd09ce2114429866314fa188c67f91cd08ca2fca47cc8f9027535de2278459088e0fb472c4603899e03ac0428d4d1cae03342e182dd0392070c7238e5f1c920cec65e86030f6e41d491681eb046e094c73046039aee180c2988e5d08ce4014917c023223d48b68728e4ca45706f402e833b027a43cc890913f002a08fa09ec011002604f23fcc6cf0ff148a60d881b3244f391c1a88e56a44b12fc910c6311cc5487606780ed1b7e03bc725921d1c9e488412252238bb2397a910c0cf01da36fc0778e4b243a393c0fd81fd005e031466b8cd5088e11348f3844f1cba462c2f387890f9e37e290fccd719aa12ec25e8e5b1cbe4794896521d83620b5c12880771b86486e72a83d11cad48660a38e46913f0b3c14f889e8c57335c66a802b021218ac3848b8f0e4a091a315c02b0c56091290bd0c51f960ccc1a8813b1c8d485617181d9241203c2909d18d1cc148460ea85d8a41f0e3c0ea83c8a41b01dc905c3d11ca948260768e532176398412c826f04ca393c72a877f1c9942ee0758e4b08ce39742f38936a0770e3c2ca84cd03aa2a3466b8cd52412396c3c885972176151c8278677207548261c784cd03aa2a34067805d00fe12ec3d2829724123974825853b1cb2334422283eb08f600bc332829aa413033c02e84bb240f01fc1de87cf240b179c0f052038c4a398262cc8451082437462c51a381da03323e1c1b305a61e1a3dac1b300fa0b641de87c3234606143da83bb1c920df40bd4f5580fa0b64879408b816202ec25d84bd097e396c72f8e63010e44b47aa808b1ca532e61398e6087e70fcc65c516999ae33548b480631c9a00cc0f8803b00620fcc72c520186a2393a8ffc1d3029147f625f8e62a3f707c47268a6b0d9929b67288e4d1ca60b0c14f8a6c94d7335466b8021005e07f40fd91fb03f2081407580ed1ca60b0c5354a6d84ca29b2535c1f91ca20a7c72e8e4b0bce39841328a6aa3f7119c8f38445018a01c28fcc6cd0489442607186d109cd41f622787909d6711944744e2380fa388a680c2591cc1240606f81b50d61163e2c78e511bfe1f7441186b30cca199c72d88d18b2e30922c7c4cd03aa335c66a8a8d071e03ac2ca8e4b0362391c2a4906d158a31e42c7835523d645e2358c6cb0c4a096416882b300fa01ec0098e511c92234411c838f053a1f7483e88230cca1aca159c2d100be1ac48ad8d01221207a40f788111c9a0a7472886b3056630841498665071644322c6c62514a23aca11ec6cb0c4a02ec0d682d1098e0fd42c689011cae08f45468e511bfe1f7440c8823101a1acc2498665091524060e081b91cbe165c724458d87ea131c3658c2b179e124c33284e312022044424423d87ea1b2c31280bb035a231c1688cd719aa47e472481b70376391c72f85490b2616348968149029a007c1998c05047a17ec3ee83fd1032124c40651f98c4a02ec2cb8e5f037e06d47238e4b020607946758e511bfe1f7440c882309ce16f435b51f39c9603c40d989771cad2946001801314a1022e31181c9099a18c47278e6105a2096446380cd01d636fc22f91f71cb647cc04551f780fe12ec893408b899a072473088c7019a03ac6df86311c9e096416887910a92391c3ea808b23eb395c1e98e54a3e70724266843d0bb11f563ea8e46a3e3450472851ef84c639328f6ce6104a6056c72651eb875e02540d54d4b8d1a352a784c5e70bba3c22495c91d124615844955045865641148f4c0550251479e29f85370e1147962a18547209120560718814a3c7030c0364e0b9c1626d28f0c54d0e11477e0a287290a9d47764a489190222250a0b6c5a902d9476e24d84951cb522be06e88af1e09433626790cca1ff1c3438881f1044943368068631005e1132798c059086534460688d10825f013c0974f1b9086135423d4f05892a43fa770c75b17bd3ace16f825f224d39f606e845d09ce1d740324e77a126138a739c4c51115380638f86bb219937f66fe8f311ec609447164dfd9bfa097c1298e009bfb3c741358e0c9b9709248a08cac9b8f371c79182731bf9371e13382691c2d37161b28ee11a712cc65988dcb1b8e09646e24dcb84be09c47394b319cfa39dc6e5425584aa28745984e0ba15e2592704c25304be38226f9cf0504be37ca6fac26b04a637d26d0c7050ce62cea6c9cd931b42377c12b8eba9ba704240bd4da19d6609646e94d9f9b42382c78d8d9e9c173684132826b04a6382a8eccb83075204aa8ebc9970ec626428eac0ed11d1474e0768074a3a32ed42155175893e16348ba51cf804200bc2184b4982460eb42d69138896b1a4425a46578cae2d22449c0810106) (ReplayFast.packedGroup 6 0x2d46df893303f902d602284bb1cb612f472f80b51cba119c8d740b58166393c02284bd1cbe075472b81d31c8e0cec0e48e4b039e32f406385e722a901160d681331c96011472b81d1039a07547238cbd1cbe178c05a8e5d0a6604dc3dc8819103a21fc3b2856a816b0dbc6df8467078d0116063804506de36fc05a81331c9602cc727805f035a0b741de87cf1436391c0e988d31cbd286e0598e4f00be031c05a81ad05ba43cc89f833b047e00543f140b5818e02cc72780cb00fe01ec05a8e5b1c920fd40e581cd039e391c72b8e5f245614c4299844508ce39721b7c1331c96031c0598e4f035a398412f81fd1cbe178c14fcd9500d505163e781e08267031c02280b31c9e06b414f81c3038e36fc7248e5700f60b744999126818f03740708132808b188c0598e4f0196031c6df820f1c96051423284671cc2396472e86250bce398c53680b31c9e017c0d68045225a14c41b783bd0f0e1f9442084e1092630ac2c185cf0b8a397a1b7c3f50166393c16e82d71cae39440e681d5143501160598e4f00be06b472d91db07d613844228843108220b426a8787008a11ec16b82d11c9a19947288e5306db07cc1568294828b032c0618e95088d031e31180b31c9e06b406580c7028a111c48a83ed1cb6396403f803b1266092a063c0b31c9e0b7411a82311cae0dc406341458c4602cc727836d1cba398412f836f000605121b6c0b31c9e06b406584631cc2396412f836d0076398c1258a6d80fa01fc7288e5b0cea1b12499c25f1cc116363618e62878f030c03a4371a0a201aa1b7c0b31c9e097c0fe8e5f08c201ac3c1912f218a33cc72b81d1039a391c7248533197a422a0a2c0b31c9e017c0d6909700f639240e581cd02890db612f82df0b190b0e681829a83fb02cc72781ad03a607547238dc31cad05163ea8e56827f037c06d81339c96083c6df40c783a207340fe8e46816704cc06180b303a2074c72b8e5f018e36fc0368021201a398c3ad8940818f031c05981c51c96036402d81d31cbe074472b8133035a018c3c4912f0f9e1f5c09f91411ca212f47aa413f8166071472581d31cbe04cc0d68333028a0d1c49a8e5506e20dbc0f083150b760db2063c0b3018e335c66a80390076393472c81f1048a090c393834f027e0fca059c0b31cc22ccc199820f1c960f1c7318e47026606b48fd87331ca6037c16a86cb058604ec177877b0f6d1b362308e60878f4034061802100da02ce72380b3078e391a0fdc45f01ba12f412540b39c96071c72b81c91cbe070c72481fb048640341998e630f5e02cc3db41fb9c96071c72b81c31c9204cc0fd81f9126639421e3cdbf026603641e38e63201a07c4726803900c61e0c8628a73035a07345368cbd026d0f1e6df80d9026606b425f86cd199e000c00280390fc6393416a82db14e6394c1e38e50999f04cc36680d9035a333c03180111a09333e02d8133035a03643668899212e392417081cd1cad314e01c8e4c858714c40618c531cba01b402690cd0586398a629c5310196030c2338fd900e12cce0618d8e8267314c599813298a7030c121802103e201b453f8dbe96672ccc06182411cc21ccc729826511ca3932599c0c323f104ce7308dbf04d609cc1388e4d1caa394c53383470686391c09983dd1c9524ce1cd893294ff39341358e608d9b0ccc0618243228207c47288e4d00fa0b6c53f8ccf0d9a36fa53fc33304860084061806d14e73984099cdbf0266398c539826b16663932539c1331cc629cc1998631049129ce0998e631b7e03640d680cb14e6393401c889900c639243c18785039e43143e98e5f02762cb42988533002e39743188b0f225a39640228e5a94e704cc5998e6283fb1ebc72441339b7e03640998e49039e397c2629005035a031c02d8cd719aa07f413582731c9a39540f88a6719fe0ccc1a483410c5a1c2408583f31cb246fc6838c530f0507f672f84c503fa0ccc5338e4d1117222c538d14100fa39420fece571cbe03640d690d5016702cc53f41d7855a0be2099c1d9026605440eb807b200a032c34c8dbf19ae3354538802f03fa07c40fc91e51c9a11341358633111641242618a731cb529c68028dbf097e03e403d81ad14e140166df80af05b60b8416a8e511cae394c0fc81d1039a391c72483c71c9a00e41358d5311310f1e53383c719b53a7e46380cc9ce70b7c12f84b9099a131c35b8e5f1cb6117c06e91f70b7a139a6c6c0dd0495333e0e381d51c9639cc72f4a738b26333c1fd4a6d8c6214c401788e3899e1132410c2db1cc60b3c72986312439053e0e8814e8e6703b4122806d1cc2012c02691cd18e6083c076807508ce392c72e85e713a1198e07785c28c0712ec1f5847a8587396422884bf01c2179c16187d1103209a427342c38bce03846fc42698d923982107ce610586083c8728e4d04ca0f74729420f8586083c14f86631cc2231c0758e5504d239340258cff14ce0554319835d08722d32107c29f1cc2083c87283471c9a09a472a42c39cc2231c0758603038a0b0c72c87331ca603345ee83dd098e397472a84af23b63a7a399c2e30c060a7c10783471caa180c14f8e6117ba083c7f28e5d06ae0084399873b201a1b6c73186c915cd180e07586031cbe0724357c8c708dd180e72386af053e198c72b8e630eb62f7472e85330c051abe14f91fb2019)) (q (ReplayFast.packedGroup 6 0xa5c879912f0cca2de414685850743133472f428d897200b400f847f08fa0fac2498e59085e113c2328dbf1cc2097c035427d851a133c1468107020a335c66a87a904f90d5e022825904be394c8d18dbe84fb00b414685c9051a031c0818e4905ea393c0168105020e18cc1d087c1076203cc0158cd719aa397c13e8e5b1af20dfc72883570ce61c242a688e284fb392413e8bcf0916169c2ce427d80be199433a827d1ca118ce66b8cd50b92397c2608e5b11c632fc8f045c98a92238a1d0c28d018e040c72481b905ea393c02f807b020e04140578cd719aa0ef425e8e5f0976396c2a487a922590a360638e63020639240dc82f51c9e017c03d80af051a0e841de87e50c6614c40818e49037215242a08e5f1cba1d6c2e446338206392403d80af03720bd4727805f0742456c40890750c66397c901875b07620bd47278105020602bc01580450d7219941ab8e511a1a0ccc0a64633805a28a21d0c105020613142618e5f1cb64064896428d808a0a34392872702990a363118e63020639240dc83b105ea393c02f807b020e041405780f3005a007c0158cd719aa1c242fd85f306ae39441cd81ef06fe0e84443828d053a199c72d84bf077a388c3e081670446160c7268ff70412397c3ad8bca874301ec05780f30fd244043e0917b02ce130c2c18c251cb50d5e14d83a105290bd66738105020e335c66a83570e1200ac3168244844f18b43198708815f1f1417a8cd719aa089c72d862b1cc60b840578e568c5700b40158cc90c6219c41868d02815f0bd40158243044e396c26387c505b6394433b82f5017a02e405780f3005a335c66a8333061a0d441a98b8f0e12391c2228507165a113c61587b904d2124c4f642278f8a0bd4015846d19fa0c346828e5706a2089c3158e6305b63944149868915f20912315c02d0c62238c281862b0219341618687c505ea00b466b8cd505c20b647318e510c6219cc681cb8f11c5089e1be8cfd06660bd405c80f306a2391c1138dbf165a1ec485a8d03099e13347318e5f05b635e4728838f1c91340e17a802d004a011406681d12412398c3188446844f02e467e82f506a2391c19980f306862cb48018789193611b4015822718a7403473142278f8a007c015869905b62de4728828f14da089c6294cfd85ea339e01582428f8b0bd4015824305ea1f1473182db1ca2424417083c11cad1f1617a802b20190bd6012802b008a393c16f82d105ae398c7298e5119ce1f1414a82f50d811f1672782d71ca20b7472b8cfd071e00b4012801f2276339c16f8e630056335c66a86730f8a397c9088503215a152c08647c59c9e0b5c72882df1cc619d472d866505ba395c67e838f1c920df41688e53008a009467391a31b7e33a472580bd017203cc01685e30b0a35e43df87c5225e0a5c40f847f0b8a0024298911f089e0dba67ece4f05a2394c022802519ce033416b8e51005633ce178829299cf393c16f84cf1cc523264648d78999f0f447294cbf899619c467d4cbd87a6392a2c6cdbf08ba177473080c70b1a462c0358e4d04be33fc727458d898e12f4063878d1032139c36386c90b1930760228148904712fc72d91db103a199c1f58f1a8fbb189416f825f04721f7440c88231ce5009e0158045243212fc06385ff0c461a640178cd719aa017460e80271c9e07e431987971ca2398403e82db0d92456c3c3881110821acc33286671cb6131c65f848b09fe124c83e84e2804f307406381e9004e011416f8cbd00fa01fc7288e5b03e6131c72691a31b7e094411c90b30f06339a65ec2df00ba12fc06381e921e644fc11f83390676486a60ec027037e06c40de8e5f1c96395c2668ce89667017402f92011c8d00460de912f00ba031c7aa8e510f0600443c382dd1c9e18c46854a73837a017406388f914da1e0c89790c502762cb4298801111a643347314a6d818e286e059806491f306f402e80c70006001401c8b2d1c9a437467f86311cc6234e25f82e121e5214e12b90568fef113c2f387f71cbe12f440ad1091cc11fde1fa844f0bce15440638cd719aa398423586d1221213a425f84931cc6435c6b28c2b0fee199433a866f130a164c7268e5100962054471862f0f523fec5c09142902b012c3688cd719aa151c60e8f6d1ff61c246648307044e393c14e825903de205240ec0c71cb6476c25d84e08fef076417188c70fee47cc40e47f79cc209944638205089e119472c91cd0fee395c90a89768fef1b442f380c710f21fd43fb87fb10a61f3c40c865f1bf213a43118e472362476a40ecdbf04c612321e3c4cf06f7011446391a286df0364032428985b60a2205ace61016a0fd41f68e59095e476c2298988816b13341078e4b181e1114298853b0a92397472380b51c9e18c47318e61118e0744099c4bf0265074602282d503f904ce0d8805d018e179c364845b18b2139a05ace6103a213341078e4b008a231c05a813305a207f68d18e528267303c31184cd088a14c42a48e47036204cc72b80c71c4633f4728903b1c9107461078e4b099a11142a48e470362150c29d8531181e188c0228cd719aa02f425f8e630f52398405a81331cae23e4199833907923954181887506f504ce19d9001231d02d612982591c9a1de47294045816a36fc022844f078d02d602280b388be3982022c0c70166393c02284bd1cbe) (q (ReplayFast.packedGroup 6 0x8fe67f8e4c847b00e4067836f00ce392c13180ef1ca5050e12b813f225e01aa09ece47037a1f5209cc5f50c3d04ce7288ceb1c91043602d8fc51fbe3944726807d05b200e484b410784860d4472383431caa0d2c12287270666188c0128cd719aa403452a82271cc6398439984bf118e1b246df803104e600cc063845f14da22643c5878d1c921fb440c8a7d0cbe138c72e86050926041c72c91db098e1664244410788c6145c21540af836a33da045c1090216089a012c139020e391c0868e4f06760ce472b8e55004a06c465e4025821a393c0838e4702720cec72b83391caa333c0838e47004a36fc04581330c4602bc079802d027e095c09e84cf0fb2400c09b8531088a113c5289126827b04fc04581071c8e04e419d8e570286398a086c23d0271009609c8333020e391c01580251cae0cec05ac2431c9d009605a8133004a011421d9209019902d600f8072811702d40458e56816b04cc09c81071c8e0cec086408b811636fc25c8025008a033490480b5016312f472f408b811604e4199802b04860a32045c08b016202ec25c81330c46041c72380af01e600b4035844f088a14c409b90030fb204369128e4e8117018405d84b90272041c72380f30f06431485981370a6212ec0458e5b021a393c730833b0672097c09e8e571caa0f44078413d8266188c0228dff151a3942099c02d027a111c09c8333020e391c012827d1cbe04cc11f81b1037a06dc7258e571c9233a4729920f1ca236fc063844f1cc246343c5877b228908fe016813d089a041c0998dbf018e111c22785311c8e02bc0798137047e33048018e5b0f120434035828d9266393a099c02d027a113413e8e5f0a763974223844f0a62041c72380af01e6009410784651c96398472c81b10bce04cc09b8e630f720f1c40c8e530fee207213ec0c7005a04f4223844f089a140c29881071c8e017405780f30b6606fc25e823f1b7e083c2338e4b1cc239742a78cbb18b221fc2ef8721121a18fc488423f805a04f4223844f089a14c40838e47015e03cc09b8cbb2006000c81f413d820e391c05780f3097213342638e5f1cb606fc03f80c71976031c0838e4700ba12e42668e5f037e02bc2638e5b00fe1e1c3c1802d0a6214cc2248e5d08c6119c72c8f891b7d04e60838e4700ba02bc079802d027212e426684c7099e397c72d8e63037e01fc06387a52242206429885331cba04f4224844f08c6396473086c91e0904f609c84cd1cbe041c72384b9037e031c07980af098e396c03f912100ba1e9440c915b1022133c73180c5003e188c21d80711b7e398422f86c909ce16ec35b4139805a0a342238623088a02bc063813d1cbe14ec72e80b51b7e0a5c09c845d1ca61edc801827d20ea1e247278065000e08fa14bc02d051a111409e8e5f0a76397409c900308ba1e24159413d818e00b414684470c4611142818531020e391c05780f319ae33540df84bd224201ec09e8e491c9e0424113428d889e0a34801878905ea36fc14b8e4f04fa394c159c13f24250436083802b19ae335425f84bd1cc6397c664862b061a23441fd810c84fb00ac134827c852f0bd46df828d20061e243db9075089e02bc15982971ca602c413e42f5851a1ee440c844f004a083c23284671c96396472e85e7103a1fdc729827d078e47f214bc44f015e24cc14b80668567095c4298297800e08da146c1071c8e0a340df8e5f052e04e60838e4701e614c409c4297808a1762146c1071c8e03cc596427d820e391c05780f3004a011406691a3019e03bc6df8e4b03622cb43f1900300061e2450d4269897e314a11ec02b1aa5050e3588e60820f040c724802d004a011417a8e4f051a0334067854d020e398c0a18e5b04d2392c3318e5304fa06ec72f8549088a113c11e8e6084fb0094022828d019a09a472581071cc6198c72986cf097e1534067827d1cae0bd472781031c9201ec14b82b284d3041c73184bf04d10a5e0838e6305ea480c7274269820639240d782f51c9e041c731920305ea393c02f81031c9201ec0578025008a0a3406680cf22b620441de87c10286396c0838e630a9a09f472b80f3005a13d419983c906fa059c2c18bcf0cca09a43594143820e398c2618025008a0a3406680cf04fa395c17a8e4f00be040c724807b020a02bc0798297028640641e48e5f06fa06ec4bf8d78852f041c73184c30a9a0094022828d019a033c13e8e5705ea393c0818e49015e03cc016844d0c4618cc9114107808a09f472b8103020e04140168cd719aa19cc14b87091b42050c2e44297851a19c436186c719aa335c0228103020a041c13e8e570ce60a5c72d854d004a03340678e49015e03cc1aa83c906fa40ac72982ef0fe642d46bc8e5f0a964842338ccd519ae041408387a8852f19c433a82970e1119ce1468107020a335c66a87a90d8918ce02f807b037613d41de83330f8223222e4c5fb11c51536012828d05ea0e86727835786ae398214bc35516750a3613e8e5705ea393c1468d011ca647b46df825b24150a3617a8e4f018e0a5c72881031c92041c26684c7099e397c2d18e5b1cc606ec2c28667051a2afa14bc1031c920a5c0dd83a0852f131c14b447f893e1d5214bc1031c9201ec05784b905ea393c02f83bd0f82133c079802b1cb60a3414d837d1af20e82146ce5b097201ec057805f0f4a) (ReplayFast.packedGroup 6 0x24340a1c22f0f0d02be01380b101de392c1fd85411cba179c2a48e5f0276033c0aa8dbf00b6188c2c68e5b015e08c411a8a80827f0fec66b8cd50a8a1e5a09dc02701620fec0aa8dbf19ae335409d8e4f051a1c9409f8e5d0a7241241218027016203bc72583fb027e397429e8e5f0bc604ec72787c9019e48a40f0413f87f6009c0aa8dbf016204ec727828d0e4a1e0c06780c1004a335c66a845d047a3e247268e5914ce07c41a783f282771e0c0aa8dbf1266009c1fd80cf02aa36fc08685411cb9043622e806a81630fec2a08e5d02aa36fc36683fb0a92397c2a08e5d02aa36fc72980b11c9e050c42284bd0bba2052058c1551b7e01140128147069e0fec3948027018a335c66a85410a8a295472e8227088e113c0868e60804f0094022813f03a2133472f81bf1c8e052409f81d1099a397c0df8e47016204ec727802702aa36fc2a085491cba397c22e85dd0286211440a413f83de39440428045019a05546df805b004e04fc09d8e4f05a2131c72d8257099a397c67b87f1099e22ac73141ef8162009c09d8e4f05a205546df8257027e016c03e8e2321e6188c89780691cb20fb40f78d7f1abe398a0f7c1551b7e009c09d8e4f089e050a034c03b08aa01a20f5c1b11c9502c625e8e5f004e04ec72782d1027e05546df8257016204f472b84bf0976398c72d808712ed02c6012804502921524058413b804e0b8c0228e61118e033417a81551b7e398422f80270da209c4171863108761b6c55140279ca6009c73040c780761154457402782aa36fc01386230276009c46380450c4a055c7314027918e05546df8025008a335c66a820f004e097c135827303fa393c7268e55019a299c0f883490efe0d041f98e5908b2396472b8e63099a131c21d8e5f095e476c7704027841e398c4638045004e393c0f580cc804f07bc1078e63118e011406684b9004a133421f84430876397c06380331ffa090401340c782aa36fc22f86c9018e01a43c5878d0fda206433084e70e5a17742bf8e5c83df05546df81ef027704ec72741ef841e398c02281eb151a39440638dff21661e0c0aa8dbf1aee05540358dbe83d70b7c0aa8dbf018e13342638e5f1cb61b2422f91f70fba06ec0e081ef1c92395c728838f19b607ac72641fd82aa36fc12f826b047e393a0aac26f06f613d4726815503fa393a0aace6102aa398c1e38e530da20fe227ac37b1cc2055473183c71ca61b4467f8e4f07f30b4412c83f910921dec27a43f986f639840aa8e63078e394c13786d1027e133c1fc90bb088d0dee73081551cc60f1c72986d1027e231c01286230c62393c168825906f61fd43fd913f103208e40f481eb1c9a012c01883f987da0fd472c8e5b08a63c121bdc1551cc60f1c7298e610c62393c12c82d10da213d2137c1551cc6083e26781d1918e011406641559cc2055431186251c9e08fc73081550c4a393c31181d103fb29ac12241d19cc2055431186251c9e342c72888c7041e392c0228c81089e11942338e591cba179c41184c70199055673081d1018a131c72d81551ca607f421d877911d239642578cd118e647342298bda83fb074473086c9041e392c2668e5f0bc632440e881551ca607f41078e4b099a397c2f184c7210e1a3c345868d0d062cd46438c19191e08242f791db0d5107f61078e4b099a397c2f18ac9098e396c0628e6108761de447491cd095e33446398aaa82ab07442638e5b00fe083c72584cd1cbe06d42f18e610d92031c25c80c50d320b8c16a86db02aa2b6c46d843b0efa23a4668415585c60314730825904ca393c72682f5087605520e8ce61118e009466b8cd503a20dec729825904ca09bc7278e4d1caa012c0f8803107da0fdc1fc91430646089c38482470e5242a20e8c8c7008a07f40e88e4f23f6083c72585031cae06cc25f8e610d960b8c34c86db11ba236c6af45039cc21b2c1718699041e392c12186db24522ccc25f88dd1abd074673088c703a2083c725853f1cbe06d42a58e570a9a394c09f86cb0a0621e22a6c53f1cbe083c72581b5098a231c0e8804501da2a3472880c71c45152e2628e61118e083c7258045120207f229fce61118e07441078e4b0a7e02ec0d981af1cae3924364858e8a7f398446381d106f6394c09f86cb09ea140e02f88c7004a1fd43f8913f162a08e46c38e5b03d239341fa804b006113d609f82ee87f7009460e4355809601ca17ace530da204fc26784c71cc6396c12281f103f23934728826514f504ee1598e5f097a031c66b8cd519fe393401c82f5099e131c7318e5b1cc2117c13586c900ce22bc3c1878d1cb2431440c83ed09ce177472e8463089214c42a085370a7e391c82481bf048e0ccc09d42f5851a01143e342b3899a335c66a82b3089a479412242b3805e091214bd22901b20ccc02d8025008a09f472a87b5097e398c65c848d097612f472e8e5b1cbe18c429d912c851b092467f8e4d007203bc725805b019e48a413e8e5504ce018c89782451a16487c7288f55243a489a13ec333068e0d0c7238a731cad043613e8e53051a09c472a8025052e395c1598e47068e190408681b31c950ace3c182971cae43140628cd719aa06f4086833306920d0409d853104010436067810d243e091a14bccff1c9a033c1a18fc5113e3942146ce5304e209f43c487d704920ccc446427d847a)))) (q (q (ReplayFast.packedGroup 6 0x1ba218cc2fd06310e8620d919686af0d5c1d08aaa87f3015c8608430878f295422243bb804200ac09443a195360d5c2008a9e86f70ca4665435795322a6a1a9c927135a04444af435181ce02921a4c11121310d06847913106dd0cce47588e7119d0bd607b85c085df1a2485242df81fa05f216bc0fd038605f2159c0e7052f013c050428f8c8e2b42146c5070a0a3f5a13ec71117022f4c38442799bfa09746e3424f9bfa371c12d824f1c0d09be02080d30312331c0b042698d1e352a133c02b003e088a11ec23d1eea3d241288e44847b382470c826b1e4908e611c823d1be6178c11fcf2104be381211ecdf504d6094c2f18e14847308e478585e31e8d08e611c82511e22178c7b942399bf6178c7214237880e413211ac741177108c63478ec6845f101c3054227884e3f42107c3a5146a015485c42019db20e4a0fec087099233820fcc75107bd07be2da8c6883d7315c2dd8c6c83a331c44348c828307060c4ec89b30aa627020cac1cf21dd060e0c182791351060e2b0908882ab40242ec41478e1a36a209fc2f307bd04f629d84cd242104ee3888e78821b1eac08a410783c606540a68e1a816b162464640b38d120a3c33f40b18d2a2caa057c0e900a2028c7e98b6480ef128c88e406387520f8a022c049146100e60708a20804f0e9485c40258d7e1b0c265867e80271a1c57c401180220ccc0598e4f015e391c009802714ce393441091f0802302d403b80b31c9e004c0578e47004e004472b80251ca2208409d40258022395c0598e4f016a02bc72381551b7e02c401380cf004a01140fc81071c92226401980391c9a1dfc15690aa8023009c0598e4f016a02bc72381551b7e004c05e80b9019e0b8447c8e6300c61e0c0088dbc820f0e3c6758c21209e16a48f540b38162004c012804505a20b7416b8e531cae39440598e49071e33ac82785a9079a06aa059c0af1c8e041c72a8027016a05546df80cf120e400c3c480b300d5041e00982dd1cae0b4466740b5804e031406083a102aa36fc05a827d19723952058c013004e05546df80ef1ca60b441698e4f1cae041c05a826301623932083c02701de01de729801305a6395c1678e5105aa398c1688e4f0172009c06780c5018205546df802519ae33543188fcb06960d4c100853122d2485c3c14013815e391c01380cf02aa36fc00980bb020e051c0868e4f00ee04f48fa4107827e394c0aa8dbf04ae041c727414782aa04fc0788026820f04fc729801302aa36fc08391ee827f004c05d80af1c8e009c06780c5018205546df810d1c9e01dc72a83d11cae0d5c6e1410d897a12fc72f8e630c620aca083c1f104d102c60f881551b7e0d0c72a826d020e394a009c1551b7e004c0588e4f021a02d41a18e5504da099c729813b9c9a07c4083413386064382086c0af1c8e04ec0f5813b002602c4727810d069602bc72381bf1cbe06dc7248cd719aa0acc5828226821b009c09d80af1c8e06dc72480130162393c099810d1ca6033c0aa8dbf004a051c728889f027d051e0f28cea8277004c0588e4f026602bc7238027019e05546df805b212e001401c87e31c9a0ccc5334133804e00940228cd719aa01f403f807b1ca2396c72481f9071e33ac6109091209e1a242c883cf23d502c60588013015e391c01380cf0276394c0a387830f121e2c09987cf0ef6392c17781b10305051e0588027019e05546df806303a2000c0a34133a16643140578e47004e05546df802507a6079472a90a3120e04ca0e8c027015e391c0df8e5f019e05546df8f8900d6396422e904b1cb9051e09d8e53016202bc7238027019e03140aa8dbf00b61e1c879909716e21e0c89f80070a6201ac11c844f0d4904ee00980af1c8e009c06781551b7e03bc72581b1241904360578e47004e03bc72581b1019e03140aa8dbf00b61e1c84b8783000a00ec0868cbb1cb239742988b0e8163009c06280c106ad004e0578e47004e033c0aa8dbf1cae06f400980b11c9d004e0578e4702aa36fc01380131ca603bc725813b14ce393444580b582aa36fc5338a7e802704ec0aa8dbf0026098c12b80b51c9a07c47274013804e033c0aa8dbf015e391c72b81bd0026370c7274013827605546df8013007204fe5338e4c802702bc7238e57037a05546df805b004e033c84b813b1cae02bc723807d0006004c728813f1c9a07cc05a81470f0642cc0e88a671c9d074619d8236816b05546df82570169051e01380cf02aa018c6df413f827602bc7238e5702aa36fc131813f1c9e0cec46c413f94e204ee72b813b027e393a0a1c1f107e504fe0aa8dbf015e391c1998a72827702bc7238e57037a009c06781551b7e02c64998dc2815f04fc72781551b7e24cc09f8e4f027642cc05783330f6639441fd8729004e02c40778e4b02aa36fc66b8cd505e2050c149917903d214e411b8e5d017212320a1c13f1c9e02bc199813b1036009c05880ef1c960df41e08e57036640ca09fc0af066604ec40d8027016203bc72581551b7e0a341a892291cae04fc1be83bb05c2488209fc1551b7e009c05880ef1c9602bc1a88e57052e3944146824119e502be05883fb004e05546df80af1c9e0a34392813e815f009c05880ef1c960fec2a48e5f036a12f42a08e5d0bce05546df845d0276033c02d80af028e10f454e8b7b11fe050a0a3cac91732) (q (ReplayFast.packedGroup 6 0xaf2489caa30ed22a72488c911092e125473f49119f3a126c74048c9807622920d4c8c9035124368e583c6920f08cc75d490587760cba418c17d05be099c09947198bda1c644184901868a441247fc4bd09c123e634a90a491cf0ea449848dd875216bc86746538ca618e455046478c8e2a7a46dc4f107f523667db8fb10b0a3c02188c3110606049a468c75123b1232666981aa91670e3c84d48af823e2e22455c0fb0291227e10c86931719226e34687d490f321e41974899846a025a155c129065d023604682aa911b18f46d2488b8b4a2e52443c0f90b06058243cc7070a59214e1d7809d0d2a0b32424c1b503b920fe09183ad2326208e383832c82771a3c09d4335866e0cd477147c58f8a3da2410c2631c251e8627c87a082072b140818c7903960c223b2c709072245e231dc63b0eca328c32a8c028ecb192431e8bfc8c772a9456b863b15b905662df85b702b228fa2a7c7650a9d20768bc867e90370bfc17e8b46902f1a4421285ab1e51205645182051d11204e20d91c8901b40c437b861c8ff71bdc37c857516dd1fe62fc81f10c351f7624b880e8c97192c69447bd8d921b447c8464d8106429a325ce6b031a061c732463196a21f745ab462d8c5a192c8098bfb0cba2b52316c62d1812329c573462d8c9a404c3278aa48b27179c78c44858ebe2852218c431172237043a78dcf085d10c6218842d0d22373a148c6d305210c7e2428111063d05960b283548a0b164c2648c128403080482744398976125c270909301250d7634d8ae4869f061483743478e861c242838505006105960b28a67069e0d1c0258cff08ca07c41ae87fb087a1fe21aec04b06b905960258cff08ca07c40b2835d844a17cc8a1416594ce0dcc67f863114ce012c0368cff0e4e03040ad846521fe07c4316843922862d341ae81650f7a1fee3fd832d0ea235223fdc1f108e208941d5832c8ff303ec40b8148868f0d1c53347f788c624523f9cde31bd206c46f0437186e204da1cdc39b036e06c40de8ef487370e6c0d781b91db50e6e76b8ed4840308041cd47f1899640ba1acc0e308a60d623f6c0851fdd1fa603d889a8fc714cc302438d839a0e346e9460f8bda082c30747dd96c616fc5a947d998b632323ebc5b70b6a2faa3eac70f11650e761ce83928f8f177461847c586723bb23dec04923591eee494811112c51ee625f87f885470a8c00847b7838a0f82365c5fb23cd068e0d18d890d950fce384832d02020fca3dac55b132918d637d87050c690d2e278815906950c66105864f0631183e31e860e803b00748c346cd81ae1b323d9c21312251bce5a28a1f02222db2366c4970976054a16cc2dd05b23d2a18fcd1b063d0b0e37d86f30585053e082814e85871c0438382c28cf33ee47468e3f092e3442315c6830d9a238c33c458d835e18aa19fc33f0b191e8e0d78d308f170ea4895477b80fa46823bcc0db23191d5e25f880c82e300ac0b8474d8752387a354c7450d51057e0dc815e8d4b095c3524603892a180a177c74105dd1cce15791488e530ad43dd4261a1620982377c0d122b90ee617983b88dd700d474e46778d1e19da374c5a516bd0ace0cd82b285af064416b46d38d0a2612366c68323211b2e0e5906c8d6f1a3c60f416f874605ba186c30d17351ac61d38e2082e3007c0b846a98e96318a352c2e319e91a1e3a28ade8cef0e9c62146518ca22b4a339c3ed07ee14b2338cbe517de16ec5f646699dd63142330c1570cf1197e110822503e636d2320c0e7161918fe0738fce832b165c0ca463380aa4102315c0d3172d182e093812b00ae2eea302c1b72301177e15c80ae8b9f130424a85e3174620fc44045c9854246121e6c3cd0ea9170633a901a8b2b07043ad8d2a84f3048408d85cc845f17b413c8637110608ba2c7c68f14b5163604b86951af5162617b84348ac316b48134555919611aa0aac1c902a915361d791c68a7f1a3c805453d880e436468c8850827f0e9c09f4485822214520b6cacb090a03342e7816c8a73106c6d94501964a15544d444f58b56149a268c5f3220d12368e58a5482f305e4833447386f2430c69e43c1874a0de419586fb0e750d2e23987bd0cd10666105819886870c04280433f8d0e35ea09cc6850271010602084091026024213cc55321b1093e815806282e709e412740f189a213d40ea888f075206ac246833f02e6020c815870f0e2203f489e80f082e70cfc387874d0e22123427a888f075206ac07e84d102e630442cb8961025a332c0108e1f184105ce0b9843d120905ce19f86ef0dd61bcc387874d0e22123427a83a903560754447808309a20d0c5058b3f12c205cc594834b1aa203c21a5c1d507a23d4c3d19014868724141d4808303aa1344608859702e625841e4834307ce3d4c3d18c21005e448a1a1c3432182448a19fc1d509ea223c19f853f07910cfe24681d509ea223c1d481ab01fa41ac04184d10782165429e87550e4e14e4384834b067e0c043ab83e7233203b47a986851b5608842a6858904f215822c4c24f0ac32b9c2a7c75f15d11536110854f049e15322a7c22104f215363b2876115d5152e39690d08a7f05cc6b7453d89a2241411a86c48a73173455e80490da603c2281c1b103b913d62d48d6e891b07544bb8083111e16a459f430b8e0a0c3418584279a8636ca1fdc5ed0e32) (ReplayFast.packedGroup 6 0x44fc7bb42c79dde3dc419c82c6878b18d421f86c0856f0e944828301056d0d6e11182f9005e07dc0628cb3142505261d283010e4e0d6c1e283010e4e05224f7ca551ffa0f1a4b0c3a50e2227ba338c9610ce21f5c5fb4a7d806e00d40084a7b81b20782333cfc11efe199c7dd4a7994f2117c2298e2694f338b422a8fa0844f148c20982268ab327642ac89c094e70e944638b5494e335441aa833094db35441aa8ca1065e1c1c29547bd8f7a3efc3678f8e94d730044c9432b86562fca52dc0c5201234da0f7c711073e0c0c64d85fd14b507460f781d08bff3e8c4f845fd8e0a17f42ff8a61932a0cb24f7c02714121c9c558486990d20de44f783790ed22762434d0d1073315e439f41d198be327c2df81d083df21a40f781d086571d8c60542b786560cb402a8fe0849f326c3cd830305be093c15b839894b7146438449f786f234ea2e6ccb70b9a3012371c6e30a25108e3a18d968757086469f83ab13ee0cac20884231701089e113832c94a3082c8734a4b93a613744cf4a3f907e2d2420b85ca87e301d46b68d5107e128f6123802100e51eee090811b16d1191e3dd89b082d3052c0a6810502d1089e38382268c77191c31d45c981a21722468c74b11a12636070898c909f33644274429882a10a24f0c9e1191522ce0e688b282e300b40b846a98e921aa220ac5f7082928c61c582c2829f0d340a74a2b944243d21c1c19d0a4204aa165c74b0e8e0e0c1654a21803e41843a587490e8a1d0c023804903511eb61c787ac9437016c84b4107833a041a00dc05b0035282618090448f730b543dc46b7874e1ada0b6c4ff02d91f0e06f87c2807306d401c49bb81ce3cb24c6c1b503bd1ab634286ac927b26345f445cb8b96047a482d12502960c1c5bf48af85660f9a1d6c3ad166d089e1828995044e2e02163cf7d1f4e0b1c7b8489fa1ca46f23dbc97906d624f232ec2b9182d042e08583f71fad18560a691050f6d16c617d8a008b170bec5bb43a38e8a0e8a2c4c7070df61e5c31a457b98aa1942245c3ab113d121631c89ba85572bf47338e6d1de507ae0f585b720790a361d2870d16fe2e3409486151561093e3cd83030b15060e017802d0046088c155411f875a294c198811f170105d61d688af17020cb205ac0c3018a07941e4824e815f121405a865d204a41544638c2f1dfe108c208843b09161a2c2c48e9f042a10f436a8b81015e1cb4482832900da05d42bd81830b621dc45c14175851a05d460685a2920b085434583a50cba16244638b81015e1cb4196806d03061c442bd877112cd165626285948ebf0154018473186560cb413391e88e5f0c1448244858cba02d48128eff185e0ffc102843d00c61cbc530873106d612143af8af4890b12143af8b22890b121417d8a1a8e631d7c580472f8e5a2824398836b0ebe1cbc5b08acf100a20ec5108a3d2042290a510c34916cd1cc6031875f0e621cbc5c58a2b06922d2a504c75f0e621cbc5048a7906922ad250dc72f140115962b282c4940304445b5498581ce0b223eac6950fa9258e20b83051329250663b85b518c919764b1865d236d0c7e17e831e8fb303ec8ff4415882a47223d9cab102511d9e028805503551c3e2f9864587da448a30ec42523910dee2fb84fb20450d8e4a083478ec224f2031c0630a950c2e30e86210e062612147c6930f65050e06182f8815f231c6a18b690c31018e031875f0ece0a3c64a4063816a050c463868b1a9230bc2088063042a02bc4578026815f1c9c05a81430c8a231c185870d0be61a2c6a48423185e018c10a8347204a16c421d868b1a9216245c18e9f078a4672031c0b502861c3c3458d490822108c21d8c2f204a231c185870d0b120ea474f83c503c62f4c0318b5907c202bc10f8b1322fa0dec3fc8bd503460d8a387c0b5028610ec812872d0c8a231c18585891d3e0f14118870f087a060a387c68b1a92162458690250256108c6178727043e1fe41b1843d08c6040c7f386571495191620d86d320aa1a2c36a84cf1cdd15de47186d48acb437c16442418e0a090227bc355194218821a1cfd70bee0d0a120cc2d0c3505962da8c948287050c3af8645154d050e05a872d1dfe30bc02c85f30e4e1a2c463814302ca364489182410e1e4544222416582ca3bfc617844180b223820b2ceff185e01642f987270e1a231c21284150aee2d74891824102ca00c43b88ab1004e0d7e118821e82873bfc61780590be61a2c38688c70886050c1af8d9109ee30148ce83c514010d7e220842c82873bfc61784250b02157c0a183550ee1050e4638eff185e016420a8b4d0e1a17cc393868b196a15940a1854506be0d8c1e886dc8ca700bc01182228ca31f6463546478ca2194c3288646942b435c00c414982920d7a505c0c3183502d63af80b4926b01bc13040b58ece02d2387c70f1f8e30121a2cb871cd105261808345029203ec196455d8aba24d24cac125132927b61f6911e8bb317640e785a09367466c2944995823a00c2186c30d180d26163a7852692ff03f409449638ebe45824b0c6710b6e16fc5f3495f813a16bc0d348998ec62fc2446c79115f120c6278888c8ed71c3c3b546478c8e2fe21d1c58f0e1e16b41d1458b906240720c7c18f0b150e8e1d188988c17465430544fd875614b443c84fd09f6085c1088030926707140a6493180a6))) (q (ReplayFast.packedGroup 6 0x2ca037c013027e1cf408e8027074a093c03780590292085420b80b3019211120a4c73d062a18b42388ff90292095414a411d86721ed2037c24f027e009c00983a50e220adc092811d064e01bc10a85f30c32408c3a386f913dd01be00983a5056e04945dd873d062a18b42388ff907e609540a4806f052b2414163424f804e004c1d28d13052a0164127835b842a105c0594295874a004c0138d130bfa04fc15b8125049e08547e39022849f11c41ad413f9a7615fa013c013004e04fc0fc848b096504fe00983a5004e0cc40928d3d027e1d3c349869507321c1c293801d803a2eb20fcc4730afd04fe69e83050f361ac41d28d3d060a0cc40928081016604fc51a8243078901be2ae893e804f1e440138219002601bc2598013074a15fc16182951b5607e40e38155116e1ba4127447fa2ca18ec23f42c38afe0b0c37a903880df004c10c8027057633fc03782c30967459431d887b08fd127e2d5841322a602ca23fcbbb068a0fce3da8671073f17447de42c3874a15fc81c90a505231bec290832c804f1e4401340b397022982013c231004e02cc161821704321a54148439993ee15fa1abc4d909be2682161c21700260e941ab8c9b065a0b0c164808117590d5e10b81ef8422086414885250826454c4ca40b3804e004c1d280b30e8e1d3c0fc83e7038e085c108871103ce03042fe84fd1f8e0c9c29387090e3e15fa059c027042e084400983a501660adc0f780811f8e13d445741ef84321cf431684d3074a0adc193811d042e084438882c9010a3f1c2e691410f520954489893f14f2156c3de87b68167004c1d2857f052a1c7c1ef9009038e1dcc164915703de0a6a013c2170422086400983a505e60ab45b280b306ae009c19682430df61c1432243578576085c10c852509660a461f6842e8167004c69d857f0c5a134c1d28291048602cc15b4345887e0ce62ad8558816715fc5dd862d01650ade411852a81671c4419383390ba2213433380b312750a460098711004e0c04393811d13dd0a3671a849b1b9109b63b08c32841f1e4488f868082673e8424d8e84821711742288e1080273f74009813302161aec66e410b802604cc34186d481673ea4721825b1ee5004e059857d00262d740998ef70c5a0e943978a3512c20d5a059c473002704cc3a0871104da0e7c18180b3041e324c533857d16ba004c15b8d7319320f4c1ee828d0da61e4443d8b7902161ea2146c62d0e523dc47208eef1d1e3e3c7d780d514ad004e0998c93041e0c0c3a083a50e22326c02a812901fa0404734901123820a44342828d1e820f3c395849f0f52004a059c26d060604cc3888c93068a0ca4427879101661b4c4f68b7881672d742be862d22b23c5c768818d1d1e0144394847f13d602cc0534345826609b4649820f14ce0c0c1cf8741074a1c4464d8055077604a407e901123820a441f385f50d0a0fcc7a08d5b0e56127c009833994aa3372191c0250cf50ade480834484db04cc32b833904da2d7419183dd06e615f43168e411f1e0d5c12b8a671ee109b6099826d091608541cc426d86722d7415b83230afa04cc3a0862d1f4e39041ab826d04b63e3c7b883d514ce33fc6aa886886af153c49f4323867204cc388835706520c8c3108657842a08641ccc2930da61a142fa8741074a1c441cc462196ba15f4316914b1e2e3b448ac818d1d1e0144394879108fe19fc4f58689014d11fe3a086f7121610fa1abc3a506ae0f9c09986d30d0a17d43a083a50e22336c1ccc8fd08fe47421abc357056e0ce45ae83a50c5a390478b83e71dde06c47d383a5062a2d9466d8e8f006a0e641338a0914ce0b1c12d8f7087330a7410b894703120634781897f1da10d5e2be833986f20e6214ac3a506f20f9a0c1c233055504ce19c8183052a35b433b83a50e5e29c46a8807506f20cbc09980c305ee03ac2be8b5d15260a6432b8cab12310a561d281830e5e0ce4310835706061e6c6b98231052918860c184730afa2d741d2872f146a0ce4121835706061e6c0998231221a1bc407e83e31b3e04a41c7804f195624ba1abc3a50672060c51a872f048611cc5ae857d0d6e18848a58821140e1b74346842b06ae2782503c18308e60ce417b8a068c43060c19c868b185e21ec3104a0796ba15f48a58821140e10ac1f6868d1503447c36a4a078f2227841ab868d095e1b54917809e93c33ed422f8e34904332c432a89e08de30f4414a839c87730ee46d38e0304ae3caa1dccf5110423c7a1a5d1b7127d04fe1dc813f146234f20c1c35506720e941a58a070de20c8c1ee81828de30d2c5038339074a2a043458731060a088c01186f09503281c19c83a50daa2a0488f8cdd07da3bfa540c731060a48bc1114a0784620ce2378d00908891a6637d8730830710d436d8183223d0d2e1a5863586f227ca1a5c34b074a0f9c1f0832d16ca0e3437d90390afa2d7432b86f086970ce41d28329064e01540948dad0e6215e428087710d161c444b386d4815f18d434c80af15ae2ae45038ae3152a2ab456185ef069529563c8911f0c5e01bc52a4a7f9c2611547b5489991322ffa509cdc51a723b9419d8f6092c3090c658486986e625823fac47501191b0625b894a841f009c107897f21d9152e0168023025110fe72084551f690ce62a58868858f0b1c7d342e981b60b4417487f5225e) (q (ReplayFast.packedGroup 6 0x3d0c7c6824d1edd17d64e18761137d177e43d806e815f02bc48d45cd847e3d1c72182511ee50e665ff839917bd16ae68b852a8b2b1a445d9458b889611240628e948b0f10948cb430d8df20c322bec87b14f115763238e0b0d460d4a2adc5d10d7e29ac3388faa850f1c341434429842600c410d84288ab326142b245578e86169c47c454fa25a1ba2143c5af050d148664487630ed232a228dc51b13e50826105820915e1146e39190e88a270c0452942a38ec2275a008c01105460a9475e44fd8b6e2aea24ec49d125e082c4a144fba21e19ca278c7631c15137e11389d2861b1c0c383830c893b083424e44b39c161d84323447188e22ba21e4c3c907c1127e257819b1fa1122e37a8eca890300bc85f447fa306280c0d24477904e22a2238c763159910fe17e858a85370a6c7104439880e144a213c36714a1104e3a988d0865f1fec82342cb80da28ac09a804b00420b2c3a5870100920cbc3a486ff009a14b467c91dd0e821d1414c8d4f1aae1d0c0118747096e123c6ac8cdf09322884691818b146e09fc516438987121eb2201cb390ec90fce1708594878f16cc3e343c5a36a177a1e0c5a50c162e821d6c1a7035603f464b439f9a5e36da1ccc40708062f8a1bdc2d511210dce06b84388537013c14d435b8e061eec8c942ab9d623b0c1318dde85370a6c155432982e60ca211fc23f04d6094c70a4357837e19a21a5cd830ea61d4409a84b6859304d40ad82c8868b44b4471867c8673014432e4331848e3f7c8d44215842a2da421343299ef23b247738f63149e3e62192c4cd0aa904e60138138860f0a8c75142c78dc236bc4f1422f92da25ac4bc897512d225cc1178970858717b431388250c19083e1078c4718890ade06286c2841f313c6248c4c83d707ac10742aba38a0b1214ad0c713b50a463a08476851b248c3b1892c84df13c438c4267a2be31da108c21103a1093e2ab89d8844f1d8c4f34223878639a2108c21103d618dc62a894083d707ac63e85b518cd084610786370ca1083e0f58c9483f325343b1895682eb2c641f1411f823e084410b8174802718d400981f79a6a27ca0f7ca5917c105263a487430e8e1d0400c919d0d8104fe12a834a8217042c53f413b907a266a092c1af0362135c59e8600824729ac35f823c816702cc6dc411d8b0a38f2053c8e100df029c22d806e815f08cc49340a780de114422e8e38803b367c1b14013802600741bc80a70af204fc41f40a7a2ca007600e90d080df278422984551c810076009801d0afe0de40378a3f188101be0378013003a15fc2bc80a706f20e945a48123075a089c19685870e021532053c5ad0b5e10aa037c01d002615fc1bc883f0af100768b289f280270e94009801d06f201bc2bf8a6c80df00741bc857f00de02bc02c801d0652052400983a5014e14a437f84fb113634cc21740af802600740378149118e0de41d2857f023a1dc40fb80af014e14a41f68994814f0524037874f07da2a02037c01d00de0ca40a48379002615fc6c0828d0a5d01be00e8379023a00741bc857f003a0e9400981f910f20c9409281490e2208d41b98d470296231c03783790ee22eec293889b027613ec053848f177607bc37c8771087e0f1c06584cd201227843d0845904dd07e61d28013003a231c0a4806f06f21c443a787490afe11fc540911709f6360419287a883df17442bf867107e63ecc7a18d091c7d01be0f7806e83ef0e9444d8021005e237c53985251a6507be34585f90c3d01be345861f0e0a17dc0374149803a0de486841399326262426e89908167192c12882aa815f1c1c27d806f932a0cba00ec3a514e20072013c35713ae136c4cd401d804e004c1d28711003a0cc403782350a42149409c847f0d061aec446406f80260e9400e8331024a34f403788c7175901be00e802708e63bdc8a5862d068a07e400ec0270e82004c1d28711003a1a0c11a806f0a36149464d832d0df61c141838305216e08c440e406f803a004c01383a50e2208d436980af0afe01bc15b86bb195a04948788ff8815f0e9481c82910e7d00760138013074a02cc02c801d118e0d6c02c82670ca63fe4240820e803b004c0598059004e0e943448219042202bc24f801d065904fe1d290390e7e1bec291832c8167004c01386d3016618b40a486d30ca60e942bf813f056e17ec0928ff9041d052634482c3023a2eec426839e8167009c3698013074a40e439f86fb0dee0cb4092852105de3fe4329820e815f004c34481ee80df15fc09f402780260e940378d3d06620c14463812501660fb40378d3d0e020e9400981491136009c51a879b060a0a643828707120a0c540fc83c11776149c08e874f0c3e1b541218cdd02e602bc1634149874a004c0378d3d060a0cc40928027118e02cc380814912c614942098697170505260378d3d0e0a1c1c00981490782149c08e874f0c3e452c316843e829307e4037c06f074a004c127857f023a1dc444d802703ee01642c38215029107de03783a50026093c2bf8027056e04fc0928eff08e2088c32981f722461be4293828d8e9e2a02137cdef1bce38ec6e48e351c7e0a343f98df70b0a03e4137424f8e7e01bc0138013074a40e437d86f7065a148c6d986531a76112209fc3a5056e11fc092821506f604fa0a4c417027d01be03783a5004e296c225413f918e) (ReplayFast.packedGroup 6 0x125c7ae849b1eb60fbc35b8efb063619948ba80c1018a0e1c7868ce31e9a0b7c706831f08b619bc7a582cf0542106c145855d0fcd106e6b38d6906fe0f3c7ac438785be383401a86631ebe01a418f85e706de1e143c4878d22161f3c40c858d1df6106c7ad83870926125c3404387863e033c0618f670122138475a84bb070d106e16f8e0d0cc63d7c01a831f06de1e3440c87852216179c03480c3093623b42fe8f67083508f611e8eb485bf198c7af8069063e033c06180e501d639d478685e70d4e3d6c24d84e9030a06340c48eb51df608f416f8f5d0b0612ec23b8ba289d3039473a86a71eb6126c3318f5f01d63c342f380ed1e9a0c7c06788ed0f32206410d84e88d4f03b47a68069063e03146b38d6907da119460784450a863d8c3d486d10d4d1b2e16f8efa8d4f1b6c195469f9df61a068bb8f5c8cc701a429d85988b8312fc3404599941601a606280c31ec212f403485e31e1a03ac3b980ef1c1a39d47a6859908c30c7c0678f6308c21b44662459980d2030c0628f610bc63c343b98e750bba3d7c6b38d690926125c24d8f5d1eb6435c58786cb0fed1576897846088b7124c24d87f107de3d6a223c31f225e1bba1a3c6c91ec5086e3688f62813314c45c340699ec212f41a3821b1eba0fd42238e7501ca03a47068f4d05aa0b3c0338f651e9621143f8912f0132128c2e08f5b15f601a2223cf61097a0c7c22d87930f3244bc40c80671e9a03b4223445b9ec20d1c10d8f5d07ea030422d8e0d01da03ac7a68f0d05aa0b3c7b28f4b0fe219d42498c251e1e3d9c2d38f1d1d6a46540f9875e88b7086c7ae84bd0aba3d34077845a8abb0fd418f82d5059e019c7b28f4b108a1fc489784930dd60b94407445b84363d7405c84bd063e033c0628d671ad23c3422d87830f121e3443687cf103213842738493093630ac7ad85830b8a171c29886a7225a2c3c7b287a91ebe166484784b383123bea22dc31f0ddd086e25e831f04762114421912f09aa442c10d8f4d01d203b473a84478dde383210dc31f1ace35a416982d5059e3d647b28f4b08b639d424b8f0f1e3a07cc2598f5b00b2118470680eb088e086c78644b3974623b42c18585030a22cc77d4447818a03041f684650062111c80386291561118635286ea88b70c7c0728e0d0ef23d8a11dc31f019e138424b8e7501d208ec7a643479ec212f418f800f1cea039407480e71e9a08ec7068f0d063e033c02d8845108244bc01c800300c9019e18f823a801f3d8425e831f019e031403c800f1dbe01740df87870f4a210440f84e10926126c24b8f5b1eba30ac2c185c500c714c42998b0f1ebd003e7b084bd063e033c06280c1001e3c3407586631c1a3d3401a806300ce1e3440c823ba2123d8a031c23b1c19003e03c8f61097a0c7c1a3853108b6209c01c805b0002003c70680ed1e9a018c7ae849706e611ec14e82a50542199478e901b1e95018e02d8e0d0f2244b423385f91ec61cf4031890e88b70c7c06787831082138424d84971eb63d743c8846522ba38321a3cf61036a01e425e831f019e22f43c389b71082160c2708493092e0d1a18fc31f1ebe10a622d8f6288373ad41c3c23d1eb90c7e22780c50182359c6b48f6308be114c7068f5b01da0394075804d07da2c3c8258f4d1cea3c3422385310a8214dc7b086d10bc606d476f805d070e0b4c16a82cf1eb23d947a586290f520e2c602831e870f12f403c80cf0efa26dc24984970b060d1e6158f5c863f0b4c58c8f58855b06344e58f8a852311647b1424588c23d8a11ec18503123bec07e838684771a947a6421b9ece3ad2109c7f90485036e3e480db240905be1bc848b207102c611880b1021e205c25941238d2613dc109807701621c3477b8dcf232e161c09183a702de091417986bf1c16157411e8346824708c4058858702561a4c6e784f7042609141b181230432196c32489e484333ac46ef82511d7505be3aa84a9059901de37e80b120c21d0c3a087450d26469c30e8619040a08641ff841b02de2d9403b8d6d086a1b5c26986d10656116c3b8904b001a30e45e28a47063e2d6a0b7c74b02de475484f416f8e861d046128019126a299c3bf851b0dd90496092869e816302c42d783af0d2605bc61d40b1810e02c20b7c415075e10a40b78bd101fa257a0b7c5af0e1a1a4c0f1816f1a8a29147a984c71ac505be04e84150436084c14885af0d260ab4386823b217a0f3c0b742918b5e1c341d782908da7184441d86e28d8325c44b484dd12f11aee4d289f109ba276a35bc59721a50c1e2918cc28023004418346b18042283a356c07d12f90cd656083350f8903c67e180f08d2f25dc04080f08d031b24271467f8f9642d43e690dd01f2181453781608cfb0794066467b9b5627ca10fc767043d19a689686ac8cbb17cc38f8a672245048e77b812284eb190c173823304ea2b3a32bcbeb0ec62f9a328c68b0aed192e31d87c50c8b09741398e0e8c7738947ac825f1f3118de4bd876312e118d63848ffb021242da316c0d900d5189e5ba862704e2097c7a746279c3a0964707455996b20e9c2ac462181da0f9230fc1ab034e03f489e43bf877e2df2306cb1f15662d3a13cc279232515ee7148e2b0b0a37aa133c2670af63192305cd7f0da9180648684448bfb12ec24a888084cf15ec13345f98296053400f91e28bef))))) (q (q (q (ReplayFast.packedGroup 6 0x3d2c0008f61038212f4067800f1e9a03b4706805b088e3d52007c0670006061408480c302f60e447a5807d071a3d6416c80011ec2070417182a1001e38340758f0d031a04fc75a400f80023d8425e80670e0a1bec383831f019e359c6b4806100b600d46c686cd02a62bec7ae849b0c6a3d6a001c0011ec212f4033831f019e000c73a803f1e1a03ac0778e0d1e9a003c2ee8f5f00c6026476f80f122fe02e477d40f1806a016c03c87bf0f8244bc3ca83bd0dd60b9404740b981de3d340758e0d063e02ec43b4099820a1504834406380023d842ee8f5f00ce06ec0df81c11df63b7c7ac834d18fd003e0018e750002018c05c800e80c7033c18f80011ec212f40018e75007e3c340758e0d01de3d3404c80bd1eb6019c2e2853100c63b7c0829068813300d4438886f0fca44bc88588470dd6023c17384e6807f000c73a80011ec212f4033831f019e030c2f181b501323d6401f8edf017a3d6c03185c5103e1f440ee406380023d840628062817b126c27788ec813300047b080031cea26340008f61036a178c25e831f019e1f243e8886d1032171c43f84e10eb61b1c24b8f6519663d7433a82d9001d000e0008f61097a019c06780c301ca03a40738e0d1e9a3c3402d85e3036a000c01f8f5905a626343e4886d0fd2171404c8efa807f0414678400380023d840738f0d0bc603940678edf0a061f34897824a8003019c18f800305163c3411d80011eb603c4706803b114a000c60881d91cea0a2c78680bd1df6061c75a804f00ce03fc0008f5b01e2383458e8783104e00fc060858317463d741fa8b81024d02f60008f5b01e2383458e8783104e00fc03380c3021205f483780bc83b300047ad828b01e2383458e8783104e00fc78680670186062411e8efb1eba04240be814f8b062e8a078c03f05163c3403380c301ca39d40788189031a3bec75a8dd3027f012418840f180023d6c0728e75007e019c001828b1e1a08ec476878f02ba03c40a7838d18223b7c4438efa81e303b414583e4807f00047ad828b063e061401f80ed01ca3d3473a849b11da1e6440c87571eca03c41f2403f830a00047ad806700060a2c786823b063e001e4648e0c800300048258f5e800304fc70680e51cea03b47a6806700060a2c786823b063e033c06185e7007e06140c4823d1df63d7405d8dd309760dcc1be83910002001c2418f4a807f04fc70681d907da00fa0ecc28b1e1a019c001823b11d61f2c88585e7027e38340728e7501da3d340678a970122076424b83ef1eb908ee0d981b11eb2053c76f403f81ca39d403386fb0e0e03046b38d69007e00f478e8eb501fe3db209fc28b1e1a019c37d80c300c20ab476f81b120963d7c2f3873b04961e243c687cf103241e411d8f5d047a39d4074813e847b063411e423b897608ea16fc7a31df50ab60018067020a47fa145c003018a41ca0ecc06701820a7415282a11e3a3d2c0fa805922760a4a05ec58303b102ee03387050df61c1c6b3829d05420d3a001c0670a62000c7ad80bb1c1a2c743c187890f1a431441387cf103214ec2a48f5f1dbe0a2c3028f591df63f340de81091d6a02f478682d70b06165c0eccba31eb902f62f390790bfa06148378f5c8177000c7ad853100ce0c7c06780c301da03940758f4d1cea3c3403c849b0a7615247af8edf0bce01740d882ad0f723ad47b2804901761e4c3ca90dd10961f3c30285670a063bec28481851526423205dc0670df6359c4768a85030a062414e82a11df63d2c1c48130800714c400180bd017612ec7ae904b0a923d7c76f81d905be03b407583e485bf3d8c03387050df61c1c18f80cf018a030c0608d671c1a0b7c786877319c639d47a68255006a1b441b882eb01f20a741508efb069f100c7a542df9c1a179c12587830f1243143e7886b0c0a41e4079834f1df5092e706831f0dde18b473a80e904a907662a48edf20963d7c06782df1c1a092c1458f0d21ba179c3e68df88007000c29d8f5e8007000c0ec82df80ce030402683ed22762d3458c41d98006019c70682df03b23b7a16fc24b1e1a179c06781b112120a2e1258f0d036214c418f80cf10d60014034424b8a62019c18f80c501861dcc73a86ef0f0643141258edf0c0a3bec0f2838c8497019c0ecc34d020a27e2001c0c501823d640018e7503b23c340758ce31e9a0b4c12581bd0a923b7a125ce0d006a3d3403c831f019e1a9412541d99eb2076414586211c190a2e0d980031cea0c7c06780350a7601a47af4003863e033c07280e901ce38347a68f0d036614ec7af80690006036a034c5e71b2a0dba033c069051639d40338f5b0b320b7c6b38d69097e12ec7b28f5d0a86151c2518d6a85bf0a2c73a86631ebe0b7c70680e71e1a179c0748f4d070e086c73e4387800a1664298828b1cea039c78680e905be3834034831f019e152476f825503620dc206dc05b03661f0c06d40678cc63d7c16f8e0d051639d40738f0d0bce03a47a68b1d0f121e343e7881900ce02ec53d428b851603040628069070e3c346718f4d05be38343318f5f063e1bbc688878d053a0a9415088191e3a3d2c44b901b1eca19d4230841b89763d72145c0c1018a01a41c38f0d19c63d3416f8e0d006a198c7af831f0926125c24d8f5d1eb60c6c332828b1eca12fc16a86cf0dde1e0c41986b50ec639f2145c49300d2) (q (ReplayFast.packedGroup 6 0x2064377918b09c239d478e849306720952007c045001e3b7c07d80f1000e3d7c2ee85b3019e3d6c02b8d671ad206440ce84ad038a305477d8bc3118204b4180851307da0d0c1b089c508660f3c2c284a11eb9003e0788185097a001c7af85dd009e113c0df8533001e383408290c5021204dc7868005068103c625e80071ebe17740678f5b00ae013c02280f11e1a3f8476f8109020a119470641058a66113c0828f62821314cc0df90c510da1f8c2e28efb0b060b5a082c0dd097a17743c1884110b601ac27386590ad503e6022897f0966248a078c1b501c212f40038f5f0bba033c7ad804f089e00048718e0d007e13842498b0d1cea00d4034403f836a00fc42340e596061812067c0cf1c1a003e024800e819f001c1ff804f00c211aa038c4cd032a073c7ae814f0ba5001e000807101ca033c7ad8f0d01c2013c2278b1d0f1a206400380f901e23d842f188fe81e314ec078810481f30004249849b052e39d2078c1b11eb62c743c487cf0bd229ea003c0cf1eb60184786804f089e06144ff8e75032e3bec0d78006819f118c02740bd82e622741e24071809e01c42318f5a80e301c46528e0c80e30114000805b01ba2c743c190c502ba01c42ea812b03ce3d840d681c50386071c25e8edf1df6088c7ac860501f21ebc3f483b3130216d40b34071830a066c038404f808a3104027407193fe39d2027c04f008a1602027cf5f008a157c6878f5f0a0201160228f5f009e01c44c880bd07da14740788e0d008a3d7c02780cf1dbe01c40008d670bce17747868f61099a07246078445200e14c40848efb0c0a400c3c486ef1cea066c0f3410980ae020c0c880fd1fc604c205ec0f11c1a01147af804f019e3b7c03885091eb62eec58e8783218a03a42f380bb1e1a14c405e40e9963a1e3440c87890fb6159c2fe853101d103c602780011e6d01c6000845108ba3d6c706805700e1033e0228f5f085201147af804f019e3d842ee8990819f2a245dd900e817b181416b8efa8177179c2ee8f0d1ec213347f6404f808a3d7c02780cf083e03c423280bd017610ec12785e70bba3c348398f6081773d8c7af8555064a02ec0658f61115614cc76f40bd8e7a02f4192854e820b1f6476f40f1808a013c0678f5f0a1203c40008b0d1cea14c422784651c1a1bbc3c487db0ace179c2ee8f0d0baa3d82078c0451a1e013c067841f1ec63d7c21e80f1020a3d7424b8e7505663c342f389d113a618e44ec4105918e0004080cc2b02da435a078c99d134618e44cf40cf9ebe3d6c2358bbb18563d7424a899b0bce17747868f61039213342e985612349013e0228955178202f2022c5090002148c28c8f5b009e15bc0678493008a03968718e0c808b01146b38d6901ba00ec58e87850f1a1f4c40c8409081a0fa41f58f5d1ec6021c89685c10c123d9478e89670c5e18ca027c0e50926013c09c40e98f223d72072c5231eb60114284800113223cdc706803b163a1e0c3c290c50fa6102400b83eb1eba1e448d789970a6215047b085bd026e3b7a022c00108aa0114706404f8a463d6c000849b1cea0acc0278dad0145033e2ba813b0a463d6c000849b1cea0acc02782971e1a06140cb8efb019e01b470640cf835e03848b58b1c81872c7424a83eb1b461e1205ec5d1109a3d8205dc9bd090a270205cc12b024e04042934099808e003a049c2d903f501f60008eb280f70f547ac40798996170a033c45f1ec5018e06b8e77012101068348ede801f0004036400389360102000c0031cea039470680e91e9a00047b0800f1e1a06d42f1831f019e019c7a58063056a2bec14f4067836a178c25e81450ef5018e0018e7501ca383402d80e91e9a00047b0800f1e1a06d42f184bd00ce1c1437d8707019e359c0ff829308060e2c77d8f5900f64282001c0011ec2003c78685e3097a0c7c067806309c2211c3e7898d00f23ad40078f0d0006030c0c281890d95018e24d80631eb501e60008f61001e3c342f184bd063e033c01e818d017a3d6c03184ef0121018e00180c50926125c6be8f5c801f00047b08067018a030c3b980ef1cea3d340078eb500c61efc03c829d054202ec7a58efb037607fc149818b01ee22d203cc0630f26030c06287731cea03ac70680350006033c54287dd01263d6c7ae84931af9018e06180c50ee639d407584471c19003e07580ef000600047b082d71df606ec12a8067001e07d406180c50ee639d403c80eb1c1a00d40778f4d00023d8425e831f0dd636343c282d305aa0b3c8858f591eca3d2c518838b052619d414e87dd1eb9003e06180c50ee639d403c80eb1c1a00d40778f4d00023d8425e831f019e2bec78e86eb1b1a0a943c282d5059e442c7b28f4b0fba024c22d8f5c8007000403387070b06000c0078efb0b3a1d3c3a985a700c639d40c4818b1e1a3ad407580ef1e9a01f402a805715f63c741668f5b054a126c531407d80ce160c001800f1df6018c73a818b1d6a00047f881850e0a1bec6b38d690f65018e00080670e0e160c007859d0b4e1d4c3a78ff10b463bec00181850182039c78681871d6a03fc02791ab025e0c9c1818b81060a121c14d400f800606140008f61097a019c0618109071a05ec7ac839103823d2c0078e7501ca03a40738e0d1e9a3c343bd85e3007f1f3c53d400f80ce000c0c2838d1eb20424061817b0722) (ReplayFast.packedGroup 6 0x3d7c23680051d6a1774031806703263c340da80e103ba1f343e890dd1032425476f81cb00f23d6c035887f002e021c00080cc80f303842ee81b503ba1f4440c808708da0004228887f002e0332033c063007a39d4236800f1ebe17740028eb515e6128c7ad8e970a1a28e2031c03d1cea11b40078f5f0bba12f40028eb5030a2bcc24984a31eb61434228806309c221144258c3d0ad9018e7af803d1cea0614236800f15e6128c7ad8451000a3ad4021849320ee177425e8151015602a407080e31e1a3d347f482af16ca3b7c7a58f1d0a6607b41ab84f3031d003e70680dd001d00f601e804d1e1900f60028eb5007a000e77d818b000500f62368067007a018c7b0406780fa3d6c2638f5f000a3ad4001849b030a062c77d81c31fd23b7c03385d71ec1019e299810880c7165c2648ffe809b001475a8045831a000a01ece0d01a2003e7af8f5d000a3ad4706803708ba177425e8e7d002e003c7ad850d01b5005e7ae84cb0179003e7af85dd1c1a117425e80051d6a00dc032878d103213842498d7d0b0638347af845d000a3ad401b80650f06431484a8edf001e1e3440c85dd097a03e47b1400f800a3ad40e281cb05be3c32004c457000f14344c54003800a3ad40078003002e03dc77d8083009a01640228e0d000e3d347b1825508be1b442058a0515460a741508a8f1e9610442e5917c800f01140028eb5002e03d476f8003001e018c14e8007089e00241f691330889001e0228e0d0006013402c80051d6a005c07b8efb010603d476f800b01e6035c01e8001000e1bbc2498497225e3d741f78c610d6e07cc7b08f4b097a0394786807907aa3d947ac81c10d590136001807d001e04b402680639c1a001475a801701ea3b7c07b8efb039603cc001800f011221dc227800907da11242228c7920d21c9c899830902060ebc0d14017800a3ad401e8003002e01ac0228e0d0dde1e1405b8113062a21dc14e800f009a01640318f4d054245f47a5406380020be2026c29d00020be4096404580fa000a013c3ef1f2e30aa00bc0170006001475a803d1ebe3d7424b802700fa3832013c45d000d005e0028eb5007a019c6c18003801e02247ad89ff1c1a000c22784511ebe02443c884af004d000e7ad89ff1c1a001475a80451ebe000c2848467012215e2001c8ed0f261eac06b803d0006005c08a404591da1e4c3d580d70a1a233c00b8002801f035c0028eb5007a04dc7af800f1eb6114428688ed00061e4c00b810c801f04dc7af86c7000a3ad401e800f1eba125c25d842900c5003e1f681371ebe1b1c0028eb5007a01ac0078f610bba12f40318e7d09263834615804d08ca3e5a007c06b026e3d7c000800f1e1a179c022813a801f01ac1f68001001e04ee7598e0c801f021c0028eb5007a1bbc003849318561adc2c1800f1df504de09b813b0123035c0028eb5007a119c29d85411ec23b7c09780f50f62442c05b88ed012204547ad84930a120134470413b826e1b1c06b80051d6a00f404484670f223d7424b84bb01221e3c3cc88271032139409d877720963c342f18f608277119c3c88f5d1eb612bc5d185830ba23d842da8998826f001475a803d00cf38344ff8f5b00ce001c24b8f5d020b0414098c4630f21019e0338e0c825f001475a85310a82421476f412d9c1a3c747a68afb11990406043800109460404586410588c614c40028eb500d646bc2a08f611dbe06fc62890030f121bbc6c18e0c81cb001475a818d0bc60112035c44f00020394082806a81cb113c0008f61025a23a4072412d889e0fbc2638791025a30ac2c185910a62001475a8001097a04bc76f83570bc613640848f0d1cea064c586412f889e00142a0800917220134216412d889e1e4429884c70002124c2518e7502123b7c47480088213001475a8001037e31443d8864d22163d9c78640e59c1a041422787910a62001475a80371df6042424984a3001239d406b8edf031603940484109922a0fbc263879119f617ec6158ff1178610ac3a78bb4820b113c8d782451ebd003e0028eb5031603dc3c1878502ba442c0b080051d6a062c00081bb03723d847ac84c91a9a33a400740df81be076a07dc493092e10b40298e7481f3231c00084e70d92055c7b240f1800a3ad40e981c9039e3b7c7868efb030e140a074cb1d0eba17f206dc46b01d1033e01d836e817b0d1c7b2406b91d23832027c0011ad2113c2328e0d1ec603740278845225e01ac05e8a1c80af0eac17c404f8926128c20d84e0808b034437780450f123d843e78848801f3d2c2e48f4c8013383422e85411ebd001e37780d113f5001600280071ebe179c0048f0c800b0014004c00f1ec2072400086ae800b033c7ad804f08ca3c340078f61019e3d6c02b80071ebe013c2278e0d000a002407c8e7480130384000808122320a5c24984a31eba01fc25d84e1108a210c89784d506de462c0048f1d08f62d9415a8d411e9a25dc06d8f58800b3834786800f1ec2033c7ad80071ebe013c2278185008a39d40cb8efb035e23ac002867f1dbd011607080350dde1e143c4910b0f9e0244666858d09261a7a002c1851c1a003c7b080071ebe013c22781971df606bc47587cd0f9644bc85a836f000a05842c1900e801f001c7af804f089e00042ee84bd01e206148718e0d01ba003c78681b5211e23d43e687d1225e))) (q (ReplayFast.packedGroup 6 0x567b180051d6a003c706803700163c340018f5d0976037422f80650cae1e3440c80151dbe0714544854101f23d842ee8f5e802b003c7068f6308be001475a803701ba01943c190c500163c340008c510c0a06fc77d8f61099a1932007c07d001e3d7c0018f5d000a3ad47ad804307d6114424a850d081220dc41785830fb630f42b685690a6202ea007c001150d002e0268e75002a3d6c000800b09262c3402980a3075e003c0018f5d1ad20fb407d842f0b5a051a005c04d1cea003c005805b0079002e00585e301c2000c7ae81b500fe00fc01c817e807f013473a80151eb6014c0078081001616cc00280011ace35a401f8edf00823d9416a80451e9901061f688ad099e447c3928629019a28442a0854504fa1c248ef8141086244ec0fa8312807f002c2f180e1036a01047a680451eca24240028eb5002a3d6c007803e808b013473a80151eb6014c6b38d6905c20b6c7ac8f4b19da12ac25483cc8083001475a80151eb6003c00585e301c2000c7ae84c1036a01fc1bd8f650436139442290dd007f3e2c29889ec802b003c0268e750016178c0018f5d01d200f2007c00b0bc603840018f5d0982001475a844f001e3d6c02183eb092a03a42708e0d108a119c41690811ebd003e227804d1cea002c2f181b5000a3ad400084651c1a003c02781851619003e01b836f226241e2005c0031eba12ec0078f5f00160914706804d007e39d2005c0151eca01047ac81b3001e3d7c7b080031eba01fc0028eb50002002c706803701b20dbc031878905b21f3c3f685e701e1002e0028eb51ec200547b2800100823d64070800b00d60b643f681cf1df6061c07b81b3001e3d7c0268333008e39d2005c00f1ebe000c7ae80051d6a01740058edf009a39d40228f5b0a1a0142035c0411eb206cc0078f5f0006481c7ae4015802a013473a406380b6018a00ac00f1ebe0054122803f1c1900560208f5905c206cc0018f5d00fe001475a80151c1a016c01b80d900c7417c1b74015802a011e7ad804588ca35b200ac0411eb20b840d9800f1ebe000c7ae807f000a3ad428680451c1a005402e800b1dbe011c73a803f00a312540018f5d07d6001475a8043081220a441788270bc211e408a8583030a061c81a8efa808f126447d401580063d7403f800f1ebe01047ac81b305c2011470680051d6a005401f8e7501a612648d9917a802b003c7af80411eb203840018f5d00fe06cc17080451c1a0fac0028eb50a1a010c879917b162a1eac41691010f92102424984991cea011c5798aef030a0a7406f88cf1e9a005467682891e95011602d845701b2417c06740419ec2013473a800101020754237403f889e35b2007c00f1ec100f66b68e0c804f13545348ba28037231c00086c91fde3d92007c0031eba01fc0028eb5209614ec7ad804307d6038425d8495001e113c2338e0d1ec62c746d887830f1a18240ae882710323c7423d80711e0a0d643328efb0c9e3d341b680f7035e124450d801b05023d2a007cc6f1a76003a00bc5d90ba1003e29d857e8007001475a80031e1a003c0228e74801f000c78680511ec206d40208051094e129400b8f5b1ace35a401e8185001e009c3c18b1d1c1a402c83b400f8082000c78680511ec2178c25e80e10926003c83e879109c2119c01f8e0c80a3000c786800f000a3ad48d7853b00a2113c2338efb1c1a29a43d1403d80063c340708f61007a077a028c53b0329010600780410a7601040018f0d001e001475a907d18561e446b8858308ce3bec3d18e0c8083000c78680e11ec206d42f181e1007b005c7ad800f0f9a1f248978027163a383423387908007005c7ad8087000200f40018e0d00b6037458e878302ba010426383f51ec6170c76f80cd03fa19340d681c71ec23bec6838f59097a1fa417082d907663d9433a81670b062f3a020c0051d6a03cc07a8040807b005c7ad80270f062c740018e0c804f003c862853b025e3d82001c003013239d2001c0051d6a000c00084c70c99005e0078017020a39d200bc00f020204c2007c005007a39d40078047002e3d6c2518465004d005e0358185001e005c77d80511ec206ec0028eb501ee00f473a8f5f0666018a035c03d1cea003c02380511ec2005c77d8f5f000a3ad400080a109463a5c7ad84510bba143403585670ada14cc3968edf12563fa40c38f0c80d7001475a80f710ba02dc467818700c5003e0288f6108da003a031c1631e190146031803d1cea014425384a51ace35a48054051800a3ad401e8e7500c6128c7ad8e97094e124c00b8efb01ee00046b38d6900a2027c0c2806b033e3c32028c0051d6a3d7c286804308a2011c0288e0d1e3a2c743c287d3016e103408b8067841a2182031c4c9000a3ad400b8efb01ee00f473a8f5f0002018c7ad8067014a028c57781850046383446782f509121e9c056858311e1019e0028eb500c63d6c26480171df600f473a8f5f0002019c0118047091238342c184570f4607f4786406780c63d6c28284c9000a3ad400b8efb01ee00f473a8f5f0002359c6b480a1030a233c3d3815d00d63c340d08067129605c41fe858302c206dc0dc8edf1eb2240c142406b800a3ad47af80171df603dc0d7833280cf0ebc6b38a7480c700f473a80011ace2aa48ba831b161a0ebc53a4017810e000400b8f610992347a00bc03d1cea) (q (ReplayFast.packedGroup 6 0x1c2c74d809d10a636ec1ee86a880771cfc1bc813f082604ac2d780f30282113c082870b067e043c5fa807306ca2edc01d88f9028903ce0958135194a187a01dc70b0e7e0de403b80730a62410c8928edd00ba04ac2d78413176e235c47c88dd030a380c01d8cc30956128401580f301fa3cfc14c8ef9111e037425d8f2707a620e47994145840e082c5638a5f20fe2c7a0a0c13f0e7e0de409581050e1601dc2d780730a6214041fc8d510ee223e40048e031e7200ec22c8f44820b01cc2988105114e140203bc12b19962c4c80f80771d3504fe09f8d1700e614c427a879d10f504fe68b841880773ce439f80730a62410c8928edd030a2fd4701803b22e23c1c1e983dd0336064479983b91e5639c477c914102be3c9a09dc97912e605e44ba40ab93a6275c055894c826f345c6c241318582067a082c3a9050e229c082412f873e0c3a039c0731a422aec3b18ab680e71e74039412da28235ca088c7610731042e31e827680e701cc08440858d260e9c37b85f90592056c04283e3051e2ca470d40b5816a40c2039c22d00e5035602f916280d329f403440739a421cfc1bc83652086195c4de807d12da1c6c119807301aa04442c5887b021504461d8896d1f8a405c4e1839d022d01ce39f8073123e0de403e810f0222269c224887b1b01045e1da80c280e71e740398d21137904561058407063a200c402882b0da503a610580e880e7188c0398d210cae162c2ef4073845a01cc2fa411389023cc4235410d818a0bdc1df407380e608b4084c9c30ec626e200fc73f20621bd42a683a90916239c37c822d2086026400f8023086e029e0368554803f44b41d4844d11c628a40658a650db60f74134904f003e03f48a340739a42043401180730c4600bc0148657021221ec58580a6821b188c2244109976e239a082c74907e21dc2081c2cd0096197a080c23306ce000207dc449005e091a07cc76318cd03de1da8b0681eb044448f40f189f61112074c207164d03968a7898081c3367c5fa40df99b647041b640db93ba24940c1897281b336ac4b440d7882a120206ac2fb1129034e58c806c819f10048eb40c3930e1d8c4c040bd8662000205cc0b90a5d02ee4a5800c816f0e941bc903904621a6205ac6f71025022677f8463011102b601f8587102e08c45898ff281570d9c13a40a7889e029a054c21d0429029612b82e88133030405a40898d16026477f8089082e0052050c63b0c8a38c412d8f68813f1c7c6a4801508c640c204ccc2f082a1972021c20d0bde0bf413f9135070a1e0440187fd008611d441a911b05520a9c335866d11de03540c5849905c2130c0dc90f881270bf4106913510061ff441a911b1a4e1d641c0400395c2000c1ae40918c9e082c3098d2f063902366e58e00811319746e74087900620ac16380be810700d401d8e8a81030e9c53a407f80fa01fc4dc89c51302274c40d826f13ad01fe3b48321137e27344f2843f100e236a03ec03d12c901ee379832080f331d430d40718fea2142035c3c31b35019638684d080c72bb453b8a5d041a2a0a004c49d0011016e3b786070a1d01468928c9d02d1013e1b2851b13b624dc69d90390e7e004c1d2847313060cc44e986fb0dee15442ba889f13720cb44d48255021e13b4171851110a220ac23a82a300aa08140098937118208c44a687df13a2204c10a899b02320234491404d8c3a109425a835a808f146c31b40458ec625ea020c24904a900fe81c873f0dee1c8429c861d0af100f63b1895a8073016421785751e6100de7578eb904a23772013cbab174a1a6c5d4400380062b8200dc2491e4500566a484411b9d003e35f8fac8013253c4ae82071271001e45886ea800b0f1c2c98c3080071a8c34e8ad88003002c7868001092600247ad800700063d7424b8e750c8235a41f68053001e383422780051d6a00dc06e80650f0a02dc0c2863f1df603dc08a8509137610ca000c00f1c1a001c22780051d6a00dc06e80650f1a20640018f5d09763d8c0008f5f00163c3427084e30bba3d840e4801a801300047af8007089e001475a800f1c1a00dc0018f5d0a1a030a000c007089e001475a800f1c1a00dc0058f0d00063d7403f800108c63d8c7ad80dd163a03a424a88c707d636c43c1878d0c12209c40c8f1d0c062e8c78283590b8219942c1864f1e9a3d941b68c29099e33947b08f590b72024a003c00f1c1a00547ad829100123d8401380151eb6003c7068007025e400c3c48b1c800f009c00a8f5b000a3ad47af8b93000d002601380151eb6003c70680051d6a14ec2a18f5f0a560022013c0031eba00547ad800f1c1a115458e80e90f061e14413802717461f5c7b0401587da00542988445099a3d8488f887b001e38340058f0d00063d746b38d6900722e1c499830d1df6168c2c28f6308be263a01cc4cd1ec2003c70680dd1eca12e431180051d6a00dc0018f5d00fe3b7c0df803d00723d3416a8255143500f60df800f1c1a03747b2805b00063d7403f80051d6a3d2c6a086ad05b644bc6ba917b17b2204426a86b90d6616fc26d847c807313347b08edf037e003c70680dd1eca016c0058f0d00063d7403f8039225e234c03d4039899a3d8476f81bf001e383406e8623000a3ad401b805b00163c340018f5d00fe2f641ea8f5905c20fcc36384db22661ccc14e8feb1ce9) (ReplayFast.packedGroup 6 0x12c029805100362fd41bc85311b3e416c23583250aaa44b44718669008603142a98aa90f7a321418b8b3080a744cc2aa40518096007c5fa873f06f2410c028404b8e7e006c1bc86932062410c37b808500fa186420883ff0e26007c00b8bf500e614c4192912d11c62de401880430aa6215c2dd86ba808726c44d689b5041e190c2dd8fc0806326a44b889d513ae274c27682fb0bca17c43218888804f16ec4da401f8036005c39f8379003e1a2c8188bb30dee01e46d9802722de0d7a013c01f20621bdc6d9868b00e614c42088576803f007c1f6873f06f2005c00d801f085601cc298811320621bdc37d904317ea0d94219802100a6091c33b8d9f07ba01f40048027225a28a43158f090de226a44ea89d11336292411b402792c2380c12f8f1e803f11ac00d801717ea01cc39f837900de08c411085310a0222641048f3907321d8c0f7401b803604dc013801b0b5a0ea482190311ac21bec37b871f09161fac4d9801f026a3284759914d194a103c060878b233e09242b180d3071e080a00fc0730a6240c438f8031003635843f5811b0b5a26cc207801b0b5a0ea4818848b0e3e1bdc37d802717ea01cc29890430aaa03147fe80930406367c15882f90746007a013c01b0b5a0ea40138d170a4e185c0214027803604dc39f83790902005c02c842f0f3a08940f881f303d2006c2d6870b0442020414e8205208601cc29883a9030a2fd41b290311ac21bd4389848b0fd6163c15f82bb00962cc419286bf021e0ffc298805b091e01a401386671efe390c7ab88a0804f14c40e881eb0c62099c04882c305f61a8c013406984222dca02dd0d70dd1012e39f83790902005c02c8465085d006e39f837900b6006c09a83550096056c197865f10e602e46b085288037016c03b80590e7e0de400d83c1002e2fd40398531208640c46b086f50e3e3f7c03f85290e9e1d4c043901f04421204112842f02960a740f9844f00fa21340558c2b119603140659009161a15940be8d9d0cf20f441cd8db901ba01a2043c32f20621c7c042c0730a6200c203fc3790d62462429288650c2e429203bc05b0e7e40c42d586f90dee408c8c4405b8e7e0de400d83c117ea01cc298904300b621342d5807f010a0c2c03b40859e863cec702845708d6475a03fc6b100fa04d4871914d0092354465280c501721e741978243077e1d3c3a981030bee0024784808480ef01f410580be80b71cfc1bc801b07822fd4039853106ca410c1ff805b00ee0f5c1e880930f3a029c19784210162043c292812701fe03f41ca870b00fa2134061823f229e021c1778235001201fc29040b180b6410c39f801700ee024c1ee8bf5014e10848e1807306f2006c1e0879d065e01f405580b302a214c442683ff016a219c06b80b1100620ac81489c70c1e272206bc073208625bc4b840b580fa200442f80b112e6183c4ba40b180fa2b3c213894f05e61482055c9251242249c418891a814f1e74039853110f501de03b904301271e74124407781c2016e2328ca080a302144ad401b80a2169400d40519a2e1cfc1bc8529221e01da01dc8e5101900de1299128802f1cfc1bc801700f9006e86d8072802f1cfc1bc801b006e005c05a8220802f00dc3ce801b002e00ec09f80730a621654028805b0d1a3bc417b8577099e008c053405ba0861cfc12483d106f201cc5fa80090a620d940a1814d00b63ab47998f1f1dba0cec4ac4085815625c2028c5950f3a006c00b803b027e41c4821873f06f201cc5fa800906ca014402dc05b12b204ea02dc0ab21ce154c40189ab129243dc4d6405197ea1cfc1bc805b040e477476082651da100de00d8017007604fc5fa80730a621cfc1bc90430a0200dc028879d010a3ab44ac8353046603ec78f4085840e47747608263049a376c51e8eb680b73ab479591dd05ce191a028c0730a6240c438f91d3006100de039853106aa1e74018c5df23ad006e01d813f00a2006c018855720623fd438f873f06f2035c03985310a021a5401b805b1a3a02c42ef86711d9d016e03791d6806308c401d869500a2006c01b82050aae0e9c00b8bf500e614c439f837906ca410c81880d70df61bdc38f88131fbe11ac7ea901f07fe12a420e80310cbe15540f983dd07a2032c49e83450402030c06d82fd06321e044f44037874e01cc298873f06f2410c09a90e506aa056c08180852061006e34a83a700e6006c09a82cd01da3acc29890310e3e44b409a84ae80371a542ab8017007604fc03985310ba22ecc5fa873f06f2410c00d80372061006e6ae820b2062256438f8353046618f400d40378e3e2fd403985312086016c105824904ce00da02dc0730a62213475740518d2a0e9c021c48b2061005e01d813f0e7e0de438583a90b5e0cfc082801717a2155c04e83dd0352407c4294017827e04142d790430e7e01cc29883a900a21c2c19f88dd00762fd41bc8365002e002406182fd226a1ff4402911b1076414c07984ed008625344a2894f12a6154c38e805b174d010e06180bf226a1ff488d9053100e0bf41fd81410086024c46141418f3a278a079c9ab129226bc45d8042802f088429881451d5a3a442998eaf099a01dc1fb83f5002d01de2668874807704fc39f83790256041438580770282104c2d780f306ca01cc5fa810f067e051435088e7007617ac2a98c3e8283)))) (q (q (ReplayFast.packedGroup 6 0x11201cc0390111022e376851b0e8601343a0874507520f9c1ef8261222a026c04e863f117202ea01cc7430e8200e4612801880731d243a187470e821d1414e83a907a601141e8877f08fe049404a809d056a1b5c11491110eda444c34b877518f61b1c36c803909821ce2044c02d0dd9021e7cf8f9d0b0a3bf2042c4cf00fd020e6c9827104ca1dfc6e840819bda161471940498092123203fc0490c0101e6024853e80ef01242c4407380920f2a038c049011501be0248a0c80d70124824406980921e5a033c0491ff50196024875480bb0124384405b80ce183202cc5a700990156024833e809f10148eb404d939e1d8c4e2402380463f6a025c9a9213a256a024cc3d0e1614d2022c3a9075900b60058bf4802b36ac00a822d0092011423988c7015200b43284045808a08c400a8dab045a0124026905b0ca1011626790fa802b1a2c1188013008a10d400a83d11a76182a00ac2310d16004c1208045000a005402585790d16182c221853717a6019200ac68b0462004c0228dab000a182c0248571002901363458b431cdd012e02680ac809302243ce40458046416c6c88415186d01060638e24807f03e462e403180621e9201cc03105d900ce0189064804b101c105800b022a1b943738611110610e2005c00b0bd64324005c0470a360d940128033074a00fc69d8331009e043423988e5044e08cc0058e170c7a05da005c041008e00fc0198013000a15d41b28d3b009e216437d8b7f0072089c119851b074a0cc4239810d11ca09541ea802500aa08c432986f5016e239c21980a3030a113c139808300150106023803f0066260c1b28d3b009e089c1198473021a239428d8905074a0cc46f282731dc500e6019803f08e60d9469d810d11ca146c4c18905074a0cc402383350c9609741398038807f011c1b5853480730cdc6f24035874a00d41ef4025808e0dac012851b06ca14d403e803f1a762ebc42c8013074a0eac463804f0152227c37d832d0082043c08c82e3051a001400988590dee36cc1ff85750aa208140fc8763136a26940388514806b1e6c06f887c806701f4012c02506ce146c022402586ce146c4b8400ba2e23c42003c3a506f227dc05e400384620e9c81c8d3b0dee000c00383e70016056c8d3804b06c5002e1188363046234ec6d590390dee000c00383a707ce0bc40058249000205cc12f81d70576009471786c913c9002e12480010c4a0d8c0b9825f03ae0aec0128e2e800f36ac69d823100660924024800520721bd43858003006600d415d8a450dee34ec11882f103ae009419183d5074e36ac124800100161c8430a8059089e00e43128e2f1dd23dec7cd8e8704be0cec0034039874e08c469d800520721c8437a8033006a0aec37b82f103ae0c8c3858a4500b200e44f340599882432c28f8a790ab500e61d39039000a0bc40018033006a0aec37a870b148a01646d587210c2a1bdc69d823103ae009419183d50492002c46386fb00720eac1478383020e1f8470d4039800a15d4385803916fe12c42a59009089900e600285750e160e9c24083831d8a0d4c2118e9b0422123c01c8a131d06036202cc70b1fea108c2ea40359a7636ac124823102e60d8a019cbdd0009003e36486d11f09002e09a8dab1a760924005817305720952005c23106c5000e005803501ce000c8dd8035074e34ec6d580330492002c81c87210c2a1bd41ef83db05720abc1944003806a00cc02c8d3b1b56092400590390dea1c2c11881a1026202040b98003001d00d601883a71a7636ac0198249000238b400590390e421854773805d000a08c414e8e85006a034402482f107aa3e6446382dd037a016c034818503c6023c38a878f09720352034ce850baa40247d486c31f5a118c262813302a5016e118800b006634ec81c87210dea310402d86890ed64024225404984aa0d8a019c00517ba002e1d38dab20721c8430a8ee7053a0f9c78982f10362002c09a806d1d0a00cc0248fc91d91002e69d8dab074e0f9c1248f1300160bc481c86f7046201645fa81730466075c15d897b12f20c8c351800e80b7003c2be8a6a80b301641788d3b1b56092481c86f704622fd44f389e502e6075c15d832313c61a7400740599c5a34ec6d5824900020a740528f8280a72f1c190405184be2fd2021c3a9078605ac03581a5034e40b4677839680771d44255919f035603f41834031917e1d8c462401f80fa453c061401b81ca256a00bc68f05e61562002c79d0e7e007c09a806100362fd41bc83652086001408690e31d66239401d8677001202fc26f863d02163d1479e8eb104660a0a002c01f0036005c5fa80730a62410c36086bb000a012c01d8a0b049200c42dd804313ca26c41198bcc8087190c525403193ae190c4e940058e7e005c35d90430d820de403e801f00362fd40398531000a00ec0188042800b03ac50582b7049200144eb89d304661a8c7ba403b9d6600ea025c04b0c7a190c4ef404b93ba193c4f24031809600c44ef84dd1339012e52589e48087256c4e989d1006314c45e48885100e109c117401fa0861cfc0398531002e006c00f804301262fd41bc804b0226367c02982f1118e0f7481887130dee0c942aa912d0472032c4ad80310d121982025c5310a0210ac03788990656193c0888fb48087410c049873f00e614c400b801f010a) (q (ReplayFast.packedGroup 6 0x2d200ec3d320120522009c9f30e921d1c04e874b001e004c09a8a2b1fca187a009c9f3001a08b40518a6900621dd2006c9f30e921d1c04e874b0e8a36ac00e800d13e6003c09580130bb60054069401da3a601d484181748027003c06a85da801b27cc3a38749013a1bd481c800d0e960fc401d400d93e6028c3a58749000a3284825879f0eea11b42c2800d0032459c5eb83d107a600cc10f8686801f27cc00280df0aea003c00e8ca10026028c8b38a690f22218a009c9f3000a15d400983a70faa08c409c401393e60074002857500521cd41bb801317ea27cc2ba8ca10a2e037c3c88b0f2096011406480310eea00d403485cc806b2c4c0339062805327cc014801d93e600142ba80df1fba007405380df14d227cc06f80050aea029c018803f1c8603147db401d93e6003c00285750026037c3c880f1099a0114065801d00720364296401d93e6001400780cb01be15d404787a114d21e4401c400f93e600142ba801301be0ea42d6800f1b56007439a83f1006a032c021803b00fd00d64f98035112600142ba85ad075200741f887351b56003c009804100aa0e8c09c404181be1e4401d8085009223cc2248045007201dc68a806c8077134c05c8736806b27cc01d80df006a29a400285750b5a0ea41f8800f0f2200e44f98005003a1cd46d5800f0b5a15d406f81910a5a19cc38187071a2a04b48914039807200fc06080b9010100fe06080b91c6d00ee4f980df006a29a400e83dd000a15d42d683a907e236ac00787910892337407d86730db6064401c80bd007e2dcc1b1403981a2031446c4035801e00e4044401d93e636ac00783a901be40e469d86f9003a015401a83c9225a127a01ac9f3000a15d469d80df0196112a00ec9f30b5a003c81c86f90a5a04841d4848b003a078c1f083e7039a0af40d3401d803a27cc0028575027100764f985ad001e40e437c852d1b560ea4002857501be0e8c04c83c91e6e00e4534802d13e6037c2ba87910322021a007c9f30b5a0ea400788d720ba00142ba80df1b561e4458791150031003e4f980050a46145c2d683a90aea004c06f87471b5600d439a803b001e1a4c2f982870d0a1c3c48b809700ba01ac0388312801f27cc00285750082004c2d685170e8e00d439a808b001e0ea41f88dab00d20072020c9f30076003c6d587470b5a0ea400285232272471c3f783a301322aa40d586db0d7a036a007c9f3006a001429185ad075215d400983dd001d00ee4f9800501be15d443d403593e600a606f80050aea34ec43d400f835600ec498400793e60dd401689f313ee137c00989f30ae6188c124800f0162001c02389f320721bdc4f98015099e44b447186c5077e00bc01488f719d247046d68292800f00043118007009a1b1c01a912d08c6119c7ca80411f2501363118047899e1b0a007c6230492001c00780e1008e04f47cd404780021894003813d1f31003e4f9862304921cfc311912d0002001c2318467009a003c7cd86251f31003e000800f0c4a3c4c1ea86db04aa011c7c1400f9f5a3c5471783d504be1b6c0078470809b013431280511c5d01367d48fa11f4a38b401885ce808f1b3c23840359f3208ac129825901423cbc0ad8f80806300c458889da806316fc071400793e6260c4fb912d13e60ec41d283df002600142ba83e11306001c0aa87e100ae00c40568707015634f45bf8731042e04a2018c9f3002600141d883a507c2001c02b898302aa15d401a83bb08e640dc4f98983074a19ec30a89f704920ec40188002806b27cc8618b7e800f27cc1d883a507c2078c4fb867b118e260c00980050c2a09241ef80ef019a12e402b8035099a118c21b846708e640e408f8cdb0df60be45bf86c7152206740cd804d000e00c6005804701ca3712003c9f31306004c1d2867b0c2a0ec458489f70492001c16c89110af6017c06e80311032031a02bc9f307620e941ef83e101de004c00a805681cf34ec4f940e581ca13f455b40e58b6a16fc56840e38b6e26e2070c00513e502c639f89f28073023c053819103ca00e40fe80b0808b023c022401b8a22346c00d406587520192043c087018a15ea01fc03f0b7e059206fcd2513e5036e0f1867c80cb02a403240d981fa45b206bc3e3074e477417381171f0d03560098bf51aba02ec26940d38026191c5fa80b709a50346721811d1be101160538044817b02f41b140c7889e138a062c45523ad030622f91d6817b19248eb40bb8caa475a05cc45323ad02de32d91d6816b160c24740b38b060602026c59f009902c62d0804c815b168c02640ab8a0e0132054c5a90099029e2d2804c814b13fc02640a38e860132021c1e3008502761d2816e8137002c5ce40778e0201da04ac8071cf5024e1108219001202466e8825f1d41022e033808a811f13e4026407ba1ce44d403d408ba1fa0892044c88b009901b613c805c808b166c02640399fe20132019c0390e8e0ea402282cd026a00e43a383a9008a0b148b982cd0136214c14e86d701161aac02f82d1226e01b409283e322261db413d803280db1d0c3a083d30c7e006426b894b20b2038c1db84b9006501163a380390e9a0ea43a08745011e3884022802107ba01b4044408f813a04d43a0802d0dda0f4450a40458e921d1c3a087451c422f5c0d340398072056c3a487430e8a0ea487283e3026a) (ReplayFast.packedGroup 6 0x7c2888855100e008c8a78393177e005400940238002001c007802502562fd43bf80270556020c6eb401f93e6000c116802501ea00d2009c9f3000608b40128001000a0d9401a85510026007c288907110aa025401f400d93e60014000800d06ee1cd4034401f93e6000c11685f4801727cc000837722820094010800f17ea00bc002800d0e6a0d9400383d114ce01a412484eb0e0e31cc1c9803d0046191c2f5801f0016010a011c9f3001e0094000837706ca00d40028551000e0bcc016807b100a20ec0118510805b2fd401a820b040e253a004c9f3001e0004003802502562fd4004802d008a0054179801d012500b602489f3001e001c012812b17ea00d400a82f30126008e02580198ec642ba004c00f0002001c012812b17ea00746c940038012000c11880448007002411889f300120e9c012802f000a00040068365006a1544003800f0c8e008c0a38003005a205402c400393e60004011800500121a4c27b8019000e003c012802f0c8e04ac5fa837706ca00d42a88003049200cc1028349019e2e1461380bd120d008e4f98019005e00041b28035000a1544011803105f62804067804f184500c64f98007001e009401780010c8e2fd41bb80410069008e4f98035000e003c012802f0002191c0048005001a0ddc1b2855111f201646578978803300940178928801327cc012802f0012005400c8045125227cc5fa802f00020ddc1b28035000a1544500834905f6081c57f401993e600bc0048015001e26c44f980050aa2001c0078025005e000400480150c8e00d41b280230642201441d88a3019e27cc0178015134200943488018804727cc1ff8009002a2fd40178035001e081410391971642033c58b4009800e002401180b9000e088400780250256011c758402393e6001c0008221001e00940958377000a0d9401a80370076360c8e780231d6225646ae812f23b9008e4f98001000e003c012812b17ea0ddc0118243006100ee003800f004a04ac5fa8eab00463cf201bc9f3004a00041bb8365006a00142a8800700c600e42d889f4804b27cc012800d11ce00bc62589f3004a003447385ea804b003c5a089f30092005401b8005001a154401d8803100a20ac41d802500f202a46c58407017d00964f98bf5006a00142a88007001202fc01284070a1500ee4f98049002a00dc5fa8001001a0ddc1b28035000e013400480bf226a030c04b808d0d06019401d863d12a22b3c4ba404d8462012601785fe8033016400c4039806a001c007805a803327cc0028001001a0062017c76906d1006646b834b003100b600383a10245000e4f9800f013d00064f98dab01ce00bc007800700020d4c5fa803512b2000c080400180022fd2001c0e7049100064f98003007a13b401680e7005e00d400285510a2221544038dab0492000405791030c6d000e4f9802d000627cc01c800f03ee30d45578049000e00b4017812b006a2c6c1038ea7044200541364049800e003c0178046807327cc0178035007208b407a89f3007208b42fa89f3007208b45fa8007005a00bc007812b006a0054001822101d23a9a023c4f10095002e4f98363001600d483d8053041636ac5cf4045801e30fa021c9f3006a00142a88007001e28cc5268a3b14820bf4116804f0c8e2daa020cb85004a2e7a01fcbb1177a0094545402f807e1d840178fa3007f00bc14a403b93e600d40028551033100e64f9800f188100be4f9800f188227cc69d822d005e00dc084803b007a00e426f403d801e2d0201dc9f3002a02fa01cc9f3000a15442f6853d0c7a2fd201bc9a50ec6266a017c02f13e500d6003807c805f0034473400793e60de4003402b95ee03dc591402780c20aac041826b1d4900863a887530031007e4f98377000a0614007812b0066450400687350aa20d941e883d7048601a4010802b005e13ac49e8035006e09ac7668ebf0186007c1bf88051d3220ec05990eb0a2202940138ed2806f27cc2758185001e04ac00285511d523a8c061801f06fe2014749883b016643ac28880a5004e3aba01ac9f309d60614007812b000a15446ec8dd50186007c1bf88051b9a20ec05990eb0a2202946ee8027804e269a019c219006300dc048402993e60ddc1ee8a671b2500764f9800f06f2012c4f98379001e13c200cc9f306f200346d5800f00e601bc82e90a511ae0f6400c8bf5003a256406180230052191c06b8e0a805327cc00a8e0b044200241da8f34804727cc05b80bb0c8e00546ae401d93e600340378dab06f2003c09590a5003a2fd200cc9f3003236ac4638379001e04ac5fa8d93004600a4155827104ca3742014cfdf04422c4c0f88d431a91008e6c98ec31bae09ac5338ea4803b364c10982210012366200cc9f306f2003c1b28dab12b2030c5fa91dd05fe382c38b83b50c4e08ac19e880b0ffe026c01e401393e6003c1bc83651b56004c50c800f123a27cc1b28d2d100a20ec3fe880905f60de4007812b000a154436f851109da27f45178d9304560cf41da8a428027288c50b8a1f144e41fc512400d93e6003c3a287470e92028c04e800d045a29a4009812b00321dd48b385db01860564705401993e6004c83086f520721d243a3809d001e04ac002800d0dfa36ac23481350c3212dc00e88d500320f4459790b113ea0b2a00cc0a30e961d0400c83e30046))) (q (ReplayFast.packedGroup 2 0x4ac5fa802307c6005c014803906a23aa4008802a801b27cc00c8001004a0034275800f06ca00142a880070026012c00d401993e60004012800d0e0e0ddc8a0839d003a008a009c025006a0064009800106ca00d483f80c2802727cc000802500060084006870709d60ddc8a0822d005e0d9401a80050aa2) (q (ReplayFast.packedGroup 1 0x94146400793e6000c00a8231006d000e4f98003000a119c1ff802500020024005801d13e60004006804520e2005400c8377228200940108007001e) (ReplayFast.packedGroup 0 0x9f3000a003c2a8803500020d940018049000e00241a48b408013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40323 : (runProg 6 (evenMask 217) (s40323,get4 s40323 0) p40323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h40 h64 h76 h84 h87 h96 h99 h104 h112 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s40323 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),(R (R Z4914 u84 84) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1723,Z5698,Z1723,Z1723⟩,⟨(R u121 Z2550 121),Z6796,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3780,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1034,(R (R Z5095 u84 84) u112 112),Z1034,Z1034⟩,⟨Z1898,(R Z5834 u127 127),Z1898,Z1898⟩,⟨Z2771,Z6995,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z422 65),Z4524,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),(R Z5221 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2123 121),Z6136,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2960 121),(R Z7375 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z650,(R (R (R Z4819 u12 12) u76 76) u112 112),Z650,Z650⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5457 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6484,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3341,Z7688,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3610,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z912 u84 84),Z4955,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1753,Z5738,Z1753,Z1753⟩,⟨(R Z2612 u116 116),Z6836,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z295,Z3835,Z295,Z295⟩,⟨Z1079,(R Z5133 u84 84),Z1079,Z1079⟩,⟨Z1956,(R (R Z5852 u112 112) u127 127),Z1956,Z1956⟩,⟨Z2829,Z7082,Z2829,Z2829⟩⟩,⟨⟨Z484,(R (R Z4743 u12 12) u76 76),Z484,Z484⟩,⟨(R (R Z1314 u30 30) u58 58),Z5274,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2175,Z6236,Z2175,Z2175⟩,⟨(R u121 Z3047 121),Z7498,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z693,(R (R Z4856 u12 12) u76 76),Z693,Z693⟩,⟨(R u126 Z1535 126),Z5499,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2346,Z6588,Z2346,Z2346⟩,⟨Z3386,(R Z7746 u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,Z5026,Z958,Z958⟩,⟨(R u99 Z1805 99),(R Z5772 u112 112),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2672,(R Z6879 u116 116),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4024 u12 12) u76 76) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1121,(R Z5169 u84 84),Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z5984,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2875 u87 87) u127 127),Z7124,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨Z532,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z532,Z532⟩,⟨Z1369,Z5310,Z1369,Z1369⟩,⟨(R u99 Z2224 99),Z6312,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7554,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4874 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 Z1580 96),(R Z5559 u112 112),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2415,Z6715,Z2415,Z2415⟩,⟨Z3446,(R Z7852 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z141,Z3729,Z141,Z141⟩,⟨Z981,(R Z5061 u84 84),Z981,Z981⟩,⟨Z1838,(R Z5800 u112 112),Z1838,Z1838⟩,⟨Z2691,(R Z6899 u116 116),Z2691,Z2691⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4200,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u7 Z1149 7),(R Z5187 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u40 Z2052 40),Z6052,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u57 Z2941 57),Z7224,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z621,(R (R Z4795 u12 12) u76 76),Z621,Z621⟩,⟨Z1392,(R Z5401 u112 112),Z1392,Z1392⟩,⟨Z2254,Z6400,Z2254,Z2254⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7594,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R (R Z4893 u12 12) u76 76) u127 127),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5665 u112 112),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u64 (R u40 Z2462 40) 64),Z6748,(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z877,(R (R Z4920 u84 84) u127 127),Z877,Z877⟩,⟨Z1734,Z5705,Z1734,Z1734⟩,⟨Z2576,Z6805,Z2576,Z2576⟩⟩,⟨⟨Z247,Z3786,Z247,Z247⟩,⟨Z1046,(R (R Z5101 u84 84) u127 127),Z1046,Z1046⟩,⟨Z1919,(R Z5840 u112 112),Z1919,Z1919⟩,⟨(R u126 Z2807 126),Z7012,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4644,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),Z5227,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,Z6172,Z2136,Z2136⟩,⟨(R u121 Z2964 121),Z7408,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z654,(R (R Z4838 u12 12) u76 76),Z654,Z654⟩,⟨Z1481,(R Z5466 u112 112),Z1481,Z1481⟩,⟨(R (R Z2318 u46 46) u61 61),Z6500,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3355,Z7708,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z916 u84 84),Z4962,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1757,Z5745,Z1757,Z1757⟩,⟨(R u99 Z2651 99),Z6842,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u7 Z302 7),Z3841,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5138 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1968,(R Z5861 u127 127),Z1968,Z1968⟩,⟨Z2836,Z7086,Z2836,Z2836⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4748 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1328,Z5280,Z1328,Z1328⟩,⟨Z2185,Z6252,Z2185,Z2185⟩,⟨(R u121 Z3060 121),Z7512,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z703,(R (R (R Z4861 u12 12) u76 76) u112 112),Z703,Z703⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5505 u127 127),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u126 Z2384 126),Z6608,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3413,(R Z7766 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3694,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5040 u112 112),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5782 u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2676,Z6885,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z326 71),Z4056,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1126,(R (R Z5173 u84 84) u112 112),Z1126,Z1126⟩,⟨(R u71 Z2018 71),Z6000,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u40 Z2884 40),(R Z7135 u116 116),(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4774 u12 12) u76 76),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1376,Z5321,Z1376,Z1376⟩,⟨(R u99 Z2233 99),(R Z6344 u116 116),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u126 Z3198 126),(R Z7566 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4878 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5571 u112 112) u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2426,Z6727,Z2426,Z2426⟩,Z3469⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3738,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z985,(R Z5065 u84 84),Z985,Z985⟩,⟨Z1859,(R Z5815 u127 127),Z1859,Z1859⟩,⟨(R (R Z2740 u54 54) u61 61),Z6928,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4248,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u32 32),(R (R Z5191 u84 84) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u40 Z2056 40),Z6068,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7256,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z626,(R (R Z4802 u12 12) u76 76),Z626,Z626⟩,⟨Z1398,Z5419,Z1398,Z1398⟩,⟨(R Z2266 u12 12),Z6412,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7603 u116 116),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z811,(R (R Z4898 u12 12) u76 76),Z811,Z811⟩,⟨Z1659,Z5678,Z1659,Z1659⟩,⟨(R u64 (R u40 Z2474 40) 64),Z6764,(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3585,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z895,Z4929,Z895,Z895⟩,⟨Z1741,(R Z5718 u112 112),Z1741,Z1741⟩,⟨(R (R Z2585 u54 54) u58 58),Z6810,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z269,Z3805,Z269,Z269⟩,⟨Z1067,(R Z5111 u84 84),Z1067,Z1067⟩,⟨Z1923,(R Z5844 u112 112),Z1923,Z1923⟩,⟨(R u126 Z2815 126),Z7039,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z459,(R Z4667 u112 112),Z459,Z459⟩,⟨(R u121 Z1280 121),Z5255,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6188,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7421 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z679,(R (R (R Z4842 u12 12) u76 76) u112 112),Z679,Z679⟩,⟨Z1490,Z5483,Z1490,Z1490⟩,⟨Z2330,Z6532,Z2330,Z2330⟩,⟨Z3373,Z7729,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3641,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z924,Z4971,Z924,Z924⟩,⟨Z1762,(R Z5754 u112 112),Z1762,Z1762⟩,⟨(R u99 Z2658 99),(R Z6854 u116 116),(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u7 Z306 7),Z3868,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1106,(R (R Z5150 u84 84) u112 112),Z1106,Z1106⟩,⟨(R Z1973 u104 104),(R Z5872 u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2842,(R Z7093 u116 116),Z2842,Z2842⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4752 u12 12) u76 76) u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1340,Z5290,Z1340,Z1340⟩,⟨Z2189,Z6272,Z2189,Z2189⟩,⟨(R u64 Z3089 64),(R Z7529 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4865 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,Z5533,Z1553,Z1553⟩,⟨(R Z2396 u112 112),(R Z6668 u116 116),(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3424,(R Z7806 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z973,(R Z5050 u127 127),Z973,Z973⟩,⟨(R u40 Z1829 40),(R Z5788 u127 127),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2680,Z6889,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z335 7),Z4108,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5177 u84 84) u112 112) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R Z6024 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u40 Z2897 40),(R Z7168 u116 116),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨Z599,(R (R Z4779 u12 12) u76 76),Z599,Z599⟩,⟨Z1384,Z5382,Z1384,Z1384⟩,⟨Z2242,Z6360,Z2242,Z2242⟩,⟨(R u126 Z3208 126),Z7584,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4883 u12 12) u76 76) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u96 Z1637 96),(R Z5580 u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6734,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3475⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3753,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z989,(R Z5069 u84 84),Z989,Z989⟩,⟨Z1877,(R Z5820 u112 112),Z1877,Z1877⟩,⟨Z2757,Z6955,Z2757,Z2757⟩⟩,⟨⟨(R Z386 u104 104),Z4340,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u96 Z1222 96),Z5196,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2095 57),Z6100,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2952 121),Z7293,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z632,(R (R (R Z4806 u12 12) u76 76) u112 112),Z632,Z632⟩,⟨(R (R Z1419 u12 12) u32 32),(R Z5424 u112 112),(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,⟨Z2271,(R Z6444 u116 116),Z2271,Z2271⟩,⟨Z3320,(R Z7628 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4902 u12 12) u76 76) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R Z5687 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),(R Z6777 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3596,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z908,(R Z4945 u112 112),Z908,Z908⟩,⟨Z1749,(R Z5733 u112 112),Z1749,Z1749⟩,⟨(R Z2607 u116 116),Z6817,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z289,Z3824,Z289,Z289⟩,⟨Z1074,(R Z5127 u84 84),Z1074,Z1074⟩,⟨Z1931,(R Z5848 u112 112),Z1931,Z1931⟩,⟨Z2825,(R Z7066 u116 116),Z2825,Z2825⟩⟩,⟨⟨Z472,(R (R Z4734 u12 12) u76 76),Z472,Z472⟩,⟨(R (R Z1310 u30 30) u58 58),Z5266,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2166,Z6212,Z2166,Z2166⟩,⟨(R u57 Z3032 57),(R Z7486 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z685,(R (R Z4850 u12 12) u76 76),Z685,Z685⟩,⟨Z1498,(R Z5489 u112 112),Z1498,Z1498⟩,⟨Z2339,(R Z6564 u116 116),Z2339,Z2339⟩,⟨Z3380,(R Z7739 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3666,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z940,(R Z5014 u112 112),Z940,Z940⟩,⟨(R u99 Z1794 99),Z5765,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2668,(R Z6861 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,(R Z5163 u84 84),Z1114,Z1114⟩,⟨Z1977,Z5968,Z1977,Z1977⟩,⟨Z2851,Z7104,Z2851,Z2851⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1349,(R Z5302 u127 127),Z1349,Z1349⟩,⟨Z2219,Z6296,Z2219,Z2219⟩,⟨(R (R Z3119 u116 116) u128 128),Z7542,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4869 u12 12) u76 76) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1569,(R Z5541 u127 127),Z1569,Z1569⟩,⟨Z2405,(R Z6704 u116 116),Z2405,Z2405⟩,⟨Z3430,Z7837,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z977,(R Z5056 u127 127),Z977,Z977⟩,⟨Z1834,Z5793,Z1834,Z1834⟩,⟨Z2684,Z6893,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z339 7),(R Z4131 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R Z5183 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 Z2041 40),Z6036,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R Z2928 u104 104) u128 128),Z7185,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z609,(R (R Z4784 u12 12) u76 76),Z609,Z609⟩,⟨Z1388,Z5393,Z1388,Z1388⟩,⟨Z2247,Z6380,Z2247,Z2247⟩,⟨(R u64 Z3220 64),Z7588,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z758,(R (R (R Z4887 u12 12) u76 76) u112 112),Z758,Z758⟩,⟨(R u96 Z1644 96),(R Z5656 u112 112),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6739,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3763,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R (R Z5087 u84 84) u127 127),Z1023,Z1023⟩,⟨Z1893,Z5828,Z1893,Z1893⟩,⟨Z2766,Z6978,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z398 1),(R Z4396 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5214,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u121 Z2115 121),Z6116,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2956 121),Z7316,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z644,(R (R Z4810 u12 12) u76 76),Z644,Z644⟩,⟨(R u96 Z1433 96),(R Z5430 u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6460,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3324,(R Z7650 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z849 65),(R Z4907 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5693,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u121 Z2542 121),Z6790,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3568,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R Z4915 u84 84),Z859,Z859⟩,⟨Z1724,Z5700,Z1724,Z1724⟩,⟨(R u121 Z2551 121),Z6802,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3782,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1038,(R Z5096 u84 84),Z1038,Z1038⟩,⟨Z1899,(R Z5836 u127 127),Z1899,Z1899⟩,⟨(R u126 Z2800 126),Z6998,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4528 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),Z5223,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),Z6148,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2961 121),(R Z7393 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z651,(R (R Z4822 u12 12) u76 76),Z651,Z651⟩,⟨(R (R Z1470 u30 30) u61 61),Z5459,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2295,(R Z6488 u116 116),Z2295,Z2295⟩,⟨Z3351,(R Z7695 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3611,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),Z4956,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1754,Z5740,Z1754,Z1754⟩,⟨Z2613,(R Z6837 u116 116),Z2613,Z2613⟩⟩,⟨⟨Z296,Z3837,Z296,Z296⟩,⟨Z1082,(R Z5135 u84 84),Z1082,Z1082⟩,⟨Z1957,Z5855,Z1957,Z1957⟩,⟨Z2830,Z7083,Z2830,Z2830⟩⟩,⟨⟨Z485,(R (R (R Z4744 u12 12) u76 76) u112 112),Z485,Z485⟩,⟨Z1316,(R Z5276 u127 127),Z1316,Z1316⟩,⟨Z2177,Z6240,Z2177,Z2177⟩,⟨(R u121 Z3048 121),(R Z7499 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z699,(R (R Z4857 u12 12) u76 76),Z699,Z699⟩,⟨(R u126 Z1536 126),Z5500,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2347,Z6592,Z2347,Z2347⟩,⟨Z3388,Z7756,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5028 u127 127),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u99 Z1808 99),(R (R Z5773 u112 112) u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2673,(R Z6881 u116 116),Z2673,Z2673⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4045 u12 12) u76 76) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1123,(R Z5170 u84 84),Z1123,Z1123⟩,⟨(R u7 Z1993 7),Z5988,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z7126 u116 116),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z535,(R (R Z4768 u12 12) u76 76),Z535,Z535⟩,⟨Z1372,(R Z5311 u127 127),Z1372,Z1372⟩,⟨(R u99 Z2226 99),Z6316,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7561,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4875 u12 12) u76 76) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 Z1582 96),Z5562,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2417,Z6716,Z2417,Z2417⟩,Z3447⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3732,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z982,(R Z5062 u84 84),Z982,Z982⟩,⟨(R u99 Z1846 99),(R (R Z5801 u112 112) u127 127),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2692,Z6900,Z2692,Z2692⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4221,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1182,(R Z5188 u84 84),Z1182,Z1182⟩,⟨(R u40 Z2053 40),Z6056,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u57 Z2945 57),(R Z7225 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z623,(R (R Z4796 u12 12) u76 76),Z623,Z623⟩,⟨Z1393,(R (R Z5402 u112 112) u127 127),Z1393,Z1393⟩,⟨Z2256,Z6404,Z2256,Z2256⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7595 u116 116),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u96 Z787 96),(R (R Z4894 u12 12) u76 76),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5671 u127 127),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u40 Z2463 40),Z6749,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z879,Z4921,Z879,Z879⟩,⟨Z1735,(R Z5706 u127 127),Z1735,Z1735⟩,⟨(R (R Z2581 u54 54) u58 58),Z6807,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z259,Z3795,Z259,Z259⟩,⟨Z1047,(R Z5106 u84 84),Z1047,Z1047⟩,⟨Z1920,(R Z5841 u112 112),Z1920,Z1920⟩,⟨(R u126 Z2809 126),(R Z7014 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4648 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),Z5229,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2145,Z6176,Z2145,Z2145⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7409 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z657,(R (R Z4839 u12 12) u76 76),Z657,Z657⟩,⟨Z1484,(R Z5472 u127 127),Z1484,Z1484⟩,⟨(R (R Z2320 u46 46) u61 61),Z6512,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,Z7719,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R Z4965 u127 127),Z917,Z917⟩,⟨Z1759,Z5750,Z1759,Z1759⟩,⟨Z2652,Z6845,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z303 7),Z3854,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5142 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1969,(R Z5862 u127 127),Z1969,Z1969⟩,⟨Z2837,Z7087,Z2837,Z2837⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4749 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1336,(R Z5285 u112 112),Z1336,Z1336⟩,⟨Z2186,Z6256,Z2186,Z2186⟩,⟨(R Z3069 u127 127),Z7518,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z704,(R (R Z4862 u12 12) u76 76),Z704,Z704⟩,⟨(R u126 Z1544 126),(R Z5507 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2391 126),Z6628,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3415,Z7767,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3696,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z969 u67 67) u87 87),(R (R Z5041 u112 112) u127 127),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5783,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2677,Z6886,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z331 71),Z4068,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1127,(R (R Z5174 u84 84) u112 112),Z1127,Z1127⟩,⟨(R u71 Z2019 71),Z6008,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2885,Z7136,Z2885,Z2885⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4776 u12 12) u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1378,(R Z5326 u127 127),Z1378,Z1378⟩,⟨Z2234,Z6348,Z2234,Z2234⟩,⟨(R u126 Z3199 126),Z7568,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4879 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 Z1633 96),(R Z5576 u127 127),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2427,(R Z6729 u116 116),Z2427,Z2427⟩,Z3470⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3739,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z986,(R (R Z5066 u84 84) u112 112),Z986,Z986⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5817 u112 112),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6932,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),Z4313,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1205,(R (R Z5192 u84 84) u127 127),Z1205,Z1205⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨(R u121 Z2949 121),Z7262,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z628,(R (R Z4803 u12 12) u76 76),Z628,Z628⟩,⟨Z1403,Z5420,Z1403,Z1403⟩,⟨(R Z2267 u12 12),Z6416,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3317,Z7608,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4899 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),(R Z5679 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6769,Z2507,Z2507⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,Z4931,Z897,Z897⟩,⟨Z1743,(R Z5724 u127 127),Z1743,Z1743⟩,⟨(R (R Z2586 u54 54) u58 58),Z6814,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z270,Z3806,Z270,Z270⟩,⟨(R Z1070 u87 87),(R Z5112 u84 84),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1924,(R Z5845 u112 112),Z1924,Z1924⟩,⟨(R u126 Z2816 126),Z7054,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4668 u112 112),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1282,Z5256,Z1282,Z1282⟩,⟨(R (R Z2161 u46 46) u58 58),Z6192,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3018,(R Z7451 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z680,(R (R Z4846 u12 12) u76 76),Z680,Z680⟩,⟨Z1495,Z5484,Z1495,Z1495⟩,⟨Z2332,Z6536,Z2332,Z2332⟩,⟨Z3375,Z7733,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3661,Z35,Z35⟩,⟨Z926,Z4976,Z926,Z926⟩,⟨Z1763,Z5758,Z1763,Z1763⟩,⟨(R u99 Z2659 99),Z6857,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u7 Z308 7),Z3875,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1107,(R Z5151 u84 84),Z1107,Z1107⟩,⟨(R Z1974 u104 104),Z5956,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2848,Z7096,Z2848,Z2848⟩⟩,⟨⟨Z493,(R (R (R Z4754 u12 12) u76 76) u84 84),Z493,Z493⟩,⟨Z1341,(R Z5292 u112 112),Z1341,Z1341⟩,⟨Z2196,Z6284,Z2196,Z2196⟩,⟨Z3091,Z7535,Z3091,Z3091⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4866 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1564,Z5534,Z1564,Z1564⟩,⟨Z2401,Z6672,Z2401,Z2401⟩,⟨Z3425,Z7812,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z974,Z5051,Z974,Z974⟩,⟨(R u40 Z1830 40),(R Z5789 u112 112),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2681,Z6890,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z336 7),(R Z4121 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R Z5178 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u40 Z2031 40),Z6028,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2908,(R Z7170 u116 116),Z2908,Z2908⟩⟩,⟨⟨Z602,(R (R Z4780 u12 12) u76 76),Z602,Z602⟩,⟨Z1385,(R Z5383 u112 112),Z1385,Z1385⟩,⟨Z2243,Z6364,Z2243,Z2243⟩,⟨(R u126 Z3209 126),Z7585,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4884 u12 12) u76 76) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u96 Z1638 96),Z5581,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2449 u112 112),Z6735,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3488⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3754,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z990,(R Z5070 u84 84),Z990,Z990⟩,⟨Z1879,(R Z5821 u112 112),Z1879,Z1879⟩,⟨Z2758,Z6960,Z2758,Z2758⟩⟩,⟨⟨Z387,Z4356,Z387,Z387⟩,⟨(R u96 Z1223 96),Z5200,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2100 57),Z6104,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2953 121),Z7294,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z635,(R (R Z4807 u12 12) u76 76),Z635,Z635⟩,⟨(R u96 Z1421 96),Z5426,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2276,Z6448,Z2276,Z2276⟩,⟨Z3321,(R Z7630 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),(R Z5690 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z6779,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3606,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,Z4946,Z909,Z909⟩,⟨Z1750,(R Z5735 u112 112),Z1750,Z1750⟩,⟨(R Z2608 u116 116),Z6829,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z290,Z3825,Z290,Z290⟩,⟨(R Z1075 u87 87),(R Z5128 u84 84),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u40 Z1937 40),(R (R Z5849 u112 112) u127 127),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2826,Z7068,Z2826,Z2826⟩⟩,⟨⟨Z473,(R (R Z4736 u12 12) u76 76),Z473,Z473⟩,⟨(R (R Z1311 u30 30) u58 58),Z5268,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2167,Z6224,Z2167,Z2167⟩,⟨(R u57 Z3033 57),Z7490,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z689,(R (R (R Z4852 u12 12) u76 76) u112 112),Z689,Z689⟩,⟨Z1499,(R Z5492 u112 112),Z1499,Z1499⟩,⟨Z2342,Z6568,Z2342,Z2342⟩,⟨Z3382,Z7740,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,Z5018,Z941,Z941⟩,⟨(R u99 Z1797 99),(R Z5769 u112 112),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2669,Z6870,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4009 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1115,(R (R Z5164 u84 84) u127 127),Z1115,Z1115⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5972,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2852,(R Z7105 u116 116),Z2852,Z2852⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4764 u12 12) u76 76) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1358,Z5304,Z1358,Z1358⟩,⟨(R u99 Z2220 99),Z6300,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R Z3120 u128 128),Z7543,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4870 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1574 u32 32),Z5551,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2407,Z6708,Z2407,Z2407⟩,⟨Z3441,(R Z7840 u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3725,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z978,(R Z5057 u84 84),Z978,Z978⟩,⟨(R u40 Z1835 40),(R Z5796 u112 112),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2685,Z6895,Z2685,Z2685⟩⟩,⟨⟨(R u7 Z340 7),(R Z4177 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R Z5184 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 Z2042 40),Z6040,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7193,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z615,(R (R (R Z4792 u12 12) u76 76) u112 112),Z615,Z615⟩,⟨Z1389,Z5394,Z1389,Z1389⟩,⟨Z2248,Z6388,Z2248,Z2248⟩,⟨Z3231,Z7589,Z3231,Z3231⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R (R (R Z4888 u12 12) u76 76) u112 112) u127 127),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u96 Z1646 96),Z5657,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2453 u127 127),Z6744,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3775,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1025,(R Z5088 u84 84),Z1025,Z1025⟩,⟨Z1894,Z5829,Z1894,Z1894⟩,⟨Z2767,Z6988,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z415 65),Z4408,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R Z5215 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),Z6120,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2957 121),Z7322,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z646,(R (R (R Z4812 u12 12) u76 76) u127 127),Z646,Z646⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5447 u112 112),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6464,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3326,Z7651,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z851 65),(R Z4910 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),Z5695,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),(R Z6791 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R Z4918 u84 84),Z864,Z864⟩,⟨Z1726,(R Z5701 u127 127),Z1726,Z1726⟩,⟨Z2560,Z6803,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3783,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1041,(R Z5098 u84 84),Z1041,Z1041⟩,⟨Z1911,(R Z5837 u127 127),Z1911,Z1911⟩,⟨(R u126 Z2803 126),(R Z6999 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4552 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),Z5224,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),Z6160,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),Z7398,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z652,(R (R Z4823 u12 12) u76 76),Z652,Z652⟩,⟨(R (R Z1472 u30 30) u61 61),Z5461,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2310,Z6492,Z2310,Z2310⟩,⟨Z3352,Z7696,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z914 u84 84),Z4957,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1755,Z5741,Z1755,Z1755⟩,⟨Z2620,Z6839,Z2620,Z2620⟩⟩,⟨⟨Z297,Z3839,Z297,Z297⟩,⟨Z1088,(R Z5136 u84 84),Z1088,Z1088⟩,⟨Z1959,Z5858,Z1959,Z1959⟩,⟨Z2831,Z7084,Z2831,Z2831⟩⟩,⟨⟨Z486,(R (R Z4745 u12 12) u76 76),Z486,Z486⟩,⟨Z1317,(R Z5278 u112 112),Z1317,Z1317⟩,⟨Z2180,Z6244,Z2180,Z2180⟩,⟨(R u121 Z3058 121),Z7500,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z701,(R (R (R Z4858 u12 12) u76 76) u127 127),Z701,Z701⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5502 u127 127),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u126 Z2380 126),(R Z6596 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,(R Z7757 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5032,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5779,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2674,(R Z6883 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4047 u12 12) u76 76) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1124,(R (R Z5171 u84 84) u127 127),Z1124,Z1124⟩,⟨(R u7 Z1997 7),Z5992,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2877 u87 87) u127 127),Z7128,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z538,(R (R Z4769 u12 12) u76 76),Z538,Z538⟩,⟨Z1373,Z5313,Z1373,Z1373⟩,⟨(R u99 Z2230 99),Z6328,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7562 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4876 u12 12) u76 76) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u96 Z1585 96),Z5563,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2423,Z6718,Z2423,Z2423⟩,Z3449⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3733,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z983,(R Z5063 u84 84),Z983,Z983⟩,⟨(R u99 Z1848 99),(R Z5806 u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2719,Z6918,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z361 71),Z4224,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1183,(R (R Z5189 u84 84) u127 127),Z1183,Z1183⟩,⟨(R u40 Z2054 40),Z6060,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u57 Z2946 57),Z7254,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z624,(R (R (R Z4798 u12 12) u76 76) u127 127),Z624,Z624⟩,⟨Z1394,Z5408,Z1394,Z1394⟩,⟨Z2259,Z6408,Z2259,Z2259⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7596,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u96 Z798 96),(R (R Z4895 u12 12) u76 76),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5672,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u64 (R u40 Z2471 40) 64),Z6751,(R u64 (R u40 Z2471 40) 64),(R u64 (R u40 Z2471 40) 64)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3575,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z882,Z4923,Z882,Z882⟩,⟨Z1738,(R Z5707 u127 127),Z1738,Z1738⟩,⟨(R (R Z2582 u54 54) u58 58),Z6808,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z267,Z3799,Z267,Z267⟩,⟨Z1049,(R (R Z5108 u84 84) u112 112),Z1049,Z1049⟩,⟨Z1921,(R (R Z5842 u112 112) u127 127),Z1921,Z1921⟩,⟨(R u126 Z2812 126),Z7031,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z436,(R Z4655 u112 112),Z436,Z436⟩,⟨(R u121 Z1277 121),Z5231,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,Z6180,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7413,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z663,(R (R Z4840 u12 12) u76 76),Z663,Z663⟩,⟨Z1485,(R Z5474 u112 112),Z1485,Z1485⟩,⟨Z2323,Z6524,Z2323,Z2323⟩,⟨Z3359,Z7727,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,Z4968,Z919,Z919⟩,⟨Z1760,(R Z5751 u127 127),Z1760,Z1760⟩,⟨(R u99 Z2655 99),(R Z6846 u116 116),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u7 Z304 7),Z3861,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,(R Z5146 u84 84),Z1103,Z1103⟩,⟨(R Z1971 u104 104),(R Z5868 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2839,Z7091,Z2839,Z2839⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4750 u12 12) u76 76) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1337,Z5288,Z1337,Z1337⟩,⟨Z2187,Z6260,Z2187,Z2187⟩,⟨Z3071,(R Z7520 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z705,(R (R Z4863 u12 12) u76 76),Z705,Z705⟩,⟨(R u126 Z1545 126),(R Z5508 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2393 126),Z6660,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3417,(R Z7768 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,Z5044,Z971,Z971⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5785 u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2678,Z6887,Z2678,Z2678⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),Z4092,(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨Z1128,(R (R Z5175 u84 84) u112 112),Z1128,Z1128⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6016,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u64 Z2887 64),(R Z7143 u116 116),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R (R Z4777 u12 12) u76 76) u112 112),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1379,(R Z5375 u112 112),Z1379,Z1379⟩,⟨(R u99 Z2235 99),Z6352,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u126 Z3204 126),Z7578,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4880 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 Z1634 96),Z5577,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2438,Z6732,Z2438,Z2438⟩,Z3471⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3750,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z987,(R Z5067 u84 84),Z987,Z987⟩,⟨Z1871,(R Z5818 u112 112),Z1871,Z1871⟩,⟨(R (R Z2744 u54 54) u61 61),Z6933,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4316,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1206 u32 32),Z5193,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2086 57),Z6092,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2950 121),(R Z7263 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z629,(R (R Z4804 u12 12) u76 76),Z629,Z629⟩,⟨Z1409,Z5421,Z1409,Z1409⟩,⟨(R Z2268 u12 12),Z6428,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3318,Z7619,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4900 u12 12) u76 76) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5680 u112 112),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u57 Z2509 57),Z6771,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,(R Z4936 u127 127),Z899,Z899⟩,⟨Z1744,(R Z5725 u112 112),Z1744,Z1744⟩,⟨Z2596,Z6815,Z2596,Z2596⟩⟩,⟨⟨Z287,Z3818,Z287,Z287⟩,⟨(R Z1072 u87 87),(R Z5113 u84 84),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u40 Z1925 40),(R (R Z5846 u112 112) u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 Z2818 126),Z7055,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4707 u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1288,Z5260,Z1288,Z1288⟩,⟨(R (R Z2162 u46 46) u58 58),Z6196,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z7452,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z682,(R (R Z4847 u12 12) u76 76),Z682,Z682⟩,⟨Z1496,Z5485,Z1496,Z1496⟩,⟨Z2334,Z6548,Z2334,Z2334⟩,⟨Z3376,Z7735,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,(R Z5005 u112 112),Z935,Z935⟩,⟨Z1764,(R Z5760 u127 127),Z1764,Z1764⟩,⟨(R Z2661 u116 116),Z6859,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3881,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1108,(R (R Z5156 u84 84) u127 127),Z1108,Z1108⟩,⟨Z1975,Z5960,Z1975,Z1975⟩,⟨Z2849,Z7097,Z2849,Z2849⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4759 u12 12) u76 76) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1346,(R Z5293 u112 112),Z1346,Z1346⟩,⟨(R Z2210 u35 35),(R Z6288 u116 116),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3107,(R Z7537 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1566,Z5537,Z1566,Z1566⟩,⟨Z2402,Z6692,Z2402,Z2402⟩,⟨Z3427,(R Z7813 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z975,(R Z5053 u127 127),Z975,Z975⟩,⟨(R u40 Z1831 40),Z5790,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2682,Z6891,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z337 7),(R Z4123 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R Z5180 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 Z2035 40),Z6030,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z7173,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z603,(R (R Z4781 u12 12) u76 76),Z603,Z603⟩,⟨Z1386,(R Z5389 u127 127),Z1386,Z1386⟩,⟨Z2244,Z6368,Z2244,Z2244⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7586 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4885 u12 12) u76 76) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u96 Z1640 96),(R Z5583 u127 127),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6736,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3498⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3756,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z992,(R (R Z5072 u84 84) u127 127),Z992,Z992⟩,⟨Z1885,(R (R Z5822 u112 112) u127 127),Z1885,Z1885⟩,⟨Z2761,Z6961,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z389 1),Z4380,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,(R Z5207 u127 127),Z1224,Z1224⟩,⟨(R u57 Z2102 57),Z6108,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2954 121),Z7298,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z638,(R (R Z4808 u12 12) u76 76),Z638,Z638⟩,⟨Z1424,Z5427,Z1424,Z1424⟩,⟨Z2282,Z6452,Z2282,Z2282⟩,⟨Z3322,(R Z7632 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z845 65),(R Z4904 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5691 u112 112),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u121 Z2538 121),Z6780,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3608,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z910,(R Z4951 u127 127),Z910,Z910⟩,⟨Z1751,(R Z5736 u112 112),Z1751,Z1751⟩,⟨(R Z2610 u116 116),Z6830,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z293,Z3830,Z293,Z293⟩,⟨Z1076,(R (R Z5131 u84 84) u112 112),Z1076,Z1076⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5850 u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2827,Z7069,Z2827,Z2827⟩⟩,⟨⟨Z476,(R (R Z4741 u12 12) u76 76),Z476,Z476⟩,⟨(R Z1312 u58 58),(R Z5270 u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2171,(R Z6228 u116 116),Z2171,Z2171⟩,⟨(R u57 Z3034 57),Z7491,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z691,(R (R Z4853 u12 12) u76 76),Z691,Z691⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R Z5493 u112 112) u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2344,Z6572,Z2344,Z2344⟩,⟨Z3384,Z7742,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3671,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z942,(R Z5020 u127 127),Z942,Z942⟩,⟨(R u99 Z1799 99),(R Z5770 u112 112),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2670,(R Z6872 u116 116),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4021 u12 12) u76 76) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1118,(R (R Z5165 u84 84) u112 112),Z1118,Z1118⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5976,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2857,Z7107,Z2857,Z2857⟩⟩,⟨⟨Z519,(R (R (R Z4765 u12 12) u76 76) u84 84),Z519,Z519⟩,⟨Z1363,Z5307,Z1363,Z1363⟩,⟨Z2222,Z6304,Z2222,Z2222⟩,⟨(R Z3121 u116 116),(R Z7544 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4871 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1577 u32 32),Z5553,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2411,(R Z6712 u116 116),Z2411,Z2411⟩,⟨Z3443,(R Z7849 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3726,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z979,(R Z5058 u84 84),Z979,Z979⟩,⟨(R u40 Z1836 40),(R Z5797 u112 112),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2686,Z6897,Z2686,Z2686⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4179 u84 84),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u7 Z1146 7),(R Z5185 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u40 Z2044 40),Z6044,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7211,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z618,(R (R Z4793 u12 12) u76 76),Z618,Z618⟩,⟨Z1390,(R Z5396 u127 127),Z1390,Z1390⟩,⟨Z2250,Z6392,Z2250,Z2250⟩,⟨(R Z3237 u61 61),Z7591,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4889 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u96 Z1649 96),Z5660,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u40 Z2459 40),Z6745,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3776,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1027,(R Z5091 u84 84),Z1027,Z1027⟩,⟨Z1895,(R Z5831 u127 127),Z1895,Z1895⟩,⟨Z2769,(R Z6990 u116 116),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z418 65),(R Z4420 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z5216,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),Z6124,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2958 121),Z7354,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z647,(R (R Z4815 u12 12) u76 76),Z647,Z647⟩,⟨Z1447,(R Z5453 u127 127),Z1447,Z1447⟩,⟨(R Z2292 u76 76),Z6472,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3328,(R Z7683 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z853 65),(R Z4912 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),Z5696,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z6793,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,(R Z4919 u84 84),Z875,Z875⟩,⟨Z1729,(R Z5704 u127 127),Z1729,Z1729⟩,⟨Z2563,(R Z6804 u116 116),Z2563,Z2563⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3784,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R Z5100 u84 84),Z1044,Z1044⟩,⟨Z1914,(R Z5838 u112 112),Z1914,Z1914⟩,⟨(R u126 Z2806 126),Z7000,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4624 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),Z5225,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),Z6168,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),Z7407,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z653,(R (R (R Z4825 u12 12) u76 76) u127 127),Z653,Z653⟩,⟨Z1475,(R Z5463 u127 127),Z1475,Z1475⟩,⟨(R (R Z2316 u46 46) u61 61),Z6496,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3353,(R Z7703 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z915,(R Z4959 u112 112),Z915,Z915⟩,⟨Z1756,Z5744,Z1756,Z1756⟩,⟨(R Z2634 u35 35),Z6840,(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨Z298,Z3840,Z298,Z298⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5137 u84 84) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1960,Z5860,Z1960,Z1960⟩,⟨Z2834,Z7085,Z2834,Z2834⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4746 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1322,Z5279,Z1322,Z1322⟩,⟨Z2183,Z6248,Z2183,Z2183⟩,⟨(R u121 Z3059 121),Z7508,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z702,(R (R Z4859 u12 12) u76 76),Z702,Z702⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5503,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u126 Z2382 126),Z6600,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3412,(R Z7764 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3692,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z5033,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5780,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2675,Z6884,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4048 u12 12) u76 76) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1125,(R (R Z5172 u84 84) u112 112),Z1125,Z1125⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5996,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2878,Z7134,Z2878,Z2878⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4770 u12 12) u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1375,(R Z5320 u112 112),Z1375,Z1375⟩,⟨(R u99 Z2232 99),Z6340,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u126 Z3197 126),(R Z7564 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4877 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1591,(R Z5565 u127 127),Z1591,Z1591⟩,⟨Z2425,Z6720,Z2425,Z2425⟩,Z3451⟩⟩,⟨⟨⟨Z164,Z3737,Z164,Z164⟩,⟨Z984,(R Z5064 u84 84),Z984,Z984⟩,⟨(R u99 Z1853 99),(R Z5810 u127 127),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2735,Z6919,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z362 71),Z4244,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1195,(R Z5190 u84 84),Z1195,Z1195⟩,⟨(R u40 Z2055 40),Z6064,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u57 Z2947 57),(R Z7255 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z625,(R (R Z4799 u12 12) u76 76),Z625,Z625⟩,⟨Z1396,(R Z5417 u127 127),Z1396,Z1396⟩,⟨(R Z2264 u12 12),Z6410,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7602,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R (R Z4897 u12 12) u76 76) u127 127),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5673 u112 112),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u40 Z2472 40),Z6760,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3581,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z887,Z4926,Z887,Z887⟩,⟨Z1740,(R Z5710 u112 112),Z1740,Z1740⟩,⟨(R Z2584 u58 58),Z6809,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z268,Z3800,Z268,Z268⟩,⟨Z1058,(R Z5110 u84 84),Z1058,Z1058⟩,⟨Z1922,(R Z5843 u112 112),Z1922,Z1922⟩,⟨(R u126 Z2813 126),(R Z7032 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z440,(R Z4665 u112 112),Z440,Z440⟩,⟨(R u121 Z1279 121),Z5232,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6184,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7420,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4841 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1487,(R Z5481 u112 112),Z1487,Z1487⟩,⟨Z2325,(R Z6528 u116 116),Z2325,Z2325⟩,⟨Z3372,(R Z7728 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z922,Z4970,Z922,Z922⟩,⟨Z1761,(R Z5752 u127 127),Z1761,Z1761⟩,⟨(R u99 Z2656 99),Z6847,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u7 Z305 7),Z3866,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1105,(R Z5148 u84 84),Z1105,Z1105⟩,⟨(R Z1972 u104 104),(R Z5870 u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2840,Z7092,Z2840,Z2840⟩⟩,⟨⟨Z491,(R (R (R Z4751 u12 12) u76 76) u84 84),Z491,Z491⟩,⟨Z1339,Z5289,Z1339,Z1339⟩,⟨Z2188,Z6264,Z2188,Z2188⟩,⟨(R u64 Z3088 64),Z7522,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4864 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1546 126),Z5524,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2394 126),Z6664,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3422,(R Z7792 u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z972,Z5047,Z972,Z972⟩,⟨Z1818,(R Z5787 u127 127),Z1818,Z1818⟩,⟨Z2679,Z6888,Z2679,Z2679⟩⟩,⟨⟨Z334,Z4105,Z334,Z334⟩,⟨(R u7 Z1132 7),(R (R Z5176 u84 84) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6020,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u40 Z2888 40),Z7167,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4778 u12 12) u76 76),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1381,Z5376,Z1381,Z1381⟩,⟨Z2238,Z6356,Z2238,Z2238⟩,⟨(R u126 Z3207 126),Z7579,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u96 Z1635 96),Z5578,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2440,Z6733,Z2440,Z2440⟩,Z3472⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3752,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z988,(R Z5068 u84 84),Z988,Z988⟩,⟨Z1876,(R Z5819 u112 112),Z1876,Z1876⟩,⟨Z2748,Z6942,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z368 71),Z4328,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1207 u32 32),Z5194,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2089 57),(R Z6096 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2951 121),(R Z7288 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z631,(R (R Z4805 u12 12) u76 76),Z631,Z631⟩,⟨(R (R Z1415 u12 12) u32 32),Z5423,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2270,Z6440,Z2270,Z2270⟩,⟨Z3319,Z7627,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4901 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),(R Z5686 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6775,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,Z4937,Z907,Z907⟩,⟨Z1746,(R Z5731 u127 127),Z1746,Z1746⟩,⟨Z2605,(R Z6816 u116 116),Z2605,Z2605⟩⟩,⟨⟨Z288,Z3823,Z288,Z288⟩,⟨(R Z1073 u87 87),(R (R Z5114 u84 84) u127 127),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u40 Z1928 40),(R Z5847 u112 112),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2821,Z7064,Z2821,Z2821⟩⟩,⟨⟨(R Z464 u12 12),(R Z4732 u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1302,Z5265,Z1302,Z1302⟩,⟨Z2164,Z6200,Z2164,Z2164⟩,⟨(R u57 Z3031 57),(R Z7484 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z683,(R (R (R Z4848 u12 12) u76 76) u127 127),Z683,Z683⟩,⟨Z1497,(R Z5487 u127 127),Z1497,Z1497⟩,⟨Z2336,Z6560,Z2336,Z2336⟩,⟨Z3378,Z7738,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z938,Z5008,Z938,Z938⟩,⟨(R u99 Z1792 99),(R Z5761 u112 112),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2667,Z6860,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z311 7),Z3886,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1109,(R (R Z5158 u84 84) u112 112),Z1109,Z1109⟩,⟨(R Z1976 u104 104),Z5964,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2850,Z7103,Z2850,Z2850⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R (R Z4761 u12 12) u76 76) u84 84) u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1347,(R (R Z5297 u112 112) u127 127),Z1347,Z1347⟩,⟨(R u99 Z2217 99),Z6292,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7540,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4868 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1568,Z5538,Z1568,Z1568⟩,⟨Z2404,Z6700,Z2404,Z2404⟩,⟨Z3428,(R Z7815 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,(R Z5055 u127 127),Z976,Z976⟩,⟨Z1833,Z5791,Z1833,Z1833⟩,⟨Z2683,Z6892,Z2683,Z2683⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4124 u84 84),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u7 Z1141 7),(R Z5181 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 Z2036 40),Z6032,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7179,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z606,(R (R (R Z4783 u12 12) u76 76) u127 127),Z606,Z606⟩,⟨Z1387,(R Z5390 u112 112),Z1387,Z1387⟩,⟨Z2245,Z6372,Z2245,Z2245⟩,⟨(R u64 Z3219 64),Z7587,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z754,(R (R (R Z4886 u12 12) u76 76) u112 112),Z754,Z754⟩,⟨(R u96 Z1643 96),(R Z5585 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6737,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3501⟩⟩,⟨⟨⟨Z194,Z3757,Z194,Z194⟩,⟨Z994,(R Z5073 u84 84),Z994,Z994⟩,⟨Z1888,(R Z5827 u127 127),Z1888,Z1888⟩,⟨Z2764,(R Z6969 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z392 1),Z4392,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1228 96),Z5212,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2112 121),Z6112,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2955 121),Z7303,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z641,(R (R Z4809 u12 12) u76 76),Z641,Z641⟩,⟨(R u96 Z1427 96),Z5428,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2289 u112 112),Z6456,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3323,Z7639,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z847 65),(R Z4905 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5692 u112 112) u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u121 Z2541 121),Z6789,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3609,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z911 u84 84),Z4952,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1752,(R (R Z5737 u112 112) u127 127),Z1752,Z1752⟩,⟨Z2611,Z6835,Z2611,Z2611⟩⟩,⟨⟨Z294,Z3833,Z294,Z294⟩,⟨Z1077,(R Z5132 u84 84),Z1077,Z1077⟩,⟨Z1955,(R (R Z5851 u112 112) u127 127),Z1955,Z1955⟩,⟨Z2828,Z7078,Z2828,Z2828⟩⟩,⟨⟨Z483,(R (R Z4742 u12 12) u76 76),Z483,Z483⟩,⟨(R (R Z1313 u30 30) u58 58),Z5271,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2173,Z6232,Z2173,Z2173⟩,⟨(R u121 Z3046 121),Z7497,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z692,(R (R Z4854 u12 12) u76 76),Z692,Z692⟩,⟨(R u126 Z1533 126),Z5496,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2345,Z6580,Z2345,Z2345⟩,⟨Z3385,Z7745,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,(R Z5022 u112 112),Z943,Z943⟩,⟨(R u99 Z1803 99),(R Z5771 u112 112),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2671,Z6878,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4023 u12 12) u76 76) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1119,(R Z5168 u84 84),Z1119,Z1119⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5980,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z7116 u116 116),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨Z531,(R (R (R Z4766 u12 12) u76 76) u84 84),Z531,Z531⟩,⟨Z1368,Z5308,Z1368,Z1368⟩,⟨(R u99 Z2223 99),Z6308,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7553,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4873 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1578 u32 32),Z5556,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2413,Z6713,Z2413,Z2413⟩,⟨Z3445,(R Z7851 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3727,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,(R Z5059 u84 84),Z980,Z980⟩,⟨(R u40 Z1837 40),(R Z5799 u112 112),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2689,Z6898,Z2689,Z2689⟩⟩,⟨⟨(R u7 Z342 7),Z4197,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R (R Z5186 u84 84) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u40 Z2047 40),Z6048,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u57 Z2940 57),Z7217,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z620,(R (R Z4794 u12 12) u76 76),Z620,Z620⟩,⟨Z1391,(R Z5399 u112 112),Z1391,Z1391⟩,⟨Z2253,(R Z6396 u116 116),Z2253,Z2253⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7593,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z4891 u12 12) u76 76),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5662 u127 127),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2461,(R Z6746 u116 116),Z2461,Z2461⟩,Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3778,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R Z5094 u84 84),Z1032,Z1032⟩,⟨Z1897,Z5832,Z1897,Z1897⟩,⟨Z2770,Z6993,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z421 65),(R Z4487 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z5219,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),Z6128,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2959 121),Z7367,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z649,(R (R Z4818 u12 12) u76 76),Z649,Z649⟩,⟨Z1461,Z5456,Z1461,Z1461⟩,⟨(R (R Z2293 u76 76) u112 112),Z6480,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3331,(R Z7685 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z854 65),(R Z4913 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,(R Z5697 u127 127),Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z6795,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40323 ok40323)
