import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s36383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83571944390680) (lf 7305766425083811184672) (lf 57349)) (node (lf 1302559) (lf 819738702581776408) (lf 1302559) (lf 1302559)) (node (lf 14295834819) (lf 1053936877918650412) (lf 14295834819) (lf 14295834819)) (node (lf 128108608413863) (lf 963880279876485192) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 900803498022609030) (lf 102263909990452) (lf 936857586492899398) (lf 900803498022609030)) (node (lf 1026915284114751620) (lf 918820090991149084) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314784459) (lf 1035922480751755308) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023651) (lf 1053958869091172436) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 918844284206678088) (lf 10805715085) (lf 10805715085)) (node (lf 96768634421388) (lf 8412634117704157593628) (lf 96768634421388) (lf 96768634421388)) (node (lf 14295916691) (lf 1053962166686400564) (lf 14295916691) (lf 14295916691)) (node (lf 3178785) (lf 7305631303900850290696) (lf 3178785) (lf 3178785))) (node (node (lf 7896026205551422750854) (lf 128650914381835) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 100063611633704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410617757850) (lf 7896107285733515526202) (lf 120410617757850) (lf 120410617757850)) (node (lf 3514795) (lf 1071957876316946452) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204359) (lf 1026906483658555403) (lf 999900283352629284) (lf 1204359)) (node (lf 12819095707) (lf 7896107267041817853976) (lf 12819095707) (lf 12819095707)) (node (lf 954875284611940484) (lf 8043618180232095678508) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 15638249700) (lf 1053952272021405768) (lf 15638249700) (lf 15638249700))) (node (node (lf 81000834017453136196747268) (lf 126450682724363) (lf 8781587036667273412678) (lf 81000834017453136196747268)) (node (lf 8486322024707295297670) (lf 8412490002516081475612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027432139) (lf 100064014286900) (lf 14027432139) (lf 14027432139)) (node (lf 7986667575) (lf 1053959968065929302) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 1053954470104891403) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 963856090620674076) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 8053981236) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195179) (lf 1044939576281907208) (lf 3195179) (lf 3195179))) (node (node (lf 101715631349911) (lf 7822122132363240767512) (lf 101715631349911) (lf 101715631349911)) (node (lf 102816351084699) (lf 109958679560232) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610177917086) (lf 8634031091878768312378) (lf 122610177917086) (lf 122610177917086)) (node (lf 3285391) (lf 7674584207470803320854) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 125353654517800) (lf 909828290939273254) (lf 2483200005)) (node (lf 725166411895472272) (lf 8634031073187070640152) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 127007486189767) (lf 900814491930394668) (lf 127007486189767) (lf 127007486189767)) (node (lf 129207784521898) (lf 8412697194487219961932) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 385041) (lf 1026920777309929483) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 85769423585308) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448519) (lf 1026930672914726964) (lf 14027448519) (lf 14027448519)) (node (lf 3547567) (lf 1053962167626055770) (lf 3547567) (lf 3547567))) (node (node (lf 83418980732527781374738436) (lf 116556688949259) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318457409680) (lf 1053928082765594652) (lf 97318457409680) (lf 97318457409680)) (node (lf 8120885333) (lf 900819988549009462) (lf 8120885333) (lf 8120885333)) (node (lf 3424567) (lf 828750301761896460) (lf 3424567) (lf 3424567))) (node (node (lf 87421711769747) (lf 963853888912687128) (lf 87421711769747) (lf 87421711769747)) (node (lf 11732696719070832476190) (lf 1026938369496236072) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15369789603) (lf 1026922977138868282) (lf 15369789603) (lf 15369789603)) (node (lf 3424633) (lf 7674755344256643710998) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122439) (lf 981879282806915083) (lf 1044943976610185258) (lf 1122439)) (node (lf 8338730055520019054755) (lf 1026904285978066968) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035271) (lf 8412679162496524402732) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407344681134) (lf 963886876006727764) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1433759) (lf 963872584167505978) (lf 1433759) (lf 1433759)) (node (lf 3020251173) (lf 8486340029205837201436) (lf 3020251173) (lf 3020251173)) (node (lf 7583965201) (lf 981901273039798324) (lf 7583965201) (lf 7583965201)) (node (lf 3293455) (lf 126452293894246) (lf 3293455) (lf 3293455))) (node (node (lf 47830836387863) (lf 119855223881739) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512784544503578646) (lf 94566053412904) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 963870384271835190) (lf 1794139) (lf 1794139)) (node (lf 3375437) (lf 5903633724897170210836) (lf 3375437) (lf 3375437))) (node (node (lf 18143888236565) (lf 774702706307989528) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515681) (lf 126452293746728) (lf 1515681) (lf 1515681)) (node (lf 127558718603428) (lf 8486421118188385828936) (lf 127558718603428) (lf 127558718603428)) (node (lf 83572212170776) (lf 7305649331493499338784) (lf 83572212170776) (lf 83572212170776))))) (node (node (node (node (lf 548869) (lf 774704900767711243) (lf 8191264183819008819232) (lf 548869)) (node (lf 6375612447) (lf 7527109335172172431384) (lf 6375612447) (lf 6375612447)) (node (lf 15369674947) (lf 6863008545114027376684) (lf 15369674947) (lf 15369674947)) (node (lf 135805726941383) (lf 981894677983346760) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 352267) (lf 112155286732811) (lf 127556906319946) (lf 352267)) (node (lf 56628003282983) (lf 1053928081825529884) (lf 56628003282983) (lf 56628003282983)) (node (lf 129207314768067) (lf 94566053969964) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859763) (lf 116556689244244) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 1026930675263766600) (lf 11879456905) (lf 11879456905)) (node (lf 4228259887) (lf 918820093944234012) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 1035953265466703924) (lf 14698569923) (lf 14698569923)) (node (lf 3293473) (lf 1044925282630533128) (lf 3293473) (lf 3293473))) (node (node (lf 1677910037) (lf 9060679792) (lf 1677910037) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 981886979388424232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523604059) (lf 900822188109135930) (lf 8523604059) (lf 8523604059)) (node (lf 3457381) (lf 7674755343157132083220) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335435) (lf 85769423388683) (lf 8191246171619522560036) (lf 1335435)) (node (lf 14966841503) (lf 900803495874592792) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276964864132) (lf 837764096207568940) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 61030076604459) (lf 109959619477576) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293082253) (lf 128652189450292) (lf 8191291228506517274698) (lf 95118293082253)) (node (lf 26940786647049) (lf 774704905868115996) (lf 26940786647049) (lf 26940786647049)) (node (lf 114362968260748) (lf 963872580610506804) (lf 114362968260748) (lf 114362968260748)) (node (lf 135805122822326) (lf 117656200806486) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 14161207443) (lf 112159515148364) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 981870488190664732) (lf 16040452263) (lf 16040452263)) (node (lf 135804653068487) (lf 7527109351664846848054) (lf 135804653068487) (lf 135804653068487)) (node (lf 3391789) (lf 1044949471886704648) (lf 3391789) (lf 3391789))) (node (node (lf 101715094446217) (lf 8486204919017992585240) (lf 101715094446217) (lf 101715094446217)) (node (lf 102816283967642) (lf 1026932871938015272) (lf 102816283967642) (lf 102816283967642)) (node (lf 6376005665) (lf 8043744288718243676218) (lf 6376005665) (lf 6376005665)) (node (lf 3408241) (lf 1044928582104989718) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1122437) (lf 9329049640) (lf 1071957877524906022) (lf 1122437)) (node (lf 3422855203) (lf 8043744270026546003992) (lf 3422855203) (lf 3422855203)) (node (lf 8486430125394151096454) (lf 8486421102795223040044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826572574827) (lf 8634103159368411021388) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 81605370723245044590002182) (lf 1053942377691824182) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102816082649251) (lf 7379517370382741323804) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972619) (lf 109959216431156) (lf 14966972619) (lf 14966972619)) (node (lf 3260681) (lf 119855224127578) (lf 3260681) (lf 3260681))) (node (node (lf 86321931657349) (lf 117655797940235) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550856883) (lf 85770363666460) (lf 12550856883) (lf 12550856883)) (node (lf 712729) (lf 7896125297933001785398) (lf 712729) (lf 712729)) (node (lf 3244351) (lf 828752500785184780) (lf 3244351) (lf 3244351))) (node (node (lf 120407060603027) (lf 83570400231448) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292335) (lf 1026940568519524392) (lf 12819292335) (lf 12819292335)) (node (lf 15772442819) (lf 1035930176393625658) (lf 15772442819) (lf 15772442819)) (node (lf 3187075) (lf 8781587010278994346006) (lf 3187075) (lf 3187075)))) (node (node (node (lf 22541666164741) (lf 1053936877918584843) (lf 127555698294832) (lf 22541666164741)) (node (lf 55528357437477) (lf 1035911485232824344) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638012041) (lf 8412697176895033917484) (lf 15638012041) (lf 15638012041)) (node (lf 202317723713616) (lf 981901274516242516) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1187857) (lf 1026922978682372154) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 837755301054070812) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912791199944) (lf 116555749425204) (lf 114912791199944) (lf 114912791199944)) (node (lf 3227925) (lf 8456700016) (lf 3227925) (lf 3227925))) (node (node (lf 84023517546408279848181766) (lf 125353386246244) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107957911) (lf 112155286732840) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275530) (lf 1026920778115612726) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490125) (lf 1044919785877618708) (lf 3490125) (lf 3490125))) (node (node (lf 1946378253) (lf 900803493190074392) (lf 1946378253) (lf 1946378253)) (node (lf 5033746499) (lf 8053981224) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219142) (lf 8412670170690432434248) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 83572212269080) (lf 7305658338692754096160) (lf 83572212269080) (lf 83572212269080))))) (node (node (node (node (lf 286739) (lf 837755296490422283) (lf 828753601907441700) (lf 286739)) (node (lf 4228112407) (lf 8412553050711841521688) (lf 4228112407) (lf 4228112407)) (node (lf 15369674953) (lf 8633895976193365557292) (lf 15369674953) (lf 15369674953)) (node (lf 9076870068535266394310) (lf 1026930673720262728) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1400971) (lf 116557561364532) (lf 1071978769453793374) (lf 1400971)) (node (lf 88859811120685952352403462) (lf 774704901304713244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058123378647646346) (lf 900819985864507444) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8523817079) (lf 981902374564741206) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027202705) (lf 109960491827272) (lf 14027202705) (lf 14027202705)) (node (lf 7449468971) (lf 8486457122796149047324) (lf 7449468971) (lf 7449468971)) (node (lf 186922681647124) (lf 125352782102580) (lf 186922681647124) (lf 186922681647124)) (node (lf 3211559) (lf 828759097586614280) (lf 3211559) (lf 3211559))) (node (node (lf 18143619751945) (lf 8456699915) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228341803) (lf 102262098051112) (lf 4228341803) (lf 4228341803)) (node (lf 69825364451415) (lf 8412634134196832010298) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408231) (lf 8781650059574266019860) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597603) (lf 85771236081692) (lf 1044957170347261988) (lf 1597603)) (node (lf 10625473221738958618640) (lf 7896125281440327368728) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 56630687948871) (lf 7822320301741961707564) (lf 56630687948871) (lf 56630687948871)) (node (lf 1630363545428901930) (lf 8486457149184428113996) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112710479093893) (lf 9060679732) (lf 1071984268219891786) (lf 112710479093893)) (node (lf 1400875) (lf 900805692213329948) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 1053944574500094004) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884563640382) (lf 1026940569324912730) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1220629) (lf 963886877818667092) (lf 1220629) (lf 1220629)) (node (lf 62125695688745) (lf 8634103132980131954716) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553951430) (lf 837769593765707830) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3309873) (lf 828743704692031500) (lf 3309873) (lf 3309873))) (node (node (lf 828750302635278484) (lf 702645113209454616) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 434221) (lf 112158239719464) (lf 434221) (lf 434221)) (node (lf 6913040483) (lf 963872583295090746) (lf 6913040483) (lf 6913040483)) (node (lf 3506545) (lf 891813891356016662) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11074183301) (lf 94561490010119) (lf 1044949473899970598) (lf 11074183301)) (node (lf 11476967587) (lf 963853891194765336) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 8043735273822407524396) (lf 1646665) (lf 1646665)) (node (lf 69826438324327) (lf 1035940072535146572) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433745) (lf 100064887242806) (lf 1433745) (lf 1433745)) (node (lf 8633859947400709554314) (lf 8486322014807327686684) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845519) (lf 981896874993221684) (lf 16040845519) (lf 16040845519)) (node (lf 3195149) (lf 1053967664647323748) (lf 3195149) (lf 3195149))) (node (node (lf 702645114753925252) (lf 1026940571136852058) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12550824083) (lf 918828887084204072) (lf 12550824083) (lf 12550824083)) (node (lf 991317) (lf 8486457137089800208438) (lf 991317) (lf 991317)) (node (lf 3547567) (lf 828755799320117260) (lf 3547567) (lf 3547567))) (node (node (lf 120409073901723) (lf 6862963498122637312024) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819308721) (lf 119855223881768) (lf 12819308721) (lf 12819308721)) (node (lf 23891583074) (lf 1053944575440011322) (lf 23891583074) (lf 23891583074)) (node (lf 3383707) (lf 828750302701420570) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79791760533807327459983364) (lf 94566053412871) (lf 1044943977012838448) (lf 79791760533807327459983364)) (node (lf 55528894341157) (lf 1053925884144992280) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 981879285223211052) (lf 58829979623499) (lf 58829979623499)) (node (lf 202317723467824) (lf 1026937270790029396) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 5435957261) (lf 1053944576715079738) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292645) (lf 8412616103305648078876) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912791167120) (lf 1026938369496236084) (lf 114912791167120) (lf 114912791167120)) (node (lf 3277079) (lf 828743704423596040) (lf 3277079) (lf 3277079))) (node (node (lf 100615985504407) (lf 126453166243942) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669463) (lf 125351036878888) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287405265141786) (lf 1053942375879884854) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3490133) (lf 1044925283435839508) (lf 3490133) (lf 3490133))) (node (node (lf 88521223397517) (lf 981868287690702872) (lf 88521223397517) (lf 88521223397517)) (node (lf 1728707) (lf 837764092583641132) (lf 1728707) (lf 1728707)) (node (lf 131407277777123) (lf 954873080219074632) (lf 131407277777123) (lf 131407277777123)) (node (lf 900803497686532120) (lf 7305703374689027883040) (lf 900803497686532120) (lf 900803497686532120))))) (node (node (node (node (lf 1138821) (lf 963856091224653852) (lf 828759099465662500) (lf 1138821)) (node (lf 10805829783) (lf 837753101628162072) (lf 10805829783) (lf 10805829783)) (node (lf 14295867525) (lf 7379535393577343860780) (lf 14295867525) (lf 14295867525)) (node (lf 9076870068535266164902) (lf 1035937872975020104) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 80999653353768227677749252) (lf 119856096297012) (lf 1044949475510583358) (lf 80999653353768227677749252)) (node (lf 819750800901554310) (lf 7527046286976412385308) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 182524299550794) (lf 1035927976698888244) (lf 182524299550794) (lf 182524299550794)) (node (lf 8523800679) (lf 1026938370838528086) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 109960223506504) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 954848891365916700) (lf 11879702699) (lf 11879702699)) (node (lf 6376054855) (lf 126452293746740) (lf 6376054855) (lf 6376054855)) (node (lf 3408169) (lf 936849886690279432) (lf 3408169) (lf 3408169))) (node (node (lf 88520954929301) (lf 702645108243398680) (lf 88520954929301) (lf 88520954929301)) (node (lf 11584834533905444192282) (lf 954873077803057192) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610245099679) (lf 918836586618650682) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391851) (lf 7305631311597431685142) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1409359877) (lf 9328558120) (lf 828759099599880230) (lf 1409359877)) (node (lf 88521223381137) (lf 918817894920978456) (lf 88521223381137) (lf 88521223381137)) (node (lf 98531217821735768159698950) (lf 8486403088396713525292) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129207851638955) (lf 8043744298613848326220) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7526974222789667537028) (lf 837769595577647158) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884478223274941366282) (lf 981870486713958428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 918844280247222324) (lf 7449731147) (lf 7449731147)) (node (lf 3260675) (lf 1035947768579670106) (lf 3260675) (lf 3260675))) (node (node (lf 46732801155093) (lf 116557293224020) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695639569) (lf 8634112140179386712092) (lf 62125695639569) (lf 62125695639569)) (node (lf 1108007568553853078) (lf 7896107283534492270646) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3506485) (lf 828747003226963980) (lf 3506485) (lf 3506485))) (node (node (lf 1269787) (lf 837753097467265048) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 1053958868151468072) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913024035) (lf 981886981401952314) (lf 6913024035) (lf 6913024035)) (node (lf 3473779) (lf 1071957876451164182) (lf 3473779) (lf 3473779)))) (node (node (node (lf 73735) (lf 837764098019508268) (lf 828759099868315690) (lf 73735)) (node (lf 12013854883) (lf 981868289704280088) (lf 12013854883) (lf 12013854883)) (node (lf 5436416009) (lf 954857686519414828) (lf 5436416009) (lf 5436416009)) (node (lf 131407411994799) (lf 112158240014412) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695883) (lf 918836587893719098) (lf 1695883) (lf 1695883)) (node (lf 1417261) (lf 7822257242551085383708) (lf 1417261) (lf 1417261)) (node (lf 5436448841) (lf 112157702848564) (lf 5436448841) (lf 5436448841)) (node (lf 3162383) (lf 125352782200932) (lf 3162383) (lf 3162383))) (node (node (lf 954848892909928580) (lf 119856096477274) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387137825643986964) (lf 1026915279751708712) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 991305) (lf 954863185017077814) (lf 991305) (lf 991305)) (node (lf 3260743) (lf 1044939576550342668) (lf 3260743) (lf 3260743))) (node (node (lf 8043618172539944263818) (lf 8043555118842196099096) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564849) (lf 125352782102568) (lf 1564849) (lf 1564849)) (node (lf 23891583012) (lf 102263038083130) (lf 23891583012) (lf 23891583012)) (node (lf 3506559) (lf 999900282681540634) (lf 3506559) (lf 3506559)))) (node (node (node (lf 684626317392527492) (lf 94566456066059) (lf 1071984266475061296) (lf 684626317392527492)) (node (lf 94569074278532) (lf 774704900767809564) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410416455883) (lf 1026915281496997932) (lf 120410416455883) (lf 120410416455883)) (node (lf 811091) (lf 1035944470044786772) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 102262634921995) (lf 3288604689) (lf 3288604689)) (node (lf 792728653582860428) (lf 900805695434719260) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 117655797940276) (lf 6107619411) (lf 6107619411)) (node (lf 3195163) (lf 828744803935240200) (lf 3195163) (lf 3195163))) (node (node (lf 118209782210711) (lf 126453166358630) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 8053489704) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 100064014762038) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473755) (lf 1044931880505704468) (lf 3473755) (lf 3473755))) (node (node (lf 87971467575444) (lf 83570400329752) (lf 87971467575444) (lf 87971467575444)) (node (lf 15235342531) (lf 963864884029063212) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 8486466154184659615816) (lf 131407277777095) (lf 131407277777095)) (node (lf 1053925884748972056) (lf 936849888300892192) (lf 1053925884748972056) (lf 1053925884748972056)))))) (node (node (node (node (node (lf 90117) (lf 83570936971275) (lf 1044939577892519968) (lf 90117)) (node (lf 2214846491) (lf 819738703118647320) (lf 2214846491) (lf 2214846491)) (node (lf 15369576643) (lf 94565516607532) (lf 15369576643) (lf 15369576643)) (node (lf 131407143526599) (lf 8412697192288196706376) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1138699) (lf 109960223064116) (lf 127556637884486) (lf 1138699)) (node (lf 125355869642884) (lf 954848888546983964) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410416439491) (lf 1053936878321745964) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023635) (lf 1053958869493825620) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 963880277192015879) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 8486421093999130017820) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 119854284357684) (lf 14698602707) (lf 14698602707)) (node (lf 3211553) (lf 8191075019440519381000) (lf 3211553) (lf 3211553))) (node (node (lf 1253401) (lf 128652189565034) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 900822184887795752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999919527894007962) (lf 8412616119798322495546) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375461) (lf 1044939577087213588) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335431) (lf 1035913685262712860) (lf 127555698196516) (lf 1335431)) (node (lf 14966579355) (lf 8043681219631762702360) (lf 14966579355) (lf 14966579355)) (node (lf 1026932878649868420) (lf 8412553061706957799468) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 15638249672) (lf 1053952272424058952) (lf 15638249672) (lf 15638249672))) (node (node (lf 86321394720901) (lf 126453166161972) (lf 1044957172628963398) (lf 86321394720901)) (node (lf 26940786663461) (lf 8486276978811053899804) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082829) (lf 900822184887795764) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781975) (lf 1053959968602800214) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 112157702848523) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 8412697168098940895260) (lf 12819226795) (lf 12819226795)) (node (lf 122609976631495) (lf 8456634420) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260715) (lf 7674737322161552801800) (lf 3260715) (lf 3260715))) (node (node (lf 101715094462601) (lf 7895909108658213191704) (lf 101715094462601) (lf 101715094462601)) (node (lf 104466155454634) (lf 109959216431144) (lf 104466155454634) (lf 104466155454634)) (node (lf 122609909481630) (lf 954865383100809274) (lf 122609909481630) (lf 122609909481630)) (node (lf 3309935) (lf 8191093041535610290198) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9463472261) (lf 126453166161960) (lf 936849888703545382) (lf 9463472261)) (node (lf 1335331) (lf 954846691403137048) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 7822338316140471222316) (lf 127008023060679) (lf 127008023060679)) (node (lf 1071985919098699946) (lf 8634058123372137234508) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 385055) (lf 1026920779927552054) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 85769960456220) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 1035937872303685684) (lf 14966989007) (lf 14966989007)) (node (lf 3178761) (lf 1053962168028708954) (lf 3178761) (lf 3178761))) (node (node (lf 86321931657363) (lf 1035945568885194763) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466419) (lf 1053928083168247836) (lf 1466419) (lf 1466419)) (node (lf 5839167513) (lf 900819989085880374) (lf 5839167513) (lf 5839167513)) (node (lf 3522871) (lf 7305631306099873546252) (lf 3522871) (lf 3522871))) (node (node (lf 102815008792731) (lf 981868287690604568) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325111) (lf 117655261069352) (lf 12819325111) (lf 12819325111)) (node (lf 15772475619) (lf 1026922977675739194) (lf 15772475619) (lf 15772475619)) (node (lf 3449251) (lf 1044946174291296278) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1237127) (lf 1026915282100977708) (lf 1044946175633473578) (lf 1237127)) (node (lf 1351717) (lf 1026904286380720152) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 8634040091381441675308) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407076245678) (lf 963886876543598676) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695903) (lf 981886979388424203) (lf 1695903) (lf 1695903)) (node (lf 24741897609229) (lf 8633913981795782049820) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901283135817486237712) (lf 1026937269984591924) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326223) (lf 128650914431082) (lf 3326223) (lf 3326223))) (node (node (lf 84022336846697872777953286) (lf 1035953267949748324) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512780695877238806) (lf 94566456066088) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905995) (lf 8486484158687564480566) (lf 52232909905995) (lf 52232909905995)) (node (lf 3391821) (lf 828744804740546580) (lf 3391821) (lf 3391821))) (node (node (lf 18143888236557) (lf 774702706844860440) (lf 18143888236557) (lf 18143888236557)) (node (lf 1450145) (lf 128650377510952) (lf 1450145) (lf 1450145)) (node (lf 1892455) (lf 918844282663174216) (lf 1892455) (lf 1892455)) (node (lf 774702707851493400) (lf 8191093047033168429088) (lf 774702707851493400) (lf 774702707851493400))))) (node (node (node (node (lf 155655) (lf 774704907143184412) (lf 1044949473497317408) (lf 155655)) (node (lf 2080595991) (lf 7822257240352062128152) (lf 2080595991) (lf 2080595991)) (node (lf 14295867593) (lf 7527091331768779194412) (lf 14295867593) (lf 14295867593)) (node (lf 135805726941351) (lf 981894678385999944) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 614411) (lf 112159514787892) (lf 999913478834339920) (lf 614411)) (node (lf 56628540153895) (lf 85769423487004) (lf 56628540153895) (lf 56628540153895)) (node (lf 8043708269824413548682) (lf 94566456623148) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1728691) (lf 8412697199984778100822) (lf 1728691) (lf 1728691))) (node (node (lf 14026940553) (lf 1026930675532202056) (lf 14026940553) (lf 14026940553)) (node (lf 7449485359) (lf 7896161312436369653788) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 1053967664244621364) (lf 14698569875) (lf 14698569875)) (node (lf 3195173) (lf 828753600028393480) (lf 3195173) (lf 3195173))) (node (node (lf 18143619768329) (lf 8053981195) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416639129) (lf 1026922976333217832) (lf 12416639129) (lf 12416639129)) (node (lf 8523604055) (lf 900822188511789114) (lf 8523604055) (lf 8523604055)) (node (lf 3506533) (lf 8191264177221939052564) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597579) (lf 85769960259591) (lf 7674755351953225105444) (lf 1597579)) (node (lf 8191210140627843104918) (lf 900803496411463704) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 837764096744439852) (lf 1630279) (lf 1630279)) (node (lf 58830516477995) (lf 7896161338824648720460) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112710479126669) (lf 7516618763) (lf 1044949476315889738) (lf 112710479126669)) (node (lf 1333091880732508196) (lf 774704906270769180) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1695823) (lf 981886979388424244) (lf 1695823) (lf 1695823)) (node (lf 25233924214) (lf 117656200872022) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013756563) (lf 112158642372619) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 981870488727535644) (lf 16040583343) (lf 16040583343)) (node (lf 122609976533143) (lf 7822257256844736544822) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178801) (lf 8781587002582412951560) (lf 3178801) (lf 3178801))) (node (node (lf 101715631349897) (lf 8633778871607937433624) (lf 101715631349897) (lf 101715631349897)) (node (lf 483381) (lf 1035940071326973992) (lf 483381) (lf 483381)) (node (lf 663585) (lf 8412679170193105797178) (lf 663585) (lf 663585)) (node (lf 3441009) (lf 7674638250666331865110) (lf 3441009) (lf 3441009)))) (node (node (node (lf 10000375941) (lf 9060679720) (lf 1044939578295173158) (lf 10000375941)) (node (lf 2886000675) (lf 8412679151501408124952) (lf 2886000675) (lf 2886000675)) (node (lf 8486466154191170060422) (lf 918828890037256236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826572574823) (lf 1026932872743518284) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1187979) (lf 100064887177270) (lf 1187979) (lf 1187979)) (node (lf 129205167055019) (lf 7527091322972686172188) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714443) (lf 109959619084340) (lf 16040714443) (lf 16040714443)) (node (lf 3293449) (lf 1035953266137808996) (lf 3293449) (lf 3293449))) (node (node (lf 117108525703317) (lf 117657073287254) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388643) (lf 94561490010152) (lf 12282388643) (lf 12282388643)) (node (lf 8120885321) (lf 918834387058524214) (lf 8120885321) (lf 8120885321)) (node (lf 3277119) (lf 1044925282898968588) (lf 3277119) (lf 3277119))) (node (node (lf 120409073885339) (lf 83570937102360) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292319) (lf 1053962166686400552) (lf 12819292319) (lf 12819292319)) (node (lf 15772442787) (lf 1035930176930496570) (lf 15772442787) (lf 15772442787)) (node (lf 3219847) (lf 1044957169407737878) (lf 3219847) (lf 3219847)))) (node (node (node (lf 22541666230281) (lf 94567060602924) (lf 1071957878195994672) (lf 22541666230281)) (node (lf 29139809902597) (lf 1035911485635477528) (lf 29139809902597) (lf 29139809902597)) (node (lf 128107132035209) (lf 8634058105779951190060) (lf 128107132035209) (lf 128107132035209)) (node (lf 202317723713584) (lf 981901275053113428) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1140957193) (lf 1026922976333217803) (lf 1140957193) (lf 1140957193)) (node (lf 3288702989) (lf 7527172387765978988572) (lf 3288702989) (lf 3288702989)) (node (lf 941365585509941392) (lf 116556286296116) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3162391) (lf 8190984947447971807240) (lf 3162391) (lf 3162391))) (node (node (lf 84023517546408279781031942) (lf 125353654681700) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 116553870114856) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275482) (lf 1026920778652483638) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3342673) (lf 828750302298767380) (lf 3342673) (lf 3342673))) (node (node (lf 18143888187405) (lf 918817891967991832) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644359235) (lf 8456634408) (lf 6644359235) (lf 6644359235)) (node (lf 13208400242012121219110) (lf 8486457146985404858440) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 819738698689216519) (lf 1044926383752790048) (lf 819738698689216519) (lf 819738698689216519))))) (node (node (node (node (lf 548883) (lf 837755301926486044) (lf 1044926384021225508) (lf 548883)) (node (lf 6375596055) (lf 8486340027006813945880) (lf 6375596055) (lf 6375596055)) (node (lf 14295834757) (lf 819749697698054188) (lf 14295834757) (lf 14295834757)) (node (lf 9076870068535266394278) (lf 1026930674257133640) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1663115) (lf 117656804573236) (lf 130857454469230) (lf 1663115)) (node (lf 100617059360931) (lf 6715389547731715719196) (lf 100617059360931) (lf 100617059360931)) (node (lf 8634058124478159274122) (lf 918834384642424884) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147495) (lf 981902374967394390) (lf 8121147495) (lf 8121147495))) (node (node (lf 7674638256168252833928) (lf 109959216431111) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 8634031075386093895708) (lf 4228243495) (lf 4228243495)) (node (lf 14295916693) (lf 1053968763756265524) (lf 14295916693) (lf 14295916693)) (node (lf 3227943) (lf 1044931879700398088) (lf 3227943) (lf 3227943))) (node (node (lf 2214797333) (lf 9329164408) (lf 2214797333) (lf 2214797333)) (node (lf 4228341787) (lf 102262634922024) (lf 4228341787) (lf 4228341787)) (node (lf 69825364451407) (lf 8486421110491804434490) (lf 69825364451407) (lf 69825364451407)) (node (lf 3424615) (lf 1071984264596013076) (lf 3424615) (lf 3424615)))) (node (node (node (lf 7158066364012550996100) (lf 85770362912779) (lf 8781650068370359042084) (lf 7158066364012550996100)) (node (lf 88521357631641) (lf 8043699234030272217112) (lf 88521357631641) (lf 88521357631641)) (node (lf 98530627489893313900199942) (lf 7896107278036934131756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630361895557480490) (lf 8634031101774372962380) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112711552835717) (lf 8053489675) (lf 1044957173300052048) (lf 112711552835717)) (node (lf 58826892337187) (lf 918820090991247388) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449747535) (lf 102262098051124) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884563509310) (lf 1026940569861783642) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 46732801122323) (lf 1035944469373550603) (lf 46732801122323) (lf 46732801122323)) (node (lf 26941055115281) (lf 1026906484464451612) (lf 26941055115281) (lf 26941055115281)) (node (lf 999917328870719638) (lf 837769594302578742) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3375413) (lf 7674521151578461880332) (lf 3375413) (lf 3375413))) (node (node (lf 828746454143238280) (lf 774702701744554008) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 434205) (lf 112158642372648) (lf 434205) (lf 434205)) (node (lf 7181475939) (lf 8412697184591615311930) (lf 7181475939) (lf 7181475939)) (node (lf 3359091) (lf 936849887629803542) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1220741) (lf 94561490010123) (lf 8781587019075087368230) (lf 1220741)) (node (lf 12013838499) (lf 963853891597418520) (lf 12013838499) (lf 12013838499)) (node (lf 5436416071) (lf 8412670155297269645356) (lf 5436416071) (lf 5436416071)) (node (lf 61030076833839) (lf 1035940072937799756) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695889) (lf 100064014286859) (lf 1695889) (lf 1695889)) (node (lf 8633913991695816810634) (lf 819740902141902876) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8781650092566125297862) (lf 1026932871938015284) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3244301) (lf 1053967665184194660) (lf 3244301) (lf 3244301))) (node (node (lf 7822122132367603810436) (lf 1035947770391609434) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 837769598262853778) (lf 954857684640038952) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 696345) (lf 8634031089679745056822) (lf 696345) (lf 696345)) (node (lf 3162439) (lf 1044928581433901068) (lf 3162439) (lf 3162439))) (node (node (lf 120409073868947) (lf 7379472332187444281368) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819308705) (lf 1053967664244621352) (lf 12819308705) (lf 12819308705)) (node (lf 195719848542244) (lf 1053944575842664506) (lf 195719848542244) (lf 195719848542244)) (node (lf 3408255) (lf 7305631313796454940698) (lf 3408255) (lf 3408255)))) (node (node (node (lf 79791760605864921497911300) (lf 94567060668460) (lf 1044946176036126768) (lf 79791760605864921497911300)) (node (lf 88255274378863047984037892) (lf 83570937692184) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99739700883462732043010058) (lf 8486529189186280128556) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974947) (lf 1026937271326900308) (lf 974947) (lf 974947))) (node (node (lf 2214731785) (lf 102262098051083) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 8486403079600620503068) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912656949392) (lf 1035945568885194804) (lf 114912656949392) (lf 114912656949392)) (node (lf 3293463) (lf 7674512142180183867400) (lf 3293463) (lf 3293463))) (node (node (lf 118208171548823) (lf 126452897874022) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015642841255) (lf 126450682724392) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066955) (lf 1053942376416755766) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359067) (lf 828753600833699860) (lf 3359067) (lf 3359067))) (node (node (lf 86322065875085) (lf 1026904284635496472) (lf 86322065875085) (lf 86322065875085)) (node (lf 1859779) (lf 900814488306352172) (lf 1859779) (lf 1859779)) (node (lf 128108608643271) (lf 954873080621727816) (lf 128108608643271) (lf 128108608643271)) (node (lf 954846692946640920) (lf 1044931881311010848) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 1204357) (lf 981870486713761799) (lf 1044931881579446308) (lf 1204357)) (node (lf 12819112095) (lf 837753102030815256) (lf 12819112095) (lf 12819112095)) (node (lf 15369609349) (lf 7527109346167288709164) (lf 15369609349) (lf 15369609349)) (node (lf 9076870067985174806694) (lf 1035937873511891016) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000833945388945089052676) (lf 125353386082356) (lf 8781587032269226901566) (lf 81000833945388945089052676)) (node (lf 1035923583015338118) (lf 7822194192156302082076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495239061920104460) (lf 1053942375476805684) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8523800663) (lf 1026938371241181270) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812127763) (lf 981896878281670732) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 8043744272225569259548) (lf 11879702695) (lf 11879702695)) (node (lf 6376054807) (lf 128650377510964) (lf 6376054807) (lf 6376054807)) (node (lf 3457321) (lf 999900281473581064) (lf 3457321) (lf 3457321))) (node (node (lf 84122774184073) (lf 6862891440528599253016) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911276715) (lf 963880277192015912) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610177982670) (lf 918836587021303866) (lf 122610177982670) (lf 122610177982670)) (node (lf 3441003) (lf 7674566193072293806102) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483101701) (lf 102258474024971) (lf 1044931881713664038) (lf 2483101701)) (node (lf 10805813401) (lf 7896161310237346398232) (lf 10805813401) (lf 10805813401)) (node (lf 118210990497987) (lf 8633977040986658373676) (lf 118210990497987) (lf 118210990497987)) (node (lf 130857656139978) (lf 8412679180088710447180) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 7527046280383705464964) (lf 900819985864507399) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884532267570048622602) (lf 1026906483658752028) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 954873077803057204) (lf 6375989319) (lf 6375989319)) (node (lf 3318163) (lf 1035947769116541018) (lf 3318163) (lf 3318163))) (node (node (lf 46732801187861) (lf 116556286296075) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215841098488869093392) (lf 1035913684256079900) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798001593970114710) (lf 8412616117599299239990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522869) (lf 7305604284502109274124) (lf 3522869) (lf 3522869))) (node (node (lf 85231410240267290920763402) (lf 900803493189976088) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216672815) (lf 116555749425192) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504023779) (lf 981886981804605498) (lf 15504023779) (lf 15504023779)) (node (lf 3252619) (lf 1044939577221431318) (lf 3252619) (lf 3252619)))) (node (node (node (lf 188423) (lf 900814492534374444) (lf 1044931881982099498) (lf 188423)) (node (lf 15235080355) (lf 981868290106933272) (lf 15235080355) (lf 15235080355)) (node (lf 14027399367) (lf 954857687056285740) (lf 14027399367) (lf 14027399367)) (node (lf 131407344877774) (lf 112158642733132) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1302663) (lf 954865384644313146) (lf 1302663) (lf 1302663)) (node (lf 26941055131685) (lf 7896044218846057807900) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 112158239719476) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211535) (lf 125352782266468) (lf 3211535) (lf 3211535))) (node (node (lf 954848893111279748) (lf 119854821228551) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1499191) (lf 1035922479140667432) (lf 1499191) (lf 1499191)) (node (lf 598041) (lf 8412679167994082541622) (lf 598041) (lf 598041)) (node (lf 3342663) (lf 1044943974596919308) (lf 3342663) (lf 3342663))) (node (node (lf 8043618171440365453450) (lf 8412490000317058220056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564833) (lf 1053968763756265512) (lf 1564833) (lf 1564833)) (node (lf 15638241507) (lf 7822338331533634011208) (lf 15638241507) (lf 15638241507)) (node (lf 3539327) (lf 127555698114586) (lf 3539327) (lf 3539327)))) (node (node (node (lf 7379382255801213173892) (lf 100059182432267) (lf 936853188446388286) (lf 7379382255801213173892)) (node (lf 125355869642914) (lf 85765396955164) (lf 125355869642914) (lf 125355869642914)) (node (lf 129206509478091) (lf 8634112148975479734316) (lf 129206509478091) (lf 129206509478091)) (node (lf 811059) (lf 1035944470581657684) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 102263910498362) (lf 5436088337) (lf 5436088337)) (node (lf 96768634470564) (lf 900805695837372444) (lf 96768634470564) (lf 96768634470564)) (node (lf 14430150867) (lf 117656200593460) (lf 14430150867) (lf 14430150867)) (node (lf 3244315) (lf 7674521149379438624776) (lf 3244315) (lf 3244315))) (node (node (lf 6715326495144419672198) (lf 128650377510923) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322647) (lf 8456142888) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489244874) (lf 100064014827574) (lf 122060489244874) (lf 122060489244874)) (node (lf 3490139) (lf 855785094202769428) (lf 3490139) (lf 3490139))) (node (node (lf 87971467575436) (lf 83570937200664) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161633475) (lf 981879282806980652) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 8634040106774604464200) (lf 131407277777063) (lf 131407277777063)) (node (lf 1053925885017407512) (lf 999900283084193824) (lf 1053925885017407512) (lf 1053925885017407512)))))) (node (node (node (node (node (lf 155653) (lf 83572212826136) (lf 1044943975939096608) (lf 155653)) (node (lf 2214846487) (lf 819738703521300504) (lf 2214846487) (lf 2214846487)) (node (lf 14295867587) (lf 94566053478444) (lf 14295867587) (lf 14295867587)) (node (lf 131407143526567) (lf 8634058121173113978952) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 106507) (lf 109955995041803) (lf 936859785516154954) (lf 106507)) (node (lf 1368103) (lf 981870486713860124) (lf 1368103) (lf 1368103)) (node (lf 129206509461699) (lf 1053936878858616876) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023603) (lf 116556286525524) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 963880277192015883) (lf 14026940557) (lf 14026940557)) (node (lf 3288719403) (lf 8633995046589074866204) (lf 3288719403) (lf 3288719403)) (node (lf 14430134467) (lf 119854821228596) (lf 14430134467) (lf 14430134467)) (node (lf 3244321) (lf 1044923083607244808) (lf 3244321) (lf 3244321))) (node (node (lf 18143619768341) (lf 128651317035019) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076626847213796245654) (lf 918836583665713192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 8633977048683239768122) (lf 1826911) (lf 1826911)) (node (lf 3391845) (lf 7674737328758622568468) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597575) (lf 1035913683047514123) (lf 1071957877390688292) (lf 1597575)) (node (lf 12819095703) (lf 8412616101106624823320) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276696379524) (lf 8486340038001930223660) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 15638233288) (lf 109959216758856) (lf 15638233288) (lf 15638233288))) (node (node (lf 95117487743109) (lf 128651921014836) (lf 8781650087062056714310) (lf 95117487743109)) (node (lf 22542605918217) (lf 8633850931400998748188) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980237) (lf 918836583665713204) (lf 13758980237) (lf 13758980237)) (node (lf 16577781943) (lf 1053959969005453398) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 112159246712908) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 8486484144393913319452) (lf 16040452267) (lf 16040452267)) (node (lf 122609976631447) (lf 8456699956) (lf 122609976631447) (lf 122609976631447)) (node (lf 3309867) (lf 1044943974328483848) (lf 3309867) (lf 3309867))) (node (node (lf 88520954912905) (lf 8043483061248158040088) (lf 88520954912905) (lf 88520954912905)) (node (lf 104466155454618) (lf 109959619084328) (lf 104466155454618) (lf 104466155454618)) (node (lf 778321) (lf 954865383637680186) (lf 778321) (lf 778321)) (node (lf 3342703) (lf 828753600967917590) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10000343173) (lf 128649974317067) (lf 999900283486847014) (lf 10000343173)) (node (lf 2617548835) (lf 954846691940007960) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 7896125292435443646508) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 981896876469731404) (lf 1957999) (lf 1957999))) (node (node (lf 647199) (lf 1035927979182309430) (lf 647199) (lf 647199)) (node (lf 129204227498147) (lf 85770363109404) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040730831) (lf 1053952271081603124) (lf 16040730831) (lf 16040730831)) (node (lf 3211529) (lf 119854821408858) (lf 3211529) (lf 3211529))) (node (node (lf 117108257235091) (lf 1053959967663112203) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 85769960947740) (lf 3691421747) (lf 3691421747)) (node (lf 712777) (lf 900819989488533558) (lf 712777) (lf 712777)) (node (lf 3391803) (lf 8191075021639542636556) (lf 3391803) (lf 3391803))) (node (node (lf 120407194837147) (lf 1026904284635398168) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 117655797940264) (lf 12819325103) (lf 12819325103)) (node (lf 15504007363) (lf 1026922978078392378) (lf 15504007363) (lf 15504007363)) (node (lf 3473785) (lf 8191291199919214952470) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1368199) (lf 1026915279751708683) (lf 1044949474168406058) (lf 1368199)) (node (lf 29140078370853) (lf 8634112137980363456536) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638077641) (lf 963864886311043116) (lf 15638077641) (lf 15638077641)) (node (lf 1076488969238724782) (lf 963886876946251860) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695919) (lf 981886982677020730) (lf 1695919) (lf 1695919)) (node (lf 3020251149) (lf 837755300114546716) (lf 3020251149) (lf 3020251149)) (node (lf 114912858317001) (lf 1035944469373550644) (lf 114912858317001) (lf 114912858317001)) (node (lf 3178773) (lf 128651317084266) (lf 3178773) (lf 3178773))) (node (node (lf 84023517438318590189256710) (lf 1053967664244621323) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091763) (lf 102258474123304) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 981884781841825846) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440973) (lf 1044917586854330388) (lf 3440973) (lf 3440973))) (node (node (lf 15944730714125) (lf 774702707247513624) (lf 15944730714125) (lf 15944730714125)) (node (lf 104465954111648) (lf 128650914381864) (lf 104465954111648) (lf 104465954111648)) (node (lf 65428391780423) (lf 918844283200045128) (lf 65428391780423) (lf 65428391780423)) (node (lf 774702708119928856) (lf 1044925284241145888) (lf 774702708119928856) (lf 774702708119928856))))) (node (node (node (node (lf 155659) (lf 85765396856843) (lf 1044957170078826528) (lf 155659)) (node (lf 4228112411) (lf 7896044216647034552344) (lf 4228112411) (lf 4228112411)) (node (lf 15369609417) (lf 7822239236948668891180) (lf 15369609417) (lf 15369609417)) (node (lf 131407143297191) (lf 8486529204579442917448) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155211) (lf 116557292929076) (lf 127557308973136) (lf 1155211)) (node (lf 88858040197222780681601030) (lf 85769960357916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634004080183119200394) (lf 94566456688684) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 135255098540210) (lf 8486484176279750525014) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 11879587985) (lf 1035937874518523976) (lf 11879587985) (lf 11879587985)) (node (lf 3154468903) (lf 8043735265026314502172) (lf 3154468903) (lf 3154468903)) (node (lf 8043744303020015894674) (lf 125351842578484) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3227941) (lf 1044926382142177288) (lf 3227941) (lf 3227941))) (node (node (lf 2214797335) (lf 9329115248) (lf 2214797335) (lf 2214797335)) (node (lf 12416630936) (lf 1035930175722176552) (lf 12416630936) (lf 12416630936)) (node (lf 8523604047) (lf 7822338323837052616762) (lf 8523604047) (lf 8523604047)) (node (lf 3539301) (lf 1044946174157078548) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335443) (lf 85770967646236) (lf 8191291207615796346916) (lf 1335443)) (node (lf 1318945) (lf 900803496814116888) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 837764097147093036) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545429098570) (lf 8043735291414593568844) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552868493) (lf 9329049652) (lf 8781587038866296668234) (lf 112711552868493)) (node (lf 1333088032240467976) (lf 819740897712701468) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5436465227) (lf 1026922976333217844) (lf 5436465227) (lf 5436465227)) (node (lf 69826438225983) (lf 8486529214475047567450) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161240211) (lf 112159515197516) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651750) (lf 981870489130188828) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804653068439) (lf 8486340043499488362550) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211569) (lf 8781650052977196253192) (lf 3211569) (lf 3211569))) (node (node (lf 6789122479188201341064) (lf 702645112269930520) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 483373) (lf 1053954470104891432) (lf 483373) (lf 483373)) (node (lf 193520355377184) (lf 963872582355566650) (lf 193520355377184) (lf 193520355377184)) (node (lf 3457393) (lf 1044931880639922198) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11074117765) (lf 9329115176) (lf 7674737338654227218470) (lf 11074117765)) (node (lf 3422904355) (lf 8634040080386325397528) (lf 3422904355) (lf 3422904355)) (node (lf 8486466157489772093574) (lf 918828890439909420) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129856897103) (lf 1026932873280389196) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1187975) (lf 100064618807350) (lf 1187975) (lf 1187975)) (node (lf 129205167022243) (lf 7822239228152575868956) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972615) (lf 954875276826345524) (lf 14966972615) (lf 14966972615)) (node (lf 3326217) (lf 1035953266674679908) (lf 3326217) (lf 3326217))) (node (node (lf 117108257235077) (lf 117656804900950) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388627) (lf 837764092583575592) (lf 12282388627) (lf 12282388627)) (node (lf 8120885273) (lf 918834387595395126) (lf 8120885273) (lf 8120885273)) (node (lf 3309887) (lf 828753600296828940) (lf 3309887) (lf 3309887))) (node (node (lf 102815008776339) (lf 83571339755544) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911309471) (lf 119854284357672) (lf 105015911309471) (lf 105015911309471)) (node (lf 8634112179769926238370) (lf 1035930177333149754) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3416479) (lf 8781650060673777647638) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40134926082057) (lf 94565516541963) (lf 1044939578966261808) (lf 40134926082057)) (node (lf 55528894308389) (lf 1053925883205468184) (lf 55528894308389) (lf 55528894308389)) (node (lf 1044949476249747592) (lf 981879284283686956) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1657386792661942320) (lf 981901275455766612) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 2214731789) (lf 1035930177937129530) (lf 2214731789) (lf 2214731789)) (node (lf 3020201997) (lf 7896107269240841109532) (lf 3020201997) (lf 3020201997)) (node (lf 941365585509941392) (lf 116556688949300) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211543) (lf 5534689829625983565832) (lf 3211543) (lf 3211543))) (node (node (lf 100615582834835) (lf 125352782102539) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107859607) (lf 117653515960360) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224209946) (lf 1035927977907241014) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391829) (lf 7305631310497920057364) (lf 3391829) (lf 3391829))) (node (node (lf 1946329101) (lf 954846689523826712) (lf 1946329101) (lf 1946329101)) (node (lf 1630403) (lf 8456699944) (lf 1630403) (lf 1630403)) (node (lf 13208400238163494748198) (lf 8634031099575349706824) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 819738698689216523) (lf 8781397864592202580000) (lf 819738698689216523) (lf 819738698689216523))))) (node (node (node (node (lf 77978150488493595035746308) (lf 900805696709787676) (lf 828755800930730020) (lf 77978150488493595035746308)) (node (lf 6375858207) (lf 8633913979596758794264) (lf 6375858207) (lf 6375858207)) (node (lf 15369576581) (lf 819749698234925100) (lf 15369576581) (lf 15369576581)) (node (lf 8781695141208057757862) (lf 1026930674659786824) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1155085) (lf 117653515960331) (lf 1044943977952362558) (lf 1155085)) (node (lf 127005875298467) (lf 6862963500321660567580) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 954863182198259764) (lf 1679437) (lf 1679437)) (node (lf 8121147479) (lf 8634103164865969160278) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 109960223457352) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 954848890426392604) (lf 7449468967) (lf 7449468967)) (node (lf 14295908500) (lf 126451354222644) (lf 14295908500) (lf 14295908500)) (node (lf 3309863) (lf 855785093397463048) (lf 3309863) (lf 3309863))) (node (node (lf 1677893641) (lf 702645107438092312) (lf 1677893641) (lf 1677893641)) (node (lf 34638576115755) (lf 102263037575208) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364451359) (lf 8633995063081749282874) (lf 69825364451359) (lf 69825364451359)) (node (lf 3457383) (lf 1044919786011836438) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1089541) (lf 85771236130844) (lf 1071984265669754916) (lf 1089541)) (node (lf 10805829789) (lf 8412634115505134338072) (lf 10805829789) (lf 10805829789)) (node (lf 98531217785703672605851654) (lf 8043681230626878980140) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411962027) (lf 954875278705459276) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112711552966797) (lf 9329115188) (lf 8781650092559614853200) (lf 112711552966797)) (node (lf 58827831877675) (lf 954848888547082268) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 102262634922036) (lf 5302214727) (lf 5302214727)) (node (lf 1720444884026638398) (lf 1026940570264436826) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 29139004497941) (lf 1053958868151468043) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695672361) (lf 1026906485001322524) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108007568553951382) (lf 837769594705231926) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3391797) (lf 1044917586317459468) (lf 3391797) (lf 3391797))) (node (node (lf 828750302635278472) (lf 83566373699608) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 368669) (lf 963886874261880872) (lf 368669) (lf 368669)) (node (lf 7181492323) (lf 8634058113476532584506) (lf 7181492323) (lf 7181492323)) (node (lf 3391859) (lf 999900282413105174) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1351813) (lf 94567328546860) (lf 1044957170481479718) (lf 1351813)) (node (lf 15235063971) (lf 8486484142194890063896) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 8486457131592242069548) (lf 44535120453641) (lf 44535120453641)) (node (lf 110620845065368920025317422) (lf 1053954471044661324) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302667) (lf 900822189384204346) (lf 1302667) (lf 1302667)) (node (lf 8633913990596238000266) (lf 819740902544556060) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1712209) (lf 1035940071326974004) (lf 1712209) (lf 1712209)) (node (lf 3260685) (lf 1053967665586847844) (lf 3260685) (lf 3260685))) (node (node (lf 954848893111279762) (lf 1053962166686400523) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3557187605) (lf 963864884028997672) (lf 3557187605) (lf 3557187605)) (node (lf 8120868937) (lf 954863184077553718) (lf 8120868937) (lf 8120868937)) (node (lf 3211591) (lf 1044931879968833548) (lf 3211591) (lf 3211591))) (node (node (lf 6862900449933387776138) (lf 7822194189957278826520) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564857) (lf 125351842578472) (lf 1564857) (lf 1564857)) (node (lf 195719848542244) (lf 102262635364410) (lf 195719848542244) (lf 195719848542244)) (node (lf 3441023) (lf 1044923084815204378) (lf 3441023) (lf 3441023)))) (node (node (node (lf 110511187370117) (lf 94566053412875) (lf 1044949474571059248) (lf 110511187370117)) (node (lf 125905692565667) (lf 83571340345368) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291179273090748661770) (lf 1026915280557473836) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974931) (lf 1026937271729553492) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 102263910432826) (lf 3288473609) (lf 3288473609)) (node (lf 95119232770189) (lf 8633977032190565351452) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1053959967663112244) (lf 1728595) (lf 1728595)) (node (lf 3326231) (lf 1044916486537379848) (lf 3326231) (lf 3326231))) (node (node (lf 118209782161559) (lf 126451891093515) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841239) (lf 128649974415400) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 1053942376819408950) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391835) (lf 1044926382947483668) (lf 3391835) (lf 3391835))) (node (node (lf 88521223348365) (lf 1035911484024455192) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 918828887084269612) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643239) (lf 8043744296414825070664) (lf 128108608643239) (lf 128108608643239)) (node (lf 963853892201398296) (lf 855785095008075808) (lf 963853892201398296) (lf 963853892201398296))))) (node (node (node (node (lf 1335429) (lf 981870490002604060) (lf 909828290805055524) (lf 1335429)) (node (lf 14966595743) (lf 7527172385566955733016) (lf 14966595743) (lf 14966595743)) (node (lf 15369674885) (lf 7822257251347178405932) (lf 15369674885) (lf 15369674885)) (node (lf 128108608659657) (lf 1035937873914544200) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 81000834017446539126980612) (lf 125351036878859) (lf 1044946177512521798) (lf 81000834017446539126980612)) (node (lf 1035927981061849222) (lf 7895981168451274506268) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 182524098199564) (lf 100063074762804) (lf 182524098199564) (lf 182524098199564)) (node (lf 8523800631) (lf 1035945570093285462) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659219) (lf 1026932871938015243) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 8412679153700431380508) (lf 12819243183) (lf 12819243183)) (node (lf 5839052823) (lf 128650914381876) (lf 5839052823) (lf 5839052823)) (node (lf 3522857) (lf 127555697967112) (lf 3522857) (lf 3522857))) (node (node (lf 101715094462613) (lf 7379400274593406222360) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911276699) (lf 981894675969933352) (lf 105015911276699) (lf 105015911276699)) (node (lf 1004422578034032798) (lf 7896161328929044070458) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3457387) (lf 1044923084546768918) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1409392645) (lf 112155286634503) (lf 855785095410728998) (lf 1409392645)) (node (lf 10805813393) (lf 8412670144302153367576) (lf 10805813393) (lf 10805813393)) (node (lf 127007083520195) (lf 900814490990870572) (lf 127007083520195) (lf 127007083520195)) (node (lf 130857656139946) (lf 963882478497087564) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7527046286980775231620) (lf 900819990092513334) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 96218878664867) (lf 1035913683047710748) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731143) (lf 963880277192015924) (lf 7449731143) (lf 7449731143)) (node (lf 3449251) (lf 1035947769519194202) (lf 3449251) (lf 3449251))) (node (node (lf 46732801122309) (lf 116557561659476) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702701) (lf 1035913684658733084) (lf 11879702701) (lf 11879702701)) (node (lf 712789) (lf 8486403093894271664182) (lf 712789) (lf 712789)) (node (lf 3359031) (lf 1044919785340747788) (lf 3359031) (lf 3359031))) (node (node (lf 85232590831888008332066826) (lf 918817891967893528) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216672799) (lf 116556286296104) (lf 69823216672799) (lf 69823216672799)) (node (lf 15772459235) (lf 8486529196882861523002) (lf 15772459235) (lf 15772459235)) (node (lf 3375481) (lf 7674737329858134196246) (lf 3375481) (lf 3375481)))) (node (node (node (lf 319495) (lf 918828887084204043) (lf 936849888971980842) (lf 319495)) (node (lf 12013887651) (lf 8634103130781108699160) (lf 12013887651) (lf 12013887651)) (node (lf 15638012103) (lf 954857687458938924) (lf 15638012103) (lf 15638012103)) (node (lf 131407344877742) (lf 8412679184486756958292) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1433735) (lf 954865381221548043) (lf 1433735) (lf 1433735)) (node (lf 3288703019) (lf 8043618171436002656284) (lf 3288703019) (lf 3288703019)) (node (lf 7583965261) (lf 112158642372660) (lf 7583965261) (lf 7583965261)) (node (lf 3244303) (lf 1053968764695822438) (lf 3244303) (lf 3244303))) (node (node (lf 1237015) (lf 119854821228555) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 1053936877918584872) (lf 34638307581975) (lf 34638307581975)) (node (lf 991257) (lf 963870383332311094) (lf 991257) (lf 991257)) (node (lf 3162443) (lf 1044949472155140108) (lf 3162443) (lf 3162443))) (node (node (lf 8043618172539877081226) (lf 8486276976612030644248) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416589985) (lf 126451354222632) (lf 12416589985) (lf 12416589985)) (node (lf 15369789605) (lf 7896125307828606435400) (lf 15369789605) (lf 15369789605)) (node (lf 109960223064075) (lf 1044943975536443418) (lf 109960223064075) (lf 109960223064075)))) (node (node (node (lf 900799099506311300) (lf 100064886702132) (lf 999903583229689918) (lf 900799099506311300)) (node (lf 1026915284114751620) (lf 837755296490520604) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 1035922479812231212) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 1035944470984310868) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 102263037575179) (lf 5436219409) (lf 5436219409)) (node (lf 96768634470540) (lf 7822338307344378200092) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698586323) (lf 1026940568519524404) (lf 14698586323) (lf 14698586323)) (node (lf 3277083) (lf 1044917586049024008) (lf 3277083) (lf 3277083))) (node (node (lf 7895918115861830975622) (lf 128652189499498) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 954863182198259752) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060489244826) (lf 7527172404258653405242) (lf 122060489244826) (lf 122060489244826)) (node (lf 3318163) (lf 999900282278887444) (lf 3318163) (lf 3318163))) (node (node (lf 86321998758028) (lf 83571339853848) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235375299) (lf 1026915279751774252) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 963880278936961096) (lf 135805324288199) (lf 135805324288199)) (node (lf 83572212760600) (lf 127555698163744) (lf 83572212760600) (lf 83572212760600)))))) (node (node (node (node (node (lf 286725) (lf 83571339624459) (lf 7674755349754201849888) (lf 286725)) (node (lf 4228128799) (lf 7379535382582227583000) (lf 4228128799) (lf 4228128799)) (node (lf 15369609411) (lf 94566456131628) (lf 15369609411) (lf 15369609411)) (node (lf 127008828350631) (lf 981894677446475848) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 221195) (lf 109960491499572) (lf 999910180299456586) (lf 221195)) (node (lf 56627600613411) (lf 1026906483658653724) (lf 56627600613411) (lf 56627600613411)) (node (lf 129207314800843) (lf 1053936879261270060) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859795) (lf 116556689178708) (lf 1859795) (lf 1859795))) (node (node (lf 10805715081) (lf 963880280748900424) (lf 10805715081) (lf 10805715081)) (node (lf 3288719399) (lf 918820093407363100) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 119855223881780) (lf 14430134419) (lf 14430134419)) (node (lf 3277089) (lf 828752500516749320) (lf 3277089) (lf 3277089))) (node (node (lf 13745439023113) (lf 128652189614186) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 954865381221548072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087639) (lf 900822187572265018) (lf 6376087639) (lf 6376087639)) (node (lf 3424613) (lf 1044943975133790228) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1204363) (lf 1053928081825431563) (lf 1044939578160955428) (lf 1204363)) (node (lf 14966579351) (lf 8633977029991542095896) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276964814980) (lf 8633913990591875072044) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 1925227) (lf 109959619412040) (lf 1925227) (lf 1925227))) (node (node (lf 112709673787525) (lf 128649974415371) (lf 1071984267951456326) (lf 112709673787525)) (node (lf 26940786663433) (lf 774704905331245084) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027432077) (lf 954865381221548084) (lf 14027432077) (lf 14027432077)) (node (lf 16577650871) (lf 117655798153302) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 112158239719435) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 8634058096983858167836) (lf 12819226791) (lf 12819226791)) (node (lf 118211661586583) (lf 7379535399074901999670) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326251) (lf 7674755336560062316552) (lf 3326251) (lf 3326251))) (node (node (lf 101715631349909) (lf 8412417942723020161048) (lf 101715631349909) (lf 101715631349909)) (node (lf 104466155389082) (lf 981896874993221672) (lf 104466155389082) (lf 104466155389082)) (node (lf 778273) (lf 954865384040333370) (lf 778273) (lf 778273)) (node (lf 3375473) (lf 7674593214670058078230) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11074084997) (lf 128652189450280) (lf 127555698212902) (lf 11074084997)) (node (lf 2885984291) (lf 954846692342661144) (lf 2885984291) (lf 2885984291)) (node (lf 7896134315035445444742) (lf 8412634126500250615852) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129856929895) (lf 981896877006602316) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647215) (lf 1053942375476805643) (lf 647215) (lf 647215)) (node (lf 129205167038635) (lf 6863008536317934354460) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198023) (lf 109958679560244) (lf 13893198023) (lf 13893198023)) (node (lf 3227913) (lf 119855224062042) (lf 3227913) (lf 3227913))) (node (node (lf 117108525670547) (lf 117656804851798) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959873587) (lf 85770363600924) (lf 3959873587) (lf 3959873587)) (node (lf 991319) (lf 7822338321638029361206) (lf 991319) (lf 991319)) (node (lf 3211583) (lf 1044923083875680268) (lf 3211583) (lf 3211583))) (node (node (lf 102814874558611) (lf 1053925882802274328) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325087) (lf 117656200593448) (lf 12819325087) (lf 12819325087)) (node (lf 15504007331) (lf 8634112156672061128762) (lf 15504007331) (lf 15504007331)) (node (lf 3539321) (lf 1044949472826228758) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1630343) (lf 1035922481355735084) (lf 999900284157935664) (lf 1630343)) (node (lf 24741763391493) (lf 1035911484695953432) (lf 24741763391493) (lf 24741763391493)) (node (lf 14027399305) (lf 963864886713696300) (lf 14027399305) (lf 14027399305)) (node (lf 62129856716849) (lf 8486484175180238897236) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7600842271574581133446) (lf 1026922976333217799) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288703013) (lf 837755300651417628) (lf 3288703013) (lf 3288703013)) (node (lf 114912724066449) (lf 1053958868151468084) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195157) (lf 128651317149802) (lf 3195157) (lf 3195157))) (node (node (lf 84023517546404981246148614) (lf 125351842578443) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957927) (lf 109955995041832) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 981884782378696758) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457357) (lf 828747003763834900) (lf 3457357) (lf 3457357))) (node (node (lf 1946378261) (lf 837753097467363352) (lf 1946378261) (lf 1946378261)) (node (lf 1597507) (lf 128651317035048) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 7896161336625625464904) (lf 61029808136231) (lf 61029808136231)) (node (lf 83571943833624) (lf 828753601639006240) (lf 83571943833624) (lf 83571943833624))))) (node (node (node (node (lf 548875) (lf 85771235524636) (lf 1071984265401319456) (lf 548875)) (node (lf 6375596059) (lf 8043618169236979400728) (lf 6375596059) (lf 6375596059)) (node (lf 13758963845) (lf 8486322023603420708908) (lf 13758963845) (lf 13758963845)) (node (lf 135805189808295) (lf 8634103157169387765832) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1269899) (lf 116553870114827) (lf 127558248497246) (lf 1269899)) (node (lf 88859811084653856798556166) (lf 85770363011100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478226456714) (lf 837769590141796404) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023543) (lf 981902374027870294) (lf 2023543) (lf 2023543))) (node (node (lf 14027071633) (lf 109960223391816) (lf 14027071633) (lf 14027071633)) (node (lf 4228243499) (lf 8412670146501176623132) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 125352379449396) (lf 1744981) (lf 1744981)) (node (lf 3162407) (lf 8781397851398063046664) (lf 3162407) (lf 3162407))) (node (node (lf 1677910025) (lf 9060728952) (lf 1677910025) (lf 1677910025)) (node (lf 1531963) (lf 1053944574500093992) (lf 1531963) (lf 1531963)) (node (lf 8523603999) (lf 8043699252721969889338) (lf 8523603999) (lf 8523603999)) (node (lf 3359079) (lf 1044949472692011028) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597587) (lf 85769960259595) (lf 1044949473765752868) (lf 1597587)) (node (lf 2214830105) (lf 7822338305145354944536) (lf 2214830105) (lf 2214830105)) (node (lf 56630687883331) (lf 7527172396562072010796) (lf 56630687883331) (lf 56630687883331)) (node (lf 1630363545429098538) (lf 8412670172889455689804) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 95118293049477) (lf 8053489671) (lf 1044957172897398858) (lf 95118293049477)) (node (lf 1333091880732491784) (lf 837755296490618908) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436465223) (lf 1035930175722176564) (lf 5436465223) (lf 5436465223)) (node (lf 1720444884563640414) (lf 8634103167064992415834) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7748434236364146507923) (lf 963886877550231636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 8486529180390187106332) (lf 1450033) (lf 1450033)) (node (lf 135804116066455) (lf 8633913996089433210934) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244337) (lf 1071984263790706696) (lf 3244337) (lf 3244337))) (node (node (lf 720660063086346376) (lf 702645112806801432) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 483357) (lf 112157702848552) (lf 483357) (lf 483357)) (node (lf 1859683) (lf 963872582892437562) (lf 1859683) (lf 1859683)) (node (lf 3482023) (lf 855785094336987158) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155205) (lf 8456044555) (lf 1044946175365038118) (lf 1155205)) (node (lf 11208532131) (lf 963853890657894424) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 7896161321232462676012) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826572574799) (lf 1035940071998275660) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1302673) (lf 100063611633675) (lf 1302673) (lf 1302673)) (node (lf 6862972516324592599178) (lf 8043600157037493141532) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714439) (lf 963882476215304244) (lf 16040714439) (lf 16040714439)) (node (lf 3178765) (lf 1035953267077333092) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670533) (lf 117657073336406) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824099) (lf 900814488306286632) (lf 12550824099) (lf 12550824099)) (node (lf 696393) (lf 918834387998048310) (lf 696393) (lf 696393)) (node (lf 3350935) (lf 1044926382410612748) (lf 3350935) (lf 3350935))) (node (node (lf 120407194820755) (lf 774702702281457688) (lf 120407194820755) (lf 120407194820755)) (node (lf 860289795624386718) (lf 119854821228584) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1876069) (lf 1053944574903140410) (lf 1876069) (lf 1876069)) (node (lf 3359103) (lf 1071984264730230806) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79790579942186610048679940) (lf 94567329038380) (lf 7674737344151785357360) (lf 79790579942186610048679940)) (node (lf 55528088969221) (lf 1053925883742339096) (lf 55528088969221) (lf 55528088969221)) (node (lf 1663051) (lf 981879284820557868) (lf 1663051) (lf 1663051)) (node (lf 1657386792661942320) (lf 8634103163766457532500) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 3288473613) (lf 1053944574500093963) (lf 3288473613) (lf 3288473613)) (node (lf 11068262641749675245580) (lf 8043681221830785957916) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912791199888) (lf 981902372551442484) (lf 114912791199888) (lf 114912791199888)) (node (lf 3227927) (lf 5903624711100845686792) (lf 3227927) (lf 3227927))) (node (node (lf 118207768879251) (lf 1053968765970890854) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669479) (lf 119852807651368) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558295504352788506) (lf 1035927978309894198) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424597) (lf 1044923084412551188) (lf 3424597) (lf 3424597))) (node (node (lf 88521223397525) (lf 963853888912785432) (lf 88521223397525) (lf 88521223397525)) (node (lf 1663171) (lf 819749693805723692) (lf 1663171) (lf 1663171)) (node (lf 13208400242012120989734) (lf 954873079682203720) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 837753102903230488) (lf 7305676353091263610912) (lf 837753102903230488) (lf 837753102903230488))))) (node (node (node (node (lf 1106053) (lf 954848891969896476) (lf 1044928583044513828) (lf 1106053)) (node (lf 10805829787) (lf 837753101091291160) (lf 10805829787) (lf 10805829787)) (node (lf 15369674957) (lf 819749698637578284) (lf 15369674957) (lf 15369674957)) (node (lf 9076843046387410583718) (lf 8634112164368642523208) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 42334217805837) (lf 119852807651339) (lf 1044946176975650878) (lf 42334217805837)) (node (lf 127005875364007) (lf 7379472334386467536924) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 1026920777309929524) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147447) (lf 1026938370301657174) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 109960491892808) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 954848890963263516) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 126451891093556) (lf 1761367) (lf 1761367)) (node (lf 3326247) (lf 891813890416492552) (lf 3326247) (lf 3326247))) (node (node (lf 2214797321) (lf 6346382606463792283672) (lf 2214797321) (lf 2214797321)) (node (lf 34638576050203) (lf 918844280247222312) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245099727) (lf 918836586081779770) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359083) (lf 828750302432985110) (lf 3359083) (lf 3359083)))) (node (node (node (lf 872488965) (lf 3489988619) (lf 828755801064947750) (lf 872488965)) (node (lf 10805829785) (lf 918817894384107544) (lf 10805829785) (lf 10805829785)) (node (lf 98531217821735768226848774) (lf 8412616112101741101100) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411765419) (lf 954875279242330188) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 6346382602072256233604) (lf 8456142859) (lf 1071984268622544976) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 963856087936040988) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 102263037575220) (lf 6375989323) (lf 6375989323)) (node (lf 3195139) (lf 8634112174264247173210) (lf 3195139) (lf 3195139))) (node (node (lf 46731190542357) (lf 116557561593940) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695672337) (lf 1026906485403975708) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108003719927611542) (lf 7822320307239519846454) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3473717) (lf 6272586616372495335436) (lf 3473717) (lf 3473717))) (node (node (lf 828750302635262088) (lf 819738698689347608) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564735) (lf 1026937269984591912) (lf 1564735) (lf 1564735)) (node (lf 6913024067) (lf 981886980865081402) (lf 6913024067) (lf 6913024067)) (node (lf 3424627) (lf 127555698081814) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1105927) (lf 837764092583575563) (lf 1071984265803972646) (lf 1105927)) (node (lf 11476983971) (lf 981868289167409176) (lf 11476983971) (lf 11476983971)) (node (lf 4899528713) (lf 8634031084182186917932) (lf 4899528713) (lf 4899528713)) (node (lf 131407411994831) (lf 1053954471447314508) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433739) (lf 918836583665713163) (lf 1433739) (lf 1433739)) (node (lf 8633913991695749628042) (lf 7379535384781250838556) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965263) (lf 1053954470104891444) (lf 7583965263) (lf 7583965263)) (node (lf 3293453) (lf 125352379547748) (lf 3293453) (lf 3293453))) (node (node (lf 954846693886673028) (lf 1053962168901124186) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3557072917) (lf 981879282806915112) (lf 3557072917) (lf 3557072917)) (node (lf 8120868889) (lf 954863184614424630) (lf 8120868889) (lf 8120868889)) (node (lf 3227975) (lf 127555697999884) (lf 3227975) (lf 3227975))) (node (node (lf 8043492070650799079562) (lf 7895981166252251250712) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819243169) (lf 125352379449384) (lf 12819243169) (lf 12819243169)) (node (lf 195719848542244) (lf 102263038017594) (lf 195719848542244) (lf 195719848542244)) (node (lf 3473791) (lf 828753601236353050) (lf 3473791) (lf 3473791)))) (node (node (node (lf 110511187435657) (lf 94567329103916) (lf 1044957171152568368) (lf 110511187435657)) (node (lf 125905692565637) (lf 83571340410904) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385855918090) (lf 1026915281094344748) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974899) (lf 8634112170965712289876) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 102263642062906) (lf 5435957257) (lf 5435957257)) (node (lf 97318390243469) (lf 900805694897848348) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 117655261069364) (lf 6107603027) (lf 6107603027)) (node (lf 3162395) (lf 5903633718300100444168) (lf 3162395) (lf 3162395))) (node (node (lf 118209782145171) (lf 126453166309478) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 7516618792) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 100063612108854) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440987) (lf 1044928581970771988) (lf 3440987) (lf 3440987))) (node (node (lf 720662262378037388) (lf 1053925882802372632) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161600707) (lf 954857684640104492) (lf 14161600707) (lf 14161600707)) (node (lf 135805726957799) (lf 8412679177889687191624) (lf 135805726957799) (lf 135805726957799)) (node (lf 1035911484024225803) (lf 891813892027105312) (lf 1035911484024225803) (lf 1035911484024225803))))) (node (node (node (node (lf 1597573) (lf 1026906486007955484) (lf 936849888569327652) (lf 1597573)) (node (lf 10671579287) (lf 7822320290746845429784) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276964864194) (lf 7896044227642150830124) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 128108541542600) (lf 1053952271484534856) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81000834017453136398098442) (lf 126452897726516) (lf 1044949476047454278) (lf 81000834017453136398098442)) (node (lf 1035927981531652230) (lf 8043555121041219354652) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 182524299550732) (lf 100063611633716) (lf 182524299550732) (lf 182524299550732)) (node (lf 7986798647) (lf 1035945570495938646) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 1035940073810214988) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 963856090218020892) (lf 16040468655) (lf 16040468655)) (node (lf 47834326425623) (lf 128651317035060) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162411) (lf 1071957875511640072) (lf 3162411) (lf 3162411))) (node (node (lf 88520954929289) (lf 7526974227183351070744) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911211163) (lf 1053952271081603112) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610177982622) (lf 8486457139288823463994) (lf 122610177982622) (lf 122610177982622)) (node (lf 3506539) (lf 828752501456273430) (lf 3506539) (lf 3506539)))) (node (node (node (lf 2483134469) (lf 112155286634507) (lf 891813892429758502) (lf 2483134469)) (node (lf 10805780625) (lf 8486457120597125791768) (lf 10805780625) (lf 10805780625)) (node (lf 118211393167559) (lf 900814491527741484) (lf 118211393167559) (lf 118211393167559)) (node (lf 130857655943338) (lf 963882478899740748) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 253969) (lf 900819985864507403) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 1053928081825628188) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 981894675969933364) (lf 14027448523) (lf 14027448523)) (node (lf 3482023) (lf 1053962167089184858) (lf 3482023) (lf 3482023))) (node (node (lf 83417800140907063963435012) (lf 116557293273172) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686289) (lf 1053928082228723740) (lf 11879686289) (lf 11879686289)) (node (lf 5839167561) (lf 8633977046484216512566) (lf 5839167561) (lf 5839167561)) (node (lf 3408183) (lf 8781343810401557757964) (lf 3408183) (lf 3408183))) (node (node (lf 85232590957989897410068490) (lf 954846689523728408) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732412989545260630046) (lf 116556688949288) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789635) (lf 8634103149472806371386) (lf 15369789635) (lf 15369789635)) (node (lf 3408249) (lf 1044943975268007958) (lf 3408249) (lf 3408249)))) (node (node (node (lf 581639) (lf 954857684640038923) (lf 127555698245674) (lf 581639)) (node (lf 15235113123) (lf 1026904285441196056) (lf 15235113123) (lf 15235113123)) (node (lf 13490512009) (lf 8043744281021662281772) (lf 13490512009) (lf 13490512009)) (node (lf 1076488969238724782) (lf 8634040113371674230868) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695879) (lf 963872580610506763) (lf 1695879) (lf 1695879)) (node (lf 26941055131661) (lf 8412553052910864777244) (lf 26941055131661) (lf 26941055131661)) (node (lf 7583965257) (lf 963886874261880884) (lf 7583965257) (lf 7583965257)) (node (lf 3260687) (lf 126451891175526) (lf 3260687) (lf 3260687))) (node (node (lf 47830433718291) (lf 119856096542810) (lf 47830433718291) (lf 47830433718291)) (node (lf 11437512784544503578662) (lf 94565516541992) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120770585) (lf 963870383869182006) (lf 8120770585) (lf 8120770585)) (node (lf 3195211) (lf 1071984264059142156) (lf 3195211) (lf 3195211))) (node (node (lf 1286173) (lf 8633850929201975492632) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 126451891093544) (lf 1515697) (lf 1515697)) (node (lf 15638241445) (lf 8043699260418551283784) (lf 15638241445) (lf 15638241445)) (node (lf 9060679691) (lf 828752502127362080) (lf 9060679691) (lf 9060679691)))) (node (node (node (lf 900803497552822404) (lf 102258474123275) (lf 127556101013566) (lf 900803497552822404)) (node (lf 125355399856260) (lf 900805692213231644) (lf 125355399856260) (lf 125355399856260)) (node (lf 129206375243971) (lf 1035922480349102124) (lf 129206375243971) (lf 129206375243971)) (node (lf 1666396739890462770) (lf 1053958868554301524) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9731940489) (lf 102263910547514) (lf 9731940489) (lf 9731940489)) (node (lf 95119165653132) (lf 8043699236229295472668) (lf 95119165653132) (lf 95119165653132)) (node (lf 14295916739) (lf 1035947767908483124) (lf 14295916739) (lf 14295916739)) (node (lf 3293467) (lf 828750301493461000) (lf 3293467) (lf 3293467))) (node (node (lf 7896026205551489900678) (lf 128651921129578) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7010591510958326464662) (lf 981884780365135912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489179290) (lf 7822320309438543102010) (lf 122060489179290) (lf 122060489179290)) (node (lf 3490145) (lf 127555698065428) (lf 3490145) (lf 3490145))) (node (node (lf 87971467526284) (lf 7822239225953552613400) (lf 87971467526284) (lf 87971467526284)) (node (lf 13758963907) (lf 1035922479140732972) (lf 13758963907) (lf 13758963907)) (node (lf 135805324288167) (lf 963880279473832008) (lf 135805324288167) (lf 135805324288167)) (node (lf 83570936971271) (lf 1071957877122252832) (lf 83570936971271) (lf 83570936971271)))))))
set_option maxRecDepth 524288 in
private def p36383 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa7a16bc09105ad0b3e04882ce85a3024416842d381220b4a86bc09121ad0b5604882d48893019c224417b80c605ea0bfc06302fd0606031818080f7018403d408180c2020205cc08d017102de04680b682fb018c0be407d80c201f2861c08f2185075e04781d683ab023c0ea41db811e076a225c06708951136033844c888f019c22350fb87ea43ea874c04721d111ae085846aa17f019485f51df80c6010c8c451a9a35201ba8a8c21900c606648a851758b9200ca396c0f522e91c863968720889f019c22751dd8b42168c8edc5030b011d363be874c98bf162c62f51d9808e443203cc04500f11bde3e486f6a3af045c0c28162a3ab047c01951d384da434a8e8c21901cd473e0188426a39b093c13f51cb82e614da8e4c4430a6d436e02490daa38f0184023807c8dbf133430d40c98dbe0322877c04721dd471626180e6a2df45bc04e4079833601e28e1c66709c547063a986c2a2930c348a4475f8eaa1d5e3e5875e8e63024418c80e6891f024c24746dd81921cc40b246d981921b6436e87c90f761b0c3ab8071001210ca249c09309252f765ee8be30ca22faa8dfc037013946f606486dd0d8e01ca371c6e3019146ee02c818b02c946e636c80c88e2b1c5414747b58f9a1ed433f51b780b20a9401d806e8e971e843a55153802a03248a986b68e4b1df439251af841a021c8d751b584fe46ce12882fc8eb71d3c3ad51b183ea442a8d7c3bf03761d343be86fe95af0eac56b516fa2de03228d6c04d05ea46ae12882788db71b6c06451a9a2f608c28d3c3ab1b81469602c80eb013201c48d1c6c70da50ade1cb82b69b17332c1d58d8aa34313e42c3856aa28301948a0519f81120ada8cec2ab0e361f128cdc3ab184d1d163e687448daf1c943be86d695c70eac5715199847607e2520c9ab13ee339c09b8abe935726ac09a8139162526ae520813b13551c6e3d7871aa2c7033c06d9162a32f1dd42b55141863645028cac3ab1935464e34886aaa3231f4c3bac7cd0ee9463e23084ec8f831f0c3e046e18dc203223b6c7cd0ed92dd65c783ab16e9463634d858b0d65462e11083ce8f9f1f443e79136a313041c0cf8078a30f1314073518589a216828c1c3ab169546061278278952b0eac54a517f857203248a987208e3f1f2438f517d8756301a389c7bb0e2545ee38286c78f761b1a8bac05d054e45d28bcc05b01921cc40b5517781c60f3a881c045220545d601c806e8da31f2c3685173a18a1e0a8b3c5d3229b19fc8a687828e23022402e824b22ce0ae438891718f961c828b7c6d90f921b3a8b6caa3157a09c4597516b8dba03228b4c7bb0ead459e125828e94db299c53a865114d911ae023846aa2cb026419d86d10e5b1f2c3965163808a01e28b0c093097e039a8afc73101911bae37580c88ddf1eec37747318dde1eec36e46eb8dbe1bc40b146bb8d761cc2135c7c90dd5099e133826f04d62ff28aec06f228f03248a386c28dfb1e8437e514f88b6108a387d14f0e1d456e1058162a2b30c9c1c251578f921c3a8aac06100f11be63e586f88ea71f243a951538f961b6a0ecc08f03b1454608e817aa29f1f2436146e78f961b9a8a6c7d10f650a0e0488282a1f3024c87c514b8fa61e663e687988e2b1c5406486bb0dc10a0e19182d284f709ec00e828283bb023c0ee514984960a320eec12503b91cae19d80c90e56451e3e486d8a28b033c06883cea28701941939141849e0a6203fc06100fd1eb63eb866b0d7f1afc3d6513f803e00c413c50df8092437a89ec109068144ee04781dca18f1a4486347438d4e0e2c0ba834b07051b06360874284b3096412d868ca27305d41c251378d221aca89ac7bf0e6b1f3439a513381ca168a898d0fd006544be34e86b28e7b1f4439e512d847244ae0a581f8a25313e42b5512789f644960a585148f6f1edc33f476f8f861dba3b9c7d10ee51af63b987d10f790d8635e874106c1448e33f87770f861eda890c3a5074e0d3c168511f805a00bc2e6511d84be0c94168511b847a02ac0fd511986460b3a88bc32105a14456357866909e71f3c3e887a689d313a406984f2a227006c0178420a223094c12883a8a21f0e941d4809104a20c8c168510d80c2042403c50e387ea438a885c199023a0542884c151005a09fa883c0d301c60902792c4531e49441603384490d46111a881c061020e069403d40018012001400084af08a61474219816522031d64378c7a10de117ce2f985fd0d1943fe06c80df006543f612982550d1914ce351853300ce131c22450fb80ce131c22350f98992124a87bc4d101cd43d634086870a6943ce2c485aca1e3041c10c819f048143be0838061035601e2876c199023a054a235c06108d601f2875c4c309e143a6030810900f9439e030846900f9439618f8662a1c7024c263848a8a7314e43418532a1c314d429986a30b3d436604983ef21b1167e260806708b60fb4224459b8b3e038c2cd50df80c2042c233807ca1bb087426185a0a1b70184085846700f5436625084bf0915435e12b82cea1ab11c431850d38d56174c868c7bf0f0b1f343c250cf8d161a0c10f82210705433602981fea19711c42b750c98d22186c32290c78d561ac43de90c58fa21f3a861c12d03ad39862a385511cc1430627f8501006542fe12b8321054142f62c390bb89f215a285cc28b0555) (ReplayFast.packedGroup 6 0xc6c97e5305809e02ea981c25d04be1a32980c68d04be0ea297fc089060a1b8297ec24f05354bee2d180cf09dd48661f69218a5f3046c36e52f7862608548b552f580964bd2804c5a50b56402297ac10305e602ea979c221073e0752978c6990d614bbe08692ed8436039a975c10d25d30874073444d899e1132973c251059d4b9608391eaa5c73d5c01e8f7ea5c3192c71247cf8f9e1ef296fc4f70ad54b762ec90d1a1a21aaa967c063259d4b6e2818824a5b316cc2eb52d7a49e18ba96ac66b25a71afc3e25235a46a10ca968d1910ad54b3e0338538a59b125c04d52c985be4b22965c05102ad4b2604c86d7233d4b1e8d18098a58b024419180e6a5870c9c14c46dd80b61b72960c2df0496467a95fc055257b177c13f52bb80aa00ca95cc24705c6467a95bc5c5256b1a9434652b381a6034433052b1867e02b417e4721860a0cec390919ea55f087c0928180a513131c944515f840a457c0b452ad873e4462955c31b06814aa631792a7876e0ac41d152a58ef61f643bc879d0c9218b4951c6730d5d4a8608180baa53f0f0c1a483a2a53b02d40ff529b863a0f3a94cccb7076230b294bc4df22294a5626e9114a52716c42e952918bd61e3c3c1528f8f0a174a8b3c5b122cd4a36281857c82b7047c0ea415582b6006c0aa528b8c921ac2944c3f5089125d62e889438f021e6a3fbc7f712e910a64a1849c883f107c00f8428a50f041405d5285809e1294941c3ef08414a0627e85148ae316442b8527f816a49f60e581fca4eb1a442de84810af649d431d527b8d4e14ea93cc6a7070549de4a19268a4eb1914939c5850d5d49c634385e100aa0fc4210526f89f61452936c6a702ea0e0a935c2c7075149a63248630a4cf16f431d5265890215ea4a1c7970ec124ce35381750a6920960e5857c8fef154449985470aba250c3fb91271049498e1f78032a4c31704019525f8b1215b292ec5c10b7e00ca92dc4fd0af5496604580890c61495e163863ca4ab16f42f048a1858e0e8a412c8a110491d9e3b3877891430ecc450525381160214926525181160224925524f8f821e6a926c4dd0935492e2d9863287330d1c1dc8398a49313dc2b7518b86460e7c8c55247811a04040735245803609e2921d11b01ce02340fd470384621c0c04c5241809e02e291fc05104fd471636887548f67087408791c48d9f00f402d80ed247a1ecc13586cea47b07ac04c523b86120efa91cc5c30c7548de370874d077d48d68e08070a467010c05c52318b2e140c2bd522f843e04940ea522d8aea430a915c0d301a247cc2e18660a4530424873c04921cd489e0ce817aa44b08441ae8162a44706dc0bd5221823e085c0f781d4a3ff0fb429591fea2df0c34125916ea2eb07540ec812d0af518262e591748c07180c304868c87f3173434643f787f20fdc346521fa212108290ec7930eee15a290dc4f70ad1486622e8448a42f018c11280e6a42b468c04d5213844e05ea8f7c04523dd474603191d0a4230c448b5520f86920ea2906c3c701cd43de11490f6a417198c33092098b861902903c11d03011c0e3688702a40b13448f9520386f60dd434650f7865643da900c5bd0c8147fe2668446a2cb1b1c37486ef22ca01c28fec4c1088d47ee0b280158de200528fcc4c109d547de1f68420a3eb00c421151f38656198a8f8d11104f147be0d49154a2930b6405d4f258e263c92387c70f229147b626783ed08911f4607a84590fa147ae0239154a3d308948f3c11d02f547961f6845d0849475e2ef8424a37f080c8ddc6d50e0e08c28dcc105094e02ea8d2c3ed084945be04c86d7057145960a0853f02c944261f983f10d193c9610784b122d51f4633384b309c51f3608381a50f9701148aa47c381de00fc17487c28f930e1c0be413f875604fa1c3c6a707010dfe1bf8685070d1c8e391874b077d1f0e04291648f7702148b7471580ba1c52299c5330a690ade04482b68f7302148d247b780a244223d9c20523ad1ebe10291ba8f4b02148df4711861a1c423d1c4591e4901ce02c807280df0164037407180b201c20ddc08703750a3602e828c813b021404e40a1810a028215cc089057106f604381bc837f021c0df443580be10d204cc085013111d604584748867017c219443980be10e221bc05f086d0a4602e8290851f0174147416b80b605aa0b2c05b02c9059e02d816682d3016c0b4416380b6058a239c08b08e511de04584768137021404d409f810a027a3d0c4dd09310aee04482ba80f3018c03c47938f861eda3c3c7c30f251d063e187408f031f0c3c347638f9a1d8a394c7cd0e511c363dd870c8dd31eec374475d8f9246e23a8c7c90eb91cee3a8873a8e3b1d4438e477f8f021dfa3bdc7810ef51dc63c087708ed31e043b4479d8f5e1e723cac7af0f291d9e3d787668f131ebc3c446b98fa21ae23cbc7d10f2d1e3e3e8878e8e9f1d3c3d2476b8e9e1daa3bec77d0f451c1e3d087068d6f1f2c35b470b8f961c2a33fc7b90cfd1ae63d9867e802b1ae400a46b78d6e00528d4c0f300b246a28a4c05d2291456e08d805b22b5478e07f804322a946260309188a23b024488e51178122445a88cc0912231478608790ea8917024c24540bd811a02f205dc08d01750a660328298891b024c246449181261242150c06505410a76032829c8537019414d429f80ca)) (q (ReplayFast.packedGroup 6 0x1cb418386c30e3e09ac91290011fc2077c8378f431e764bcc0ea8fef071e4b02837cef31e463ef40338fe103be04c47b680651fd21cb436586bb060e0a9c07a80cd002e02dc16c833a9fc3019c0318f99022e04c47b680651fd21cb4361826b244a4004362870b0dce1b4401c81410a1e01940338fe9054e03d422880cd004a005c011900523ae10842128fe1092a173c122809b04e63d0c16c82db016e3fbc95681f89f7b4e4c9da8f231de60644033806500c63c048268fbd20de045c39686c304d615143d753b78bbe18929dac3df21034e4c0338f0121014ece3688098a763468c3964f2380c2019c22893771e023c8a9d7c1eb01da026a9d6d2cf128d4eae2ac8938a7534b4c33453a785d202729d2c24505194e8e32585e8a73f019c9cf845708b242029d0c3b310311f3e3e79192a73f019c0308f1708a63c629cbc1cb26dd3e1622c909e9de7114406f80cd00c23c047c2939709e23bca006c75922d21bc48b5800d02c94e762dd85e0a7371a1c34085369e273c4c78653998aee16827c2cf85272f15642a7855b127220040a588b10c330ecc41646158c321a0430a4f859e02114406f80cd00ce115c2788f84a72b115c841539388a24dda8ebc025002e475a780c06700c2114c78084591e2d3f4e2bd81d69e773cec7e981e51e853cee0f581e11e753c0622c8f009edb019c0318f99030e3db29c8c6910d5d4e3e2d785d0a71b120431d515f86ba0c4c8af4f0188a6019c03085590a9e156c2d58545128e24e44008f01034e49ba9c5c3e908e54be610592f8a38b16c42e85153a38a026a034c06922a54e1e06f80db00ce018c2d193870b414e26033806309f614da9c3c5030a6d4e160c68ef8a707061477c4f6b9ed6062c0c88f629ed73dac0c38f969ff7062c7fd4f1385463c4a9c0c1cb03f14dfe0c58ff6a6fb0a9c1529018a6f7019c03293798b76185a9bbc0df019a13c29bac01d05314dce364875908aa10cc00480708c7318dc31c8610a477081c91d5371825604840fc536f86920e9258ec54716394db602180ff00f54dae87f8448a6d3133c22453678cae170c3085365894a4b261f7848a8dff04640f281bc8dfb0c2c077916a8dab15d489d41bb84b20a62003c39705be001c0dd800500224b22003c6ff0dfa1c9436a82b7000e0262964c305259145c6105811b02d51df61fe868c8e9f00740a84727819a032c1f7805300651c5e0cc817c85230c34148471580a611b4211471183e6056a32ac47924610cde07f807c8667022c314824b06661c5414787110e2e0cdc3a7865486670ccc15c872722e21d3c36d83390ca90cce19a83330efa19529b1c1fb03fe047c89d53618f3a1de29afc7bf26bb1e142e8535b89f64d66353868ca6af011403f53558cf60d629a9c5b30ba14d3e3538534a26b4d3c3c485d30ce619ec355913506b14d3e39b87c506b219dc355534584364b1299cc589267219e433a862d22961aba99cc58925074a9446152098cf2175a85cc1fb03f2012c05d497d8ed21e2a4b1c5e100aa4a0a468c6a70a61232e23d84a8919319242d989750c59230e2c48568914716cc3c187970c5921f632385b50c59213605a82fc9093100c20a8032908f013c05e4841812602449044839865e19aa409c0d700520a64409885926160364049808d0122210431092010cbe0bf417f832f04c620e4465884912e225f41458843a06e410431490489073035c0148299107225dc468884d13060a2c323904890734ce435587c50e360eac43e88a3217220e2420c0d700520a649858841119621249a28970908321649858093011a02449a788c310864804320884105fa0bfc31f85af065e098c322866b26a2174a421c84301b2035c423865f0c8e424a461d33910b24c2c06c80d701260244461905f21121aac3df87851192197c4b7862921252326049808d01224804320896305fe16bc13185d29187035c014829910b24c2c06c93451192230c32f48c981ae00a414c93451192424a461c8c901260234048920111860bf417f832f04c619ac94993518f021eaa464c09301221914323863f11914d3e06b802905324c2c4bb88d1109a4d161459046a6831cd41ac4859a68a4d0442c48e5a66623927a8c2e91ea14d3613485d8a697136c33453498126023c2bf5345875a4d129a3d0c50d614d0e04680270032023c0ab81fc9ecf19143584f319ed63d9c0f18f30a6174d0c409930b268b0eac42a5317811a0064048802904fe0bfa985c3df1173023404882fc91031e2439b4813a62e22e49a1885911024c2c4094881a65a098c9a2813111020d141ac873b0f8e4cfa9a2c08d011e07f29a1c3ad26830ec4440533f8d2e1aaa99ec6a323911df63be86e0a6770ee486353398d2e1a4c462533784d24b6299ac4710ad14cce049808f265d4c5e98b88faa66311c4319532f89fa1602996c08d01220bfa995c02904f14ca601b806e8be317c43465327875e20c2992c6bf0cd14c8e00c9321805209fa1b0c3610fa94c7e36087c6a63313c42545311a6324c441d783ab101d4c762c4856aa637024c04791da8f4b00dc03891a30f494c66046808f262a45440fe5317875622d2988d30b10264c448a89315811a4c4e04781faa623009c06a817b2616204c046808f047607da987c7930fa94c3606b80cb06814c2e1d98880a6130c8412b829aa60f) (q (ReplayFast.packedGroup 6 0xec462b54b987622a6a176c79b0f3e1e043b492d905da1272550c3b1154152de1a483c3074952d61da8c00a7af00b401793d6a967013405c54b1865e0bf2a06d40d19cd52be67283b3162152b628581d30af952ae1369292961f0ecc58754a98a7a3a62a53c6a30c2152961a492b6a9470fd4263848ca9431a2c1d2549f809211b2a4ec3a929370e8c11081d6a93302cc17e480d901a525e1d983ab1021203640683af10fd229e9e388a6a7774eec29c53e58d46186a56bd3e507662b5aa4ac093218214541f781470065524e2c88568a4c7024c93154918ab2157451251d5812614541f791d4a91f162c745548d8f361e049a9548b823e0542a44c2731229521e016802f05ae0394249548584764a72a34c0e101c651a2a41c02f003e055aa40c3ab1b4951fe1a28358a8fb139c073547b8a0a00caa3cc1750a715156a2a8d20a8ef08e40ab5475838607eaa39d42f0b121dec3ec86aea8e30ebc55c546f8ee21e2aa36d3610add51ae12f82510bc151a616b80310925511e670944719cd519ea249411a8221f52a32c6870d0214c2a31c38328c3087c09281d6a8bf043c278545d87662c52a2dc4cb0cc151661d98b40a8af1efc3555447a88e33b2a2acd0526723492a29c3b703720e92a28c3b31665513e3cc944d8f5219a2a25c4df0cd1512634c864b0d5d511e99c8ce8a88b0ecc59b54438b664efaa20d2930cd60a8c2f5543fa87e39fa1e6c3cd07053df609d8f7ca87f192c73b543d8c92194470c543b87662d0aa1cc6490ca239e2a1bc13b027226c2a1ac6490ca23452a19c5470ab2379aa18c775118550be27b88c28d7b13dc46186910d7950b601983512857141c3465429874a0edc3e754278a0e05dc93d54258b121f3aa11c5891d8150862d991d2a83f007c13f46bd8d7a1aaaa0ed2070369506e19f8300a7d3191c73e4ae395c64fa2a0cce171c3d505e06e8032a82b49a432494138f3a1f5c35854118f82464aa07c64b25e1220e1398882a81b0ecc589540b9286174aa04c54f0aa2384a9d6c5510a7a4eb2a03c69121a5493e9279268a80b095c19082d6a80732cc1d78ac0a803153c2a8853d1bfd28ee2a38a3aa7ff0eac4cd53fd84a209fa40bc3b3102d4fee9fb93f987560ecc56c53f7956a0ebc6534ae387662b8a9fac3250cc14fce348869719414fc665683af15754fbe2a8853d19f14fb62a7855119914fae3bf879ea7d332c41d78abea7cf15442a989faa7cb2ac41d78ca2800f0c240035223844e488a9d1c69927454dce07b9372a7c7140c49946fd810a1bf297bc05d25ed4bee26192faa74f00fc9d353398c924ce2977c31d25dd4f8610e85a2a7bf04441a0523d807a48f22b8c4f90ae10ade18782b68f7300dc3dc4fbd84463ef238bc2190e2d4f7608492aa8dab088c36a4f018bea3c0219bc043066d48b6111922ca23b18d488e50d78642435a9e6d3cd27b202ea9edc3ef09194f6600e801f27af0b449eac0e509194f4e0e5857ea7a3072c9e7c57d0d160ea29e6c0d101a60b44018848ca79713449e4c32501cd25160458945217a25529e3c3b3104d4f160e59224a787093c14c486d876221b29e0c34907014efe13685d2a77b43143b053bb91a245429dcc7690f614ed61349292a7630c6c14f46d9805a006c13f40038db2000c0079234a75f093c14e53ab8d12185a9cfc68b070946060239180a40f05fc90381b6a733132c19286370cbd4e4e268937784521682148c24b05214d7e0288158a5ff2c841d78db0a58f4224849862920bd4b061d983b518094ab670b8e1d0c8e388a70bc64b0c92385a948c6a50b7618427c2c3a905e2443a3d1cf850f463ca27c2c4571f093f0601b8fc0a46717649a8866a8dab04b436a428d848a0c4c146522781fe48ca13ec25104f9489627e857ca3fb088c0ad51d78d1a44248dbc5c70065452668791178756370a840c3ed23f941be1d483ce9fd317e49b44fc584ae445a7e0c0eb258e01ba7dec4c927313eae2e4847f0c753e6e7cd8fab152209b45504fab84ca09a455d4f9b94f22a1c1388a7a8cbb04741b492268cb7196c072865c9e770b1c17d4f338c961ac43ea87410f0e0d7c33d85ea9e4716c4949864b25213c06340868704b23bce18d829a816f013c05b472d809211a403d470b8d2616c49af86aa88e715442a3892e84e7018c0308fe91f7a3c8c139847307c23bda239c45101be0334278845500c60f847cd427380c63fa47de8f231de611440328f01007211540c88273092a11cc9bb8fa71e660f7c9d793b11f5511ce139845101be03342788495032203cc22a806301be036c03280571f4e12941ef8fc11f56022c25a83e9060e1cb436187510eba11cc10485610b423f12139c451032203cc22a803900c6037c0668065004a005c2758fa71f8e108c2e785df07be3e847d582a5048a46dc36286d10e163cec13991491e653c060308fe900c64e4c7808efa9e7707ac79d470d8da61c34139500183e202e27fbc72f06753fc610280f90db91c968cf872525fd1c0e07687029fdf14343464fe99e463bcc098851d1fd215644a34fe9a4de153c9d54fe18d061a2c1c44fbda7264e7a7ccc4a709d53db625084ea9e4742041f08f229e87128486c928108413cee17480989e47019c7de8ff71e460f7c7f84f239de6019c0318fbd1f32045c0328fe902623c8c7b680db0042) (ReplayFast.packedGroup 6 0x56caaacc4dd2ab156662c59448a52f192494b54f389ba13646f75447ab664f5e02781fca6833f1494ac36b0745310e3bd94f290d74d043e9477f876e503a2d6d447039621acacc85ad0efe348466d84dd1a3a301469293d70c921614a5b8c9f18b21f5c35f866d066a2de23bfc86b288e56642d693d70aa216146668ce719da4a5467445adab3221aca2381cb296e4f5c2c28c430762316c6428c4b191a322460a84dd18b21f4c3ec87630efe16b429e822d18ca07ec28180950b0211bc24d4c598c921a743574c4390d6511c9eb9599076215442c28c5718ba310c62c92958d22192494a55c1899212329ebc1cb27ae15faa5dc2b10c5d511e43594bb288e515667085511a09511ea5d94472b325152a77c5bb2b75511eacc94bb10d653bc2a8886b288e3332a77c55119cd52eeacc94bb2b8253baae3d4a72b8b0ca414c55c18762312cae08c8cab87110c23655c1985e3212a5dc86b29760ec42a88c50ab7f0944a8054bbab321544a5d55bd871649b2addc443294d538615894e0ab73161429c55098b0a4e42a5dd5b910d652ec238950926720ec462c55b990d60ec462155b78ece1262adacccd19c2339ca23c471288d56ce0fc81fd020202eaad8c4f7219556be26e95ad8c9219a2ad5c01d0062108295ac5bb256956a623886bcab4f13dc98e55a58aa6563296bd2d70d55568ea258cc8ab431a743585507aa0e33aaaccc40d10d65664ac7559f8c92512aaccc40d10d65664a83854f2b3b0ec461f5599881a21ac2a895989be715646f9559b866a552aaccc3b10ab230c2acbc34f0745565634e8f32ab27153c6a15591868a1a5c1af558fab1e33242a78ceaab1f4fb42ac8cbaab1b28ac2a78a44a86746348978d5ea243035489054018992168a98cc08d0126032c06c93189adf5004a198d6eab1755041d142c98046098416480e6ab130ec4aa44615888e1852ac3c08f005254926b7ce630a8a37c2636c6910d2e1a4c6b7486b98da21ac208841728aa5616abe91270aba560e2ac89e8ab03137426f8cb8a25b052c896930503f955f6abe957f8ab2151467c557d999255ee2a38cbcaaf33414abbc54719dd55d62da86470c5d55ceab88d070b0e33eaab8c58b0b1233baa9fc4712a7d27be2ae854713dd55be10d81f8aadb0c64ab5c1030681515668e8d0519b611c4a2a5569874a0e9c0489540aacf278c2a48c64aacb023c04883a6944315742a385591441558e0e39524aa9331bc8d08c64aa830d3c1a88032aa6f03940698340aa030c64168511d85620e9a71cc3a3223a1a32435c86b18db13f40e58581278a132420b93da90df19249c8486baa6e38e420b859b08225404435886f29de30be238933907623222437c3b1189521ae20e8411081213ec63683b1185e11c499c954110d621bc2dd86a32a9155861a785c10d1955562389338aa035404a7c4e399c7254dea7484110a8e15742ac8a2d224e380271cce392a6e5554a77555f89ba1364703555b8d4654eaaa4d5492a75555620b83b12aa954dea7c8e398822105ca9b84e92a02556c636ce39076231b4aaec649275313749d4555b8b120ec46178471267242a4aacc4d9187930be2ac8c2ea55316d432892a925e1555e6ee9127143954ce2ae85592a66449c513555599124ce42388c4aa9cb19d41db862f0ad60ac4a724e398a8e157471c91271465554e348864b222953fe0a594feaaa30f0c1a4838927820e2c0be536b8b8216ec9b5554f8372432aaa6c5912721552e96a9192aa930d4434655478c9619a2aa2c6170c26133c2235537812654dc2648fbd0b42448607082292241550e26f93a9a752464aaa0c5892672540c63e5537a78a54daa9fc4f90b224a0aa9ec5910d5d524e87e8278a8ef13e4a4953d7a7a251dc9eb553b80660d3c8eb54c9a53e0f0ca64553989ba40b2635c3b118d554061d895009aeb1a4434b8d74aa6f105ca9ac3ef092154062ac8c3aa96b5404a5a8abeaa67151c2ac8dfaa91f1624a4755318d4a171c346552f84e209b45b0552d87662ceaa95d4d717fd54a660383b51589549e7e283a292eb16cc4ba93d8aa3b1a1c341951caa4b0ea41d2832305a1548e1368b5aaa4309c45ab551f86924d6aa8ec2950c35546e07181d6aa331a241d15517a5822b0aa5ec3b3297954561348b7aaa27014c21155118d461a32a87c79b0f0e17aaa86c5890eee1f5492f9453a8a644daa85c65127b2452c978550987623172a83c3b118b543468689352aa0b06e41d45503a7b2452ca784aa187662a82a80c3b107662a92a7fc23b03fd53f634282990c3553ee63583b11a0153e61d88c84a9ef01542124a9f87622a7aa7ac3b1158953ce3ec94f18ca21a6435754ef876231baa76c3b118d153ae13490d2a9d30ec464654e7876231c2a72c1b9074d538e09b89fca9c30d0c1d454df97ee0ed455a54dd84da2d8aa6dc3b5155953662c586aea9af0ed455e54d5876a2aeaa69c78f0f7953462d8869321a5533e3498c98a4c3178420d9260a8ef52b423c81cb27a215f434583a50646129420d82d103f651dc0119344a99b15e434654cb87623472a3bc0ab03f651dc0fe54c99f8a4f02a63cd250ca2345aa62c6a3088614c2a61c49d12fa175aa60d4b9156952fe62b83b119cd52f61d88aa88efb0fec3be53d98b6a194431653d7a7ae4f649e681cb03f607f411d8156a977)))) (q (q (ReplayFast.packedGroup 6 0x327c67c86a11a0a13e43c987770a9246844fd89f18372052c8cc49df83fa12949ed49d98b8a46da3f3c1cb07491f8e2c8856a85a30b443f385470aba15443f183b118c6277c8938c568fc70b442a8855d0fce27642d989f10d22474c1d88f8b0fc6449c5a949dda82221ba3f1d5632b0e1f8c4ea84fb24de053c38589dd20671a8c8eb4f8b8b1215742ac85470ac2310c2cd8c3313ae052c205912d0802311424881b908e2502c1ab8f8a93e30b442ae85470fce4f341d88c67224e27924f5c54718cd1f9e16885470aba15443f38cf513ee449c67347e793b240cc2c482d10d22151c2ae855113e21564ab1958720121f9c893897599be2daa3f3c9ed13d21f9c27d926f0816053c4f5840108e225d4aad89f4a013151c2b08c4f13de55f42cd823b0296102c200841303fe333c248928708e24024854503385a215749e68e39224e27f22b5c7bf0f7a1dd486294530ad538e62a38cfa99bf16cca7549f197f22fdc89389ce93b30b4466f910f1c72449c4f8855d076227624f8ce3919be449c88782d10aba27c271cccdf221e53ec1688cdf279a40cc348910f1c714c0618480fd0e5540ce8878d010b662fec34894eb16dd337e1688cdf299655e4819911da9f61a4471c503385a2337ca6595791d863a4c2d9869523a62f4271cc5b323a60ec45ab4cdf85a2313c642c3b11885313e2a393ef19bd310e2a38551189d0b462d682e1223a158462184fb26020f0c94f94b70d4e09ec0e193031c720b4407285a129d21624a1983b1190a2d8413690330c923222a19cd1d180a0b765bc82dd1a414c0627d94e90b1250cc98081b9076216246428c150b661a74a6382b107460edc35987d30fae1dd435f925f08e218a4625840b1912512c61f54c78b12549a980c3a507524c041db82b10d1e1a8c35987d307621e646428c7f0ca257daa19c4fb29d2162468e8c9f0d3a50cc0dc94c705620e8c1db86b30fa61f5c3ba86bf24be11c43148cdb1a42102cad154c78b12541aa19cd1d074a0ea498083b705621a8ca6394e4988744742b0956328664a7ca5b8fc50372070caa886a529d2162462194f90ef65622a7cc7d907623214a788c7e9887162468e8cf91a2e310c8d05433a23a53a4a1981b929f2162467c95ff076e0e8c1589506a86716241d283a9076e0ac4a1987d52a0e0ec46428c1518ca16cc27c95c8aa0f347464f85b32c2553e6b01856109f253e2a74d4e91a494476a8382e5221f561c0e5910f2a4a0ea47e2911caa0f0b84a6582e585ca31baa65c4fd2be5502e96c84710f061dcc2b653cd85c244862a8912096c72dec1d88b62a24331741d88cec85c35814a8382e1191a301464285b3279a1a2c1a48c15224231bc27b95c90eee1e6c3ea940b1911448664285b3191a072caf988250b021614890859708de532c1d382b12a4f452c64454cb90ee21cc1db83c5225e039c3e9911b047a1d8c62581fb012a12729e6cc85191a4f3463784f70b12532c0dc95a70eee1de43bd879d0fb2154c95489e318fe572460a83c307161a94a9355c9868a1a743c954cba96e0e9460a83b7068a1a74987912ea79b21dc0e583a9221e54947e295d7223b072c1d4825f00620e941e392db0a06165c2c082c922361232170d507279a0d241a1868b2c220ec468e8c9f0b661a741708d0509ee1e4c3bb879b0faa502c69042e19a3a16cc0e595f3104a16042c291210b2e11bc88e82e119b5447645888b52236039c69083c5223a452a9e6d507279a532cb0885b32b920ec4a5b81b9253e0ac468295a70ef21e7431786491a415726b0883b1193e34142c495c90372569c3bd87d918b23482ae4c5890b660ea41589612a79b5844a6585b30762072c1d48fc52a4a443cac396152b9208ec29e81fb19f24f348ed5615839652dc64f83a904be0ac41d283c722360b2423c93d30b0a584e8a58d20ac230ec4692560f84e23412b06c5050b8a544216ec64905b9582e2c495a7232244ba8a5c64918b2452c3175609876233c2b03cc530762338ab02c5ad0c6731dc1d88d0e85db11c43d042e587623412170c2ed0c660b84172548da91a57da392c3050e49580e1d88c64a9f3580c2d994f8ac070ec4aa48c152bf61ddab00c3b119d5530e1588632a68f4d1c3d342e585ca530aa93c3492a4e4f02affc69b09f2164496886b2aac700b4ab155fd816207faa6ec27129b954861369520abf70d14350879285bb09a496c935105b922061ac8881277d53b6a768cfc98f331e41d88d10aae345cc96c5515a9ba0ec4a8a54dda9ba301a62fcc5f076255c2a72d5f722961ad2951d2a30c5d19d633a856aa81716242d986490d6a539435742dd8b6619ac16e82e7281657da747c5890b163a3aafccec723423aa262fc58918bd29262c4858b1491504ea0995f78b6618baafac6471a314c069809524abe7072c412858122425002af8c47d2a8157be13489b4abdb4d4433855eb8b6a1a7c32395e9851617aa0d0c19d034207e2a3ec4cb0efa124a272c4e528f9579e9b0862cabcb00c4286532f83964cba24cc4710931578e29a8537099a1682ae4c01d005a5722af0c4db0931577e0fc81fb0096055aaeec3290375576e02a8278abb3034c2d155d78a7a31926f8c55b1be11676268859cabab038c27755d38c96566aae8c3350cd5573e282868cab9b1924aa555cb8f32431495455c982ae) (ReplayFast.packedGroup 6 0x5ace28b84730a7a24e2791c6991e454dce2579372a46b061491a53a781de4e9a91ec0ed24791c5e08e8716a76f11949db5165831245928afc05d22bd1bae02d86ea801b016c0065235840a59423d7c18b26e6115437887af0026001491a52f9810e4be28cac33f067a039a697d1951a5d5ac6022807aad5f1e142ec56ad8c8a19a2b55c05308415aa60879186ad4f15442ac8decad4b0c0417f833d05ad5a8e2c4912ead430bc41e883a6a83702a4a0d569f809201fab4ec0e101c61982b4dc63d21ae186ab4cd65d06815a5e04780930b015a560bb85372c7e14d2b49c17707095876b09961cad231a14af15673aa8200cc0a181c70a0e59cab47c0ff017508e606782392ccd001e0778006ad1b05c40da541781ae505ab45c5590aba1fc2b44c6890d020e0ab43c6f90d895a16305868cad0715ec2c092310446039a6abc6a50c2d34de69b8d56ac571a94860962aad0313f4280913aacff170413a85e0a8d751ac16b567d842e44eab3dc1ff03f6047c9655679869a44eaac6c5892b1959de1d58d88ac734c6cb1c56758066071cab4567382de04bab38c349227159be047913b01b600cab36c1c7025d573e35395ceacd70eacb1153838ab22d9a7b5cf6b1dfe4e0c7785669885a3aaaa15c3ab1b354166351942aa02b023c04883a89ea341647a89014accf44ec0fd566584520e92b31d61326b159868ed857f2cbf130c2d154e9839253a29acc50326b118568db8614acbb0c6418f863cacb7087c0be56198b7a178402a961890d70d144355659843e04940bd5657844244ea922c02d248959561d8958eac471544b11517d875a45f2b29cd05075636e2b28c11702c9593e2a88a0aac9b0c8c16b42b98c520ae2b25c3fb091559261c28381044a05f269bc5591a6d55e6359912f2af1591e0ba913924f25916193829aac8750042c0564186561992b1fc4cd089158f629c8d6eac77122493347c98f920dfab1cc0332c6b142c0e496352c6f57042c056358af615f424681c921fd58ce07396318b3207142be4d379a6e15446a1562f973e56a45cb562d8d4a58aeb09868cac53162c6d75627807201c2b12c3ad17254df608b82050db93c467888f0726fa4042b11c5591afd58861c2961f82521a32b0ec6a72855586e2a88c30ac3316f432091ab0bc1584e1a59612a373013c8dc4c3f987e585e2a78c5aac2b05b40d756098b1231ba788d6091e21584e1a68032ac23130c27555a586520a6a199c5510aba287a18ac315066556362c58e909be356946f8958cac130aa41518f0aac0f3c748349605854e411ab01c6a70a0e0d343464b7f8b122dfaaf9d0c10066051c28a55f19b12568e1d58cc8aafb16149e74df3aafa15446f95481a90233aa115c173045508ce119822aa2731a9c89c5525aa4a369aac9c0b5095156260ba837eab0f1a2c1c04d57ab26355aabece290a9e3a22abcc6991ad9558e2aa8d80aab7296c2c38a529e2340e49be8f10aa930d4c884400380be000aa93c05302ad54961d58cecaa0f07142c0527b82f249eaa7dc12102461a324efc69113bd53e609181fca9d702a40fd449b89b6126aa74c50b0af9532e1d58dd4a98f0eac5c954bf8516323aa19ccd9282313646634ddf89be557c6ef486b90d61ac29e7d41127214dee2de82c70c7a19042658093279a50cc34293cf297e0b1c2de86410c7a132c9e694330d0a024c05a841b109a11fc17f954121ca177c9bd520d878a48329e7d3cd03964f3c1d3938721ed52fe163949f8b7a190431e945389964b22a26c1c3074d50ce04983a90746070c0e583c501ce0094245940b87b221329e6c0a9067e0bf29c4c64922294d8618c834098c7318c94552d1a3a62eea943c3b1198d46de3518612a33314dc9098530a03b10640e5901ca25b11b4a4f9154a23b1644437485b8762216a887c1cb0b0140961748fc0a03b1a2c99995f10b01402680a90250c5240727c5c3ed089539762d9862c98e30ec45b74c63a54e57da525c6a50c2527c63c2944c93bf1a6c34e8d5e92ff30cc4bac3b1197916b634d859109f24b4435742dd89ee13e473142d18b5a25d416e82d112fe449c3fc497f8b5a0b7416885472c1231823c9c5470f2525d616e82d10b5a1f923fcc55d13b60ec44f947e58aa2581a3c9c55d14950b862a885471cb90b762d6863305a30b441a8834f0d160b7417085150296053c3c995330aba10043fc87fb2a811e4e4c1897f14de00cc2ad84011c410b8616e82e10aa252fa16ec2d106a20d3c342868b05ba1e4c4ba89f1224e15642ae93890a2a053c1d887e513be274a4f8c97505ba16cc2a883b118ba1a448e98b5292eb1e4c16e82d106a20d3c342868b12ea449c2ae87e913e1315e202803292eb0b744ba8c2f8aa22fda4bac2dd0aa233b4348897493e3449c2ac855d271214544f4814f13bf1004019479385ba0b4434595f313be0ec43c9911d18e1277e168868b2be655cc16e90092af11e4e2a38f8b18cd15b631693610ad90b7616e879305c20b441a483b1182a31bc64685890d3a277c6178c4a93bf102c6449297187d0b7660282dd1a491e4e3c982e105a20d3c34593c5039616042cb89df029e27c41d88873292927c645894948f270b842d982d106920d0c34595f318ae30546328c6f0d4213e43c987770a9255244f889e298af0b441a183490b660b8434595f30762)) (q (ReplayFast.packedGroup 6 0x1762b43c48127a54c7e1dc869700d64c7c8c9566589a2132491c565b84465992789c5032c9501ae145806a9e13596c7898f08acb7596c15382a52035596e80982a920753f2e105820f1f95561e1518f0caa93093c91f553989f6528635381750a6d52262c49390a89f010cb47544198462fc41368b4ca0ef188483b53ad89f624ca99ac4f926694e860ba81b28c5f19243175385a99a0ea2961c05302a13f46268904c9e734b0c7e88f389fef1c4c7fb530f823e048c2be53018c961a6488a52cf81220c94b5452c383d63ce290cc6832b0d473e12783792585470e28e9234a37b03ac03950b1840e03ec371504fa04641a415190468ceb162486287730cea1aba7a0d04f213a179c8584f399e82078479c4fd183ca3f428cfcbd716f209c45b0517b84ca09a46875173ad7e19c2386c03f05d21c349d3498f8076263a852c03b00e141361958660a053065c9c24ffb8056108a7f6c03701313e9e08d81649f4753ec0a84fa1a6060b3a79bc221073e45d2787c4c925913bee2b081d695df0b7c182833a93ab17d4346498f855201ba4c4c45b210125ce1f484b5086925a601b8070929b12fc9ed4947875630a249fc22303a924e61bc836d07c924be04480871e6d1c8612382db0e412496018802f2a91246657d858915dd245612b83210531243e9e1804701a24552486c1252cb524260228156889f131c1fa844e920316042be88f787de570244fc05b00ba0d8a00ac363113e016c00a48ed89021602327c64f0b1a1aba474c329053d236e2be858109920fbc9069568919b05d40da428180aa473c14048bd8b8a111430b48b18d0e15f42c083fd2b81227e1af83630422059244dd30f0d65224e264848a911b1a2c3428534910715742a889d490e7316c2a989e290cf192c99d48638c9227c496c485b89b6212e33493510ba120b635285c30c25208e10a84b1246d207e25882152601206611b881787960f92400c7950fad1fd6244857a8e47141c29b45e9a81e45cc9494395871608ec1f2424b8c921a442da9193218e4f3cacd87bf0f8a08543cc87950d7e18bc2f4805f0722092a126c395049a1c8c8cf47f381fa12c439547df8b661e243ce94410ba51f76a27862c8fb70154931474b80c655a409280328e17179c84146c18f0a1db42ec861986ae14421b0c69d06c244ba239c7b3098214c2218c2cb057e0b42217c0fd23850b4e02c91bc8513180490c4287807204640f080f3037a5a1c038427381220c84073425f896a0fa4219416188b647fa06fc119040606f206dc2d3059e097c31d40cd8c6e4fd202bc5bd0c79008e2e19256802f005c02b806300c2151c2ae88930fea06bc1d9823b1031005e06680df01b6168c4a3858b291222c429e893900ce018c00b8023082225a4425827f04da40a428e8fa2819b263c2a3894c8193072ca50405780ae5acc02b892f01be036c2d193ac80af015c44989470aba033202bc0c90a8e015c2a488008193151c458406981921d2c034415f9f6a3fec78d406987560efa010c46f0c75001603480050042151c34184730aba1fd489293a0819b03343fa40dd8c6e1232066c14b274101ae1a3835e80d3008400285471125008601088b0804b03cc118917b00e1008600280212d66251a010c02100c6018401288010366015e0a58618804b00142a489468043001413989151096009402b802101be03340338061081613bc23640579312251c06f80cd00ce0194205892509de137428e904c804326240028273122a212c01289470fbe037c06e80db00ce018402b86c1119a1a941c589731002168c4c780210cc6192c143828902be05848528f2d085e10c403580688d83262406f80db019a005c011828b12e6187420585a3004225a413f892509de09b4a9c402581be0334032806300c2005c011840b124a262427784dd1df63e9c20882a504fe3e82010c98f0b16251a002c005004222c4342868301be036c012948908164b3c2d083b110e60eac1d988f70d8220b2010c0050d461a1434180df01b6009401082730e16243420592cf0b420ec443383ab076623b436088228e170014351802104e61f6c35388bd0d46037c066870b09d6216c139890112321f7406f80dd00ca018402b82d90cc6243c32584dd218e552c9e790531e560ef41dd82a701ea1634395470b84e6105c38589088fb7037c06d840b259e1684208870b0d0a1a0c06f802507560ec41d988e910c6207c360c1cb221e0ea4163848c8043227c44184110e16226a002c00511621544446400581be036c96785a1000a1b0401085510fe500863ed92cf0b0a1a1403180610042005c0d781590aa224fc3e783ab076e1f9c46d47db8aa21fcc11d88168d831574002c939000a1b042a988008d83018c03081af04761862002c6a7119a0d143518973131e4b3c2c285170d1e008400b815902ae077c11d818310960a2c787800506c61b043ed944913113c3e4b9898f01be037403280611312198c3258f0e800b09cc4b9898f01be037403280051312198c3258fec800b03cc10282310e0a1b1c3778071000a0592b5fd2d30d555af60c381851e095aee78585e71e2d5ae629087aead6f0d244505441abee098c15882fa8e4b16c43e987d50fae1e143c386bf288112de92b82c72a31092e325869310fa16d431795472a9612dc2f5824b01fa1c92b5ac69521a1) (q (ReplayFast.packedGroup 6 0x28be7478ec6804b009408f837f145e3be60ed834907061a94bbe4a2f804a014c01281ef07ca07cc08f837f06365a2477c8341019e28ba77cc0652e360a549314a3b808a3bc40f7910d07c900960128a3b1de30dfc77883e502125df48aa86a50036076c1a483829de3085cb474a3b804a0dfcb448a3b1dd7478c0ff4a1f8c02291429e8a5086434a7c12bc3830642095c352829a804b00949ec86a724f214d41a4834d0d7b088c89d4025a1b2009435e90e308da1e8c5108a2a8d7b436425293d90a2a00942378eeb1de20e0c352844f08da1e8c5168a2314561af450f4ef186920d341f181ff03b53baeb44837f07ca28ee10b8a2f89261a941c18035869259e2012c37f2d1200941c186a5006a085c24947038e063d8c0ca8ef88e07063c0c48ef08c03154451d45f5945e154451c4493a6124a7c89d802d005e0a6cad280e50c7a124a01ad68906fe0f9418d930905364a7c01680312276038cbb38f01092500962fa845101260dfc03293d906960d241a6913b03b6038406780e30402088c10b81df07ca18041a0927b05b20fbcb09848b006a02c424a929d22c63bfc52480251e8a1e9478140258e06009477545f586fe01942fa8349069a44ec071862507de024cb09841b09154f66341868b07053f36ad2863c9f234f642da950e9e5b3f3479681871f215df6984929f03b6076401680e1053517d62fa86228f870c2c3e145f58d4a0e0c48683810bea4d6c6f8484b8b62212aadbc4712b6e4cd2814c11121d53bfe8148efe8fc713e43f1577b891218ea480d25512015de60e383a905ea07dabbbd67f10915dd6166884890735b1c17d864510715dce0a1929caee31a8c34188ed24ca0714bb85401904a50048875771acca168aa00d65b28015dbe11485a2aedb0b1c320576b8066172c166976989021902976c6890d020e0282dc32b25d9405e80b905b05c6406a80bc2e905be405abb3c65b0cc6132c3205765811a5d92b5cc0f32d715d960589674aec711ec91c5761894a4c12bafc0d105315d7612792baaeb70fb422357598066100c13f5757922a450417f407388aa01cabaac25905355d4e02391aaaea312bc102818d08a61474ba8800f2e315d460c68453040a1474006574f898a13c27cbc3ed1f2d461e25084e8a20304448c349d58bfe2752307c6070c1e1a320b5c16b2202097aba6c34d024a0de41d256858c0a5a12ba5c11109e154761a5951d2a61461e18f9186ae9303cc0cb807085730c4415c400d801a10caba3c0e3019e13c2ba2d30305ad263e07a898e8c03180414d57438dea1d6c21b5741844a0602b9fc2112e615cf608691d0ae7701941bb868d221204a4860850c886b0fa421a57398092455218ac4b906295cde250848cac3f049cb0f4f6d897e3db2b9ac0610212039ab99c20706121d72b98c089061e45aa95dd10925755cbe268866080e703dc039572d88be5a82979c12525e52536250894cae5704a4b1645f18bee17c27cbc45d1fd13ce605481fe82b71454892815a9be337c4199c559066526864d08551135d3cc679c8f309dff3bfc0c78f9698bb32342a88c5c9ec3063c0ca81971ec15ca61d58c1a90e7220c4395727a86e291ab92d61324f105a6102851d02d11bae04486eaae4307d4b90572380aa109a3d2c0eb0f495c860258158ae3f014c0ac571d96e60eac5c6571ba6124c1c17f57198dba00340098432ae2f408c82382a51e39538e1d4822107452c464d48b1102722af2a1bd43729c62b12b8ac6890c6a41bab89c2631e755c462d0970901cd075609581d4ad43012403e530b8212020242ac4fb2a21203e047838b2d424c2a405c80f0766202a407c855101d24c62a885471261255eb7c895690ab0ed442a480b8762202a390c0fd0e41579e23895e70ad11bae18786eaae1f22e413c53ab8d0a1a243084fafa41618fa4b8cff503163eba4b7c40d2631254e34293aa923f25c44b7897912a6555448f520f8122023c907570d8126024432057098126023cb84857eae170354b85931b0b455c2e06c80d50b4142c63ad90b0ae13024c06c80d5011e4772acdc6492b355c1e018802f06a55afe2dd96beabf713e423895fb0f3618b2b82c14502de06ca49fc02f0a12160449f857a919312a423788c8ae0708ec0a5929cae035bfc161958aadff00cc0e99568a03b072c80e81fb07b60e92b7ec35125955bee2de802f058e0d4492b92010752132c0e9848aadf302440499200adef0b1c79d96f585fe040c05c4f01a6123c0431e56f3865618f2b78c4dd14715bbe23d863aaddb077c8a956eb922a46dab74c11702cd5b9e59b826d151d5b961368a8c92fb127c4be85d8adc709a45fb56e1839652dab6fc4dd093d5b763229256a383470412f56db81fa0ceab6cc35729a15b5e163929eadab4e8ca24842b0b0a14c28a6d14d0ba10a3e183828eada7129c920515381e2097c24b9152ada30844b2856cf821a0c02a04d4091ce55b36a048de8ad97157451f56c993f609c4530555b962e04e45614a499492556aa36c6a5071115b62b6847121aa19e4a36456d88e215b28dbd1b727ca110c3125571aae24a2ab63c5c30c7957a634f95e8ad8b411c7db835d20fd4b5e2da864725ad5b0e23792388fbf0cbc3ef56c18c7a5afe48a861aad670b0c1d451f5803a47d205ec04b01795a3e0838240ac3b587401955edabda) (ReplayFast.packedGroup 6 0x43ec84084a8899f18ec32084cf2791347608092409a37116c8fc4d1389f6449c7e94d0b82024002680c051226133d61058fa699cf0bdcab54cd785be3fb2662c04f07de12942114c9b8aee43e255fc683273d27de0a7814713b10c9e193829e91530fb48a748a59a3a22942a38cf4914b34742ae89f72eaa339c27d88a51936342c49948a5aeaa339c27d9783198a34742ae89f70826449c68d840b19ae137445288a90d2e347c68594c51a26192caa98c0d0b120edc55f8ae31a02496c1f79700af1b1884bc5c40d0c4501ae34f806aaf1311bc3d0549987425264aa05787a94615ea685c5851a3e1a4468585471a3950a627e91249a1750a46858d1d0ab21544662841119cd5e161a4868cad830a5cb97542999ea346cb608d132eaa339ca148cc52f07156468e54299a3e102c66b84dd222a1914a1487bf23263472a14c4430d4613ec29b8227114a22a43c29429224e14542098401028e479c2ec95f313b2584c13193032edf0a54130542988861a8c27d8537044e347c45288a915c65dbc2d0946101ca52dc0dd93e50d1250a468e576fa502047420984012a755d562a88d1cad83347c9aed4490b624d743e956718cf60d7ab19c64b0e4a5122b04d46107494b5696a86aaab73111c31287a2a727192c8635347acf60c02279c6b109e619b2960c4430d4632c627d8530980316c4af44abf98020eb41da8cb105a22afa919c3eb217e0e8a8e4d1c91dbe194477151c98c92192c76e4fff9dc23ba43238ee692e325c478a4fb99ffe3ee40c58f1e9fef0a8c17480ef1fed45fe35185369e6716d432885ea98ab5a0c24396329863049c1a949f18c9227c49a94c2b8c8218ec1928662981b4d1c3344aa98c96212a54dc08922fd21c6922935e8e3316eca88466f8a6e04748cc458d859a098226bc383070a0c9cbaa43eb864e0a820cec4fb24de014c211802f07e60fb42988537044e06740bd865d26b50a1662e82850aa2135c2c68c0d0cde30741dc83eb0b4a1f3a337c2850aa216346068c5d272630c462184d707d616945fb83b3279e2a6c322864b05a231542e186a308865b022c6c2850aa2310c439838b17ee0eac60e84e187860d2493643eb8d2e45ca142cc5b187e135c60283eb0c3a2d8463b826d0b1a14f463284430d46301496083ab155230ac16885c30c360a1413696af0e320aaa1f5cc5d18fe301462d853d18ca30fc26b93930d32192c4388c15068a2d841458f3307760fac270866f0f561e9c3a08787218a0d8c2f7944902ba10acadc4871980a21c462d458d8c8a48ca26bc4d70aa230144398c3f0a7a31942c68c15071605d4353887123924f641e186e290e321cc1c585510a7a319443896710dc521c62a89309253e1b8e1d58c2a8b1b4e4c26b8551187e2d8419c833118ba0fae2a88c0507d64b041d58aa905a230aa1f5c5510a7a31942c685852c12140c1f594c518fd16362a88c050d3a15445b0835b0a7a31941f58c7f0d46187422185c318ee09b4b5787d30d5e1914b6043eb8d3a2d8443888750bc6192c31083eb222a103451d43eb8c960a2c34e858f0b1a169437186690eb61eac3c385ef2bd20fac2195591868e1ed29f1c50324c93be63d587872bd1135e1978b5306720cc45a9939318b621cc6218ef918aa2fdc26b8c0d18ba315434986ab0f7a431432593cf291216149f18c5089af316c34986ab0f7a1cf43e286bf0f2a0a2c1a2959106c6084426b864b18b9135e62d86930aba151c42f85ef2e32135c3344ef9a72630c430e8c5318b621cc5fb83b307562a6c60e8ef916a609b460696178d2e4b729c9c5592c2d3d9e2d786731ece18f2989d2ed0c2546d68da827a8dab0cac11481fb0daa0f3c0e593928dab134436a976e8f5b1eb435a522b87562e425c5c3ab17151b560fd81ff023e0f0cb2b97832626023c35386d5240a48ac9ac8373117a014cb3146d58d4e07ec1e186d5240a17e42f883750a6d532ea658d20af070cac11481fb09a246142d181cb079e1a9c9c347af895e1eba989d31321ed0a1e0c88286af030d341a588488e9f398c2e6911f0e9d5dfe2fd88e89623025416f8f5087ef0fdc2234a3f805a00c4ad59261084927d65888a3f026e04ec4fa4a3f947e04d4672577d8c9257daba9c2f12ea55c1625f848aad9707ec02581f8ad1f014402681fca8f7048ca3d549d858e5bec9bd949c84b310ec35384fb0826117cb099705227209640195689823e075ab3cc11f042e075aaafc1012a1f012c05c53558766332a722c3b31a0d377e6ef955f1c894c9632082ff09964d92974c031059e0b541928faaa2c7172cbb45017858e0bfa7b1c4dd0cd13d4e3c2873526aa174a7a5d057206a0a947974f45a96e4a7c1e1812526120e221e6c17106920f325e8c26d17a13c0e28284450a6d3c0626d93249df30f0c1ca4ef188864de2775cfc528d9398e017801f02a12c5658a813702722b0258acb15026a33a251dcc8909ba312a01ac55d0069124e25f84a3091d0c862a896ca85b7024c26492e88383405c7aa8f4b05b63d4a01ac5490aa6398a012c37f004a28ec38181c106420c6c0849155003a0a6c3528383069200d40ed82171dd50c860e0837f07ca085c01a8321227507061a683830d4a28ec012870306fe5a2477881c109253b1e2c38ea894773b1c0f7802514763bfa746c58b1d193b1e08f8ef906fd))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc2019753063601841c581b102da1f6c87f920a82cf3efcbf29082818f030422f90df08a2093c0638167122a450414c890f22864ebc194818302d24014877908282d3178c02d836f095e05a428e843722d21b747bb8f7906fa3e0a36ed6d1200643bc83f436f9f1e426485b851d2da212f4ba141678182117c86f8451008e093c030835b02ce3e3c84f81890a3a5ba413f86f5080610343ad825f2156024c93197912e9a5f44948805727aa0a6a0b3c35b08be1144127804700c20dbc779930905365914ad280d701a203948aa818304fe100c20680571092123408a8167214e41c48309095096603f410886ea82cf059c257805b0dea1bbc3ad851d04be418c839909706fb03f4b9f436f88a2178c1b7837d02d31bd43ad816886fb5f9c302835b018e0304023824f00c20df436e92e5030609fc7a3851d2dd13d1e31c8f688dbb3dbc08b818902cf14740b3437d8a3a45c21b7d7e70c0a0a5c2f1835b018e030422f8451008e093c03090051f0e041c877818904fe100c206837d0c723f74367820b22b61bd43ad836e8d9f024c265848b2f2201921b7c1170312018432085a5214613447e8821d248e0dbc0788f5a8c73100c0478849025a58b21bec6a502ba0244bc8838321ee1694851436f82d2418484a909d095a1baa0b4c4af237d031e2d582050182117c86f824f1f1e427c0c281170a3a031c48a91410532419483a83030652022407c86dd097a42da063d0df08a2117c84f851d01823e3c8e186f50eb6097c855822d02ba011c030835b018e47648aa91e301a23d7497e86cf0d4a0b64be086391f89031e1279263069a0fbc13f81b10bba10341b7974d2fa21a3402b850b2a69030686f8fd50182031c0b481a9211905a6091834d049e011c8aa80d1201e4bf2063c5ab1e8d0306030824f0fb60df47ea835b1e8e117c86f8451008e45e4bac80d725fa178c060909f215612d40b440c1818247bc1be8f4708be557c84140c181ae4bf42f1808d011e011c8aa818306fa3f541ad8f4708be437c22880c702d2427c06082d9230105a68df87590de205a28dfc51d086d03060608f5b213a3f7424b81e3237e027a8bcc047049e01840659758a01f4ad413f437d9faa01848078079023a0ddc1be80cb2eb9403e7a38fd521be093c0308fb7201e48fc8f792fd06de0d9c2dd80cb29f65d72807c0d100f25e7a7eac7cd2282243c8a181a907c93d1e3e68f4703523ff27a3c45f0f9a401486f900b095e011c127806123b2243c8aa91e31fe60d6c06580d101d23d1c97e80852eb204541a6811d023e048c7ce8fd52d0a1474105900f061645e2bf3d7e723995fa6023827e82d714740b551cd808e4732bf3c45f25215f960d1836d121d5f8e80790050bce3faabf0c5bd2fbf5e7461552d78d264b5abeed76d0996495abedc04d04fd5c4e1979712afb30ebc1d58ac2afaf3984753853d1d095f5674b858b1db15f4e2e582c50c795e1e16382fca8cb1a1cbc3946480cb0194019829b0532142c95a57d189965694964850b2d095f3e30e929081bb132c06e574d8126245498486a52c2618e4a0284912e9a074c285812ea79702449e541d584420e740ea57cd8b12161c700579f8b563f1a87ad79f21e95f2e2d385a520155d7ebaf807c952b0ecc1d88a94af9309a41368c06af8f050c0fb57c5a1261c2c82357c3962a26b409d89f8af8341947ae82df20e95efe2a98e888c870364243857f0b0243dc3438642af7b1a1c31d57bb81c2033c1a0406f807203cc0c8806eaf730224182916aaf6f145c510854914552df65c0855116f93ffe8e48ffe8ebf4e2c3af825eaf6b0b1c02b57b3944229442ad8dfe816f02dc25457b1890248e2bc5d78b24a95ebe07786dcaf5b137433857aba4de54e41f6956aaf53041c8e357a7ac2600cc2e5935a9ff700647fd57a58d261aaabd1c61d27392c662a88b18ae4f16d4af454378996122a776c18d1dd904d6a1b9727163204d467657a182ee04babcfd63f27355e7632c9238a2b3035cb099158a3cb01542ef91e4ae4b444cb8f51598d4e4564b92532981d64ca2bc1c4b922f104de09b978313cd04de09a8137194d556ebce955b026e04d4675579d948a26bc09d89faaf37192c7b15799a18a4bc2bcbcf6f2d7a3e72bcac68909ad5e4e2a88d8caf230d34424578f8aa63a12bc1d78315b204e44cd5783827604d450557558b0a05741b0575182de4e6aba7c313061e40daba0c6850a6d500e342868b2e892b96a0183ab07662b92b69c55919215a0e0939740a31b0ee48c65679877244bab1accf1075636aab10d62119520ebc55b562187660eac56d5587875634126b0c6970d223582350c9df0d4235eaabcc6950d223a4aab6d58d1d9155ae0a2814d00653cce34c8f329e8b0d347a2428784060a1a300c55d0c01557e07d975082d306340b454d98d36536249fc47d127d2bbe0778aeeaaa70aa4ac3442f896610ba800c02d2001001e1068006a71712d49c5553182225d3a9e4c2f32ad925a60758968a37b00dc8de48bd8d4622f2066c4cb0199037e0f080de84e701941394819871620629cfc1f52abd4dae0f79678925f021449741dd843e07728fcc1052da50b261a782c8a2cb045c8b2514f8a065a0a898d1372af142061a69620a003006cb1a431580ba0c527f6c5bf26d53f4e1a595309f4f37d42c58e0a9a3f) (ReplayFast.packedGroup 6 0x30f25f9c3b315d52ac61d98af0952f2a5c1d983b517e52a5e55883b1152d00160028f5a921f001448753cb800a4f2a333c0050ccd0806002820082d700140b54435800a10d250fc005143d57ce00297aaabcb0014bd34d01800a3402ab5c0052ad5190e0028642a2b300148ac44cf800a133aaeec0052eed27de00289f698ab001462a5499800a526212cc00504b156560029774ab170014bc042db800a0b6a51fc005147d51ee002947a93b300144ec5033800a40caab4c0052ec945860029160a577001495d47db800a1f6a880c0052201416e002905a98af001462b5561800a5c02aa0c0052c5954ee00296fea03b001480e525d800a4972a8cc0052e2150b6002942ca59f001496754f9800a562a8cac005232953ae00296a891b7001446d4473800a11caa6ac0052c7152560029674a8fb0014b39514f800a453a931c00524c54f5e0029662a41b001490653d5800a57ca9d9c0052c25139600284e4a70f0014aa05345800a55a2983c0052a7549860029260a3ab00148ea52ef800a52528ebc00523ad21260028848a5d700149a24731800a1cc2966c00525d54b1600292c4a57b00149775247800a491a921c00524851ece00287b2a1ef001487b40e7800a039a019c0050065430600290c0a5572be41d98cc88f231e643c851ef921a0e0a8e7c60924ad2bce66183b315e545d68ba857ea39b09b45c151c38cf2174211cc0ab047146fe2e1969aa303038406783411031306660c83ad07562fca60ccc190762328a8bcc0b505fd1f7e35f87df0cd5456e1d588a4a28300b4af250b387563302838c405083241c2858c2c72a325db2064c0c9221d428e345910ea12f425c1cf88eca13b13448ee509789025da431f85c324093cde93296870d0e3cda84ac1cb074d3cde24097691e6e15fa839c6230bc11fd6002816b0fea00ca838c005084623b40e9976aa0d318243465065a66622c4304c0050c11418e1d98aeca0c35edcbd9500f838e5f1a802c2c3016a0fc4002967500660e7ca7c46d7800a4f4441282c302d50adeb3e81fe807f00fc171824701321b5c15b4a4b852a292a7eec11d02f93f56b0f817c9fa357243ea4fcf8d165d027e5c3d507113f0e1c683e49f7f0a2caca4fbb895e10ca7d6c56109153ea63108f0880cf1a4c32392d480c713545544017816a0c02002c00500ce018c00b93870a7102fe05f80709f43191c3344f95a71a1a1c9324f87847a53aa7adc68b02d63d1e16683a89e7b014c9eb4f35954253545fe4e9789fa430a6cbcaa70766300a30bc6890d0a1a2c30b95dd275535f631d8641064a3e82191c323280535866b08d7d09ba361a6b0c4d909be365a50fd5612859243ea7d85131a011d562e0824f0bc11bd684790830976420c7fe908d1f6e5ae478e4045808a01f2375c4c109e11b761d58c1c8d9f43ec91c46058b123aca1b9d00d0b5642ca032c1f705a244ea030d39d0849003e0308047049e019403e975f0196034406992fd001e181c1f69613086a111a007c061008e093c032975f00fa032c06892fd001e1814874827f0d9e1a94bd486dd06e6487a36ec061008e093c032975f00fa032c06892fd001e1814874810b04fe1a9413c8337080e584c10084a928fa18dc17e46cf881258aa1b9c36706e60f92063c3ab1979003e023806500fa093c06892fd2ebe4af4063400dae32003c00646678d4e14dc9cd868b086918e67688e971d624cd472544378d2a358221ad5cf2c3900d601a8a1e86df3b6c76b8ed326723aca100c68d02d7142c284803282d315445dd406588d201920b3c41104fd031e127929104fd0306105816a80cb437c06380651f8e437cbf2908c80cb011c127827f086e0ca49e1824f2b4a18142f1860b02d20dbc228845f0182031c0b384af008e0184201840d04020244bc888492c06019431c973b1eca3f0c7d68f95086a03f43aa86d10c523cd417a944e8c5300f40f292cc84031044201824f086e56942f1816906de114422f80c1018e059c2578201011e02343148f651f863eb47d48f951e6a10d407e803d05be07949d987548c53011c0659155004e0ca49e1824f2b4a178c8c491cf2fca05d41bb96850a1a158482f86671fe641cc83680fb061e18a2333c0fd060a4224314c08d0106023c257805f086a1d548b4875722d64e2c24b8f59041a3cf2100c403086e0ca49e1824f2b4a18140b4836f08be031c0b3804700c25e44424972b1092100cad286050bc60ca4257805f08a23f0c7d68fa92c06019431c808b086a03f41828f9522d245ac100859d1f9510de0b4836f018e011c1278061086e5f9c984829b01ae03448aa827f0bba104402b88492c0605b47e18fad1f9e3ea431486671dc63a842a08e7e886f05a41b7845108be031c0b3824f275e10dc22f804704fe177420894a720d2424c33397d6886f4ebc2f1824f05320c0c8a184af00be43bcbf28f9d1f863eec04590b108690dbe127804706de10dc48a829901ca09fc1bec3ef06f910de1f7824f008e5f9c984829b01ca09fc1bec40d00ae12321b7c3ef008e0184127926301260ca49e196132fa210348e64169849e011c030930722820c6c13f97e7080610343678047018e4504060824f04fe1044206840302124aac98397e70c0a0bdc22f806102d20f741eb918927b23cd47e1962d22fe125c498892882d34504023824f23b2)) (q (ReplayFast.packedGroup 6 0x607c53c83b114f5607e1d983b5169528f62ae8a3ca533449cc0d517da2fa4a62c0ed81d075a0eac5f7581d98120ec4647581b8d46110c27d866f24dd60669c387e6b02f14148cc58158aa23562c09c229044a14e2c08cc23195a0eb45fe51cb8d46110c8e5580f876a0ebc5f84ef18d463bc2a6dc3b129b55dd6bba82fab01b5fc4bf9580b82020bf2c04d12520c153ce43792690b0a53cac03d8050762251a698cc9d075634c2c02cc03075a32cac01c4052ff355ac9374d9798260eb46984ac19b2e5fe41da8ac0839f05ac0e7858098470eac1d88c22afd75fac5b34b5996b20ec45b84a8796e20ecc543580188124f52bc8d3092f2102b605684a8afff491489f82790a1a43f2bfec04d00a207fa9bcc5bb26f20fb4aa255cf80664974ae757fb8a0e5a52bfcc3b11b2d5fde9ac85c129a95fd61a492a8afe72ffc1d683b5195e0b4455e57f187620eac1d98c2505a22a8abf7c5510aba290abf6c3b10756365c1688c28afd70ec45a757e787562e1abf2c1232a4d48ae9158b76afb703449205791af220a6abebc3b315155f4606880e509dd2ed62a88bb4af8f10242dd841d2e215f065c383ad16a55edeb4a8150af6716f4b014fcda6123f32bd5d1ad03f936a61d58da8af5332041d88d18af4f05dc1c4579f85364bb2bc8c31b05f505c61c583cb02e20dfabc0c5471b3958560a19614aeef117c00793789ccb151c73256958d4e5a52bbad4b305f95dae20e925ca4c3101c930576582da135a87ac5bf21e9447e88f9602aebf47bc9404a3d8aa228f2baec40127a9373664083ad1b995d666b781752c7944b621f912caea71c5c1bf574d89f649bc2cf93baac63140cb1840db81b618fa5b2c1b1036a052403e4b4d96ca0eac1d88b4c96cb2d941d68b4aae870eac5bd5741aa422dbab9fc0cf01a61682775c34907860b4477555d9819e5762b95c04f03fd3baea5b929f28c23baab89c4fd0d195c468609540add30cbcb0f4bb58a8e2ed2b56c04b06010dde34583770a754756b0491d4acab106486056498b36168c1118580ac731a1c4fb8514814f12a42bd80a702d5385e1a48e16ac3f0becbed82fc8c0f1a1c303853aac13014c28a4a538a8e157452954f388de496aa31c22901cd37261d68dc8a89b0d241e19463296d4cbe20993b28ccf05dc33353139a224a1e1d58dc4a41758241c451ef880255aa70cc6a5063a0c7c9894e17a3de0e92706c349074a24341c44de1852a355a69fd0812c9134f61e580e69873110ca9c4c358a0a40ca411c823239a30e461a8c9185a22a5a61cd287187930d6b7497110f7a43143e286bf0f7e1d8c3e08823239a34f454b8de1265e4c6461a83b1192232fca4496a30c8a192c1db8fab1872170c31e82cd0832525261ad32f186a34fca4494490c8a30e47d5923908de54346f5c419270d37863488de1076232e47b184dd0c8a192c8b98c3905d65b0c9264de18aba587c6edd12713a534fe2c28589278a30d269ed6552c35242e1db8f66917753cc6ed482390465ab4b74890b2e221f1441188bb2e322e8657a8af38766229245dc90b10465ba4b8887c50d7e473445d8ba115e60b1c95880231082191432b8659241619ac906847f065e0e8ca4c83a69743473416388232dd25c443e286bf1742008c42088390c8a19ac86393cf065e0edc2c2978707460e9ca59804d069e0d4406787f503ad2e868e696e912165c444118af311771f1435f87bf0f0a192c94997130cd5208eb74890b0d2247344118af10d2222ec70c8cc70b6222fa578ccc71c3e16cc45fd1d31741208e8e696e912165c443e2882311761a44b8c88a5173e09b496e4823917e4734b74890b2e221f1435f88230c3e34f41638af1016a5c0c42693b107c60f7c1ec81fb2cb25b12578cd3d09d22bc269ece170cb64f3c8498585278a58e4893838c95e35c44578823b0296449c98a938103f207fcb1c81c7015e34fc9e74af1871a423457884dd1bc12bc63df8785238922fe45f85511bdd22feb7497110f8a1efc3c2890b239a22fc45d97192d4d22fe2a891c51bd522ee4208af090470e3c6a088bb117e34f433590c7279e19a418480fd104530de90694f895e30b1c01193cd2899242eb7491cd19825c4469d8e110f7a43141d983b115e230dc4858e0f0c9231642c2948929b2380c96d8df69217242c16393cd2e563834b9dc023289b195c32c920d289a039ab95c7bd218a51242c293d10b12380ab74ce151996351434b96e925b934fe32291ce9a7b191432586491a7a008c69f56e984da2e92b1cc5891f4d14ce29c8533088a4a22b15c0b503f54736af88ad72e5630648e683ab2c56052c2ae89e8a39b5ba46c191cd194558aeb1580b52c71473634b91cd25b95caeaf896230756563ab8cc6490fbd5c4635591930d2e3512b80c6570cb2039a9b3c65726ce131c91c56ff89f24872661c2fd21fa5f6a61cccc3076230e2b74cc910756349ab5cc3b313d15ab657b95f78766331a3cbc7830f2e57dab54c32f1e755a6e27d9032a61f4c3c961567589aa5ab2b39c1e50f71598e0e19194ac734a0428a8501056d58b61d58b82856f0adc0fe562ba502145428084ff084658ac02782b6a65f1204997516f9eae00dc075916eac573cf4211561faaf60ec42a38c32ac3b042403d556f85d22d3a110c2212add2b261d98ac8ac270ecc53f4f5b8762) (q (ReplayFast.packedGroup 6 0x13495058d58aba593aaebc4dd1c6534ae6cf8da11b462e4469550bd96aa42f45ab49a18aba26823c8c4710f21534eaeb8c5a8f2321f43c895ea97234cfca6995ea971b2e445c78b8d304a2e12a54d4a91ce5634e4248622b1a33a8c29e8e80b19f49542088622b19b0ed454649d78aba151c4eb58cb976a2f1429e8bbcb19314f471e58c7866a4b52c62c4e730e159a6b348e28b18762840729884b1830b14b7a58bf8aa639cac5ed1f522121732c5dc03328f6047429a4073807601ca7f7d1091fdd5066a0c83a4aef761cc04886092ef600ca1f9c3f30b9962e62688c2aaf031544bc055bb8b8656eac5bce211bca11c470458b58caa120461558b3880e00ca390c7210cd5291e2a88a46b16359640fc58afa51247b431d56bdae0218ea7b2ca6f14e6192453b4ef59eca5af477a46358b9618d2ad9c5c32f3a4b9c32046358c1218d40489872a87f56cca1f82b6b0fb3ff40c68fb6a87f02ec067913aa873072c28484890b014fa69f49439287d4ba62e492e931315b3606880d30cc518d632d86090c6a035cc4d5409ad9a1564a0453e99d0e4fa474156f5adea0bea9b4c4df30f9036e22493692512039406d58adacb247a41d258ab8bf618f2c54c93f2e1200ca848cfff212139de43794490aa239dac53c5511d0d38d62a88e34b14b161c75a58a381c630aac50c2cf30e9627e1959766b13b065c7fe5753aea60f92c4dc5c930e643fc331589988fe1902bdfceff289e07eab21d6430af95e3ebdf8a76ab1b5e3c5394ebd890e48c2303c60718692946b188a51229d3a7e1f181fa9d1b3a3475e85871d3d55b6ac6956d0b0e3aaac4bcc6d0d5562568f687a2b12711fc900588990826222c48d3190c11134e26980e6b11f196c9569092b11b111430b588b8d46276430d5667894e5d1cb33431b863606eabcbd86917c93d96bcb819103163d92c44c5c3186b416461a8032b10f4a249b49266b10b4b2461558838b86215226cc4d909be2ebac40c55b0ab2272a4dec9bd138d61fe0d8936cb0fb389426e8de4ad7b5af477e587b8c922ecaa0cc90d06fd418648a977f00ad294624180e688ab115478549c394a241824dec9bd1392270caaa89cca55b4ab4a0c4a5194422942c3cc18f1f4961de931920088ab40fc22a9042b0eb5d9c31e410d821a5a62c39c63d0c7e024c304587180a61092c37d0111e9a0b8c81b57cda0fa3ed41ae9044ab7f03440708240a87b0bc4adf4fa7af9a3e9a451c8a325b14ab6956943caeb71334bad5395a72a3c72c36d19505f130363248c0c94a3156c2a28a50b0d73c748468455210561a65d88471179d619e1178b48a87b50f47134ec789b23962517ce8f1d8e28ba8bbc0e522ed619608784eeb0c70c7c32f5861a20e517aa0cd4191c453be677c8f629bdf15442ac8deeb0bf49749d9935ab0bb534c355585b8f0a4d4ac2cc4fd2c6e0fbc2c05857869224fc9d95855a56e2764aa058538d261a44c105639802e45e418c9744a90f58e4a8f45ff802e2134ac98251012201541f787db292a53a4a434261acfe09d416185ff04c11db63c2876d0ba2470e33c85108d83470c36055c58c3a5712c28c5b50ca257a26cec08d28f935fe6bf854b1b3938ae2a38e2ab09f0cdc9148300b09b188cb3f54e382964054a71956aad1319249a554e3869e0b0c1d494e32d1158de27e96372449612e2a889ecb0930b0ca7c584787622292034c4b100d161162dd8854ab8f1874ae357c3a002072caef4b15a4c6564a40fc81f0cd1290ebe18b15148560963238f62b0332bcc598447381ca11cabf2c02730495de6ab29818a1eb16ec87a4e1986363862303c6810c0d0dde34283768daf4d2436b462981e218a2350c6950d4158ce34c963299af03ac66b4a3f805228fa3d7c0f30f5d53be30e94ee9de31874778575f8a265f92b4bd3332ebd292e2e38a4aa00300bc800432387360c8ab41c3752d053fde1838ff6a64b4c9431e515d80b2457246dd69711b53e463288f90ae2b0cacb8a447381b211ca164c0290591459601c916498ab140c62a559581225652b99c3512ef12c461978b10947f007451f553b81f25cca0add68102b50c3eab2953a849b0c3c126474baaca1d2a61fd61b187d5586ab29560a9f35594a7c561b8ab2586a585c5510a8e2c2a2a6c54d0a82155c506454d941615346ce5843a3265c643e25841898a13b2c1fc68d2212144cb55531ba636140c8195817805e1114c0b583d8476403ac1dcce90756368ac1cc3ad076232ca36ec6dd17ee0eb465346dd87621b72bf6c2d12fd960168609124afdb5fb4c02583785a26042c1ac64929b1571677895c529dd60be04a849eb01f08a494d497b92f649444b352a185ee4a82548d80f305e2a42c19c503298960c62a88b6a93ff15442ae89fe99e733942a08cf2956b30bc1da8551156960be1d68aae95070ecc54154b9876652e2a6dc46f24d12a4e1d994db152526b61d989acb05b1544674582b8d2a1a5c6ad55c7888659fc2dd95c71de160a60db811d036947be20080329a5b47bc28a4c999a5a0eac64c4e5f8aa2151c72f4e658aa23992c13c1d1304e15fc345965ab04f07442c05825805e006ca7c9345057e073407351cb8886472c34581732cb614e2c11c0770225533e34b94ce9d1b16247464e7d9cfa155c53558218aa239f2c0fc55119c929ee2a88d5094f3) (ReplayFast.packedGroup 6 0x22ec553800526f634c4c0a9193159215446a3400591760014c0e49b7882a0fae2019494800b22ecc0a91930f7a431445d8005154e0fac2de96f920c234dcbd18415080652541db940f0f9e16246b143eb993a0ec46094005954e22ec00296f9303a307421b86ab07d62b246a385411a910fae6aa85411ab900162de96f924aa4dec0e59439288e3cf49c396ab000a5de44a39401186a212423483d907aa0f6c1f5947d023a5efc78889b6917722ec57e89bd24561a5c35587c50d7e38d4bd18b8c937b2a9c65c89bd173b4cb4204841d27aa0b0c17d8b9987b253e24decbbb154e22ec65c8afd1c5a1a5c35587bd218a1f1435f87bf0f321d8c4de8095011a02bc5ce84d91732100cbd1938709ba2eb45d58bb2973b19a424f987b175926f635587c50d7e0bfc180809105860cbc33892d509b22e6442497a3307a4fa42ab89bc97332e645d2962f17392eee45d8afd1c5a2eec5f18beb175e56a45e64e2d99722a9c57e88bb0d2e1aac3e286bf1a5638b4208922b1c6b38d41d593829c6b2e3c5ca8b852d122e0a716ccb9154e2bf4800932d1a565ca42f086970d561f1435f88bb1c5a18749158b8dae3a2e3443397429c5b2a9c800932d1a565ca42f095ab2d4a0d4c057816b0c4640cc6b74d2ba836072cc7c8f3d30b210841f888da95fb2a9c65c937b11761a5c3558d2b24560eac57e4cb9954e32e416888bb1699376e6ed83ab07625fc461398251835376e4529829304a5fca65cc8bb169a1a5c55386ab0b7a5be445d9061145232e41d88d2b96ee2b245b44afd95922e12514c41d3001251e2de906091771a5c5538afd1176251c35587bf0ec6104451485470aba1564c899556945310442a3855d0ab237f48938a28928f10441d885470aba15646ed8c3291771544a608d2b128e1a5c71a86ab0f7e1d8c73397a32d4e37cc45d8649279e16247164e678d2e1aac3e286bf0f7e1e649f492d50cd20cbcaeb82fb17220ac471890d51ccd38d6a608d2b0d2e38d46f797a30aa239fc7348e7908e20a2c7c898a69177643cc8c88baa98334ac4a38aa715fa16f4c76937b2df24954a0d90e729820eac34b86ab15925e4aa60d7ef1bde398411d884902de050c0d74d2b928e2a9c57e94c12b6a0eacb1197a30aa234aab94c5c124ba02bcb5255b5a8364cb40e598f92b563cf40b588daa983251c5538afd26f64cb460e941187565e0260ed63128363af462a919505820bea4a3cafd128e0eac1d885511839466e1d58c20928f2a9c168919b15fa0ec4b9486970d560ec45648946a3372a9c2de96f915fa41841d88cb9988630fc4398415080651f25b5c3b123352bf634b8afd114a2dac35587c50d7e504466c8cdd0c92512c2088cb8a8231a5c5b594c12822104435587bf0ec66442a08c411320d2dae34b8afd29821aac3df87c50ec61e5435f95b516d632ee2a88ccc96d722945b597a3197664125b5d5ab2d4a02545b59411093d56d6553958f31f21544ada4cbb972232eac7cd0012e12072c20a840310921b5cab09387058608a41e2906ea9832bf4553869705a22294a6086ab0f8a5fb48be86bf2b5d60a65fa83ad194953065fa8cd92b36337257ed6f924aa1a5c553855115fa1044204841d0c4655ec9ea926f09f6449c35193030cde3fa402b545d87725a8a57ecce9199a1aac564c7c50d7e1efc3b198f8956b4b4cad74aa795922a9c2a8945d19d12a9e5538ac90aa22ad464a4aa78d2e2a9c2a883b315922bf4a6086ab0f7e1d8cc894aa78aa22a9a65dd5af1a312daeac0849e954f2b2455388a50d2e1aac3df876316d63334a5c8b9119ca5e8cc8c8cba959b11a40db98292e3d2ad61d98acc954f2b2455a8aa730592ad65648ab532365bdc2a893f8b2372ad4564925507620a1255acac9156a5bdc2a893f6956b2b2455a4aa787622a9cb7b8ae49333279c1d78998958f0ecc1d58ac6b233136cc875917952e1554a5c591597f60ed455c4ac988222b22c82cd1530a2348a5f9c3b3151104260848300959364145f9855915912fcec8299150ab22fcac8ac6970d561efc3b19903320a15641d98af732271374c875905ada6640c34b86ab0f7e1d8cc82990732235604c87d173321b0cbcc85d82f0601537e4cb8557297352e4a6f5901b2022acac84c5591a81641e2ac8cc6932f641c1d983b1132d641e4e783b5133164162ac8cb8b207156454b5901876a0ecc5fa557b8ab255ea8bac481271a5db461584d101c645d2992c2c7264963fe16297d32402195c24556f7adee013c80b58fd8d4650b2830c34f20c163ee240938d18565b3426280b6b1f31e847b18e7d88de39f2553c3b3154d5f6e2fc90e324cd39f6322926694eb5a94bed82d694e329c42ab98f894e339f453892d714e963e673e8e8325ae3a1a830d25520c21632bfbd3590b7e5fdac7bd31f18f963d65c88c16b1e7155c5385295a6124a52c78d30930e92eae9548baa98174c7c60558ef80ae499c16780e52591575606795d4b1db0b1499258eb8aa2314ac74c25b24ba035c14d58e7a4ba0802c72cd9908e236e23e6c7cd08d9638e014802b0b99559e4eb9566b1c3478c8ec82fcb1bf29642388a38b1bb170c8db4097951a2ec404b8b609c9b393475984711da5636e23d80e696a32d447b18b5e85df0cd417747978f2e4b621fcd0fd07f163666d2853d1b5d635e2a88b86a543)))) (q (q (ReplayFast.packedGroup 6 0xc0405781db26120c8c002865b006a29d4a0d86a7154e178420187432a6a117423293b3071205e421a868d057a14942694aa78d4e1a24bd39728952b614c19097ef11764b5253dc1db02b20b441918a7a908f4f3c8be4743882a100c9d997f686471d0c1ec80050e860f0c1e4884707160a0c0ed82fb06465014a35913908d23c445da4743908e00140ac828303b60e543a1932d152a39847329781176a0eac452824b19e52a5694f8a75858626da423c00502b20a0c0ed82d1154e0e2c3538175119a2b3454a415985065e8c141841102b20f640ed8a75108e537a566c6872f2929d6002838b02b20f0c14181db15220c0417d8d1d159a29d20acc2830822056249cd29f296e4c24694415985065e8c0ac48bba7d2192c32398f282b3056419089a103b60014bf788bb1a560ebc1d98ae331ae092c65b48bb83b6001445d83df108f614c35587c50d7e1efc3cc97ef06420bec158957516710566002828303b6211c0ac8bbb0e870e2cac487431de5211e002828307160f94423823f161624e41da8c429a570d2494f9309173b4f043539418967322941d98b3f16862ce4bcd8b04952b11a42f041598716483c94f930902e20dfc0b68159058621220acc3192a6e5404b9a973d003a05640db4939a4820c02423c38b2b121d0cade829b069a035c424428383b600141418847152a0cfcb508939173a10742048d2b011a0bcc9ea802d1a5d2a561418847000a34d46f88d6f12720e2c9ee83d92b11211e14181db000a640c19f92412d420bfc0488847152a34acb8d86230786178469b92ed0716288269bc4fb08125a54187c41d0812617a141c00505060c3c69b82fb06022e7404880af08124f546a38a2109f61a9c9814d479032052c11d815b03f134de0028d359a4e5a2c510926f083a10240a3985e9a4f0e2c0a5823b29fe513c0db430f8506076c002990305f60c0418780910b7610742048d27248134c62a385591c010a0e0028283060234c4a0d80af00fa24e2698c283000a0c0491388468507076c00299172d4e37c461f82d12c4624e41c58395056a513c1418f509a5f5ca401985e11972188a695c33d05fe2a54311946a96d7006c0a782b695fb2dac4524a9585fe02442dd86a5083a102454a93b3280a2bf2694d46106fd349e9d98a95280a1a9406992b30c3621542234a9585865c42548ca95152132e61a5976e97d730d4019868b088a14ea53ad4050bc259fcb2692ec861f0bec53a830f06012f3627d86a702ea578a5d5c4fb24de582473197b6971b1f1435f8b7d85a2376cbf64b4d87865932187c30f0d0241ca53ac6232cfe29d2187d29f05863d1490783c306925e44905804f31cd0b3e0ba81b083b7001492a96f90b7a076c2088409083a4ecc9ad8a2107162d34914830f059e1a94b88983f31fe04340db430f87160c3c1f1968c969b00140ed84110b7a1024b7c841d27664d6c5108819061e0b3c3529711307e00b4c7f82950b1a50fcc81430fa6b613f4187815b2c852bf61ec83df07010b3ec6781db8b7a5be492a800503b60b3cb2e922912725e8c20a840316fa4ecc57e8b4d006a08ecb0a988530ea21241629536969b10d446698ed14f52bf649c84152df2100c9d98b7d0b7a2eac9ac8aa7af020eb462149399be223346b742cf83b616f4b7c9255000a0b3cbd18469082a100c9d98939154e63b44248435006a08ecb0a4aa796fa16f45c68aa7006a450411d838b072a480c0da4aa7919a29ee19086932fde21cc5a6917d0c96631a466c23b119924e600281db059e1054b7c84032766495423485bd26b22ed401a823b071606d449c8f10859f49546f895ab2226188c1c5839515fa0f0c55382ce83b716f4b7c9255000a076cb2e9229108e5e8c20a840327660f7c1ec83e3159a00d435398f10701211e6f88d6f2e4a0e2c9d041db8b7a49540028a7b03b60c0492080d32e7e621430e97db2eb237c20edca7b000a16f4b7c9255179a5e8c20a840327662fac5dd96f90b7a4ecc5f588472c06076cb8f86a7310a0394c3a90d711760e0489c83db1e6226825f5c3c3253e52dc166930928c210d41bf838b00692f366f89113059e20640eb94b694f716f4b7c9255000a29ec18092271a3a013c5e68df11ade23361c588cc979b100c9eb803507162b3253dc00524aa2f3430e8df12b56444cb92838b14f52f362de96f90c46105420193d7061e2eee58583af2f012eae2de965d2df261d416282f31092072474f4b8d96fa16f4c614b7dadf20f0c94f82cd136d0c3e1e1929f059a0c3a149c29330e92bf6a0d96f906024a149339701102f08d440b4aa7a4aa16f44de839514f644640a4987694f749542de89bd0d4a5be440c8a7b047e439cb8081b30c7658ec8df8175090e111a53dc3e5036e44640249876937b1a941a483c3296e4f0434685fb0af218ea45dc38b29bd0b3e2de86232b5663bc32b865925920b3c3204005954e22ec0028a7b137a2e746978d3115fa0eac694955d1a6926f645d8a7b13792bf620896d294f72a9c00288bb14f61044c848afd075615646934afda7e61aac5648c9294f75be44a38a28800b22ec0028afd1a5e34c469b98152f4629ec1258b7c95fb22ec0028afd154e34ac5c68d37302a5e8c8c98a7b0f8a519c32586bf0b4a19a25c6cd551ae2352c6bc95a91ac92bf600288bb137b2a9c168981c800b) (q (ReplayFast.packedGroup 6 0x1b063c286c097e30ecc9ff4adf87560ecc56f4025804a2fc42a88ced182e449c71c4bf1804a00146888cdd05ce2b145f88c178aba27f25f8c3af196e2fc44528bf707160d241e1926d2d6a33ea5fbd3f321a12fc6b6b8f3b27e60cbc69184dd22e52aae1d78cb6949b151c2ae8a4c9117596c2d140259556464c3df878517ee0b9c5558bf123261f1435f8691000a305c4458cd91976314c19783d925aa31a4322864b194a009466a8c2f1071314e1738aab17e2305c65d888b16d2506c8c987bd218a001479d82fb0602329416280af218230bc6398c530c8a0334b8094892a0e3342629c5c32e2200bc9319238985f2da48c987bd218a324c48a931f2676463466a864531ba333a60bc2e715562fc48c987bd218a1f1435f8005182e4cb4617832f07b231a462980250c8a19ac2a3948919ee3074681402587b231a41f183df067a5f4c01282f30c7a5b1cbcf4025a9fe07ec0ff811f029e1824bbd863b03ba0092629d1930f7a43143e286bf2f5a314a634c2c721620e9c25b84cb2cc530be99691930f8a1afc79d82fb06020b1404a80af18d231d4617809523261f1435f87bf0ec6493426e846f2a8e48e4b8e8c73a6121884639904f0716478a63ad0c116ee15646638d2d23c631cc2e184012e2131ce9848fa898d343048c987bd218a1efc3b1891518a64ea4322864b0ab249348e6846f1a5a48e41c68621209e5c72629cb77196632742ac918d263e331c67b92991a2930be3228f62982f464c3df87850f8a1afcc1691c50ec64ea43228c17065e5eb260bc301012a305a611c6bf1ec5305ec168551249a5b0c6724bf1a3261efc5f8878517ed2fc660b91930f8a1afc3488ab319b20ebc6528f3b058e0cbc5f84c17a3261f1435f87bf0ec65bdc57284dd1ec65eb4aa38645065e0c0404a924d08de48e4600ccaf157b0ebc55e4bfd8c8a12da5fbd35311492fc641c92d50c9633525b9cab3075e3292555c2e7000a464c3df87c50ec61afc6698aab1a1a5eb426e8f63065e551c32283011a122cc691c809508de4932555c8a52b5e34324f5c2b129e5276ead78dbe8ff32cccad78b3085cf276c3fc8b7329ba0b9c89083b129a232048be83b306922aac168988313d52dce17387f913b644845bd8c072f92534468c917d076a0d2456282d1310638e2566c3b107662aaa4edc7f905ce2b344ed8b7307622d64693855d13652dce5ac8a7896ab311c8c949db959a0b9c3fc8b5516e6276c693855d13692dce8c987bf0f0a29e41da9337276a2a444528abd0692620c2a38ab696ab2d546938b7296ab2a441a483c316aa2dce2ae89ce96ab56f45fb4acda3261efc3fc8b5507622b345acd19319e61efa5aacc2f3062276e8c987bf0f0a4d323fcc00518f20b9c00287f913b60ec44ed8b5516e1276e5fe8f3513b6314c61183492dc23bacc418b7293b73cd45fe919318460d241e196e129da155c3f189db2b7a31823fcc0050ff22d641d88b55a3261f1435f8cd316a634323fccc7317fa63ac79a8c231802519c63a47e58c964d2a173c7e505ce1fe453c8b55076215645b392990a8e2db25aac559169e4a642a38b548ff300143f287f917e25f2460b8a9307621f1466e86bf16a6348a60bd617182d311eb5787be97e300143f287f923261efc3c2934d000a1f943fc91930f7e2fc46798bf497e3001417387e523261ef48628c47152260746958559239a4a645f883ab13a2152460f4bf197f246345f84c47800a0b9c3f287f9188e34ac1c68c692532559a601c26d180531a631284e92ab24232623cc470aba265a623c80b23261ef486287bf3206151c6238c6919e709b4b574c6997de2fec5fc94892d4613ec99e84430c8a0edc209816f28c2622c48a83a6988f202c8c987bf0f0a5a5c209802d069e1764b4d826d17ef151c5fc47f996b231e45fb87f9188d2fde8c987c50d7e2fdc5a983b11a192fde5fb8cf2980316142c493c518d12fde79a912716e7151c6304b518aa22efa3f2c0050fca2d8c8c98b590f7e2b341d898308fcb448400287e516a20ec465d83b123261f1435f855119d22d4e19a97ac96a315448c987bf0f0a2fdc5a5c26d0bb12b363c28b4b0d822d4a549c6ab07624fca3fcc3b119a50b9e00287f916c6464c5ac87c50d7e2d441d88b7316d2534417397ad16ed1fe60028acd1526464c3e28795000a0e343fc8d35180209a46974d3584da34be310902298032ffc5f78c010c96300a679c55d13b52a4e0028a93159b31e4be494d12f512a4e5668d2f1a56464c3e287950f7e1cd46798a93076209b41d9947f2db22a8a679c78519e62ffc5f78c010c962b02697c0051e6a34ae8938d29829653fc11d81f9289e4abc0d74cf3a76a535a654c3272e2d2eee2ec8b5b0aa260c41d88b5296b709a41368c2e96a32d7c5ad864b16a12ed61ef971696732cdc1d98d1095b70ee43e74acd800a31b435587bf0f0a1f948e285d9303e09b41388b5a954f3e6c54ac3b507662ffa2a0c3ab1afe1504ab14a7b809e0c0253ad58f076230fa538c6a702ee141caf148bb82ee135a3a1c1492e550086322802089a75be4bd9830e86470eac6d642bd95b60ecc65441dba7d2155495641599faa0e0a002c2832f460a0c208800507b2076c53d8005076e0c8c17d82b106425fbc45d90c714e100160ed8005065e0c8c54a40058506056453d82fb1172) (ReplayFast.packedGroup 6 0xaf615e88a50766173c2ac88231566102c15e855116250af655991930f7a43143df87750d220af44058bc70cee0ecc1d7877f2912162432286b3076e12dc572864b195e170c01084f708164fda3bfd1930f7a4314681889919562a9c34485c311421dfc67f4677978e202c15e8ab323261ef486287bf0eea1a4455b94890b12191435983b7096e2b9433b864b15a2170c01084f708162c3255bd1930f7a431440e8b2915720eac56e8aa70d12170c450877f16492a9e1638b01158e495c9c38645016652c4aa54a9584c61762405c2bd1566464c3de90c50f7e1dd44058a91153e2b04c818aa707660ed4a44855d0c8a192c4e78a950b86008431e84f909ee0b3455b980329712a9e54f91930f7a43143df87850b9e52243258aa70b5e170c8b685d2954f464c3de90c5153e1efc3ba802109ee102ca5c4021a912008446142bda3261efc3c28ab3154e26c433b938f174e4e3428186452676151c15e49b189025db4858868713612a9e559970923261ef486287bf0f0a173c5608a91178e2fc434385af0b8649942e9858528922a9a5f8d769174e0b34341868b17c7103c1004bc78b9e15644114a9fb22a0ecc54f9914958f0b1c45097dd2562483233bcac70ced2ebe27e8ba7a71a4994322957c940b434c34b855d14092c6e2c58b1a961b2c34a2e8ad892170b1c4854b95a1a61a5cc0a4ad195a22c94a2e8ae096ab00bc0eb4acba5265e643c14ab395662d5401282632c2e0ecc5654ab396aa324c34b8ab3004a098c35587bf0f7a1e143ba83b5218a4b645fa88a5172a170c8698b730cf20b1cbb6802319b211bc66e864511863d9caa58cd1076e0cbc2449787009a55825cacb55004a098c64986970d561efc3c2929319a92d565ca83b316aa2e540128263075e0ed49f98d23180e32dc86986ab0b5e16cc3e288a50d7e5b747b14b95804a098c5aa961715a92d56012826316a92e1623788c28b1b0d3c2c64b51803e20fa5a5c5c32a812d0e5f8899893af275c1d889ee934f27cc1d989a6959b2b34a944b3d8ab2332a55bcbf9076a2ada56fcadf27e129460158a508b1b172c2c641cf8036073a598c02f2ff52c662e38cb88d43145c3504b018b92626212cc2592a712ba6069912c955b60246b740a78196029a547d7ed158129f6234977694bb4b04ba641cf81aa073a4e6c09120091fd69a487f49363425c79b498781ca5f82321c0d30c8504de0ef8136925b023ca4c47f9a61e4a023c5c3270c421e2c89e904e8f1718846544677991e18e61d78aac85db0ecc1d58a7c85cf48340e883a6804b0094002863905ce1fe44d88a8f05da2ecc4968e5704da16cc2a394d123a619dc71f8e530d2e521c6a742ed85da19de1d585471b6215748938a1a85db0bb42a3855d178e449c4e642ed84da261c2d992d921a61e2c3c686770d2a1da439d835902624a04937957905da3aa24c3c26d29a2261c52e91270a8e3a92547ca8f0aba298a547d12713b7151c74d49b185ce18e401289b113b62d44544c26d14ca16cc8698e650d2e60541e183492b7a291e2ae8a4694cb154474149b18c72001441ec5511ce91fe61738639004a1fe40028839288a09b41d994d116862cf42a385b31642434c2ac855d0d2e2bec4d88c3915a91fe61d98a8e85cf18e401282e7107a2a04a158025075618e43fc802505ce20f45408dd7172a13741368a6507be407c811846509d12996180809512f9276e1d585511b4d20f631c8025103e5bdc173483987662c6240fc3b307562ba23fcc639004a0b9c0029287000a2a04a224639804a0b9c16c800523261efc3c286390ff2207c41c883d23261f1435f87bf0f0a56bc5a58b74903f469c40f91930f8a1afc1d589da8ff318e48c987c50d7e1efc3b1802505ce1fe441c8a6507561e145a58b8494cb5eb426e990c9073464c3df8785169648aa3fcc2e70c72009400287f9103f0eac6c847f9a3261f1435f87bf0ec6469c7b197ad0c8a192c19783ab1b7a2cc418046398ff2464c3df8785004a0b9c16c800515022a2431c881f16021a4486891930f8a1afc41c8f632f5a192c19788b914bb2934a99855d14ca521c94c4839a3261efc3c28b4b17c5207e31c91930f7e1dd43c282d90476052c89594ff270206e404a8a5d103e20e413692092639297634890d1224e464c3df87632dbe151c7504639a3261ef4862863914ba392c724864910de52242c293c51c8129768c987c50d7e2974ad7855d14bd29762ae8a5c8c73464c3df87750476052c8939381291e4f3c31c8649160f151c74a4a8985ce1fe4540802505b22a24581d1930f7e1e145458b019696207a545d1930f8a1afc3df86910d822a2c2d995af25a12a2e8c987bf0f0a1b045a58bb89513001454485511c5d2a260028a8123261f1435f85511ce256bc7374a819e76405ca0d808d015e31a490697dd0d1218240e3926a9073390ca218ba68ff3464c3df8785004a00143fc8adf07660eac5a58a7c8ff3464c3e286bf0f7e1e1401282e70ff22a241d98a81160e09b4a2194d110712a2601282e70ff2464c3e286bf07665bdc5458b592b5e2a2241fd76d2fba122a41ccb0516060b1c41c47f9a3261f1435f800507662c0459987f92d525eb241ec81f075609b496c8d94903f464c3de90c50f8a1afc3488baf175a20fc41e928b2b9a2774324881e95171a445459421167d))) (q (ReplayFast.packedGroup 6 0xbd415e815b11d21efc3c29353013e1064202840b10b208ec11a814703de45442898afd0c1223b45458a212bc64eec35180da82b70af417a809f15264c542e7815b224e102c27d89d7140a073c20293871072620c11983c5078e0884c578a8b0a7108863408609044259b2502c2f5013e0af44eb88e90f7e1e143de815b0816173c41184fb224e4c542e885af0b62281435198831afa4dc424084a516b607ec11196590a692816974840b224e036c30f98b5140a07fc0fc8cc526da06e4b2c863b1dea1914535867514a9281654981472cce1e8c03d80cf2276446a4ebc2bd05ea0b444eb415b857a0bd404f8a93262a056c50282d11557101441c4a93829e57f2502c09f057a4c5417a85cf152623a43de8aab03fe07e405581b916c6102c66292392e02088c50292390c8a45f49e786750a8e36a4ab94b63857a0bd455581f903fe027c54988e90f7e1e142e786a9081633149c78d7d1856038cb404aab85ea2a4c974809f057a4c542e7814b028e053c3048aab0816144c8e68b6309025dc46be4b638c12599c5ad80cf01c601ecadc4b5ba27607ec88d8cc52d792aae17a8a9325d2027c15e9315029e051c01986090a261aa46be9303090261cc8be864518be4f3a549c2f513af23a43df878526a62bf2110c147029e1824c3a82cd07364304834415b93ae027c15e931505ea052c20594ff029207e411080ab1526056c16881c731222992549c2bd05ea027c0a581f923160524205815b05a2071c1e2989130e9056e15e809f029607e4110815a846747a4c58409f857a0bd404f823b046637c41f193430b9e213400b86d9167a0944207803291d3464c35586971555027e17a8233057a02d40fd8b5b013e1a0434382bd05ea08cc94e80b503f6047c04785cf15260f94197833d11d22e648bc96390586070ca938b630292139458a4b99967a3402474c5cf057a0bd4119929d016a2a4c1f281fb011e31a4474409f857a0bd411980b503f6027c5add18b2815027e15e82f504664a7405a81fb023e023c2e7809f038629d4a93814916b60f94197833d16c613941ff9849162929d66349786813f0af417a8233016a4a740fd811f011e0b6424a81df0b9e23a453a818317ee2d6c1f2833d2eae2dfc8db86211ffa3d5c83f820701da46ec04f4b7fad3a4404a2d959296c737bc6f995cd2d4d2d6e94e8a9387be213400b8251247d29d6b3d8157003a5a92474c2bd05ea08cc05a929d03f6047c04785cf17ee24dc47483e5067e0cf462a81dd227606d45b2822308be14e2474c8e9253924dec6a83ab160523a61ef884d002e0b1491f45f5a53a02d42fa423384660af41688afd11d21efc8c98a9318b923a615e82d10f0a4b645ad85512f81211ec2d87be84670af417a85cf108e08cc11d93431be21e2c2e485cb07b6103ca4a478b84760e3411e823504f62a240868a8b15aa29944748621209e423c5b183db16fe2c34b624233908e173c13d82f5057a08cc34385c317e22ecc1ea8621076e0f143c5902316c61f3c2c4974084675c3415e82f5108e2a245ca8149046629d45dd8a650156139c03b900f0952044c5fa83ff0c6e2e62119c14901c2038c1e381c3126e0e940d0934504661a2c7d5859b0cc611148bf4bf59f5618f4166803294cb5c0456a4937af760f1c1f2484794ca211a0a4c1492bf9211e5dd893710b20bd497482bd0b9e29d45fb84430d4646fc3228bf502e614e42c2884697eb195c32c9701248602ac5fa913b028607fa5fbd411189d2fd624080ab03fe63142544bbb98da1aac3df878517752fc634490150b961724ab490cd29292ece240910e972b21cc1d88b038aba612a56ac63d0c7610c4c6d4a8b8b424614b774a8989024e34b4381cb304e4272532c2bd047624da502c481038a15fa49bd8d5075a21ca2fac1fb023e549a17ac02504c60bd449b82bd21a617d48938436926f19cc96e45f5a1a61a4450242f597e2173c56882d907560bd42fa979316062a245d945f5804a098c5ca85b31516299217acbf1004a098c1d585cf167a2b4415e82f50bea5e4c11d913502624e0441f85af0b8631b486942f597e2009413183ab29a2173c59e8ad1057a2e542d786730d561efc3e287bd1ea61b0435f90c502622b5411d89371ec6191431e82f503fd2b5601a98d506420b1c92b883f25b62b5442093cd21ed2e56a038b9497e3009413193f325b92f1e41f82b705ea190431e84cb2c952cf6018941e926f24dcc1d8e872fba0b1c59e8b47a79a48322fac55d0be92b560e580c90fce2b541d38f870d1610c416d8824967b0b1c25b83a70c8a072ca448e68962713ecb048401107320e4a4a4ad583962b52586d65902f60d441d24ad5874a0d44aef4ad184f60092555d8150ab2102c6a241cfa666102c0e7493f8166109241cc2cd29f120d62c28f94839f13f483840ad8b8626c42078481127e5e7491c9769058a00cc0e7970109ca02b23bfc81f10150af63bf82bd17ee1dfa15ec2bd07662b542d986970b9e5b9c869477f857a1dfca1d88a48eff20e43bf8ab3057a2aac56883b3106a2b545a386970d561f1435f8b0d065e0f645fe866a961b0b1c58097871e7602cc131938721a616bc5634ad1857a20e440f8aab9566102c59e483995560af441c4ab787662b52555c2bd154f1544676480b95562b123bfcacd057b0af433bc69121a1) (q (ReplayFast.packedGroup 6 0x34e41a48aca818f37fc04f83b12dae30ca034c069018e37f2034cdff00d21eac3e091931c0101a614186450cfe0dac5cd8dff1bfa32f422685fb0d4a0d6c2dd8905120619ac33483310672380486493cf042a01a21b5ccbd0cfe1a942dd890712ea30cc2f0967f04ee4de44bf8ddd080e105c6938d631bce08041d58d812a8253ec096936f07520dac4e68aed1f4e166c7be497f8cfe241c24a86110d9f1a94be38349243d19fe4bf867f0bbe37fc1418005197a0ecc576801722f202d419e9531095218dca2d467f9bfa34e42dd82830c8a1784b3f826304ee32f46ff8907267e1efc3e287350d7e0eac1d9947f1b022bb40988f631bba101c94e83db29290a0e1418cbd12ea30cc011861085072e6c6fe8dfb197a1b3c197833506720cc46198bc91a720d141418df70b6609b4a218e0107560ecc3c187890c921a746c08aed218a19fc35788a309ea158c2c288251be90a0e6ff8e01197a19241d58d81279e2f4c141801720c52f4e2c2827707662bb436b8fa6979332f4482890306b638043248dff2326431c9e787c5042a1afc03486688d9f37ec6fe8e012b9a37fa308c3ab1b01031e7008dff104618941ad91930f8a1afc06386450c9619246fc8dfb0b861a943678610818f241448190c7279e19a43358215096203f418486e10e9a031c1df4ba997b22ea45e98bd52aaa2f22779c2772ac12be61d98af89ddf44fc922951b091508de13b8275006508ae523978e82fb08dc115417b82fa4f5c0bd4eedb19238da618c25318613b1ea638b7882571a3487e812b0fb53aa602f808b096a45aa147c30705464e92122c2451fee0a8c147490983fe07ec08f8908845f08bc7cd4e9b80aa013cb524bbba41e2eea5ccd32317313926724948f1d353a960c6818f1e093a0eb47827c9cd345d4c7d4e67a4d61a24bb64e578b66432c3bb87810ba139369a593510bb1261e900898725cd1f7e32387de93ff13ec204841d143d0ad64f182b51431220e2d885ec90e727ec2a98cea86670ccc58147c7876221ca199c33313fe291c4d087c7147a220c4d5c3ab31a9220e19989ff148e464c3de90c50f8a1e54353850306924d6495a85af06425b54bf747c7a3261efc3c2826d07560ec496c8f5331aa220cb7096d713550cce58187c7066526862ae8e4c8f8f1a5c13189a10e761f1c35549a1868a0d641d5813131aa0ecc9c089a086670d6c04f8a3d0666394e20680249c9b15444df45f98a4a14b487e45298a52148c87e40218f7e1ef43ba90c5004111362fc844c85274c241498fcc937706d477f89ba9c93523cc5241899ec239240c481931ded39267b08eed1ddd38fe16082fe9c73016402f8f169c6b13143314e2d882e0012715d0c10a29376eb6489e299531a0c6544dc78cb6166cab690908dbf134436f44bba07e12ec8224dad812636a604892c713050dbe726836e96330b0c58c4d95882a100c6ae88489aff5bc45394d7d880e5dcc6b14d75a61259141d14d718d0e16fc45d4b1b8b122c6a6b1d67f006609dc93048bb8d4e4ecc45d80329abb05dc65c91590535353e20e90c09a97602cbba4c6988165a5c27e801d21fa31a26a4d4bb253d32e63538cb896b70d345ad4d4785a22b326a2c5bd30e934fe27e8055292534de02a8032899f16f49c644c7898e133a69ac5c321ae62aa697c5891bbd349e203841b2765348e310901a9a3302540ff4c03a19e5a025dec3c3127324e4352944c827704ec5de4bff84da5b8a555c40b15552d7ea918bfe96bb22941368b5c84e309c46018b5e84e309a41388b7699bb5d04a90826917f53366345834b069a582428a975d02a12d76452827116b933161e5817906fd30be61789b304da273a565c65115964a9c3cb4cbba526192c2f48f230f061e1418990c50f525124334866b0b1e1fca65cc34d2d2532de3be8490996707c417e4ca98d0e1a2c69f4c9dac125d72649c40508324f5263dc4db2bd92b9ebec8cb507662b9a371c6e3180a0eb465a46e387621b8a63cc23b029131d69f78cea98e74da47638e2498d34c0cb7a4c5facd23b8262ec4fd2c85314e932848111d130be13895ee82b30d241e1929f296e0b440e181c70f924c2435298830b86056260bc5511c552ff6ac7933d303d2f1e21d853697770d24c2a4bb3ae0218f25c7d43511492d8e16282f48ce719cc9474b5b8a0e5e8257ec2c32b2d2aae0a59429224a104c20086870a0243045e398ec952702bc5b548918aa22242545c3c327812a268608d2c94d702d400b80552369295620c8aaa940b5c04bb149d7838e0ea2474d8b90c75216623f80328f17071cc3946f597661a1c54445d58292036c5fa42f5a9d21fd2119c503174d08866e383ad18f5056e2e18a6481b7071c0a181f8813f0af417a809f01b602d447487bf0f0a056c11a823d08164c6411083e3109a005c160826301ce1754465847b0b5e131431d42218f0a4d4c15e82f501b635d41f1801704c64b720adc2f5057a027c06d88e90f7e1e1405a9703262a4a7454981fb0262051cb2c840b080a144c9a9803302b6182416297d3109a4ac48bc8641099654c487283df00f6243c1298fbd0be2441437a415b914a3d4c13683ab04c645e41618b8e81b70af40ad809f05ea173c06d82d107b6559411085c9083220e2110c3db2aca1e2a06dc2bd02b608ec04f82f50816036c9378a2081b7) (ReplayFast.packedGroup 6 0x1cdc39987890f3a1dcca2189051d9a16bcae7951f26b2106c73d8ebb2b6239421f9c977027239eca8f976b07e524163178ee08f8f345c1d88c7e8e930eac68b47478d361924a9e470990825c02300c69f0d3235ea1b8c3b316690c4e59a83b31a1d099e2bb8892845f130ca3141cf811248420cecd77013e35a207cc5610b3502de03782d0814f394472c94491cb5028e11e80e6813b5ae44ce406f816e4a7c16680a32dae01bc2de809d0d06029c62995db0049029e03780a3014e5e2c94f82cd2dae576a053d29f059a028c05b806f0b7a027435383491aea5b5ca5b8025248a029c0eb8eef3145029e1e183490bf60f8411d9418813b0d246ba9015296e0f0c7a28a8b07120dac34683e1043e573c9ac8acb218501be05b929f059a0d240518d752dae52dc1e1838f06b6188413d802500de408c813838b07be0f846918fe501f248ec3a68709013a0e2414180a728c2073c19940a7a04e3f9410381df0aba08c204ec6830d021a3c3538c530d56166c3df90310f0a3a349498e4880df02dcb6b827b004a028c94f82cd069235d41659015296e0f0c037837f07123f841c583df0d021a3c35386ab0f7e1dd404e801b023e38ac300409d98a609ec310809d03ae3e6c0718c2b0cc611bc5fa80a700923c22053c3b52179027604e84190c0102760198a5507fe37c2037c0b72dae09ec01280a3253e0b341a49015296e0f0c092806f0d061a04353837118a6243449c80a718f22162037d4b7043e049405b96d704f600940518621092a4a7c16683491aea40541e1838f06b62a2caa8838b07be0f8404e904b20763fac91d87490e8e1b1c36893a71e9e478c7848f0d131e01bc11781f31ee902761ad809d20da400c151828f1fee455c7ac86c323c63c844c7806f045e07cc7c1409d824a0d6c189809d077e0854103900d1fe6149415190692c12268204ec27b06b61d243a387130da24e941478f0904ce3fcc8f18f5501da02741da809a82b326f48cf40b7a53e0b341a480a31aea4054b6b83c3016e04340ac83df07c22734b70859b2ada06742fd9255136e188a2fdd7fd04f115be20d8904833b188413d907720aa40c4151919e82b34a7c1668349014635d405b810d07c252dc1e186a707120564a309015033a1a3421a804f2ebe07fa0ced4b707864a7c1668349014635d4353838928c2043480a96d70b7a2fc43e38b130339056694f82cd0692028c6ba86a71e8a02dc08690152dae5b849ac85030b7a1824310827b07c25824961955b1ee23dbc1178dda821b0f0c1a48b9c816f4a7c1658349202a5b5c1e1838b2302029c05b839507ca24e411f848701cd02de1a4901507860e2cb6b929f014e028c9cc82cd1aea4bb40869537016e5b842ea9884816f5b5c4e640a787864a7c1668349014635d41c592ed24325b5c4748c2b0af654dc1ca893881474a7c1a494b707861a942e180a701460e2cade944d038e0e549e494ff1fdd028eb6b86a50b86028c0ac80a7253e0b341a49015296e0f0c346812d0bf609ec01292390cae2bb470b83e115aa075c06780b72e8e103c2b74ad5a47204b40e18ad52e0200cc86080ab290607fa576c6a504f600941a4868d202a52dc94f83c3186a2bb4545944d219e09cc11e8ad495db09ec01286a507c22b54a30922d0712183429c4ad5aebe57f22fdd6d70d4a170c94f82cd06924054a5b83c324ce58642fd946d15163834a3083e1186a2b2ebfe887388360092051c5c30d4a0d24346975f01451df60a790c081475b5c4e694b70692170c352868d025a056491c929f059a40540e19701047a07fc051856fa21200ca0acc46f014e170c35294b703720d24b6b868d09ea05644e6877d0f7e1dd42b78a9e8efb464c529885504550566a5b83490b861a94346812d253e0b3480a877d00660b2cb6b8873019a070c56a80e726ce2b2c0ac814f07c25caa565cacb0bbe09ea565c0250f8d26f6565917b2a5e3012439d29f014e170c35282cd06924054a5b83c3019e034c346877d2c96430cab48839047a4332053c5c30d4a0d24a5b94cd15e20f0c1c583490b86405494f82cd15da52dc0e896e1245a5b5c91c89bd2e02586411f827b07ca4404053887295e31a9457685030692170cb89803495db1a941a485c30d1921ce01289cc8f8f1f1c4394acb97ae45ec63b49cda97a545a4bac0252f2d2446015988d1869242e237864524ce2292483d5852b1d1cd611492c48c23389c7128611198e0eac6c395f715ee25d44838de3198e38948c987bf0e6a242c1d58d872bee2bdc70f82d104ea09dc4bf89111c0d25fe8c987bf0f321dd42c484710f9e230c92f83b70cf206e4a6183a69223331c13183ab1b0e57dc57b8911039605acb708825221e3e1c6a084c928fe483409897ab074d241e4838e2492eb4dec7ad490b9c4a0014483c4171bdd241620394948c23184441149038b7a106c1639893270e2b1a45fc4f90b22487233fc5bd26f60b1c99297692ded184666386111c22389c1d88c3d0d221aac3de90c5117e0eac6c3890b2d6d1846713869115e23842226d2e11c3501a60348cbc86d70e2c14140c784c60092035c3b900d501a68318dfd1c02031c6fb80691bf237fca338585076230cc5cd8623049659fc6fd925500aa0bd47d3428386924a5470640c78c2201a47008df90b62031c6fd8b9b04da174c3c1878f30a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x404481b805504fa177c82349bb85d6032c06984bb01a21aec7f392cd040a3c2c0619043019e060cc3c81951ee63f7408e852d0a5614948848d0100e640fa175c0cb01a612ec06886bb1fce4b3481c82051e160cec0619043092a125c82083ef11ee3c3c1338fd713760bac0f487b89377081478580cb030661e40ca8f7300a626ec08e86089377033c0658053023a05ea36ac3970d970f6c81e46bb8186139e2d59042840b030c102904280e740e4808807323464e9a25dc0c3208611862d2904486f7158496440739e163c4403990108677030c82184591e160816083810b8b563f9a061c111020a042c81c8f4d1e162cec061898f265240449db960481870cec824810b01860374785410f84fa40da06ec457018b411c7cb903e81871b0c3a9871f067641240828f4d021e3f9c06e80c3018a08241038203040a411481e8fd71f4a1b5491792f3071e40dc95c901106f6058481f40dd8676412408581051e9a043c7f38111207203a457b80dd0d8a1b443638f0b00b2253486c8637206e5ee466b84bb03c615dc7eb40dd86764124085810f02220fd406e90fb1fd2581c4dd40dd87ea1b2c35d833b2092042c0828f4d022240e423084e72c0e0374577903695ef41045bf903f08b641045bf8af7207d2dfe3618753067641240858f0b00b204147a68085021e3f9c0889039096a097c4b9953b0a32178c81e920520892bde19d904902163c2c088903915ee3e5cb024af78216043c5bf89bb9fce26ec2958af696ff01a42a38ba296c73ef47eb4b3b82163c2c08781971fcd2c560f58230897b0e7c81b433b822240e4185810b1e1601640828f4d006e02140878fe701d22c5481f84bd08ae5d2436186cb0ea654ec3ae86bb207a08241018205208a3f5c7d2837b20220ba4788833a86f70494085810f01960dec0db9223121a1a9c1ba85f925750dee09280cb06f6145c296852508660f9c680437b824a042c08780cf0196481cb41837b2576442412a90fd121e15d48a04b159312116c08890390616042c78581051e9a00dc042810f1fce065c58a91ff1f4a2cec25c918720812cee102851707da03a4065915d1fe23c4408a85291a6d2c560878fe715ef169c8224af1816a232426a89f095db0f840fc4ad58902261a476c23b00f507260e4850b11d91bd637a82d0940b0c0417d80af16c51fd605783008c2b52b42de9769059a106c3fa43878b7a5da41629275083605aa139d3b3070d097650285df140a185413980b522f2005c20b831916fe0f8c94e962b023e17d463c840d080e613c01983df058609743118ad52276599ca3484a895ab071498d8d1f2a3a5072502ca050c2b024c06580d90c29281656a8417081a37c230ad593081a13c2139c0b50b7a5be430a84170bc22b54139967b07c608f411a884d0582039c23d88cb1c6a499a30ac41b2df2185494e962b023e177c8bc82c5316518561f185df002d09ce20696f90b7a02d420384170bc22b54b3d83e3047a08d44268709140a09cc30a4ad5847635f2565d65d2ee929a615894da937b13f420296092ac125de16182cd05a124b605496cf1e71241668b835d2a591f1e45082c7096e42c458083a7099643944964749858e12dc85884cb0cf35b34872977486bb19e43a48dcb0f8e0d7415f833d074e32cc76f86790f8e0d7419e87491b960afc4268e51074e072c75d95971dc2555417d8edd2ffa4dec13f435d8cf23b7c3a48dcb0f8e24e432d8905019e038c0e182352c56394427784dd06b90fce272840f16290d763e387491b9619e40e183a7058e0fcc85f83a50d1635b47708fff20a6426c1ae8fc9044e209485a85891d75241633c87491b961f1c4828edd12732284163868930e924164828ee10cf23b7c3a48dcb0f8e25dc99c8ebb0fce072c3458f872c8620942cb80e6920b19e476f87491b961f1c1f98d6d08de42c40648edd1d7611c4728959309aa3b843edc69d0b124e2233ccedf0e92372c3e383f31ada0edc1e283c71dc21a743ed8ecd120a3b748e4928b0fa61f5c35f8939167619e41589415137a512c70d49bd88de25dc52a8f631ca119e63a48dcb0f8e1dd41f98d6d0d3a25dc9e680e72896386c4de8679159629a434583a90372072c98e8eba959711bc264933927a23aea534c7491b961f1c4bb910f1d76555453449bd8f320fcc6b68d17068a1f1c4bb87b50c5a13d423789bd14d3394452ac4e52b2524e61d98d16920b0b1c6a247db8e92372c1e287c7120a0b1cc3a86890b960ea452a86450c7e24e454081c70fb529562d78ee107e635b434e83b71a2e1ac43e98785277e2f7a482cedf1dc20fcc6b6869d076e345c76e928b0fa61e1448249bd88de345c3a48dcb076611c459d910f1d751c8694587d70d7e504cab88721181924e6a968d168ee3175c3b891c2920b510c5ef43f387e61d246e5456f8c42424a1f9cedf07e61a9c74e8ee100de345c76e94b7037260d41d987d316761dd4b7091a11d750fce68b929f0f8e0b0c15f834907860fcc14d838087e72f7c1f9826d1d9a54b43e3929f05863b7c0378edd078625dcb708ebb0ade3b84aaa8e5087e724e40378f45253e1f1c16183c306d60e2c53483f3296e3b7c15881b91dba0d641d9867b0cfa2cec48296e10f3e3aec770877b263924e65ef83c306d64a7c3e382c31dbe3d1415894b7037201bc76e834912ee) (ReplayFast.packedGroup 6 0x14c8d294fb0bc217f47cb98af2092076c7ff4153806e014c8d283ed084204ac7eb80c30066497403e825d02a628fc7cb90490486173c0bd901101860d0407080e506320c741649037207a0e5c61f958f2c4609945c9417b9e16404424a800720723c444c7870d0d9a3d343b584a70fa2410a0a9d1e5208d04ae01b811f2e3e030c01b8053234a0fb4210808f023e01cc095803303e6097468f85270a5e4c0c680986f187d04ae029811f02562d940ab412b80a6054cb5081b480e7047c0f7971e807f145c28d8447099a411201bc037207e0fb4289803f2086061478580f702f601cc7d2812b000e030c2d585a51fce4114266821d2c7e111c882851703263f5c67a86f10d9225a48528f4d202202340fa85292ff209020c9c053011e07bc08f930723f906160bd804581860112095c0c308b201147854073807e410c0bd8037207e47fc230403782f600fc8218007018610ac229823f0a2e13ec0c9811d0b5616947f3904522060874102819922a214b47858f4d0fe2090401b82d303be053c0c29041276604ac0394193832608fc28b803f208605ec7d280e91e16440c08540e9800e4dcc07486f11fce33d49b58fd6832708fc28b803f2086114c257842b02f6001c061933303263e9429c85990b2e039c181955f1fce440c78580f700064be41088fd7207a07bc1e291fc8327014c999823f02f600fc82180c30b5616947f390452206087410291510b2e3d340c980e7079209ca11fc03f2086114c0bd83e700d105ee0bd904708a200fc821840b080211a422e8f0b207e08fc7a6939f021508fe11f83e78a3a3e9438b810a847f001c4b486c304d60b4c82085ab0b4a3f9c822871704ce08fc7d2417ba08e00fc82180070186145c27d840b08ba40fc2399125029e051c39684011e164dcc37885ab0b4a3f9c822939f043a07bc7a68fd705a633d48208fa501260f9c832817a88e700fc823845d207e102c28b9043000e030ca878f4d080211a4785937305a61bc482085ab0b4a3f9c822821d04ce09047eb819919ea3e921f3c48b0922224c07195e523ce14e218fc0c306e90316003859b018900fe01f80c3063e0dd625f84ee863f0c7c2338f0b007e030c68d903f20820dd482284c309dd0dd600385190b4e0b4c7f3833ba73e3d3218fc03f09d10bae03e8f0a85a7115c0ca423f99ea3f5a0eac4570a3a06568e0896882034be47d2403f807e1254253840b0942410408081a5032a3f9a080cf4d000e030c78586eb207e115c1f484b512d21b0c3a9875108664e2c28b85190ac2040201fc03f1fce102c0cac0c30b4e43ac82241018b36411201fc40b007d03165249044807f001c250904123c2144c2bd904526d63f5c2b28a230ab22962003c183018a3f9c080904305a63c2cc3c81951ee61c5c8a886a7000e37c427d847328bd001e0618183018a3f9c080904303aa3d341698f0b30f208640ca8f73007e40e438b91510d4e047412081df03de3f5c11f903d2432001c239903730ca4b3c20590492596404478887c2847f03147f382d31e1606547b980c3030661e410c824103de1c5c8a8811d0202410c1e491612cc2437452e9526807f03147f382d31e1661e40ca8f730e2e4544353811d043207547a680eb0202410c0c180c304820f5c0ef81ef207a48647eb84730e62619481b840b007e4b2c80841d5818a3f9c11f81f51ee60754169c1012086060c86d423f820247e482141d5832a3c2a080c1010306478c0ea8f0a840b012c8d841d5820203147f380c303aa06547b941d5830607d4120821930f1049e18f84cb23a10406080812683273c2c01b80530a2e13541f783ed208240fc22a96ed221504ae02983d704e5049e7a680c51fce060c06197391e1600dc09381df30f211640ca8f730e2e06140959046830b145c1f783ed2082454c81f412b818a3f9c09380c303065ce478581951ee661e438b91510d4e145c029811d08b2077c7a6803701e204ac22e903f22a6410404993b32ebe01ce049903f00a614c4680906900e6125447b412b80a6077c7a68f0b006e04acc3884230a26125404d86d30d8e46f45cc8f10825740e47a685df20223c44180956e824f030c0c197391e1661e40ca8f73023a4b0a083d7ef2b19040606283e31fcd03160c180c3032e3c2c0628fa5030a1f2c7b940c5818a064c7b940c5832e3c2c03c80c38186410c062846081d314743d740c5abb2030c82180e9096612bc062904881d303a410281071e1604040cb9879032a3f9c1ba91511ee5041e10286850d16032c02481070a6e0fb49c393b32289041e0838fe701fe3d340248517040a1a14345833b0186410c0658375024e14ac8cc903f03363dcc0f5803d22a641041f793872289040607480c320863c2c0858517040a0cec06980cf01a2491c7a689690d8609ac0808fa519ea3f5c11e81d4820308141ba8127047e484a074c517040a1a24342868b0676030c82180d301a2032c81e81011e9a1aec7f38107259a3c2c81c830901d208341088fd71f4a14ac81f82d312d21b0c3a98fbb04be0f9c82082670256125403942d383060654b2c8f7306924882074cf0b006e40e40428205067603a416996051e22094c95f41018186040482142058186410c1028f4d02030404085420585d6032c06984bb01a21aec7f392cd20720814785833b13761e9416c82e905be)) (q (ReplayFast.packedGroup 6 0x3c2c02c803901e604ae8a39748824f411406185ab2086130c253846709d5026622f91ff30fd00462738193208a08a406184e709864b1481b80e92082022c0048f73000e03cc008845701ba40fc824898902c20c4428b937d1f49004607980091ee600e482282290186139c26192c5206e5d2436286d100223d340f5809919ae0b6481c831d27bd004636286e70d861c7c0048f73007208a406184c3258a40dc0749041000e02348dc91f921ee08bc16c81df2092210c18182b90576004409f411980121144229936d207e04068ff81b081e300247b981eb001503a607480f11e9a1294264810101e23d3400480c3041e49049f081f8820303c47a68101208a13242bb936482030404095410b87c640e2080c0c301e23d3408080e981d24112080c4a30aee088c1338493005e007c2e4913b0176461492b40f181d241145b180f11fce00247b981eb0332002a078c09300123dcc003810b1e16046481f845712d203c47eb81e502ca06fc00540f188de03c4822857721b2040208cc46f021603c48228f0b16c60fd40048f7303ca078411f410f81865cb2085c00903b60402040c0c3033e0202080c0091ee607b400540f1a08203a6102812a81bf4704038407385b240441749039012a61bc18c80c30681002e003810100aa042c785800b207201ccb038fc105b208c2039c00b2072042c785810100aa001c2ef80e90f720b6416f810e8017042c074810b1e16040402a80091ee6037c08c8fd7011e045c7d2800b022a410c078803d000e030c0398969092a125c363904107de498c1338251208a40dc25885a91fce049c1eb9049207a08540e7410b820201540048f7301be045c7d2810b2085040682180091ee6040402480df022e3e94085d189021504060808f0b2086001c22c87b881bf410c0048f73007a001c14383ef0592037c785807312d21ee424a86c505b21b9c0a0850f03c60404140c055050210842ef846c83c700247b9803d000e410c14382c901be3c2c4b486c50dce050428787b905b201cc24a94a30202015414085dd03c640e4118c2df235640da0f1c0c32d31040616c8095018608c49b0986e81bf030cb969043050e00247b9803d000e078c24a810102821b9437b846107de00247b982671e1e3f5c2b080df0dfe3f9c10686ca8203410c078828707de40fc25781e30a1e125400380c30b56169429e84dd1fce411416d82670606041c7eb819f0201078e8218287059203c40048f73007a001c04d86d30dd20504287853d03c611a482341e383c601a2164c45303c240fa143d04301e200247b9803d000e030c820849701361b4c3748141050e3c2c16484512d410b2600380091ee600f48219041092e0a1c78580c30a7a454cb96903e850f1164039423f812600247b9803d000e25a4039849521c6099c2b081651fad08c67859011000e40e47889024841f002493780c3041e410c23080c3094a4c1402783ef084e49040498009000e099c78795c11fae07e462a937b058240dc36a823b31aa2862107c4a506e90816250831e83c74a147a680f103c60fbc81f84af0186012403d8205033e042a102c517207e024c004800701863e9429c939b0362132416d8303001a4be41088fd7207a326c975905b0c79078e229903e83c311441f790fb018607840f18f6d2085078e26a8451001203a493780490841078622880c309425a84074416580123dcc0f281190d861b1437b86d1037a00247b981e50186083c1069045207a132497592bd02c906660048f7303c2066478581db87de01242338f42833300247b985ab208606642d3904502c2436481f856108ae0a1a0ccc20300123dcc08c8fa503323c2c07991650df606f40dfc56121b1066611680090362436a0cac495092e10840278f4c8327437c7854165a06e335c81c40e9a0861164785407392d203ac90a4037989e31d2004c009006e11948234037806e410c02985ab1fce01cc7d290430b563f9c0959045001211440038165207e14740c984691e1603a49b985610de233d47eb857720821d7c0ca84950675064e0b28009208616ac3e68fe682f713440734073823a01ca0b2c00902a7117482340138ea609ac219801302c904ae2d2904280e706640ab404599ce5c5a004c0371ade145c0a9812b207e00dc00380451e16115c0c9817b0de206fc82184af0b5603dc7f380090eb61b344b497211e99002624a812b207e014c01b800704be10cc8208009250a01c47a686c500e61b447eb809b19ea077c8768fa4837f001c25384a11e9a0b4c8204193825640fc01b800701865aac1f7904105a63d349cf8fe70b4e41142d596112085054e095903f006e001c08e811f22263e947eb820b02a6145c67a86ef0de21c140bd8f0b22063f9c2d59043094e3d340f180ed046105ee364800708ae4dcc4b49043094e3d320a9c11d1f4a04ac81f805301861474034845705d504ae0298037234a0fb4210849502563f5c0a9971f005a0454090811d1f4a05ec2dd90591add05ee10583ed000e4a2422584492c7e47b4c4390410a2e0394255904519ea159437686f90eae06fc23b838f05ae210a0a9c03700a60fb421091a512de00dc02991a507da108412e8153248a05ea0c2c843144d05ee06181432d6200b401b8053234a0fb4210825d000e05ec2ed85bd0b765c5c16882d5251247b442189c682f7) (q (ReplayFast.packedGroup 6 0x14e428387230d0a04bc133846708a206c4685865b0a2e002c0098905211a422497190831eae2ff41d9915280271c2c849401197c2019c5f340098c9619245ed40078bc21054b9c80cb24b90006000815300020fb400385171312111c82184cd08c1001e009904308c2004c821800b1e161164008803d00020fb407490410012001c29585230366287428a8194802300f40058f0b0026410c07b80e90002411c7cb904907da00247b9803900223f9c00380c3092a116403886cd0ed610bc81c85a5208a087429584cd2c7e06cc3989239030900f6009904300163c2c22c80688027030c37580008017043c000c0111fce00040058013033e436a009d03f1e16115c0048f73002603a4820903f00223f9c003825f0eb61b34b1380f50215002e00580111fce0004228808108a9002e01e80111fce077c0058f4d2086000402080f7007d01060749041002640fc12f875b0d9a00f40088fe703be002c7a6800100123dcc0039627007f477c785403d8026000481f80111fce03a482080091ee6001c01e904321e23c2c22a803901ee037a01ec01300223f9c00080e9208240fc00390f11e160b4c01f401380223f9c0008219207e145c28c904500b640fc00080111fce004c8788f0b08ae00247b980390432145c00380f700e214f436286e7007a060495781151fae079c0a0403da07e00040088fe7002643c4785845701d2410400380091ee600e407b80710d861d4c4b985e30d8a1b443a884b50a8e145c061821904820fa40b6803d1e9a347424a938b08ea15843138dc6807b00447f38001043240fc074904100123dcc31484971fae3bec9c540138a2e00447f38001043208ec0bf890d1952590c0624001a07e3e9428e8013000200247b98fa5022e03a4820903f07d212d402f80111fce022c02c825f00921bb43ab86d1271611d42b08627008241142b28fd70086077c0f88f4d007a026c07780a10d6e40e416c82430566540481b404380223f9c10b821300123dcc08b80e9208212d4045800703b2114c8219047245247e402190392f5e3d32020d03f01d241041f484b51f4a000402c843900921bb43ab84750c4e01042f1865a808340fc074904107d212d47d2800100b210e402486ed0eae11d42da862727161bcc3a6825f08a2004c0048f73022e017c04580c32092210c32985e50c8e19448e3901100821adc121824901323f5c10585670f6a1cfc05f83b7169a0d7c6bc40bfa07a0e4c1e0409980be03a4820808b00123dcc08b83e900821adc12180111fce087425a875708ea189c9c5856108a2030c039903d04220f041c7967d03b2006c4764073873e5932024cfa500123dcc0088fe7000e012202cc0091ee600447f380070eb21bc4024d6d10d95004e7d2903f01d241040048f73000e3c2c01c804900b2004c12f40599e16115c81f40499e1600047d2903f00223f9c28b8521208a012422891e108a901260088fe7043a00247b9803901d2410481f83e9096a001c024904301ee01c436186cd0ea61d443b58973271611d402c84e280b7597c82140598c8e15842ce9048809300447f3821d2cbd004e3ac875b0de21b3405f965080033e940009043092a40fc06180131e9a012478584672c22411410980491e16147423380091ee603a482084b500be001c06196510dde411c914903909da1bf42629048809303a4820800703a9004e7d28001208603a4820903f096a00447f380091ee6001c8fc81f11fae082c1f1903921be3c2c01c80f508ae147403880130d85000624a80091ee6045c0749041207e0fa402f80111fce022c00380c3092e3d340278d1d260a342c0ef8fd70416012407e903905e60bdc81b90110a3a000412391fa8093082c0048f73022e40fc0088fe701d2410402486ed0dde1be475481bd06061594822821d248e1344824830b062240e417990368093082c0048f73207e001c28e96508087023c061830301ce13148248317062212f481e40118b4e004201fd1f91e99004611680e9208200247b99045002212d425684b9207e410c824804900863c2c01c97490d8609ac22d91ff07da3e9401f9234808708b482280e92082004425a903f095a410c004846300850126004845101ba3c2c021c10121b50046822822d0092412400880dd1e16010c82180f102323d32021c0492092004406e81928023004481e820701d2410404580091ee6010c785803901e65d2402c86c906125d3c383903900e63d342d582f32372410a021c0492092004481e9045045a002406180ed00b6010cba793cb044e06c486d84e680b74114116800900be40fc02d80f101323d3202dc05f207e016c0b08fa481db03ec86f90428087004481e820701d2410404580c30eba1c040398f4d008616ac03e8467208501ce10380091ee6001c58a4049802240f410380e92082022c0048f73062e049c7a6803d01da03c4024819300b30164095404980123dcc0938f4d03d603b4008903d062e081c82280e92082022c22880491e16016422b916b207e45948ff8fa4809311440938f4d01e200247b980ed002240f418b8207208a08b407490410116030c024807b0362058481f805f0db6411c368846b00e648f2093d045045a030c0938451027e3c2c08c904309863e6209fc0c308b2115c821903f094e346a093c011207a0c5c10380e92082022c0048f73024e) (ReplayFast.packedGroup 6 0x514a109c4812f6259d4ac9420f804a083602a827e840f110ca8e820589f63272101c0e5091507de087867e8023101c6b1400997ba002400841f18476300c0fc41eda6060bfa0f5c3630e7a1e0a0f3c64b2a9507961368bce83c3078453041e3876626ba0f0c26d1395076e1d889e283b30b444f183ad1431075606283b113a20b444cb40ef8756031206ec9252a2503164fd80c513e6075458189fa818b27e406289cf13fa0374c2188a4818b0b6406289fc81bb27f404f87e923261efc3c281d7133215442ac89ed13d203bc4f740c593f61a444e780dd13f6273c04f806f0189075e037809e83ab1044ac141cf922a450c17d41bd8b764e740cc97fe836300a400c970e83572d241d98d2483530a2c6b941a5935e0ecc4fd41a3b1be29ba0ccc0550bc106564f183b113f5064ec728dd0830b035c06c866482ff4d5457d4165920a2f142168ba282c353c44008f3282bb48341d1415382b2408a0a0c30105f602cc1618032827f428c1d4412f857e0fca095c6490e41049e8c582fc8233165c96d4117ae02008a088d78b0009043e2de976d04ea09dcb7d84890065042e15f83c5074d04061e180fb8836101cab040f584ba1bd2078c4f7004103a6c1688ad01d203c4012826301ea343455994d11a2a2b943528349253e1b6412892ba81eb1564208861081e303c42a38cf681e3449c2ae89f881df1a9c89384fb24de104c66c814726a641a445240ed83922ebc20c860881d70edc9b740e98816641a025c04b023e07cc0a840df8516000206ec8a519be26d2062c3ad13cd030e349985d0bd500260048bdc817f02bc17e40a187ca5d4c38b82568137397cc6840999e3e0a9c8354081ad763c7a038cb6d04d22fe2033c3ff107101967cf8f0703163f7a005c00b00ca00041ad800708a23c7403880991eae020482f400b800e0194005806719721a9c02695dd227e09e49d990fd070a149c8dc846c81330194778800b00ce09446ca407180e20194003960700ce1a9c0058099003a00c4b3f90fd04e654dc293831d242e0444236409980ca3bc40338d9480e3019403386a72b160e12033c06500020d6c0038517011e0244041808d01263d5c78e905f21123f6c075830d00e2019c7db90930416046cbc140818e1e46f2038c1750122024cb7c80671b5a4b1c2ae87fa80cf036406b80651de2198a032c00b000e145c228824f00ca178c22195c506b638e4033808f012202340498f571e3a417c84490831fb603ac4b984b50eb245a437891711f6e0de483f820d2e61019e03285bb0016093cae296031091019600593af25fa035c1278d9480870ec45bc400b881a001492a80432f4624140058b6100ca633428180051202072cb12406597622f945f4986910fa016e3cf80598ed21e82021d7a30085011eaa081ba8087010c92a840d000a3ffa021c00700863c2400987552b49010e206800524aa002c003953730c63d2c7e293b1253e1b8a009d0791e5e0aa481a400b881a00140059255000e59fc2f08415109216bc2dd89052f22004c04a804305f65bd48008bb517ca2fa45d898690c8e10a43164043812a0ac41798f0917ca2fa45d895750f3e1da4b6f4013acfe17842dd9791000a241492a830105fe0cbc1588bb517ca2fa45d895750c8e1e643d484dd0cd9001e009840d000a001c005c091011a0bfc0468091261a070443b40078026002c22f800703464e6c2f040078016105422f8013071a00fc003400b8026002c03a85e108be5d4492e400b8016004c20a85e1273a1d546b8829c8017004c206800524aa3bc4b9c890501a2034c32f845f001500e6be583728027003c77880470072117c00980d701b24cac33188b9101e010ca508175157d010e40990152aca1a2c1a18685076e14dc298815d0b0a002c462836112f1004e2ee8403081a00e4009800f1de2212411b805904a218f403b845f00b6003cc0680430a72068c005404384a2011c0328597186e010a032c6930d561f1435f825104a6010c5be949b2221016e31e93051ffe016c0d5909280b73ffc02d81a92125016e0ff89cc80b3004c42482510bba003c778989f007201dc2068403002608dc982884904a2094c1d1805921de06a40ff8a9080b3004c424825304a20e8c0078403007208dc2ee845f1de21b8c12880470c8a5d9c32d965d07ca462411d85390b0a4f3c56640498d261802021c6930d562e3454840398026011c8aa80cb24ba577406980cf01a24b948ec91e3001e3bc422f84110806212412895272d9a35141be8039120a0ccc03289f51f1a075c4fa8f931eee3de47b78f751ed2080c18a4039a2aa5b3406780cb23c6002c1c6929f27ae44ec0fb8a908027117c2ee8411081a003c778801300720c8448240398bba00e201fc027005a199a01cc04722aa5b340079603071a002a009c45f0a0e009c007816f00ee528429c87230d0a00e40d481a5023e050c43880430cb600fc005c013001500fe01f8904808723a426492c90b32465407382c12ee900fe2c2803f1f0a603cb628c98807f0f941db87cf304100e622f816f0e461a3c34285390b0a141c233802f008e003c09781b904ce23a401c90ef007e241435587bf0f7a1dd486280430b2e012473c92df1d71012673b98208087088c2d0900103a601062a893fa807f196cbf185ab007b414485b85e7213d00e6017816f08be)))) (q (q (ReplayFast.packedGroup 6 0x9c017806130e205dc353872317560a24283834d0c1e0e241e981770d4e0d3439185071756183c1c485f3003601fc14483d11e120b7c75281968513141c1a6860f197101860138177069a1a9c0aa841721ea60fa013c02700c21774b014061805a006c13f802787160d340bb8cb9005e006c01680272ad61a9c39198bb099a0a24b23844300c10e5e99388fa843b2bf4168403f882a100c9d984430c3a16ec1538c34800f110c30e840d007e100c20a82a7000e43fc42495c3019613ba0bdc21d02f50df64ef86a11d550c662c5831886f348b4b04948b0a290dd690683a480273d2c9d88012865b196c19641979dfa065c7ce436394f610921afd4bf195d0d661dc8fbe862f09b41ac87370e721e243b84211876e3efa006c28b068a1a7c2d8826d277e1e0c3c6873d0f1e1c7439d835f06c617ac44182ab055a51fc10883170c9a0ce40c3800c86e7478c8f5830086c30eac1034341ad9a610218fc3b307562b820f8c3b301d1028605081f105c200dc1a08361000a0ec462182751ade24c418f8373028621221b9c0a1006e07c4170834106c200141d88c4307565e0418f823b1ade24c4b998403046d0d8612e8c848683028401b83b3161507c60508e5f0b6600dc732869123a6632a050c5470ab201a420880a1013e0c7c74a982b19e21aac1d883b30f7e318458e8775224a052ca14823b2e0613d474581f92a9e38ea050c31f071602841a0833303e244921a0d29f07860d0416894ff05e60e521a0d28106770e2c5de40a1863e0e2c0a58333253e0f0c05082b3056252d4352980d25ae2a3a199c5472c41028618f8333004a0e2c94f834905e20282199c31f0296101420b833307860d244de94e286672b945718adf3086151c97f431f806a0c7c3c9841114410c7e526867714a50c662c38b2c862b03644ec86de862316f431e8d452d9a2b2a09fc1cb027d08ce96c88a4840f286410385471419081e50c8311142e0c543e286bf046628241038a1114363d8c322864b29de284a18aca1b23262862119ca1b143208cc0ea8a148467081c50885bd062a282c50d8a19232603c41198a0e862b081c20b8a10840f2d0c50c8a1b018a464c3df831514121b045058a19013e286c8c987c50d7e1fbc50b84dd1ec61564aa38645013a081c50943159432593c20583118ab20272185c39324bd07563488627061603148c987c50f7a1afc86283110c925734ad7886f0d6219a419783ab0b0a0edc26a81d5062a28d42ff89a6862b0c4431391930f8a03141d5971903a90c4618580c50d22297c2d991d305bd0c2e18580c506220c5431391930f7a1dd418c83ab142e0d24a5b831f0372295c33a91a10b1215ac5368a4f09ea1c6218fd6e113590c6618580c5062a189c8c987bd218a1f1435f86492b5e21bcc1a83ab291216141d981d5063e266c4d28101133d0c568c987bd218a1f1435f86910fd61fb450086492b9a21bc32786b1075619a407e83090b1e48da185c62723261ef439e90c50f8a1afc3ca835b062a0c4418587990d22031418c83450c92496443798352b5e19ac358889f075619a4aa185850b1e0c243f983b303aa0274c28831f1346571c4d4431f84ba28cc50492db14610c6631391930f8a1e5418a830b13c2295c3fe8319063e09742c2858b05be00948008a4f30a208dc96d8a672e0e583218fc62723261ef4862869129e21abc89b967914ce19141db8a170fce032407a81cb0d0a528cb5f83a6863326b406243158616162418a91930f7a4314437967913c2285c4bf80c5146e09744d6431593ba2802188c69128ad0c2e1d6862705b20752181c78f110502760628a2b013a289c18182310756075c50343038756281c04e8a2707620ecc4e9937b133902760628a2b013a08c451685b3280e09b416f409d94560ec44e9809d04ba28745169193156a1842175c4812c924992174c3b92b410b7e16f9881047d0b7e06283ab13720ec44d983b3132a0b7c4e287e11396027c94f82c30a8e27042a88205137d0b7e16f9881082208fa16fc9a113950b565bb97d702d32fa40b48be905aa052c2ae89c885af0b0c94f42d597d20b542a3926f17850b560b48be883ef5be40fb415da02a057201fc01b007d0b4e34b98c6859329f4bd142bb8982463a15cc5bb31d1095e1a78256856701bca6442a78b8e3782143c38b09c109e60748d2084e7195cbb1426b8d462faa134c5c33135099e1b3929484c31574c5f425f8b8618d212bc5c704c109260378eea848716ecb3f819931fa30d41a4891084830d24087949c847f2d9cb168ba517460904118823f16ce2e5c8c987c50d7e0ec41d98b4f14fe4dec5cf95af0c2109065d1823f16ce0094131809f174a0eac3488b8321a601bc2d98b9e847f2e8c5b3823f04622e9404f869107562e0c868806f173d08fe5b397eb04ba584a118ce13048237a411f8d3b1c2a1a4435582311c0613dc2ab8a25071642cc6c183490ad613847d34231998208c411f8d3b19825b845584241847e34ec70a86110482384c34886ab0f7e1ef43cc90c52166360c037929f13d6383a120ce0304861614709823f1a76330470a8611279e19241204243847e34ec7098243275a5242121ce150d22184411f8d3b0d561ef48628cc100d24474120ce0f00de08c211fc35b1046384a118c3ab1b0508be3e38748843319fcbb68903021e) (q (ReplayFast.packedGroup 6 0x44e3db802481e7188457440398062172c01c40798052024406b933304d205ea013c0270802104c205926f028a097c03c9697006601fe048817a80f3009c200912708160b14be9864102f6121c63486a30cf1014e13f825500730b140bd4027a24e102c01c802515ce449c2058039004a009c200841109f6104c00c9565268a53e49c3956128c20ac4161933d246624141b7865b1ffe1884a46905703522f9201cc02708021044209803927fa53e201cd1270032104401c8ae6809f00cc9c396b2804f449c2058019004e604c03c805322ee013a029c07924de104498b84010826449c20580532ad501e60139813080213ec20980790d464cf496090fd02de5a5c87f85a080f301e4208862080f349bc01398130802104427d8413224e102c0a28b990d0a09fc991825100fe01dc91380790a725704079831d05f903ce00c83cf01ce48c4a71407f882213ec013814526462e6434283d5081611b44a6807f0a7206d4be887b280ff1044209827f04a205140139813081600642fc8d132fa241ba01cc09f15bd009e2088413081622a422e845f004e086c1148225036a00e40d74027804e117c22e84110816104c45494a300324c8403f802d04a614a412782511a26496c1d4929b24de00e4b038ec7013e2ea201cc1a7007101fe27d8d2c804f4cb400c840b224e10fc013804f08262a242058413224e014e16196f4809f451494d9241258a0be2013c40b004a10fc221964108be1174a5184010032086c114822524b622340d794e31ffe004c76340198032059c07986a709f643f499186d92575006600c804f09f605d4013933d0d4e03cc0b3805307160962013c027009e059c8fa8ffb2be5009e027817509f6102c28a8419004d014ec71868c809f49bc00c805302ce03cc9ad98e3009e102c35384fb0e9e0814981929f00fe58c445894650e22165cc36407f89f61a9c00c805302ce03cc9ad98e3009e1d3c1029303253e096c88f840b196e01fc1c48537269e0f2cb2b843f23b901fe00c86a7009e102c0798cb709f6014c0b3935b31c61d3c1029303253e096c0bc81dd1f0e01e4310807f087e465407383c9065901fe20580250225014e02784fb267a05dc079932d2c126152027c18b03ea014c079801909f65a7c027807f004a5a14639819709d20db4846419789d23e3c7948fc7216e061c7b2407f83ea013c14a80f308321014996803302ee065c0c280b500fe181a0cbc0f3003249e41ec8b4d05f5013e0fa818b0bc6059c07980530d4e13ec45e804f08324cb40cb8cb923ad065e99686a707aa5e9c8eb404f804a108c02784e918e6065c828902f20ea09147ae40738d4e05dc5ad8073071107d60b380f300321a9c27d81f5080a4d6c2e6930304b60bec1ef83d925d907d60b380f300321a9cc5e935a8227196c4828fff1e823d2c4ba405380a6044c013d32d01e61a9c27d8537269e0fb4b1f84fb26b661544fb802682274cb40b380f30d4e13ec0bb80532212108c019930322f2044a0c5c1670c4906161ef830082cf0614996816702ee0c3a0b3c0f326b606140b385c109f61c6435397911f95061607985dd26b5059e20886a701e613ec38c84d702ee4d6c2e085bf0032188c20e88bb05723fb4999896f123e0614be24113804e0542084c65b216d03ce084834d069600640fa9263054a0234019830f080a0fb4200953926da145c59e802509d218940898c7306d20d9c1b28f292156426484f900b1f8e4144079808b096a062c8af411389d21894c35816702250a960fa834b069a0bcc019801906920a9459e96a485e70d340fa810905e64c540a8926e85e74ccc06a8bcc854b04241a68349061e104406a9333262a2f34b45839683eb0d2c1a480191d35042600c834906963a6c084416792a64eacb6083768227187cc47410982124ecc1f188b882130d2c1a48019005657cc1f18109080a56fca018d4a821313ec28a83e107c6205c1a5834900321a9c27d81f524420bf4ba280e507da32c497791dc8033059c1a5834d0212498c0b3868906960d3400c8109054a1a9c27d863b0c82024401983ed08025284468853702a205e49e580a928361a2431d864127960bc4268834909d24774910935702250a9614486410122315a144c09310b1042602980198212015400c417b8c7a50dc3204019821210640b38349054a00640578b6b00aa24b471f8c548213059c1a6834b06921a2427d828909a64cb401984050802498c1f6863b0c8254e41608109078224b48a782b705e60f4c0fc823502f60f8438492cf06ee3c4430f823f09b242321e9c34d06921af493d913a8783059c1a5834d05124cb40198349080a0a92084d36d021201ea152c02515cd0a260b386892e1a059c1a5834d061e09fa0b3c16724dd065e012930b18e613a48178f2920a23e3c84682a507ba0b7c0c8900a82cf4d6c2e485bd0b96620c35384fb032e059c1ef83d917325e441c0416789f622e4ab59069029e059a0cbd88309f64d6c0bb85bd0b961a9c0cb83892a925e420cbc3d509ad059e45c8e631a025ab40a8407f804e2d6c111807f0b42009c940407f804e2d6c111859714e1018622f8722804f018400d802d004e01fc0b3815480ff01840bb8507267a009c0aa840b004a1a9c7a28ae680c30184013815500fe006c0178b31069a6114211407f803600b420b827e80c3) (ReplayFast.packedGroup 6 0x1efc3cc810124a206bc10d888f0aa2064a10dc7bf0f7a43143e286bf0eea1d8c043808b010a00ac45b88950ae24934acc88971112084c3fb42058f7e04043cc9251101a01bc45341f3832621a40eb88570756214a080c7bf040a07cc08088a500de21fc10d83ad10a5086e45b87bf03e622943de90c50eea1d8c0c98083010e022c042924d24be22241c3889682031efc10283ab043608a403783b110d201bc3ba8763010e022c042924d24be2484080895484530eac394883b0452215c13281f484530eac3b1822507662042112c25d24a6235a10dc8fd00de26120f9c7750326020c043808b01124b5c0f987f7116e0eac1d888fd10f20d2494f83c305864ad46a7894107664924419939712c1081644e83ab11d601bc4b281f312d907d6042808905dd07ce0c9808b0112493c8c941efa5b2250c92841ed8116021424d41b58c96191c4c241afa2b623ba0d4c25f2ed9069ebee8197858e2d1a0c9c8b30116021c0c9895d034e24ec924877b0fb226440da8197100606bc47c81ed12920a1c467869d0d5e1914b5183b7035212dc4c092a5131507b60d3853d127506d60c9895d0b1226420d7c3ab1165069e4c888b3034e064c0cb880311662574043808b24be0eac47c877b0fb21de43ce85890112449c4a4898b0b5a0ec4a2492690c8a21d43fb80231301065e2a9893b032e15244a44197832e22ca0d3c3b3105d065e1d9882f005606a20c9c8b3032e06bc4c08193105e264416896e1119e1a744c581cb1322021c0458085011219240d39415124e0edc05a80c9074e033479f41af9166064c4178083035e50e40e583b110ea0b1c540926b125e01349c341af832e22ca0d4c3b110e9069e0458085011249dc9264197875623e20c9c3b31165062e343850109fa13fc01c883f152600ca0bbca052ffa0bd2093c12702ee009416c85cf04f505de0c991930f7e1e140bb83b5032e13f40c5938f174d062e8c987bf0f0a0ec416c85cf0315065e04f83b10326464c3de90c5076a0b6455c8a91049252240378b8e8327027c1d8817705b202dc1d685590816328a093c09f076a0b6409380b729e905de04f83b505b2173c0bb83b1158a464c3df8a910f0a01bc0c5cf9b046505de04f82d9016e05be2a886dc824f0b648be4113879234f206ec0910126035c06c8fae80f75be411b98c1006501e601c827e805749bc893801900560e3403d402b803200ac0938f3d01ba051c12f81130d4601e4492890f183901ee06e80190012449c0938f3d00f600ac0a3825f315e05bc00c802b01ba044c5148275319d05be8e6861f272901e600c84fb0d46620c03c835281bb00ac0049127024e3cf403d801901ba1014492840907da1a8c8e6861f09d21e8a06ec0190056044c0938f8709f6051c79e9127001200cc0b7866f1a024c0cb1c80dd30b2528cb3f800505f60aec639838d07b2421482e907b0722064a0b7c6a3024e3cf40a380190056044c019800902ee45440b741778d46049c79e8147003200ac0898033001205dc11a816fac5605ba0bbc1271e7a051c00c802b022600cc0bb96370caa02d48ca817882ef1a8c27d81271e7a051c00c802b022600cc004818b21c214cc0bb418b824e3cf40a380190056044c0198f87001243e48758177ab2605bec2691f4822713ec06a93332622204c35195e2805713ec0a381271e7a449c00480191f0e236c0159345009e47a41e39691202900ae27d91271e7a01ec0a3802b080a10241f691990d0a1a8cc5683750c3e14e42618112829f3e1c0858a5080f7440c03d80ff03f5049e93781f3028e053c047801909f6049c35189d910aa05bc1a9825303d905be047814f0d46449cc0b9386824f05bc93781ef029e449c00c96590012049c0bb861f30fa0274b0e818b25120fb42cf95930845062e29c90290f4505de0478009309a28a2093d26f02de07bc0f98019024e0f920b7d12700320e32089c7a30225048607281bb0629044e1188611104638a42268c7310960d72079c3d905f501e687e85cb31d9014e66182fa808b53e45aa83a680130064013981b0826009c00c8009013e011493781510242047c029926b15cd011602284fb0a2a051c20984010816014c01c807927a9014e00c8009013e10440138fff0cb60e342b7404589f614542088027081600649999631040a01140bb833d067e46548a7916101e50116b188ebd2fa64654029400988261004013840b003213ec00480450a2a051c03c825f040a0b14be9864109964394029d1f302f24e7c7e1404580121044013804525021fe49618379024249ac56f40458012104c20080270816006427d8045058e20fca7c86890d020f1c1d496592bc50116208800908261004205804500a60092022cb35075e370a004d26f0cb6104c208802708a2006416c811303be05bc197833d067e0a7c1c6862122aa424c78e8fff001201147ab83e3313a1ee20b7c1130822102c0bb816f06dd05de2098401004e102cc2c94d5009605e20b7c1130826100420584fb02de05dc45c93d482ef43f4012416f88220064013840b02261a140b788b9040a05dc15882fb049e63841c686212c0e2ea20bbc177075609e468492d7114905e68d9830082ef36f46e092d71b7d05be0a384130802009c80a8205009e0b0c0b741138822102c2098401004e054408f963702260dba0b7c04b05f9))) (q (ReplayFast.packedGroup 6 0x3dac0d6805a80175e8c094861d0b7603dc6ab800b2106011c060840d08a2178c0078f1d02c6131420893db211225cc3ad86cd022a02344a5893d1eae150c4b441158c3a03dc84184510bc6011c0b184c5025210349ed908912e61d643788415080616ec6ab800f1e3a0a9c3528849022a55020b1c5bb0c3a03dc6ab800f08d904a607b861d0402495207bc083008e18742dd86a50bc60d6c21e84430c1a0004840805d02525be492a841108b6066416482372a8246ac8468f1d037a586482f80f70ae615e41868291211e3c947ed41298c3a117c023860d0822110c22081292c0e632a094ce190cc1011e060861d0b761a94309929114960a5c094843d0b761874309840d2df2499c0cc804702d6438a094c43d081a528c22f85bb0c3a184c20a8da9008e212409494fb0e0606cc02d40c183e6030208ac35b022a04a409694fb1f6e3f6c7bf820b030e058a100c61d0b76355c0078f1d052e0a9c20684510d4a5be49b381990806562c0238849040204a409694fb091605ec7db8fdb1efe58648d6818705b259cc7ab40c18c3a16ec6ab800b1ca6003c14b9083054e103422886a506b6028423696f908061054ac580471092080408a8129025a5c147db8fdb018242220f9c61d001607cc32286a50c1a0284b7c84112b160e041db90c71cc907ce2dd861d081a1a949488a4b01425be493384152b16080487141efa82e0a6a0f6d6cd0cb638d42628f6d2fbd07aeac0943283c709b418b867b0cfa175ca37851083c35b1c4824161851605820edd1910ad107666388b56836b33fc1d98b24835f0eac6db41a5881a4b220d1c3ab076230820cacec91a0e539c0ca85511cd906560d18eb5032a104470541a397a2027c0d187bf0d5655e42a880191cd9068e3c292d907563b0c0378dba832b068c76485550a9639b474991270329068e52d855f1d9106567228b2c83273d4458882e3203104ee1fa83fd0c3504060bc97e881eb22941368ed281df634c2f040df82762de2062cd5f01be2f12045d293051607aa044cb45168219245a4405b818a022402d808b01de13f41d983ab135e081c9e288f7221d03be0448a6f011628e45398a592aaa29da045c0c503c6022c53080891eca29cc53b8a6f15e20b446ed82b50f2d022e04481a504ba076202dc0c503c6065402d846f011203bc12e808a81df016c2378a45100a03bcac985f5046a03d4158884d0a9e0cf42728a2a81eb03bc02d846f0bea08b45398a61018a0d84ac984d5011229bc07a8a5914ee5df49f590f281eb49fcbaf910e81df016c23780890117068c0778207221e140c01a405b94e6022c0ca80c503c603140448a6f05620b7c07a8a6104ba016a07ad24b1286510a02dc08914de0ac451c80f500b618c207ac0891ec9022e062808b03c20654045826314e60bfc17d8095065e069412e8a39249a1da43d897ac81170654062808b03c60224537825d018a0eac103929f140603d41978a731afe29dc7b2869d09e64ce41db909514b103d694f8a0304ba28e40448a6f05fa025453b869d14e63d9492693390ec22964862927327a1022e0448a6f14c23d944514089818a0d8406281e301122984062937b03b5022653b808314e6031440287ff07620ecc1d589e3135e081c163806f15024f345018263010e2414791828b1975021e163973a810b170cbb440838326020c35581930d2222dc0c986910d2e234c1d581930d261fdc3488695010e02240458349050e0214403896d0aae61144a0408b83261a4447e408983261a4403788fc810f064c46f806f01410216427898504da07ba041c7bf0f32020c042819312ce25ec0eb8086810b1efc3b188ab10da022c04283b31052097424e8922810f23cc1d58278810704043df80f5035e064c04f87bd218a1d8c3a28083011602140da88c112ca25b434b808711d60b1c0f98089076e29d405a924d12390226358940f03d9021e0438089073107ce41083b3113907b632296c70fed06d607a87bf035e1ef48628763010607cc32281b5114a21ec45b82e910fe240c33f96fb111208dc0f68403110906d60f981b501ea1efc0d78763011602141d5820504ba08949bd924d124108169e39497010608620fac2c712060c420f9c1b501ea1efc0d7874503e607d20dac0f50f7e06bc3e287950b5e16f42dd88c70fee06d4af4884483eb021c04488a510f622dcbda839910fd07ce3df8763011602141d5924d03ea0ecc0f941f584ba089492b892083e7209cbda8810835f064c04f87990ec6022c042808924d225b445b924d125609741d9883281eb1efc07a87990112022c9348879076222da07ac0f5308e21a207ac0870326027c3df8775011606bc43281f3000a38b4429885f07560ecc9248857101203d443041f38f7e1dd4043808b03e6218492f887883e71ef486287bf0ec607cc929885c83e716f40c984cf2ed2191419292e70c2a542443c41af8762064c04f87bf113a21ec41b85bd0eea1ca40c9808701160b4c0fa864504c618ec0028e2d0902223c924889682031efc3cc810124a206bc1d881f3075a21fa0f9c06f114906be3df8799020249443ba8087011607cc10281af00de5b844aa9249126a00ac4a241af8f7e04043cc925103261dd43b18083010e022c04281af04360eac114802b11fa237c2b8924d11c603b446b42298756064c2a888dc8437) (q (ReplayFast.packedGroup 6 0x1a440b18cfd045222940da86490a8e33bc1158cff04962dba115d5c7008a1aac969944a8453226416389030cfe00e4b7d920104ee498a0b1c5cf046207d411582bc81ef2cac11f8acf103a08c40fa8a9f0d2e0af45918b2901ee2c9cbda89030b7a191457f883f0d56100c3e28f01008903de54f823f103a08c40fa82bd16462ca40ca8acf0d2e206c16c95cd0c924f3c86386ab042a0edc1dd87c50d7e56b407b824b164a16ec0b18229270e100ca258044845320741d182c3186a08a211fc23103ea01bc5938b2b045606d40ca4231875651c2115c22b15722c8c0eb8195164e1a442d991d3150908ae03a87bf0f320ecc67e81d7253e065445282b12efa09e20facadd076632aa0daca9f00ea1ef486287bf0f320d2495480c1036907aeb6385c32dd5073e57882d0820f041c190864b045505fe17094a8825737646ea86491ba1043e160965d05f903ee06e937b03e9027606e81f480d31a64324812b0e4a4bc2022c09d00d2073c02280fb021e08c49bd89072cd6073a087c06901f601140e781d72cd6241a034c09d008a00ac0348547039d027608783b1008a073c2a3961b0aba01a4893809c821f011448381ce808b05fc0f581cf0d2203ec54b8ad7110e0b1c0eb82312f6a19fc308890302c6191408790c725aa0edc1978045019e5dd20f5c1cf01f60ecc54b8ad7102a075c11897b50cfe240c322810f12324f3a07dc23f03d62e840e7823f03d62b5c07d809f253e0ac403a87bf0f325df4308423f839e03ec04f80750f7e1e146658e23047e4b620f5c1cf01f6027c03a87bf0f0a4d4c0e780fb013e01d445283ab0762361461d96e1069238143f1806900560a1c6f68557013903ee0e780fb114a0ecc57a95332d4d03ee14b817f0462073c14a82970c222b5c8c986490f8a431c9e786bf076e56b414d83b303d6162407d8cbe8537184448c95af01f62baa14bc1cf052a08c412e82970c22362c8c987c50d7e56b46b083ab03d50a5e14b81cf052a02840158df2852f073c14a82310c2209740028277232619243e293cf0d7e1614ad686d71a5d0a566488c18843719243cd87d518c5073e6648af90c22568c6c4821b046238a414a8e2105a22bc4ad18d89052a0b44710821b1c5218446f295551c12073c9e2841e852b086c71482312b4636243088cc9122e244c0378d432b3a003616c82c715024f341318087120a0034041421bab463624664821b1c424decace421bab46362431382d104ba086c14a95a31b12189c1688611039e4f449e98a691c51086ead18d890c4e0b44308879d0fae0a540e796e125b6350c714821b18b10a566f286111c1255547144291832e170cbee41cf9992073c2cb859915f2072c0858f872a31073e0e7868b155a4aaa0e7d65b19924aac0e5926b2c8613d471485850c22073c28182950522097457c41cfacee38a471086110c921614034869b0d5e1f4c3cc87d509ea073c48285b52aea5724158929f1a85073e7148e210c2219242c280690d361abc3eb86bf0d161a1c34182970dbe19ac19781cf074a15d42cd41cf8786073a14bc68b111508fe136823e852b18441188e290b0a0a549ae8904852b140c29185250d16245c14b84d1052a0a6cb3b959d0d161a1c563429ba09a19849fa8329074651b48e642978d0e1894a5342958d160a5427d841e852b1674b2d95f085233824c5b92831c410a3e1a78f4684d31b8c16889cc84b7305c776425986925a14706424589b208fa0a9c27b02a500f64828c7309d2188c01e40118c460042120cd910756334a0f8c1f1166508b6a7b836282ef08f40679349232a02a40bc817684530c6458d8b20844b035406c85a2843701a42c58e28843301d4c4b420b993e0a2c5bc42058ab2153c7354201956e32820f9c5bd2df60b1c90095dd12c5030e716827504ee6002060c1b10b760d2490781a302c610d2046c0fd09620232045c64b0b620d6c03a80c328ce079ca6890c70f8a0a3c3ca86bf0e264e8caa384af01fa0302006c3450d3e0a2c006826d2956459c04587830a3e0c0a0dec1b11a9d061e0c382b2836309d458c41a3814201bc0f981bd0a82068c54881bd075606c403a87bf0eea5be420b88e111e2239446c93350b2223fa0d8ce2d04ea5f1a0d1c1f3034609747168275037a01d41d587c50d7e5f1c46a88d9036223d426d832f0ce1068e0d181f30b7638b435295b321f646fc31b84091a7e105c0bd41a3837a01d471683ab0d4a1ef48628d3f0762068c60f8c2718521d1c8be41f38822080400581bd0d4a07cc0c3c349071601bc1e1818683e70eac0f942018142394c20881bd0756002c20696f9048207ce1c5854c837b313c208957a8367351c8be41adb06a56bc6674187a6823832094c5912a9a1d1c48590ba80eb464c03a8e650d56464c34a8075129e028467d83b118ce04a452983b315562c82094c075232634c203ac18700ea00648c985590aba06b40948c3913ca049c53141ad830e01d400c85bb000e547c60c418780ea006435586932326320409385591d9e104470e416384ee21ca03ac16302ea0e2c35586930d1e464c6f9982108864cf4a3c87230a0614149ec8abf26ee0a5487f8075119a5c7c0d94163a32608aa094c231024e310208acda70aae081a041c08319750056041801481ef020c3f940c181064bda046c0830dc1011e041872a801f) (ReplayFast.packedGroup 6 0x20d40064295a5b60032130d6e5158508ce6bb8d732aaa3532114cee72bfe3a8a0a7c14f229106a628194c52eaa4cf20a7c14f1a1e0dc431981a900b608a401582608353343c1b881a904520a1c6b5800d224e08ec73984f705a23b6c3028ed3001a3b5c1b78c592c561f4c0dc9196835300341148313224e39cc27b823b1db60a1c6b5869d0c0a036c76b8633058e2a040f097fd0d5e06a43e9846f286108a6319814f04523b4c6878e99001a0dbc1b88edb12d602d413e8ed70a8a192499c80450b5a11bc0dc810b14a908a66878e9900de35ac1a2814f001a0b1c76d869b0452191431f846f24ae16bc45f422989f253642d687d303721dd45c28e66829f343c1b88633029e452405a81cb203a58acc5f823b14c1053e687896b045208ec11983ab1b86072c412910f040644acae0814f02fd08ce27e850302fd08a602d822909fa0982114c05b1a1e25ac114911703962094887820302163e1c16d97c2845300ac2a48e988407072c16383a7279a190c90641d5816a003413e81cb02163e1cb1580e707b611e40644167840a059c0cac5510aba39d4531800909f644945664167840a55742a8855d1c5e075400484fb224a3cd2046c241302201d43de90c50f8a1afc1ad81671b8a239c32486912b5a57349e786b10b1e0c240464167875e0eac55d83ab14d60cbcae68d10807b00f4738801901423b5a01ec195007a0d24742807501821efc3de8e792b963a1a01ec167037a00f494f83c3296e0ac40dc84091de6105c0068a2f040639647ff856c840728bc006834900ea1efc3de87c10eea4314afc820329e211c47274203801a5434afc403d882206f494f93090812059c22584171c5a196c01e41959da239fc0b38ea11dc609e403a834907660f0c59f8ee5272e06520ded20f069206f495a41f7816a09f41d18a75043a04ba0d5cd251d1206ac76d853d1d560a1c6bd85b3068a0ecc5a4823b253a2fb4098826d110106ae12e81aa83cb102c0224137826e2b6409c8aae83b30f7c1c141af83662a44a5a92a9301906563f1800c82d30edc9c9415d936207da07bc6491149031e2ad8044811b0efc3a6808c801b031c0ae800d01ee05a40eb81ae82d3031c006815d032a1a448688ebe81ef340c063c16903b200340ae819501ee031c5e581d703c9031e04f80750f7e1e1496c8af1018d05a6006815d013e05a410180750f7e1e1466e92d918d608ca101c00d02ba173c0eb8127233608a20b4c169001a03dca2a802b2aed05a6006815d16b206520aec1690406057414a841119c10a562a8800c82d30ec40ae800d040605a42a8841118a1080e102800c82f744fc2de817b25ce080c4c3416981ee09740b48295053e0eac14d429f801a06548c987c50d7e2294ad78cd0853700340ca829523261ef486287c50d7e05a407b825d000a09dc13a86910536363c48d8e43251656b41db83eb1bbd0a6e0068195052a464c3e286bf02d256bc6da80a1052a05a4006819523261f1435f95af09ba551c75b895701ee00ac11896a6852b05a400680f704ba06549bd9193052a0eac5648d8e852b03dc12e8ac919a107965b783ab171105a607b8d0302d24dec0d74169801a065407b81691d7e340c1d58db723261efc3cc87c50f2a1ef4862829503ca3ae214ad8512fea35920f2c0f7001a09740028d03032a0eac6db895903ca4f3c747823f8bbe090a0f2c5bb01ee003412e80051a0606541d58db712b209dc13a864503ca525420182058ab201120f2c3b7078a0f0c3e793c31d1e4f9422298fc82bb53b40f28db3001a06543488eb10d561f143de86bf218a0574006869101ee3abcad795cd251656b44378e4103cf0cbc1db84d50b0a17fa0aec00d032a254407b82c7279a021c756815d2dd2079a0f2c3ab19f90576018801d001a065407b81d710723ab41db93931d61003668282051d6607940ae8e47040a3acc00682e51a0a0eac6dc8ec509b631ec726897d065e0254bc38ec10c920652006c19502ba391c1028eb31a0a08fc6b383ab1b7200347608ec509ba218a006c19501ee0b9468282051d66256c4af800d1d8908fe68283ab1b7208fc0378ec0847f05747238ec509ba081475988630329081617280f72ca64dec7628ec1032a057472384dd12be56b43d390c5306a3a44015823f120a08c41028044847f065417280f72ca64dec762815d1c8e137476095ad0f4e43143d587870f521e645e795eb2fea359a118c61d04850576762815d1d6603dc12e82e482bb05743c295871b7208c42e885d90b5e098cb07932518dd08c6ac38db901ee06540e78ec082bb594c3d480f70462057405a82e482bb0a5407b819512be23242548ec1047e232c0ae82cb04fa039a0aec19501ee0a544648ec1119612a411f901718de11fc2e7895f03c219ac197827d02ba30dc0e080e70d12103c30f82978cb218f211fd01718de065407b829712ee078411f4297a23608f40e3872703fd0a560ca84d521b256b43348aa91d82191491c890484fb08d4a3a41e18c8a192c0f0423180aa03dc3d485cf12be08c463782d104fa2c049c383a9038e61cc322823faba22f3a118c19512be03dc05a8af11d820b1cbc38b01065e4e1c335926b0c8a1e2a115c4db008908a65fd812719f907d62068044836b104402241638bde17b4356967081ef2a7c11881f501ee0ecc0ca8d051a06))))) (q (q (q (ReplayFast.packedGroup 6 0x9d41a48f452b9d002e01e855901420114005810d005a05d4b84850302de09740028237126e10eca504175807a1564022800b021a05d420d800504ee05ba0bac03d0ab20114005810d033a100c0ba419d8ab20114729827502dd05d6050803d0ab20114005802d021a07bc87f8033198a1684448819d02ea26aa0cec6a7111a0e12016c02d003600bc6ae410d807a0b441a4929f05ae0f0c6ba810d04ba0e541788004815b60eca9293e90cd23d8caeb824b0159062e2c4800c82cf191cc6341358816081208cc18b007902368c987bd218a1f1435f808d2b360cd4bd68b04811b2a74c1a8aa4807b023401e805f1e6902360b3803d011a017cc0c40cd85723702046c03d23261ef4862808d001a522432480cc811b0234066c27900be5142046c05f040a464c3de90c50d224a2c0e483b707fe2b7c2079560807b017c0b391930f7e1ef43ba80cd026a0234a5b96e10372003408c86752b4e192401e4119a3261efc3ba805f0a8e569c74a802b1cdd023602f808d114a0eac6df408d82ce03348c987c50d7e017c08c83ab011a370208cd1930f8a1afc02f8279011b56bc04640cd80be60dc02f80cd0aa239bc0158b06819b017c102816723261ef486287c50f2a03c40eb800d2e1207940ce81a930a2370476581cb1f0e03241db920d226e0464bea40c98396042c3f380c9043a0e9c34586850d12033414c88250dbe46dc09d93e12c5657020f2d1930f7a43143e286bf0d2221bcae695ad2516079c0e441d780be08140b391930f7a43140789489284a19241db81a91b8208740eb80251c9609fcad484131ce1075e02f8551081639c20b3c05f040a059c205883c82cf017c76c81671da906a602f91930f7a43146b483b9068e59e498f94252faa3b2c0d4800c8393017c0b3c167014104d602f983681e304d40788204826b154409a8bbe81e31044078413581e204d40e48551040e05748c982d50f8a1afc0eb81e51ec6081410985a52b59084e5dc840b175907960e4813501e2081c0ae82d50aa207920ebc13501e20724103815d23261ef486282d50aa221bc0eb42078aa203c40e48135001a16240d293cf05aa079632481d78ab206d45dc41a58b7a5f74bb68559034a01120e4c1c901e215640fa41c981e200149228135040a29e416880ed2b2a527a076c1cb01d903c6078805f0aba15442a389c5176e449c5e0413580be04d45c5818b026a1544bf3418b8822081209ad831026a105c09a82d516f6464c3e286bf16d256bc5648b74826b017c5b84127a7c6003208ad78d0bc103c602f8a8681db5a3c8f8409f8c963d8cc80407f89fa13fc343807f0315017e04f80750f7e1e1454a805f004902b66c983ab19a9021649f84a880bf081408a80ed013e017c1c5808501ba075c078840f30ae022cc5480ad024e05acbb240f183ae03c2042c115010a027c03a87bf0f0a4d4c6798bf281e300342058115010a027c03a87bf0f0a0bb440f93f9277e16bc078411581da017ca42805f0816021404f80750f7e0eac076813102863d4c131826d002e4cb43b683d9170e0d240fb40ed8816021404f80750f7e017c0768115026a04c47a98263002e04dc1f1962a826f071ca93413588164d0c05a929d03fa0f8c097c1c3038e02d44268179025d045602f840b01da021404f80750f7e0eac9a180b50eea081c08a869121a204d47a9813102724a740fe8da10372085c1f1884d02f20b041f98a55039211bc92f800c826b102c04283ab040e09b42ab8b86822b02141d5840b022903b6205808500be04dc52181350756610c52081d701d904de042809f00ea1efc7a9826d0aa22a0a076c137040d022e1629162810b0794042855119da102cac24085842a03a404f81d700ea1ef486287bf0eea021404580ed001a52243228559008a102cc0f85c3247203c4237830b194d03b604f821500be0794074808b01ba01d43e286bf042603b4c0f41e5813e085402f80dd03ae01d43e286bf01d2202c0458c010b86079405697b1008a1914a2541e5801a03c42ac81e527f5085604f8075108e2292093c6811cd1021603a87bd218a431c89b94250c8a0a6a02fc09f00ea1ef486287bf0f321e141ad812704e2017c2d992d92a2a1a4432489dd2efa4a2c72e8585042a093423786b909ea158c15a407185a2309a02fc09f00ea1efc3c285d900be173c04f8ad104e2049c03a951516ba022c0378b5f0d4a170c038836721ae1a3404284f500420032038cb5d024e027c138951501162d7c2e78ad100be0e2c6178495048e09b4038885104de1894205855717fd09be13780750f7a43143e286bf105a1914334866b218e4e44184955301fa085425891e30f763d3a123c06f2306510202fc5cf013e09c409382bb2a2a2d74045806f28822d7c02f8001230601c6093809f04e254540458b5f0b86173c56880750f8a1afc3df877504da0a8c3358645236e5ec491c8071001a11bca3b405f813e0aec5ae806f21ae173c568951504e2049c03a87bd218a1f1435f96c71a6a0214322860d20be0034334866b2722420c1238595060a03f4258805f15350aee04f8c4700e909c6093809f00ea1efc3c2827125b2320c0378c2905730eac07442b58af60032159d22500190a7e205818b00723272013c29f040a009c2058ad0853f08ec15e829f054b1544671429f84760af42a88b0e8537) (ReplayFast.packedGroup 6 0x2749fd4003805a017c001800b000a2b7c1d9822f166e2cbc0b48b3280230cdc8748100800703a402f80111a22002c6848003005a00149c983b72d6e2b7a013c00d27c633c2008c003000a00b400596f900de09e408880272f6608dc008804d16e601d43e286bf2f363002026c005000601bc3bf4027800a000c037833280235be41ff80108007017c0018d1100061dfc002802d00160272001c00b00e200949d7800504c6533c01680f1009a027c00680d1013a0d7c6528caf191e0004bd28027071a1efc3e287bd03061dd438d87950d7e431439e827902520ab4a33833906621f9400140d180160344078409f801603c404f80d1957a4c7c31c409f805a0014026815d001601c46528caf2f4a1f1435f979b01d101360028071004a098c016800b01e2017c6848c970db2009c98f832f195a5e1c16394b3009a5b34c394071805a002c00280f100be01c404f8d09192e34444d8931f1959027e002802d001616f48ba407180e204d4553802d000a06942a8808b801603c464a8ca7263e3392038c05f040a102c152402d958201c40168acd0016001402f952b1e6a519c2de8e69031501c60168acd0016001402f8aa107620ecc2de8aa31cd2062ca33402d959a002c10c87c50d7e00b404f952a805b2b3400582190f8a1afc1d883b315465e6c54c4021804236f2001c59302c61654001402785164674bd240219b825e6c6c8400b80160084016400b80be002c01380213021019e2078066804f001401380538b865c3406880e105962eca013c00b00be0814205817f000a014c038800b00be081420585c32e1a0ffc51e802718f2472c41c8a6509ca0f64055982280a7008402f800b1e690086005805f040a014c04580050042008c32c8071004a4f0c00580f1020f21042e18b3d107e080c16380232fba02b4bc3961f244e013412994f9020e0f542fb9606815b0cfc173919480a7001401080230c8a0b1c2e1976d2fba002c02f86a3015a0234789835100a60cbc0128b99167a4a8441f927d03e2552c59c40ad800a00841638841015a02d442683d914e902b6002802113620034005805f004619140868b388043002c02f82050042102c41e8005001601c410280ad03d619148c987bd218a4f3ca44858530660032056c0210016017c102808b881605fa010c00b0042022c02f93130b16017cb1a408b80be002c038808b0f9e02b41dc85471ab502b602f85471b55022e02f89da8043001401080250016017c03882050b861a8c28190fd011646dc32280ad0b0a4f3c0ca40ad8b861a8c281868d088630c429d4021800a002c03885c3001a00e40458021236e1914056810d8b124f3a010c00b00be276c006810d0016017c724802115b636aa010c00d00be002c038982b000a170c010410d80be002c038982b000a170c6ad80218d5613e4010408b8b86245414b829880e301c41a4800b00be6044002808b04e6170c038868b0d4a002c02f810d0c4a046400c82eb0b3639248478367080a551208cc05f281104362e1970d0d160ffc2078b4a811701c41a5800b041d01c6005807101162b42046c68d2fba5db4083964a80e30014038800b00be022c04682e0820f5db41639384815b002c050c05f262502362e186a50d1a017cb8984ff00fe20fc56f408b800a210403885c30d4a1a3400582730116102c1fb96550c4a0a9a045c05f05c1021688482731082170c045848117c60214ba5822c80e300142e19359001a2154352868d09ea01d4005805f0aa2008473a4041a562039a01ec5c32e1a034407082c1176500b6568800b800a5be400581a3007e0812005c205000a104403880410c3a1034b7c800b2bba5bec5fb400b800a10440388041086e170c30e819901e246ac02b86451cc2631c6214005823200f4002800b005a0814ae380a080e35e8c102402d805a01ae45283ab296a0ec4038402d8366464c3e286bf005a0114acf8a8e805b06cc8c987bd218a1f1435f802d05a200f4005800501e210347298041151e02341d981ac805b00b48be4041ab8a093c778402d951e00f407891932b3619243e286bf005a56bca2581f5183500b632480f12b3600141d5933b17dd002e00280f1001600b402082190f7a08846e690c500d6372463e406bab36192461282e9181d010601680ad001600f412e831f180100b6056800b000a00f4078802d04ba2b940208ae2805b31b410c87c50f7a1e5439e810702ce00b40868c1300d6322a0b3cc83190e30444338c26820f041c1d68dcf2ba6374a083c2190f8a1e54636802d1b2e0eb408340ad801602b4078411598163132086cc2d30a23022056c2190f8a1afc2a880ac820f61446eb40c1a89607d2020c24b17220802005c551001500b60b3824b31e9002e00582d12971002e10c87c50d7e1e54002803d01e24fa4016800b04ba01047b18e7f2e4e39e2020ce312e4e38ca005c0f1000a00b49f482190f8a1e54005402d9ab235446a9824b1aa9002ea069727295d001601e800b000a0d242dd81a301824d64124400580164a7c1a49015000a00f49848041020e009401686811e8a106c92e410782aa01d43de90c50f7e1e6412881af04ee028403995ce80830a1c050402d822a0092005c0050081001e7b195af2be90016005838b007a02846f88b03148e1a9c0038107172a431c12e83ab076e0014c6a956504ee)) (q (ReplayFast.packedGroup 6 0x9a61d9809e84c31e5c127c3b3000509361d98166849716cc158933081430eac050400380060982119c003046509260019480829f000c0a741ab800606aa021c0030085091e001986683c3000c0f0412b800604aa105c0030415090600194d282a7000c0a9423980065802116c00304d1031600180c48453000cb14400f8006003a044c0030111037e00180de80b7000c02d422180060df210cc003299505960018164842b000c7634213800624120acc00302b1029e00180a6841f000c62f40978006025a103c0030dc5081600189cc8403000c57341f5800663620f8c0032cd107be0018c7283cf000caad41e580063ffa0ebc0031475072600182dc8367000c49441af800622d20d6c003115d06a6001882a834b000c41841a3800626320d0c003132506760018ea68333000c6d74195800633e20c5c0031c6d05fe0018d4c82f7000c62541758006336a0b7c0031c7905a60018e5882cf000c546416380062c220a4c003168904fe0018cb4826b000c64f412f800633aa094c00317d9049e0018c5a8233000c644411580063232088c00310ed043e0018ee8821b000c72d41018006376207bc0031d5503d60018d7a81e3000c74440ed80063662074c0031a6503460018da4819b000c47d40c980063492061c003182902c60018d768143000c5c9409f80062d2204ec0031761026e0018c648117000c5b0407580062b0a035c00316f1019e0018b8080bf000c58f405780062b4a016c003162d009e0018e84803b000c013800300d6015c00e80450a9e3a0401585451d450076001806b00ae007402f805a803b000c02b823b1dce00b4035942300ea00344c180db003a019c0dc808b1d0253fc05798048117000c773869d06b6143c96f87770ef61e043ec86af1ffe026cae28be5029e03d42ec40678006022c1db805700ce08ec4c183a503f207ec89596cb074e1a2c342938725ea0f940d08bc70135022e00180570476019c72a8ee309ba00b4773942300ea44bc3e98763011606e4c1781fa8117000c016800d00d6015c03a808b1dcd0076001802d001a01ac02b80751dce260c00e8031043a013c1db81b9011708a4b05802b1d01019e001806b00ae260c05a827d0116019c02d983d047658ac097833d07b208741f9408b8006015c03580450a9e3a0403cd7030056270a03ac003114a51640018d7300ea016c035805f80f200ac02f407980061524751407580060f0c94f802d07160a1c6e386a5289a0e549e494ff0135019e001840b00bf154c740402d914a000ca2c802d03963cf4001802d00d6260c02f813f221e0b0c0b5405f800601ac01681cb02161b5c2c28f871dc65b8402f8ee71306132416d920d2c56395426e93010192241202fc003005a01ac4c1805f00ae40040e58f871e7a236c284804e80bf000c03588a504ba516202bc00315e62d02016c003004f456c6e84025800635cc6bb86491af500860018d2501ee09e2005d4e90019001627e800c800700b401080270aa200146768025011601d43e286bf00163394001825d199a5e6c6744027804e0016002802d00060084b7c80c2804f009c00582190f8a1afc2a88025000600b4010825d075636346cf979b1b45009e2a8802d000600941d595250056151c6d840218042009402f80cc8043002c10c87bd218a1f1435f8025000a017c0108057004e0eac6de864b28ce5664a448585024e36aa013c00b000a017c684864b28ce5664a448585004d015e01280a08043009402f9313004a002c02f805700ce0eac0104067af36342202bc02500be0902026c5cb2fa60b140879766805b009402f981100060014005804d04321efc3ba8111004a2b54006898708de00b463680f100ce49240dc968f2356015c3228079318e02741d5942f180d0276a178c2c80f30094c034067809a009409a86dc809b002c10c87c50d7e00b4636802501e201341d6806716a6631c6c9864b1b35019e0129838809b00b4012800b01e201346cb8c8b31ee30a2026c005001608640268ac918990136002800b04321f1435f804d15923122026c0250c9601347b18c1a809b00b40788f63022900b6012805f302200b4012800300160014b7c85bd02220a4c4c3804d25d22b5423d924500ce4b2c15b80b1015646b49d9811330ea038489d8aed0f91019e8c0823901ce044cb2e8394809b0094002800b022205ec0128005001604444c385bd009a5be424493d7089e121c001802d2356015c6a296cd065643941ca97d123d60a02026c00b000a16f4016802500060074c50965d07920e5449b402d805a1074026402d805a013602f8025302100b600296f91c5a44fc92291ab30be015c322854700ea009420b87c50d7e03c4016832301d100b6ae88f63188900961028025081a00b40028205004a394c001937b2df2527c1669245109100b60028205004a394c001937b01d90096102800b005a0134310807100ce4c34a9b90e504f6000c00280f1004a16342058fab07be0f641f195692e2e20e40a4890880cf002c001802d00e218840268205000a03c413d8ad101ba413c1ea806680e3245414e83272b2d013600282c70006077c00580f10c42037410182190f8a1c6c540804d109a02fc03c404d84c60b1c16c8627065e0cf417b82ab055e24e41e8916f20bd00b603780048007081400184110aa20014016800b0006) (q (ReplayFast.packedGroup 6 0x74e2cc800c8397074c00641c5839600320dac509001906be285800c835b140c00641938d3622fa0bbc841052105ae04a819282bb12fcb9b41179082045a0a1c6a31e0504fe1418e16825f2764135408587860daa035d70d0ba90136ab28b12807b5c345fa4039aaca29d2010d015158d003eb7c8902800f09e40648007029e0084006800f02ea00f410081ad0b12137400e93010072084c026804502ba153c322812f24722a4c977404d81920084006803d04021624007817509ba4c0410981ad003a04fc026846f2472191403587a71ec501ae2c490c50cea0e4c35a406389ba3d8c88a86730f5101360ba800d009a00ac097921b0ece1e82026c1af053e00da01ec06b001f008400680c9007a003c0d6801c807b008400680c9040202d40d6801d00ea04bc2a78553008a016c01b83ff18f208ec94e962b26c6050c0ee82232cde14e4221804c8043001c06481af02d605d40318021090226c401e82012ee201d409780850a9e1a2c022950714a900860b581750192001c0a7801d04be0074031816b02ea03240d78177304e06d40e981e9032a19543518503232a15ec2c280210d3a04d41a48fd3054e4aec0a0402180420324003814f038a1aba0f4c16b02ea0084003814f019253640e2d7190fad06d6c1391db18ba00da0bbc021000e053c064846f1cba1e743eb94d9032a05dc94694b70b0a316409a417788f211f4237814f035e07440e9817680c705ac0ba80210192001c0a781af0426018c00e8af10fbe08043eb94490b0a162ca5681950caa140c946857b03a211bc23e8177a32a228c131814080c712044d8820100c6564a010c0c90c8a192c01097b1042505ae0d7849502d601ac10081b50c8a0084b6397d3058248e4244848702ee31540738195046a0714b6581f90066051c29e812e82ef121c7c38fbd02ed06d626e8007029e057402281b5025e14f40ca8503088603249f394c52942161409a869d222906d60049429032a06c62a4805a82d705d4003814f0192084c26e8aa880d70324003814f02ea003c00e84dd13e1001e06481af040605d40f48279000e16ec007801d004201ac09a834904fa06f40d8812f036a00340b59359082a065429f8044836b06bc238953f032a00fc022934b27725782035c00f003a09e40d7869d00d6090c0ca858b252e06d401b406b8d3a16ec13c8175035e187402284db222a162c0ca86a313fe563a003c1e9040605d407d801d00d6084c2da80c90c963be400381350f521e9c1a495ca83d3080c0ba80c9027e07a4100827909ba0a9410986990c960a54097803727ce0abc2c29114855f140c499813506b201aa152c2a5025e0a56015829503290a9628781af27da00dc01fc03f2b8d0a562a281b483d3003406481e904f109f62dd86a52f09080e20b840d2b1d01d603a85850b12162c00693e3032901d6205804504fa55fc0158075075e080a13ec2790816011426f81af040a081c03781350d3a44540f082cd192509c626e817484df010c045422f80ea06b41d7801d0407003c09f41e9840607a409a81ad003a15840d7825d02ea00e41178a29025d07a60d6801d0ac206bc101825d007207a4514803683d3080c1ad81e90056563a0f4c1ad003a0024ae3812f01f604fc0d6801d0a1e09f412e81750a9e0114035822f026a0d640f4422f8a9e01142878589045e50bc23792670c8a09bc61187d684df06bca2494d9042600fc0ca422f835e1dec3ec9449042600fc01b41adaaaa05d40d6825d040701d41018270835b06b409784f70b12053c2d9822f026a1a7462c914b0fa60ac43ba87b52b22569c1a19505027d08be0a7955502ea08bc12fc13f075e2bc403a422f835a04bc32483490aa60f0ca5b805b2b7a06e42d681948407003c00e81ad025e154c02d856104060cec09a4203835a16241ad8c590faa1e1c03595eb2b1e07a601b95c7042506b6aaa81750b12102c0228545032a006409a869d252d003e13c81ad00de04d4064806b001e01061098211045d003e16380c903c201bc09a869d001e00342e1976d08de01043e985890d5d06b60d7800f001a0b1c16c81ad26f6053c9e68a81010e03241318589042658cc041404181921dd4007800d28ee0654020802b285e04ba020c7750ec606bc007800d058e01d492f81b903d249ac1d3810b249a1a241e381752fba0102007c9b1001d0606a6c86af032a16142c4829482bb136c064885b26961e9c86287a90ec627c400e8aa90426393413185af0b9e12540d780ad027e0ba409a86a508a218949b3815c815b0b1c79d97dd150202b45a896f482bb09e402284db3216189419f84f107be4232007c00f202e4cb41018f3b02064902007c2c700aa003c34482a504bd003e06e820304de01bc02a84fd02ba0b1c92b976d2fba0ae42448c3705fa352cab09387019e5b34082922707aa0ea415786030be2074c0c08715001d09be137815d2eda1224b91426f84c605740a786890b86228410983b70bd209ba15cc0dd058e5f7405642b78c5e4a9c94542af8a065442156c169021a162ca6c9835014e1914011801c8557187c85342a78a125292152c1d307510a8e06683ab035d0a76c4a8044853703b407495fb03310a5e14583b300ad0a4e07683ab02e908e611c812682f705d41d8817a83e75be40f9428186a2275a13ec07504e30ebc09f426f8192) (ReplayFast.packedGroup 6 0x1c03c801d0b66021c05a80270586565c1ec8178804f00ec0a78017037200e40038079003a16cc043808f1926073c2c480b1004e1a741a284f722464b7a043c01d0b1208cc34e8345010a55543248c590b5a1f4c0b7877500564b7c0c5408582d211c490e819309ee0674015802680f300e400b8589038606e41638079216212dc237864524be1dec3ec86af0092084c9e6811680f300e400b8589076e00ec0a78a8102ee098c89896af0fa500e601d814f007201e43bc879d253e01bc1254079807206e400b807900de007201cc0170b1206e40478039005602140b782ad232244a2042d29f12ee324a01cc349038e06e404780170076053c0428039003a0f0c0fb82b9039e009a042c3490b12062c96f87790ef61e743ec80a70d4a021400e85c3011902160b482cb2efa4a9c35a407988e2497a00bc0a900f2005c04281a102163e1c05f80f70062001429e80f08063042c7c380bf010e52dc148800d2946516cae084c900621714a7e888a817f06b403e800c815301e400b810d05ee00ec0a780a9003a16cc23894b701ea001c1a280bf005603c427b84990eca1e043b7861925b102fe16480f704425bfa054c079010a0b1c0bb83a680f3005c042803b0386071403c82c70b86045cbee864101523eb459e901680f307140dc8017021a0bdc01d814f003a01e401582c92b6e03da03cc10d058a03c200bc1a1016a00e4057801703fe02fc2058078817f00740d58136802f068401c80af038e021411d83db07c6016c10e884d002e15241d080f70d464aea057c0b52c5607f474f823b07b605e41d283511926549a042c03b010a071405f810d016a00e4b1581fd03ca196c11d83db07c602bc1d296fd002d02fe109803b029e043c17b80bf03ca212a042c085003a02fe01d814f0072043410981a1021e0bdc05f87a90f0a4a4c1318a80817f0b1c14086692f5a191419780bf239d00e616380b5109a0f6401c40858076189c042810d03ca196c05780f1035603962a9805a815f084c205802b1f1607c41554085807611c4313814f042616c408782f703ca1f7201dc03b038a0ba40858f8700fa089404284c905221a2c0da81af074a08dc02783d90fe9021617481c502163e1c03e822506ea4f843458351069e5b2c931829080fb074c0ee95188077001c9bd801d04ba00ec2c280f9005601f40f7808508e20bdca8182132b8e483c01f408582d206cc086803f0c92084c05385b50d321f4c0b087991a9101f601d80f9005609749bd801d000e01f4238816903160434324855300b60a1c0bf869d05d6084c2da816080fb00ec07c802b26f6097416d8585000e021494f94b70692483c16b86a7057e070c0e3972f054e573c26684c304ee42b40f297cf00f9021600e8085042607942da80492a060584af384f701e10216ae38257010a03c4aaa8026810b486c3b3849880774dec00e825d007600ac057808503b6104427481ef0592095c23890a9054a0a7c10480e500620a6409d425783de0bc2104c4cb0549076e01d825d26f6084c0f2865b08220c2a042d29f037a4c240428a8a815f00ec0158685083a405405786a905ae6002057c685202a107412b980080770974003937b003a00ec342868f202a02bc10482832b8e095c0e482f504b626dc17b8471076e16240ed86b28507007410985b5060a0582104c2d7061905860bf818b021a0d1427b85890f6a1f4c05340af83de007417a86a30426079432d830a8077097417995ab04ba0bcc0b0821300764a7ca5b8349256a49c42ef807da41e0d2412e81ef09d216ec003937b003a1b3cc1f80af05da0a0c180403b84ba0bcc0f784e902c2084c9bd801d03be37c40c1823b01b61d0c93182f9283601f4178847105de40ac85490071e4e082401d82a923510be690f91f70bbe185a179c161042616ec12e937b003a5e8c201861d04ea09dc14f830308e242bc18695c705f20bca186c3c3241e26da0b0c5e302c24a7ca5b8349241e0b5c7a2930903862a2caa883df07c20e2cae780af268d0c2e27481ef0bc6188c85b4161a6f6007412e8305013a05fc086858902c10c16182810f02521e4407a430588e21624a814303836650b412d42f98b120bde26e810e85eb096c179c1c908e212643b087730ad21624078853d01ed0bc60b4817f0fb60432177c47109321d843b487730f6219c4087942f004d0bb623883a122120a7c1768f88850705a4141810c85db11c41ab902a85d3071414a800b001a024c1fd82e885d716140d98169021a03e401f81ef22290ba679e804e85070cbc15886490cd61ea43d38799218a5df493492a3029e11bc2c297a3000e0a0c1d98589052a058a141c799056243541d982950576017c0d6871907420a0a14ac1c505290b9e7e98d2c85cb038c06980d9098d0b8e11b80ee85c30ec413c42df85aa192c094424b8496007216ec499277256b206fc0df02cd0b6e26482a485a70eac09542cb82d21924086426d829e09b40038158859316242c380f6858b13dc72b404588ae0112036c06d00890b0626f8044857b10b402242bb8a8a011215cc54f00890abe2b0850c854f15842d042a58ac2123a14fc561092100362be800c852b15fc00642918b020032141c583001909f623c800c84d71204006425f890e00320e8c1d10019090e244800c8407120c00641e988fa00320eec5970019)))) (q (q (ReplayFast.packedGroup 6 0x1147954029802600c4204814d082e047401b8029009e081201bc4092ff202440d283b52dea0442018c11d083a0542009c0192622047400484fb082e10742048033006200bc893819b006e02f438c98cf0c46079432d8f5f0026025a01bc0092cfe6114311402f8032454408e965923ce0544067802e8063105c20e80192622047492e803123ce449c10040318d0a00648a880cf043e05cc7d1802f805642e2004c0090822009e01382068033006411684d30032081c00c802780620812005c03100161034017804d2b1d002e01e8043007a0b8401e800b076205d2005c031004e00dc005802f007613dc01e80390f521e9c3ba90c50762032409a88c30d3a39f40c0403996a600f201bc01705a100be0188017001600f41d8802f01920b4403a82d10b7a071c03c841d08120122018c03d076200c40ca8039006e005c05b80310a92014a030c27104f1014e694805a806f00c401b40398062005c168803700ea0322018c01705a200e411d8053038a00c414781fb2d963672029c01705a202dc029803900c2018c48a86a30b8607ac32086590cae3c4c0dd4063802e02dc48a82d10b8609ec11d803d18f201ac139970d16025dfc41c8c3707b202ac0e04061802e0b4402985c3007209ec01e858d00c231e4b86802f28fa62241d08b0080c3170c8db864502b2053c1d8817b019209e42c4806280a7005c05b80710426056413d803d0c42019c8094039802e02dc01c8621071a054a01cc017016e01940179659038601e402d82d1007a014c139815b007202ac13d8159071a01847a483d9073e05aa032c017016e0e3403240678762082a032c01700ca18840a94065802e0b442e1805b016e002c0178079038659640f586592e02195c11e8061073a0e7cb068fad0c8101861f2973504f60564032404d876200f2024c033059a61cc32084cb1f5900f600b800b022a1624168806f01861a7401e8127005e04640dc92df0ef61f6435794490c8a084c1208c3f050a56ea01ec00b002e022c168806f02220124205802f022a070c0e385890576026c893805b071a5a7c20c806d0c1200f478d84d1054d012600b82d100de075c0248d2b00b6018402685490135013600b808b02320b4403780c32532013410982110229018631284e902b209ec8174049802e012402d8411224e0aec04d40498822031a01dc0170471002e0e2800a805f52dc00b82d100760a3c005807900ce034c042808703f607e4b6590b904e6084c1508049011a0e941d483d907aa028c017947d07fe101c30f8e83209e09ba017c27323d200bc34082e511d214e2017c05b23d251ec139821301c60254346802f028e16f4b8a80a7010201849b640a7887e1092051c01705a209cc03c86a9012a051c06d8034812b00cc1f89068811b09cc109801700f21a2c1a186850d124e1c17288e9080e10140a785b10a6207248a64087802e01e404280e3296e0b4401d828f0016077c1c783db04760f8c1f083a5161a1a2c342868905ca18ec32b84d1054214ec1648fb520ce41f47ec97cd02360c248d7408581a6005c168847b090a42e41ed8f3d1071019e00b82d10076002c03c803903f6019cbb080ab06f502067dc80010102179c9bf8fb080cf005c03c82d1007600e4b6581fb0016019c07c82a7019e0f1c11380bb17e220e40a18c2a80cf005c168803b00f200e40fc96cb03f652dc147800b010a02ac08180ff010e0f54033877d28f6048c1f882ae80cf005c168803b1f5e0e6c1db81fb012a5b2c0fc828f001601e4033811d01b6016c0af82c9311230ac340853480cf41a43048c2b0c761a8c2fb860b0592581c03382d5013a04a489784dd277a127a043c01700f20b4401d803903f607e4b6580850206033c7d7828f074a0f9434483510cba30ac09780872bbe5d744e1408780160b241d281f9019e07ec08183e50cba0d4400b82d12d960414055828f029617ec043959523ee58f2043c1591fc616ac8164085802e01e4168803b01ce02ec1ba920d06a24e1c1ff840502ae05f46b7407981ba0b42005c00b0126032c06a80d701b2546414a400b802e0b4401d800b04be0a5414884d12f7900ee21883a9074e1a24b79400b802e0b44018828f007207ec0fc96cb292a4e1c01983a90016047406d873500b603fc1ea8efe807308d40514031836a090c1484027802e02da012c16f021a0b2c2d64017804e071400b80b51d3e22e40ea40178076053c01c801d0b66009c0e28017021652dc7c380bf13be01e41db8031052a0a442c284f50d16226c1d482b12826001c1a28024806301e41db8027038a042c7c394b70072007400b846f0126528ca2d950b241a084c10184c90062002c3418687009e4dd430d40798072007401381c5002e55941d2868b05220034018846f0b0a540c1094039804e07141638e67074e024c12f8196804f009c01c801d010e01e40138017010a52dc058408582d211c42c4803b029e16cc34e80850cfa0d0c46183a50ef60edc3ec96a2810f01e401381a3015d01e60138079016a3a7c45c80ae80f3005c0138079003a192401d814f0b661624aaa808702de00ac0c584f7011a0ac48a594e501d605fa046c589074e0ea41db83430692226c34e8232810f555427c869b055a1f4c3cc87b529c218ba03cc02700730b1c93580dd074e1a240d340278076053c00b81b90072) (q (ReplayFast.packedGroup 6 0x24486800705b200f406782232d3a0f7c02d83730592007a012c001037a4a7c161820c803f0ecc0448f2c80030b6401e929f05860f0ca5b920f003e0e2c984800102e20dfc0b68efb0006015410684090e95000600f838b07864a7c03781e50cb60b6401e94b7241e4c240b8837f000205b477d8003287a4d7c1f28f81033e026406f401f87864a7c03781e50cb60b6401e82c3296e483c1a48025003e00ac00486a703ce05547c082670062000c0d6827707f100ae012801f00360f0c94f806f03ca0b6401e8007003a0b0c158920f027e1a041718261029d00961e1929f00de079416c803d003a0b0c15894b703720d24015930900620024164856d004a102c4e1403182aa00d435380730712087c77d402ba53e01bc0f2865b04260b0ca5b920f0692000c0e58033005610148f7830a805709fcae7803480274a7c161920f0692004c015827f0b7610d401a402ba53e098c00b8007056209dc0a7802b0039004e352929f287a098c00b800705860ac41e194b70692007440c838b070605b477d801304ee00ac0a740138e9606d45dd400d803a005c04f8013000e00c4006814e80630d240214013802e022404f801d00ae004c01d805f29b21f4c3c287990062053cbbe80372aaa00e40b1840b005900de00b81a50006098c96c4031882214f40164013802e027c02b869d0112069400e8009005a004c15880370072000c0d6827700621abc3588585076e0e8ca7c8685056a0fd429840318faa1f5c3c386bf006100e600b93390b1213dc3158038806f007400b8009005a015c04f814f0b6600dc2c484f7007331647e8822e806f053c00e80170112015c04f81a9034a0b640018263006e084c791828b010500de13181ad029e16cc00b80570d3a174c43187830582431435785852989004e00b809f00ae1a740d280130f361e743cc87870fae1ea435785890006098c0188797029d00c600b81a502ce6144334821304620b02009d77d2aea053c109823105821f6c11f8002801b005c044809f034a0074009800d00bd004e94f82b1296e06e41a485ad29b2000c0e587d3046e1e640da92b72aea084a006c009050e0394016400380260f1c0e883a7058e007407193f50562001c0678375069e1a24342868b296e5f9407080170522003403e846f0062053c2d9924b0f360ecc3c080030ba500c642480ef2eb65afa015c79707660222009c013067a0afc17d4013802e001c0098689006e00c405683490056011c34486850d16465418d8045029e0ad4b9786df007101160a7945b2946186c01c403780261a2401b91952fba011201bc0131e76011c2038036808f3cec00e80070056053c17d868b002e0ac41d0829108de492c1d9879f029201640b14045803e004c003834900560d44342868b002e4654101814f056a5cbc090803983ca18841279034806f004c1a883490d0a1a2c018801f03d20a4415a83a12e5e0bec95883df232a0c6c03e8121099a084c0f28621214e0ffc15e80c480630d443459387028202cc8ca82ff04fa0e84148402b869e0d444248007002e00ac1d982b9005900ae204841d270d004e0038017006e001c0158031003a005c0098039029e0ecc021c64902ce000ca2187970f020ac410d929f0d3a015a01cd7a300720ecc01dc2bb00bd00e60d6871880270074324801705b2084c2da8699002600e40a783b32b5e03040b14039842616d434c80130c920e3c10d87810f0e01a479992d91f4219ac9df93a300ba0c1cb6d80fd095e1cbc0238713077a0a32018c2c701e62282015c0070053005c1344019858e0e8c1a78351096e42c426583a701ba006401481d1005602cc144402b8172007c7d64029858e0e8c1a884b72162132c1d381171df64394135977480330b1c1d18351074e42c406780a51df6090c9c340138f521e9c3cc90c5056d004600582048013002400880c700b5004627d85150052004c0048b3d2646010c31280070056053c00c814d2ad60954129825110aa004401c801d0c7a07b414e4029806200ac003802900120b0401b4039a6a608041d98781270e015c04f81490d3a086a018c009005200c4160811880630ec41608278805300e401880290076129c00493193006010c17f82c30401010e0098026807700a401c84a70026002401d974b0602009a01dc009005200c4c30974721b600e4253801300b6006426184c5004e0c041c6862507b200ec7fe908f21261ab4123403b9fea3c544b8819123ce3dea01cc029001213a2014c039224e004c0a7803b02b200a4001403b80260024312902e807300641c6908d00260024312402f842e3bea009c01324dd00a61d980068027105c01c805b002601440048019005e0e3401440398026014400484fb224e105c0a28409007209d411b807b0342498c04781b303460074148822b05b900e689382048027105c009403787660522009c00909f6004c27481ef0e32633c31181e50211004e009803700b622347e784cd08120534018970b270e080201bc009002600a40c18019071900a627481ef005100c6015800b040d00a67d9818f031a3c648818ff88027004c0058013023a0064018814d081200a4b7c8947006500a6018814d082e00a42e080368053004c018840902e605340cd8417023a002427d8029011e4e1c50f87190a5a14bc689848d02ba132c0f281ef2142) (ReplayFast.packedGroup 5 0x3600d83b30019005600180150032001c2088213000600243118f8b002e13a40f7909f041e0af40ce864b06160eac32d80fb0331006600180150822006200fc0050569006600a80030012188c00c9255082e196c0f290351f16084c31180030012007c85382bd032a099404d4019802a000c004913f0896005c00c401f8426188c001800905be059412290a70682427a00cc2130c46000c00484e903de427c15e81950762026a00bc417000500560138007002a0eac0148100802b084c0138007002e006c00a8001049a053c13682971e45005e01380070016006c00ac213029e000c00480a12c660eac114400f81c244ca001c003040e0044001c007002a080400b8001002a006c1d9802d00ae007c006809f01be000c020800f03e6187415c40038006005c00d83b3001a005404f82c703c2000402b869d003e00b406f80410046170c32c976d278611bc083947304d5000e00b801b0766003400a809f058e07840d280031e76405c2c4832f00320edc3d6401f802e000400a83b300ae069400d800d013e0b1c0f0801f067e059c02080232e020f1c00c83a705fe06e40e882630cea1ccca3f401f802e006c0068015013e0b1c0f0800100ae1a7417e8f3b0032098c1db886a802f081400ac3ab002a009400b81f4802b00bc01581310036009400b83ab01a204e402d823b253a03b400f8015029e09b468c897c802b0eac0128017005604c4068813900b608ec94e80ed027a04cc08080cd005e0d5401880e90d3a145c00d82b9007e084c325828b1ec63be43d585b70b721d0400a403187160b3a017c025002e0282015c025002e02840128017075607d4012801707560404124802b03c6053a015c017019a006c12e80ed003e00ac109803f057100ae3258699222a3d8c2c285890f5206b43b19789056900960268206803f1374076401b84f208641d983b1007a0522009c3ab032900060378001004a004c16c803d00021a949078003003e0f0c1a494b700363bec10f81d8803f52dc16c803d241e000c00d8efb043e00bc01280010d4a00ac0aa805b0602478c0c4401b85b200f4037802500021a9490780030056055400394b707860d2400d8125025a07341c4838313aa5a1430780310066007c88382a7284d00ce02d830123c63bd2015c3c3296e0d24019402580021a941e194b705b200f49078349004a000c015803387160f341c1816d1df500ae012800900021a941e194b71c2e00ac0258184805701bc1e180010d4a002470b8e0d296e243416c803d004a483c0018007069200ac74b8efb04b2275400d8031003f03e4164830100b6478c00f403180b60f748868ef48057))) (q (ReplayFast.packedGroup 4 0xb1c0108b011bd5002e00880070016000c00480010442005400680230c8a006c1d9805f013e058c26e858b22290036008800d000d000600a800300121a940078001030d003e0018009002e00640a7802b004a018400784f5000a0b2407c8293005e000c100807f04f60564810400f802e00940158019002a000c0048fd3001e0b2407c820d052640841368026801f00547e98003003e003c8ea82b2801f024c0018009002e00940f7802b002a1a94aec800f0992044c073822707064f6c121932e803f00547e98017004a00ac00c86a50006002400f800f2c925994268801d2e8a0834804826d013a009e26e82d4804b000c00a80170056009401380051fa60064106802d203d009e0028fd300124becbe895d50a2a007c159811f0e4e4582012c02b002e00540018009059203e401284e92fa257540138293054600c42e181bf0c765c04a758077036e144c1734031803a11c484384bf054900ae1c5802780b600ac1d580030012009a017c01d0b660b4caf3402d84da0852015c007040d00a61d580278a92066200cc017002a000c00485bb082213a40f78409083a009c00c8024804f00240029541011e089415940258006002416480f92115005e00184170006102c0048625002e054c00cc38b1385005e001840b0012270c00197030401) (q (ReplayFast.packedGroup 2 0xaea002c00100060024005800c8003002c10380010016001c06e8003001208041d58aab03620662000c0030816001400580010012007410380070822053c2d983ab02560a6a002c00b040e000c0058005001e449402d8007001200a2007c00b0401003615d81988017005400180110016102c98c800d0b86) (ReplayFast.packedGroup 0 0x6002400280130002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36383 : (runProg 6 (evenMask 217) (s36383,get4 s36383 0) p36383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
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
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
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
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h52 h64 h84 h90 h96 h98 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u108 := (R u44 Z2242 44)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have good : Claims4 f s36383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4042 u124 124),Z7454,(R u1 Z3 1)⟩,⟨Z705,(R Z4810 u120 120),Z705,Z705⟩,⟨(R u98 Z1740 98),(R Z5204 u90 90),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2649,(R Z5679 u127 127),Z2649,Z2649⟩⟩,⟨⟨(R Z192 u84 84),(R Z4260 u90 90),(R Z7749 u28 28),(R Z192 u84 84)⟩,⟨(R Z915 u90 90),(R Z4910 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1905,(R Z5306 u127 127),Z1905,Z1905⟩,⟨(R u121 Z2955 121),(R Z5784 u124 124),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4470,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5006,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),(R Z5393 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3469,Z6786,Z3469,Z3469⟩⟩,⟨⟨Z545,(R Z4715 u124 124),Z545,Z545⟩,⟨Z1389,(R (R Z5100 u84 84) u124 124),Z1389,Z1389⟩,⟨(R (R Z2346 u110 110) u125 125),Z5523,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3763,(R Z7136 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4099,(R Z7528 u28 28),(R u65 Z25 65)⟩,⟨(R u71 Z745 71),Z4840,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1760 98),Z5227,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z5703 u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z272,(R Z4295 u90 90),Z7826,Z272⟩,⟨Z969,Z4931,Z969,Z969⟩,⟨(R u98 Z1951 98),(R (R Z5326 u90 90) u127 127),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z3034 57),(R Z5811 u120 120),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4539,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),(R Z5028 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,(R (R (R Z5415 u90 90) u120 120) u124 124),Z2207,Z2207⟩,⟨Z3519,(R Z6854 u52 52),Z3519,Z3519⟩⟩,⟨⟨Z578,Z4741,Z578,Z578⟩,⟨Z1490,(R (R Z5135 u84 84) u120 120),Z1490,Z1490⟩,⟨(R (R Z2451 u112 112) u127 127),Z5547,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3823,Z7210,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4168 u84 84),(R Z7591 u28 28),(R u1 Z43 1)⟩,⟨(R Z806 u112 112),Z4864,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1797,(R Z5257 u127 127),Z1797,Z1797⟩,⟨(R (R Z2770 u118 118) u125 125),Z5726,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4347,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1053,(R (R Z4949 u90 90) u120 120),Z1053,Z1053⟩,⟨(R u71 Z2010 71),(R Z5357 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3339,(R Z5833 u124 124),Z3339,Z3339⟩⟩,⟨⟨Z462,(R Z4587 u127 127),Z462,Z462⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5052 u124 124),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 Z2245 44),(R Z5451 u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3575,(R Z6936 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z626,(R Z4759 u84 84),Z626,Z626⟩,⟨(R Z1577 u32 32),(R Z5159 u84 84),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u121 Z2542 121),(R Z5574 u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3860,Z7278,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4223,(R Z7671 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z859,(R Z4892 u124 124),Z859,Z859⟩,⟨Z1850,Z5279,Z1850,Z1850⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z5758 u120 120),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4388,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u30 Z1081 30),Z4974,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u48 Z2050 48),(R Z5374 u90 90),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3388,(R (R Z5868 u124 124) u127 127),Z3388,Z3388⟩⟩,⟨⟨Z500,(R Z4647 u127 127),Z500,Z500⟩,⟨(R Z1364 u28 28),(R (R Z5071 u84 84) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,(R Z5480 u127 127),Z2295,Z2295⟩,⟨Z3671,Z7038,Z3671,Z3671⟩⟩,⟨⟨Z653,(R Z4781 u120 120),Z653,Z653⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5186 u84 84) u127 127),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R Z2608 u118 118) u122 122),Z5658,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨(R Z3980 u84 84),Z7404,(R Z3980 u84 84),(R Z3980 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4055,Z7476,(R u1 Z7 1)⟩,⟨(R u7 Z714 7),Z4815,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 Z1746 98),Z5208,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2656,(R Z5685 u124 124),Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4271 u90 90),(R (R Z7757 u28 28) u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z924,(R Z4917 u84 84),Z924,Z924⟩,⟨Z1914,(R (R Z5310 u120 120) u124 124),Z1914,Z1914⟩,⟨(R u121 Z2962 121),(R (R Z5788 u124 124) u127 127),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4490,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),(R Z5010 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),(R Z5403 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3473,(R Z6804 u52 52),Z3473,Z3473⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4722 u120 120) u124 124),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1393,(R Z5107 u84 84),Z1393,Z1393⟩,⟨(R u48 Z2404 48),(R Z5530 u124 124),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3780,Z7158,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4111 u120 120),Z7549,(R u65 Z29 65)⟩,⟨(R u71 Z751 71),(R Z4846 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1764 98),(R Z5232 u120 120),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2735,(R (R Z5707 u124 124) u127 127),Z2735,Z2735⟩⟩,⟨⟨Z287,(R Z4300 u90 90),Z7834,Z287⟩,⟨Z982,(R Z4935 u124 124),Z982,Z982⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5331 u90 90),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z3069 u124 124) u127 127),(R (R Z5815 u120 120) u127 127),(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4548 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),(R Z5033 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2232,Z5420,Z2232,Z2232⟩,⟨Z3528,(R Z6876 u52 52),Z3528,Z3528⟩⟩,⟨⟨Z586,Z4746,Z586,Z586⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5142 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u48 Z2463 48),Z5551,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3827,(R Z7236 u52 52),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4180 u84 84) u120 120),(R Z7596 u28 28),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u1 Z819 1),Z4868,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1814,Z5263,Z1814,Z1814⟩,⟨Z2827,Z5739,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z317 7),Z4356,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1060,Z4954,Z1060,Z1060⟩,⟨(R u71 Z2018 71),(R (R Z5361 u90 90) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3355,(R (R Z5837 u124 124) u127 127),Z3355,Z3355⟩⟩,⟨⟨Z477,(R Z4615 u124 124),Z477,Z477⟩,⟨(R u121 Z1274 121),(R (R Z5056 u124 124) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u48 (R u44 Z2249 44) 48),Z5455,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨Z3609,(R Z6949 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z632,(R (R Z4765 u84 84) u120 120),Z632,Z632⟩,⟨(R u96 Z1584 96),(R Z5166 u84 84),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 Z2550 121),(R Z5578 u120 120),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3866,Z7286,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z155,Z4239,(R (R Z7695 u28 28) u52 52),Z155⟩,⟨Z877,(R Z4896 u124 124),Z877,Z877⟩,⟨(R u98 Z1860 98),Z5286,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5765 u120 120),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z334,Z4398,Z334,Z334⟩,⟨Z1088,(R Z4978 u127 127),Z1088,Z1088⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z5379 u90 90) u120 120),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3415,(R (R (R Z5872 u120 120) u124 124) u127 127),Z3415,Z3415⟩⟩,⟨⟨Z518,(R Z4686 u124 124),Z518,Z518⟩,⟨Z1370,(R (R Z5077 u84 84) u90 90),Z1370,Z1370⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5496 u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3677,(R Z7066 u52 52),Z3677,Z3677⟩⟩,⟨⟨(R u30 Z660 30),(R Z4787 u90 90),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u1 Z1672 1),(R (R (R Z5190 u84 84) u120 120) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2634 u52 52),Z5666,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨(R Z3988 u90 90),Z7416,(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4067,(R Z7491 u28 28),(R u1 Z15 1)⟩,⟨(R u7 Z722 7),Z4820,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1752 98),Z5218,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2660,(R Z5695 u120 120),Z2660,Z2660⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4276 u90 90),(R Z7767 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z943,(R Z4921 u90 90),Z943,Z943⟩,⟨Z1922,(R Z5315 u90 90),Z1922,Z1922⟩,⟨(R u57 Z3019 57),(R Z5794 u124 124),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4504 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),Z5016,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R Z5407 u90 90) u127 127),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨Z3500,(R Z6829 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z557,(R (R Z4731 u124 124) u127 127),Z557,Z557⟩,⟨(R u30 Z1449 30),(R (R Z5112 u84 84) u120 120),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2413,Z5536,Z2413,Z2413⟩,⟨Z3786,Z7171,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4116 u124 124),(R Z7564 u52 52),(R u65 Z33 65)⟩,⟨(R Z779 u32 32),Z4850,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1782,Z5248,Z1782,Z1782⟩,⟨(R (R Z2743 u54 54) u61 61),Z5712,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z291,(R (R Z4306 u90 90) u124 124),(R Z7842 u52 52),Z291⟩,⟨Z1023,(R Z4940 u90 90),Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R Z5336 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z5825 u120 120),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z440,Z4556,Z440,Z440⟩,⟨Z1189,Z5043,Z1189,Z1189⟩,⟨(R Z2236 u108 108),(R Z5428 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3550,(R Z6891 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z595 u108 108),(R Z4750 u127 127),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5146 u84 84) u124 124),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2509 57),(R Z5558 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3831,(R Z7250 u28 28),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4189 u90 90),(R Z7625 u52 52),(R u65 Z69 65)⟩,⟨(R u65 Z843 65),(R Z4874 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5269,Z1818,Z1818⟩,⟨Z2836,(R Z5745 u124 124),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z321 71),(R Z4364 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1072,Z4961,Z1072,Z1072⟩,⟨(R u71 Z2023 71),(R Z5365 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3373,(R Z5857 u120 120),Z3373,Z3373⟩⟩,⟨⟨(R Z487 u90 90),Z4628,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u121 Z1280 121),(R Z5062 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 (R u44 Z2254 44) 48),Z5468,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨Z3620,(R Z6972 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z641,Z4770,Z641,Z641⟩,⟨(R u96 Z1637 96),(R (R Z5171 u84 84) u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R Z5582 u124 124),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3881,(R Z7297 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z163,(R Z4245 u124 124),(R Z7716 u52 52),Z163⟩,⟨Z882,(R Z4900 u127 127),Z882,Z882⟩,⟨Z1879,(R Z5291 u127 127),Z1879,Z1879⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5776 u120 120),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4408,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1103,Z4996,Z1103,Z1103⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5384 u90 90),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3427,(R Z6738 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z525,(R Z4700 u120 120),Z525,Z525⟩,⟨Z1377,(R (R Z5082 u84 84) u90 90),Z1377,Z1377⟩,⟨(R Z2321 u61 61),(R Z5503 u120 120),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3713,(R Z7093 u52 52),Z3713,Z3713⟩⟩,⟨⟨Z680,(R Z4791 u90 90),Z680,Z680⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5194 u90 90),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2640,(R Z5670 u124 124),Z2640,Z2640⟩,⟨Z4004,Z7437,Z4004,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4086,(R Z7512 u28 28),(R u65 Z20 65)⟩,⟨(R u71 Z736 71),(R Z4824 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1756 98),Z5223,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2664,(R Z5699 u120 120),Z2664,Z2664⟩⟩,⟨⟨Z268,(R Z4284 u90 90),(R Z7789 u52 52),Z268⟩,⟨(R Z964 u84 84),Z4926,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R Z5322 u90 90),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨(R u57 Z3029 57),(R Z5805 u124 124),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4510 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),(R Z5020 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2194 44),(R (R Z5411 u90 90) u127 127),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3509,(R Z6843 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z573,(R Z4735 u90 90),Z573,Z573⟩,⟨(R Z1473 u61 61),(R Z5128 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2440,(R Z5540 u124 124),Z2440,Z2440⟩,⟨Z3803,Z7195,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4128 u84 84) u90 90),(R Z7578 u28 28),(R u1 Z37 1)⟩,⟨Z795,(R Z4857 u124 124),Z795,Z795⟩,⟨Z1791,Z5253,Z1791,Z1791⟩,⟨Z2764,Z5717,Z2764,Z2764⟩⟩,⟨⟨Z295,Z4316,Z295,Z295⟩,⟨Z1046,(R Z4944 u90 90),Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z5352 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3323,(R Z5829 u120 120),Z3323,Z3323⟩⟩,⟨⟨Z456,(R Z4582 u124 124),Z456,Z456⟩,⟨Z1201,Z5047,Z1201,Z1201⟩,⟨(R Z2240 u108 108),Z5445,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3569,(R Z6922 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z599,(R Z4754 u84 84),Z599,Z599⟩,⟨Z1566,(R Z5153 u84 84),Z1566,Z1566⟩,⟨(R u57 Z2522 57),(R Z5564 u124 124),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3839,(R Z7256 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4200,(R Z7633 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z851 65),(R Z4881 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u44 Z1836 44),(R Z5274 u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2864,(R (R Z5750 u120 120) u124 124),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z326 71),Z4380,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1076,Z4969,Z1076,Z1076⟩,⟨(R u48 Z2041 48),(R (R Z5370 u90 90) u120 120),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3382,(R (R Z5861 u120 120) u127 127),Z3382,Z3382⟩⟩,⟨⟨(R Z491 u90 90),(R Z4640 u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5067 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u48 (R u44 Z2259 44) 48),(R Z5472 u127 127),(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,⟨Z3647,(R Z7007 u52 52),Z3647,Z3647⟩⟩,⟨⟨Z649,Z4776,Z649,Z649⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5182 u84 84) u127 127),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R Z5586 u124 124) u127 127),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3885,(R Z7359 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4251 u127 127),(R Z7732 u52 52),(R Z188 u84 84)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4904 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1899,(R Z5302 u127 127),Z1899,Z1899⟩,⟨(R u57 Z2945 57),(R Z5780 u120 120),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4415 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1123 u94 94),(R Z5000 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2095 57),(R (R Z5388 u90 90) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3443,(R Z6754 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z538,(R Z4708 u127 127),Z538,Z538⟩,⟨Z1384,(R (R (R Z5086 u84 84) u90 90) u124 124),Z1384,Z1384⟩,⟨Z2339,(R (R Z5507 u120 120) u127 127),Z2339,Z2339⟩,⟨Z3738,(R Z7126 u52 52),Z3738,Z3738⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4796 u90 90) u120 120),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),(R Z5199 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,Z5675,Z2645,Z2645⟩,⟨Z4034,(R Z7448 u28 28),Z4034,Z4034⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4043 u124 124),(R Z7459 u52 52),(R u1 Z4 1)⟩,⟨(R u7 Z707 7),(R Z4811 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1741 98),(R (R Z5205 u90 90) u120 120),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2651,Z5681,Z2651,Z2651⟩⟩,⟨⟨Z194,(R Z4266 u90 90),(R (R Z7752 u28 28) u52 52),Z194⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4911 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1908,(R Z5307 u120 120),Z1908,Z1908⟩,⟨(R u121 Z2956 121),(R Z5785 u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4477,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,Z5007,Z1129,Z1129⟩,⟨(R u121 Z2121 121),(R (R Z5394 u90 90) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3470,Z6790,Z3470,Z3470⟩⟩,⟨⟨Z546,(R Z4716 u124 124),Z546,Z546⟩,⟨Z1390,(R Z5103 u84 84),Z1390,Z1390⟩,⟨(R Z2347 u125 125),Z5526,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3775,(R Z7143 u52 52),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4102,(R (R Z7529 u28 28) u52 52),(R u65 Z26 65)⟩,⟨(R u71 Z746 71),Z4841,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1761 98),Z5229,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z5704 u127 127),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z284,(R Z4296 u90 90),(R Z7830 u52 52),Z284⟩,⟨Z971,Z4932,Z971,Z971⟩,⟨Z1954,(R Z5328 u90 90),Z1954,Z1954⟩,⟨(R u121 Z3058 121),(R Z5812 u124 124),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4543 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),Z5030,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2226,(R (R (R Z5416 u90 90) u120 120) u127 127),Z2226,Z2226⟩,⟨Z3522,Z6864,Z3522,Z3522⟩⟩,⟨⟨Z580,Z4742,Z580,Z580⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5136 u84 84) u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z5548 u120 120),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3824,Z7212,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4172 u84 84),(R Z7592 u28 28),(R u65 Z62 65)⟩,⟨Z811,(R Z4865 u120 120),Z811,Z811⟩,⟨Z1799,Z5258,Z1799,Z1799⟩,⟨(R Z2771 u125 125),Z5728,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z4348,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1054,(R (R Z4950 u90 90) u124 124),Z1054,Z1054⟩,⟨(R u71 Z2012 71),(R Z5358 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3351,(R Z5834 u127 127),Z3351,Z3351⟩⟩,⟨⟨Z467,Z4603,Z467,Z467⟩,⟨Z1235,(R Z5053 u127 127),Z1235,Z1235⟩,⟨(R u44 Z2246 44),(R Z5452 u124 124),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3579,Z6939,Z3579,Z3579⟩⟩,⟨⟨Z628,(R Z4760 u84 84),Z628,Z628⟩,⟨(R u96 Z1580 96),(R (R Z5162 u84 84) u120 120),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2544 121),(R Z5575 u124 124),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3861,(R Z7281 u52 52),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4230,(R Z7676 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z864,(R Z4893 u127 127),Z864,Z864⟩,⟨Z1851,Z5281,Z1851,Z1851⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z5759 u124 124),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4391,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1082,Z4975,Z1082,Z1082⟩,⟨Z2053,(R Z5376 u90 90),Z2053,Z2053⟩,⟨Z3390,(R (R Z5869 u120 120) u124 124),Z3390,Z3390⟩⟩,⟨⟨Z514,Z4676,Z514,Z514⟩,⟨(R Z1365 u28 28),(R (R Z5072 u84 84) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2306,Z5483,Z2306,Z2306⟩,⟨Z3672,(R Z7043 u28 28),Z3672,Z3672⟩⟩,⟨⟨Z654,(R Z4782 u124 124),Z654,Z654⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5187 u84 84) u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2613,(R Z5660 u120 120),Z2613,Z2613⟩,⟨Z3982,Z7408,Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4056,(R Z7481 u52 52),(R u1 Z9 1)⟩,⟨(R u7 Z716 7),Z4816,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1749 98),Z5211,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2657,(R Z5686 u127 127),Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4272 u90 90),(R Z7760 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z926,(R (R Z4918 u84 84) u120 120),Z926,Z926⟩,⟨Z1919,(R (R Z5311 u120 120) u127 127),Z1919,Z1919⟩,⟨(R u121 Z2963 121),Z5790,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4492,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),Z5012,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),(R Z5404 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3489,(R Z6808 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z551,(R (R Z4723 u120 120) u124 124),Z551,Z551⟩,⟨(R u96 Z1426 96),(R Z5109 u84 84),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u48 Z2407 48),(R Z5531 u127 127),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3782,Z7160,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4113 u124 124),Z7552,(R u65 Z30 65)⟩,⟨Z754,(R Z4847 u124 124),Z754,Z754⟩,⟨Z1765,(R Z5233 u124 124),Z1765,Z1765⟩,⟨Z2738,Z5708,Z2738,Z2738⟩⟩,⟨⟨Z288,(R (R Z4303 u90 90) u120 120),(R Z7835 u52 52),Z288⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4936 u127 127),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1977,(R Z5332 u90 90),Z1977,Z1977⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5816 u124 124) u127 127),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4551 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),(R Z5034 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2233,Z5421,Z2233,Z2233⟩,⟨Z3545,Z6877,Z3545,Z3545⟩⟩,⟨⟨Z589,Z4747,Z589,Z589⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5143 u84 84),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u48 (R u44 Z2472 44) 48),Z5553,(R u48 (R u44 Z2472 44) 48),(R u48 (R u44 Z2472 44) 48)⟩,⟨Z3828,Z7243,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4182 u84 84) u124 124),(R Z7603 u52 52),(R u65 Z66 65)⟩,⟨(R u1 Z823 1),Z4870,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1815,(R Z5266 u124 124),Z1815,Z1815⟩,⟨Z2830,(R Z5740 u120 120),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z318 71),(R Z4360 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1064,Z4955,Z1064,Z1064⟩,⟨(R u71 Z2019 71),(R (R Z5362 u90 90) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3357,(R Z5854 u120 120),Z3357,Z3357⟩⟩,⟨⟨Z479,(R Z4616 u124 124),Z479,Z479⟩,⟨(R u121 Z1276 121),(R (R Z5057 u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2250 44),(R Z5461 u120 120),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3610,(R Z6957 u52 52),Z3610,Z3610⟩⟩,⟨⟨Z635,(R (R Z4766 u84 84) u124 124),Z635,Z635⟩,⟨(R u96 Z1585 96),(R Z5168 u84 84),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2551 121),(R Z5579 u124 124),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3868,(R Z7290 u52 52),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z158,(R Z4242 u120 120),(R Z7696 u28 28),Z158⟩,⟨Z878,(R Z4897 u127 127),Z878,Z878⟩,⟨Z1863,Z5288,Z1863,Z1863⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5766 u124 124),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4399,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u30 Z1090 30),Z4991,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2078 u112 112),(R (R Z5380 u90 90) u124 124),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3422,Z6728,Z3422,Z3422⟩⟩,⟨⟨Z519,(R Z4688 u124 124),Z519,Z519⟩,⟨Z1372,(R (R Z5078 u84 84) u90 90),Z1372,Z1372⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5497 u124 124),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3696,(R Z7072 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z663,(R Z4788 u90 90),Z663,Z663⟩,⟨(R u1 Z1675 1),(R (R (R Z5191 u84 84) u120 120) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2635 u52 52),Z5667,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3989,(R Z7421 u52 52),Z3989,Z3989⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4068,(R Z7499 u52 52),(R u1 Z16 1)⟩,⟨(R u7 Z723 7),Z4821,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1753 98),(R Z5219 u120 120),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2661,(R Z5696 u124 124),Z2661,Z2661⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4278 u90 90),(R (R Z7768 u28 28) u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z954,Z4922,Z954,Z954⟩,⟨Z1923,(R Z5316 u90 90),Z1923,Z1923⟩,⟨(R u57 Z3020 57),(R Z5795 u127 127),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z386,(R Z4505 u124 124),Z386,Z386⟩,⟨(R u7 Z1146 7),Z5017,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u98 Z2171 98),(R Z5408 u90 90),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3501,(R Z6837 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u44 Z559 44),(R (R Z4732 u124 124) u127 127),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u30 Z1450 30),(R (R Z5113 u84 84) u124 124),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2415,Z5537,Z2415,Z2415⟩,⟨Z3787,(R Z7172 u52 52),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4119 u127 127),Z7565,(R u65 Z34 65)⟩,⟨Z785,Z4851,Z785,Z785⟩,⟨Z1787,Z5249,Z1787,Z1787⟩,⟨(R (R Z2744 u54 54) u61 61),Z5713,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z292,(R (R Z4307 u90 90) u124 124),(R Z7846 u52 52),Z292⟩,⟨Z1030,(R Z4941 u90 90),Z1030,Z1030⟩,⟨(R u7 Z1987 7),(R (R Z5337 u90 90) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z5826 u124 124),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z450,Z4571,Z450,Z450⟩,⟨Z1194,(R Z5044 u120 120),Z1194,Z1194⟩,⟨(R Z2237 u108 108),(R Z5429 u124 124),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3563,Z6912,Z3563,Z3563⟩⟩,⟨⟨(R Z596 u108 108),(R Z4751 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5147 u84 84) u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2512 57),Z5560,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3833,(R Z7252 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4191 u90 90),Z7626,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u65 Z845 65),(R Z4875 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u44 Z1823 44),Z5271,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2838,(R Z5746 u127 127),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z322 71),(R Z4367 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1073,(R Z4964 u124 124),Z1073,Z1073⟩,⟨Z2024,(R Z5367 u90 90),Z2024,Z2024⟩,⟨Z3375,(R Z5858 u124 124),Z3375,Z3375⟩⟩,⟨⟨Z488,Z4632,Z488,Z488⟩,⟨(R Z1282 u90 90),(R Z5063 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u48 (R u44 Z2255 44) 48),Z5469,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨Z3642,(R Z6980 u52 52),Z3642,Z3642⟩⟩,⟨⟨Z644,Z4772,Z644,Z644⟩,⟨(R u96 Z1638 96),(R Z5179 u84 84),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5583 u127 127),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3882,Z7300,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z164,(R Z4246 u124 124),(R Z7721 u52 52),Z164⟩,⟨Z887,(R (R Z4901 u120 120) u124 124),Z887,Z887⟩,⟨Z1893,Z5298,Z1893,Z1893⟩,⟨(R u57 Z2939 57),(R Z5777 u124 124),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4411 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,Z4997,Z1105,Z1105⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5385 u90 90),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3428,Z6743,Z3428,Z3428⟩⟩,⟨⟨Z526,(R Z4702 u124 124),Z526,Z526⟩,⟨Z1378,(R (R Z5083 u84 84) u90 90),Z1378,Z1378⟩,⟨Z2332,(R Z5504 u124 124),Z2332,Z2332⟩,⟨Z3733,(R Z7097 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z683,(R Z4793 u90 90),Z683,Z683⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5196 u90 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2642,(R Z5671 u127 127),Z2642,Z2642⟩,⟨Z4010,(R Z7442 u52 52),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4089,(R Z7520 u52 52),(R u65 Z21 65)⟩,⟨(R u71 Z739 71),(R Z4825 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1757 98),Z5224,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2665,(R Z5700 u124 124),Z2665,Z2665⟩⟩,⟨⟨Z269,(R Z4290 u90 90),Z7790,Z269⟩,⟨(R Z966 u84 84),Z4927,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5323 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3030 57),(R Z5806 u127 127),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4524,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),Z5021,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2196 44),(R (R Z5412 u90 90) u120 120),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3512,(R Z6845 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z574,Z4737,Z574,Z574⟩,⟨Z1484,(R Z5129 u84 84),Z1484,Z1484⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z5541 u127 127),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3805,Z7197,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4135 u84 84),(R Z7586 u52 52),(R u1 Z38 1)⟩,⟨(R u96 Z796 96),Z4859,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1793,Z5254,Z1793,Z1793⟩,⟨(R (R Z2766 u118 118) u125 125),Z5719,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z296,Z4321,Z296,Z296⟩,⟨Z1047,(R Z4946 u90 90),Z1047,Z1047⟩,⟨(R u7 Z1995 7),(R Z5353 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3326,(R Z5830 u124 124),Z3326,Z3326⟩⟩,⟨⟨Z459,(R Z4583 u124 124),Z459,Z459⟩,⟨(R Z1203 u32 32),(R Z5049 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2241,Z5448,Z2241,Z2241⟩,⟨Z3570,Z6925,Z3570,Z3570⟩⟩,⟨⟨Z620,(R Z4756 u84 84),Z620,Z620⟩,⟨Z1571,(R (R Z5154 u84 84) u120 120),Z1571,Z1571⟩,⟨(R u121 Z2535 121),(R Z5565 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3854,(R Z7263 u52 52),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4206,(R Z7641 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z853 65),(R Z4882 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1845 98),(R Z5275 u124 124),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z2872 u120 120) u127 127),(R (R Z5752 u124 124) u127 127),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4382,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1077,Z4970,Z1077,Z1077⟩,⟨Z2042,(R (R Z5371 u90 90) u124 124),Z2042,Z2042⟩,⟨Z3384,(R (R Z5862 u124 124) u127 127),Z3384,Z3384⟩⟩,⟨⟨(R Z492 u90 90),(R Z4641 u124 124),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1341,(R Z5068 u84 84),Z1341,Z1341⟩,⟨(R u48 (R u44 Z2260 44) 48),Z5475,(R u48 (R u44 Z2260 44) 48),(R u48 (R u44 Z2260 44) 48)⟩,⟨Z3651,(R Z7020 u52 52),Z3651,Z3651⟩⟩,⟨⟨Z650,Z4778,Z650,Z650⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5183 u84 84),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u98 Z2589 98),Z5653,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3886,(R (R Z7360 u28 28) u52 52),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z189,(R Z4255 u90 90),(R Z7736 u28 28),Z189⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4905 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1900,Z5303,Z1900,Z1900⟩,⟨(R u57 Z2946 57),(R Z5781 u124 124),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4416 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5001 u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2112 121),(R (R Z5389 u90 90) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3445,Z6759,Z3445,Z3445⟩⟩,⟨⟨Z540,(R Z4711 u120 120),Z540,Z540⟩,⟨Z1386,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1386,Z1386⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5508 u124 124) u127 127),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3739,(R Z7128 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4797 u90 90) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),(R Z5200 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,Z5676,Z2646,Z2646⟩,⟨Z4036,(R Z7450 u28 28),Z4036,Z4036⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4044 u124 124),(R Z7472 u52 52),(R u1 Z5 1)⟩,⟨(R u7 Z710 7),(R Z4812 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1743 98),(R (R Z5206 u90 90) u124 124),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2652,Z5683,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4267 u90 90),(R Z7754 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z917,(R Z4913 u84 84),Z917,Z917⟩,⟨Z1909,(R Z5308 u124 124),Z1909,Z1909⟩,⟨(R u121 Z2957 121),(R (R Z5786 u120 120) u124 124),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4479,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),Z5008,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2123 121),(R (R Z5395 u90 90) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3471,(R Z6791 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z547,(R Z4719 u127 127),Z547,Z547⟩,⟨Z1391,(R Z5104 u84 84),Z1391,Z1391⟩,⟨Z2401,Z5528,Z2401,Z2401⟩,⟨Z3776,Z7153,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4103,(R Z7530 u28 28),(R u65 Z27 65)⟩,⟨(R u71 Z748 71),Z4843,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1762 98),Z5230,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R Z5705 u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z285,(R Z4298 u90 90),Z7831,Z285⟩,⟨Z973,Z4933,Z973,Z973⟩,⟨(R u98 Z1957 98),(R Z5329 u90 90),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z3059 121),(R Z5813 u127 127),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4546 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),Z5031,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2228,(R (R (R Z5417 u90 90) u124 124) u127 127),Z2228,Z2228⟩,⟨Z3524,(R Z6867 u52 52),Z3524,Z3524⟩⟩,⟨⟨Z583,Z4743,Z583,Z583⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5137 u84 84) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u48 (R u44 Z2459 44) 48),(R Z5549 u124 124),(R u48 (R u44 Z2459 44) 48),(R u48 (R u44 Z2459 44) 48)⟩,⟨Z3825,(R Z7217 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4175 u84 84),(R Z7594 u28 28),(R u65 Z63 65)⟩,⟨(R u1 Z814 1),(R Z4866 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,Z5259,Z1805,Z1805⟩,⟨Z2825,(R Z5729 u120 120),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z315 7),Z4352,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1056,(R (R Z4951 u90 90) u127 127),Z1056,Z1056⟩,⟨(R u71 Z2013 71),(R Z5359 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3352,(R (R Z5835 u120 120) u124 124),Z3352,Z3352⟩⟩,⟨⟨Z470,Z4607,Z470,Z470⟩,⟨(R u57 Z1239 57),(R (R Z5054 u120 120) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 (R u44 Z2247 44) 48),(R Z5453 u127 127),(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,⟨Z3591,Z6943,Z3591,Z3591⟩⟩,⟨⟨Z629,(R Z4762 u84 84),Z629,Z629⟩,⟨(R u96 Z1581 96),(R (R Z5163 u84 84) u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 Z2547 121),(R Z5576 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3862,Z7284,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4231,(R Z7680 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z875,Z4894,Z875,Z875⟩,⟨(R u98 Z1856 98),(R Z5283 u124 124),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z2877 u127 127),(R Z5760 u127 127),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4392,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u30 Z1084 30),(R Z4976 u120 120),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2057,(R Z5377 u90 90),Z2057,Z2057⟩,⟨Z3412,(R (R Z5870 u120 120) u127 127),Z3412,Z3412⟩⟩,⟨⟨Z515,Z4679,Z515,Z515⟩,⟨Z1368,(R (R Z5074 u84 84) u90 90),Z1368,Z1368⟩,⟨Z2310,(R Z5485 u120 120),Z2310,Z2310⟩,⟨Z3674,(R Z7051 u52 52),Z3674,Z3674⟩⟩,⟨⟨Z657,(R Z4783 u127 127),Z657,Z657⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5188 u84 84) u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2630,(R Z5661 u124 124),Z2630,Z2630⟩,⟨Z3984,(R Z7409 u52 52),Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4059 u90 90),(R Z7486 u52 52),(R u1 Z12 1)⟩,⟨(R u7 Z719 7),Z4817,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1750 98),Z5212,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2658,Z5693,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4274 u90 90),(R (R Z7761 u28 28) u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z938,(R (R Z4919 u84 84) u124 124),Z938,Z938⟩,⟨Z1920,(R (R Z5312 u124 124) u127 127),Z1920,Z1920⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z5791,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4494,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),Z5013,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2131,(R (R Z5405 u90 90) u120 120),Z2131,Z2131⟩,⟨Z3491,(R Z6816 u52 52),Z3491,Z3491⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4724 u120 120) u124 124),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z5110 u84 84),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨(R u48 Z2409 48),Z5532,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3783,(R Z7161 u52 52),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4114 u124 124),Z7558,(R u65 Z31 65)⟩,⟨Z758,(R Z4848 u127 127),Z758,Z758⟩,⟨Z1773,(R Z5234 u127 127),Z1773,Z1773⟩,⟨(R (R Z2740 u54 54) u61 61),Z5709,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z289,(R (R Z4304 u90 90) u120 120),Z7836,Z289⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4937 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),(R Z5334 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3231,Z5823,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z431 65),(R Z4552 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1177,(R Z5035 u127 127),Z1177,Z1177⟩,⟨Z2234,Z5426,Z2234,Z2234⟩,⟨Z3546,Z6882,Z3546,Z3546⟩⟩,⟨⟨Z593,(R Z4748 u120 120),Z593,Z593⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5144 u84 84),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R Z5556 u120 120),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3829,(R Z7246 u52 52),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4184 u84 84) u124 124),Z7613,(R u65 Z67 65)⟩,⟨(R u1 Z828 1),Z4872,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1816,(R Z5267 u127 127),Z1816,Z1816⟩,⟨Z2831,(R Z5741 u124 124),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z319 71),(R Z4362 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1067,Z4956,Z1067,Z1067⟩,⟨(R u71 Z2021 71),(R Z5363 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3359,(R Z5855 u124 124),Z3359,Z3359⟩⟩,⟨⟨Z481,(R Z4618 u127 127),Z481,Z481⟩,⟨(R u121 Z1277 121),(R Z5059 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2252 44),(R Z5462 u124 124),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3611,(R Z6961 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z637,(R (R Z4767 u84 84) u127 127),Z637,Z637⟩,⟨Z1591,(R (R Z5169 u84 84) u120 120),Z1591,Z1591⟩,⟨Z2556,(R Z5580 u127 127),Z2556,Z2556⟩,⟨Z3875,Z7291,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z161,(R Z4243 u120 120),(R Z7703 u52 52),Z161⟩,⟨Z879,(R Z4898 u120 120),Z879,Z879⟩,⟨(R Z1869 u108 108),(R Z5289 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z5767 u127 127),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4402,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u30 Z1093 30),Z4993,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2079 u120 120),(R (R Z5381 u90 90) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3424,Z6731,Z3424,Z3424⟩⟩,⟨⟨Z522,(R Z4691 u127 127),Z522,Z522⟩,⟨Z1375,(R (R Z5079 u84 84) u90 90),Z1375,Z1375⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5501 u124 124),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3708,Z7075,Z3708,Z3708⟩⟩,⟨⟨(R u30 Z669 30),(R Z4789 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R (R Z5192 u84 84) u124 124) u127 127),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2637 u52 52),Z5668,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3991,Z7422,Z3991,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4076,(R Z7502 u28 28),(R u1 Z18 1)⟩,⟨(R u7 Z725 7),Z4822,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1754 98),(R Z5220 u124 124),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2662,(R Z5697 u127 127),Z2662,Z2662⟩⟩,⟨⟨Z247,(R Z4279 u90 90),(R Z7780 u52 52),Z247⟩,⟨Z958,Z4923,Z958,Z958⟩,⟨Z1924,(R Z5317 u90 90),Z1924,Z1924⟩,⟨(R u57 Z3021 57),Z5803,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,(R Z4506 u124 124),Z387,Z387⟩,⟨(R u7 Z1148 7),(R Z5018 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z5409 u90 90) u120 120),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3505,(R Z6839 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u44 Z561 44),(R Z4733 u84 84),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1458,(R (R Z5114 u84 84) u127 127),Z1458,Z1458⟩,⟨Z2417,Z5538,Z2417,Z2417⟩,⟨Z3789,(R Z7186 u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z35,(R Z4120 u127 127),(R Z7566 u52 52),Z35⟩,⟨(R u96 Z787 96),Z4853,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1788,Z5250,Z1788,Z1788⟩,⟨Z2758,(R Z5714 u120 120),Z2758,Z2758⟩⟩,⟨⟨Z293,(R (R Z4308 u90 90) u124 124),Z7847,Z293⟩,⟨Z1032,(R Z4942 u90 90),Z1032,Z1032⟩,⟨(R u7 Z1990 7),(R (R Z5338 u90 90) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z5827 u127 127),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z452,Z4575,Z452,Z452⟩,⟨Z1195,(R Z5045 u124 124),Z1195,Z1195⟩,⟨(R Z2238 u108 108),(R Z5430 u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3564,(R Z6915 u52 52),Z3564,Z3564⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4752 u84 84) u90 90),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5148 u84 84),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2518 57),Z5562,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3835,(R Z7254 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4192 u90 90),(R Z7630 u52 52),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u65 Z847 65),Z4878,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,Z5272,Z1825,Z1825⟩,⟨Z2848,(R Z5748 u124 124),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z324 71),Z4376,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1074,(R Z4965 u127 127),Z1074,Z1074⟩,⟨Z2030,(R Z5368 u90 90),Z2030,Z2030⟩,⟨Z3376,(R Z5859 u127 127),Z3376,Z3376⟩⟩,⟨⟨(R Z489 u90 90),Z4635,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u30 Z1294 30),(R Z5064 u84 84),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u44 Z2256 44),(R Z5470 u120 120),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3644,(R Z6990 u52 52),Z3644,Z3644⟩⟩,⟨⟨Z646,Z4774,Z646,Z646⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5180 u84 84) u120 120),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R Z5584 u120 120) u124 124),(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R (R Z2584 u34 34) u52 52) u58 58)⟩,⟨Z3883,(R Z7305 u52 52),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z182,(R Z4247 u124 124),(R Z7725 u52 52),Z182⟩,⟨Z897,(R (R Z4902 u120 120) u127 127),Z897,Z897⟩,⟨Z1894,(R Z5300 u120 120),Z1894,Z1894⟩,⟨(R u57 Z2940 57),(R Z5778 u127 127),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4412 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1108,Z4998,Z1108,Z1108⟩,⟨Z2083,(R Z5386 u90 90),Z2083,Z2083⟩,⟨Z3430,(R Z6746 u52 52),Z3430,Z3430⟩⟩,⟨⟨Z529,(R Z4703 u124 124),Z529,Z529⟩,⟨Z1379,(R (R Z5084 u84 84) u90 90),Z1379,Z1379⟩,⟨Z2334,(R Z5505 u127 127),Z2334,Z2334⟩,⟨Z3735,(R Z7105 u52 52),Z3735,Z3735⟩⟩,⟨⟨Z689,(R Z4794 u90 90),Z689,Z689⟩,⟨(R u65 Z1698 65),(R Z5197 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2643,Z5672,Z2643,Z2643⟩,⟨Z4014,(R Z7444 u28 28),Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R Z7525 u28 28),(R u65 Z22 65)⟩,⟨(R u71 Z740 71),Z4838,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1758 98),Z5225,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2695,(R Z5701 u127 127),Z2695,Z2695⟩⟩,⟨⟨Z270,(R Z4291 u90 90),(R Z7821 u52 52),Z270⟩,⟨(R Z967 u84 84),Z4928,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R Z5324 u90 90) u120 120),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R u57 Z3031 57),(R Z5809 u124 124),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4531,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),Z5023,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2198 44),(R (R Z5413 u90 90) u124 124),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3515,(R (R Z6846 u28 28) u52 52),Z3515,Z3515⟩⟩,⟨⟨Z575,Z4739,Z575,Z575⟩,⟨Z1485,(R Z5130 u84 84),Z1485,Z1485⟩,⟨(R Z2449 u112 112),Z5542,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3806,(R Z7200 u52 52),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4145 u84 84),(R Z7588 u28 28),(R u1 Z40 1)⟩,⟨(R u96 Z798 96),Z4862,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1794,(R Z5255 u120 120),Z1794,Z1794⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z5723 u124 124),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z298,Z4322,Z298,Z298⟩,⟨Z1050,(R Z4947 u90 90),Z1050,Z1050⟩,⟨(R u7 Z1996 7),(R Z5354 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3333,(R Z5831 u127 127),Z3333,Z3333⟩⟩,⟨⟨Z460,(R Z4584 u124 124),Z460,Z460⟩,⟨(R u96 Z1210 96),(R Z5050 u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u48 (R u44 Z2243 44) 48),Z5449,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨Z3572,(R Z6930 u52 52),Z3572,Z3572⟩⟩,⟨⟨Z621,(R Z4757 u84 84),Z621,Z621⟩,⟨Z1572,(R (R Z5155 u84 84) u124 124),Z1572,Z1572⟩,⟨(R u121 Z2538 121),Z5572,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3858,Z7273,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4211,(R Z7647 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z854 65),Z4890,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1847 98),(R Z5276 u127 127),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2873 u120 120) u127 127),Z5755,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4383,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u30 Z1078 30),Z4971,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u48 Z2044 48),(R (R Z5372 u90 90) u127 127),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3385,(R Z5864 u124 124),Z3385,Z3385⟩⟩,⟨⟨Z493,(R Z4643 u124 124),Z493,Z493⟩,⟨Z1358,(R Z5069 u84 84),Z1358,Z1358⟩,⟨(R u48 (R u44 Z2261 44) 48),(R Z5478 u120 120),(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨Z3661,(R Z7029 u52 52),Z3661,Z3661⟩⟩,⟨⟨Z651,Z4779,Z651,Z651⟩,⟨(R u96 Z1649 96),(R (R Z5184 u84 84) u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u98 Z2596 98),Z5654,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3927,(R Z7381 u52 52),Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4256 u90 90),(R Z7738 u28 28),(R Z190 u84 84)⟩,⟨(R Z913 u84 84),(R Z4907 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1902,(R Z5304 u120 120),Z1902,Z1902⟩,⟨(R u57 Z2947 57),(R Z5782 u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4419 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5002,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),(R Z5391 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3446,(R Z6762 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z541,(R Z4712 u120 120),Z541,Z541⟩,⟨Z1387,(R Z5092 u84 84),Z1387,Z1387⟩,⟨(R (R Z2344 u110 110) u125 125),Z5521,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3756,(R Z7134 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4798 u90 90) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R Z5202 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,(R Z5677 u120 120),Z2647,Z2647⟩,⟨(R Z4040 u120 120),(R (R Z7451 u28 28) u52 52),(R Z4040 u120 120),(R Z4040 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4047 u127 127),Z7474,(R u1 Z6 1)⟩,⟨(R u7 Z713 7),Z4814,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 Z1744 98),(R (R Z5207 u90 90) u127 127),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2655,(R Z5684 u120 120),Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4268 u90 90),(R Z7756 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z921,(R Z4915 u84 84),Z921,Z921⟩,⟨Z1911,(R Z5309 u127 127),Z1911,Z1911⟩,⟨(R u121 Z2961 121),(R (R Z5787 u120 120) u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4480,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),(R Z5009 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),(R (R Z5396 u90 90) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3472,(R Z6796 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z548,(R Z4720 u127 127),Z548,Z548⟩,⟨Z1392,(R Z5105 u84 84),Z1392,Z1392⟩,⟨(R u48 Z2402 48),(R Z5529 u120 120),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3778,(R Z7156 u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4107,(R Z7537 u52 52),(R u65 Z28 65)⟩,⟨(R u71 Z749 71),Z4845,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1763 98),Z5231,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2719,(R (R Z5706 u120 120) u127 127),Z2719,Z2719⟩⟩,⟨⟨Z286,(R Z4299 u90 90),(R Z7832 u52 52),Z286⟩,⟨Z976,(R Z4934 u120 120),Z976,Z976⟩,⟨(R u98 Z1963 98),(R Z5330 u90 90),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z3060 121),(R (R Z5814 u120 120) u124 124),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4547 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),Z5032,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2230,Z5419,Z2230,Z2230⟩,⟨Z3525,Z6869,Z3525,Z3525⟩⟩,⟨⟨Z584,Z4745,Z584,Z584⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5140 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u48 (R u44 Z2461 44) 48),(R Z5550 u127 127),(R u48 (R u44 Z2461 44) 48),(R u48 (R u44 Z2461 44) 48)⟩,⟨Z3826,Z7222,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4176 u84 84),(R (R Z7595 u28 28) u52 52),(R u65 Z64 65)⟩,⟨(R u1 Z817 1),(R Z4867 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1813,Z5262,Z1813,Z1813⟩,⟨Z2826,(R Z5730 u124 124),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z316 7),Z4355,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1058,Z4952,Z1058,Z1058⟩,⟨(R u71 Z2016 71),(R (R Z5360 u90 90) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3353,(R (R Z5836 u120 120) u127 127),Z3353,Z3353⟩⟩,⟨⟨Z473,(R Z4614 u124 124),Z473,Z473⟩,⟨(R u57 Z1248 57),(R (R Z5055 u120 120) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 (R u44 Z2248 44) 48),Z5454,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨Z3608,(R Z6944 u52 52),Z3608,Z3608⟩⟩,⟨⟨Z631,(R Z4764 u84 84),Z631,Z631⟩,⟨(R u96 Z1582 96),(R (R Z5164 u84 84) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 Z2548 121),Z5577,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3864,(R Z7285 u52 52),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4234,(R Z7694 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z876,(R Z4895 u120 120),Z876,Z876⟩,⟨(R u98 Z1857 98),(R Z5284 u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2888,Z5763,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z333 71),Z4397,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u30 Z1087 30),(R Z4977 u124 124),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2069,(R Z5378 u90 90),Z2069,Z2069⟩,⟨Z3413,(R (R Z5871 u124 124) u127 127),Z3413,Z3413⟩⟩,⟨⟨Z517,(R Z4683 u120 120),Z517,Z517⟩,⟨Z1369,(R (R Z5076 u84 84) u90 90),Z1369,Z1369⟩,⟨Z2313,(R Z5486 u124 124),Z2313,Z2313⟩,⟨Z3675,(R Z7058 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u30 Z658 30),(R Z4785 u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1659,(R (R Z5189 u84 84) u127 127),Z1659,Z1659⟩,⟨Z2632,Z5663,Z2632,Z2632⟩,⟨(R Z3986 u90 90),(R Z7413 u28 28),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4060 u90 90),(R Z7488 u52 52),(R u1 Z14 1)⟩,⟨(R u7 Z720 7),Z4818,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1751 98),Z5217,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2659,Z5694,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4275 u90 90),(R (R Z7766 u28 28) u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z940,(R (R Z4920 u84 84) u127 127),Z940,Z940⟩,⟨Z1921,(R Z5313 u90 90),Z1921,Z1921⟩,⟨Z3018,(R Z5793 u120 120),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z369 71),(R Z4502 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),Z5015,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,(R (R Z5406 u90 90) u124 124),Z2136,Z2136⟩,⟨Z3498,Z6817,Z3498,Z3498⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4730 u124 124) u127 127),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1447,(R Z5111 u84 84),Z1447,Z1447⟩,⟨(R u48 Z2411 48),Z5534,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3784,(R Z7165 u52 52),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4115 u124 124),(R Z7559 u52 52),(R u65 Z32 65)⟩,⟨(R u48 Z771 48),Z4849,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1779,Z5247,Z1779,Z1779⟩,⟨(R (R Z2741 u54 54) u61 61),Z5711,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z290,(R (R Z4305 u90 90) u124 124),(R Z7840 u52 52),Z290⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4938 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),(R Z5335 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z5824,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z436,Z4554,Z436,Z436⟩,⟨Z1182,Z5042,Z1182,Z1182⟩,⟨Z2235,Z5427,Z2235,Z2235⟩,⟨Z3547,(R Z6883 u52 52),Z3547,Z3547⟩⟩,⟨⟨(R Z594 u108 108),(R Z4749 u124 124),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5145 u84 84) u120 120),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2507,(R Z5557 u124 124),Z2507,Z2507⟩,⟨Z3830,(R Z7248 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4187 u84 84) u127 127),(R Z7621 u52 52),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u65 Z840 65),(R Z4873 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,Z5268,Z1817,Z1817⟩,⟨Z2833,(R Z5744 u120 120),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z320 71),(R Z4363 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1070,Z4958,Z1070,Z1070⟩,⟨(R u71 Z2022 71),(R Z5364 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3372,(R Z5856 u127 127),Z3372,Z3372⟩⟩,⟨⟨Z484,(R Z4620 u127 127),Z484,Z484⟩,⟨(R u121 Z1279 121),(R Z5061 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 (R u44 Z2253 44) 48),(R Z5463 u127 127),(R u48 (R u44 Z2253 44) 48),(R u48 (R u44 Z2253 44) 48)⟩,⟨Z3613,(R Z6969 u52 52),Z3613,Z3613⟩⟩,⟨⟨Z638,(R Z4768 u90 90),Z638,Z638⟩,⟨(R Z1605 u127 127),(R (R Z5170 u84 84) u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2560,(R Z5581 u120 120),Z2560,Z2560⟩,⟨Z3880,(R Z7292 u52 52),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z162,(R Z4244 u120 120),Z7713,Z162⟩,⟨Z880,(R Z4899 u124 124),Z880,Z880⟩,⟨Z1871,(R Z5290 u124 124),Z1871,Z1871⟩,⟨(R (R Z2903 u52 52) u64 64),Z5775,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4407,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1099 u54 54),Z4994,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5382 u90 90),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3425,Z6733,Z3425,Z3425⟩⟩,⟨⟨Z523,Z4696,Z523,Z523⟩,⟨Z1376,(R (R Z5080 u84 84) u90 90),Z1376,Z1376⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5502 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3710,(R Z7080 u52 52),Z3710,Z3710⟩⟩,⟨⟨Z679,(R Z4790 u90 90),Z679,Z679⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5193 u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2638 u52 52),(R Z5669 u120 120),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3996,Z7427,Z3996,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4082,(R Z7510 u52 52),(R u65 Z19 65)⟩,⟨(R u71 Z733 71),(R Z4823 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1755 98),(R Z5221 u127 127),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2663,Z5698,Z2663,Z2663⟩⟩,⟨⟨Z267,(R Z4283 u90 90),(R Z7785 u52 52),Z267⟩,⟨Z961,Z4925,Z961,Z961⟩,⟨Z1928,(R Z5321 u90 90),Z1928,Z1928⟩,⟨(R u57 Z3022 57),(R Z5804 u120 120),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4508 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),(R Z5019 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2189,(R (R Z5410 u90 90) u124 124),Z2189,Z2189⟩,⟨Z3506,(R Z6841 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u44 Z564 44),Z4734,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1461,(R Z5127 u84 84),Z1461,Z1461⟩,⟨Z2438,(R Z5539 u120 120),Z2438,Z2438⟩,⟨Z3801,(R Z7192 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4127 u84 84) u90 90),(R Z7568 u28 28),(R u1 Z36 1)⟩,⟨(R u96 Z790 96),(R Z4856 u120 120),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1790,Z5252,Z1790,Z1790⟩,⟨Z2761,(R Z5715 u124 124),Z2761,Z2761⟩⟩,⟨⟨Z294,(R (R Z4311 u90 90) u127 127),(R Z7848 u52 52),Z294⟩,⟨Z1044,(R Z4943 u90 90),Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R (R Z5339 u90 90) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3319,Z5828,Z3319,Z3319⟩⟩,⟨⟨Z453,(R Z4580 u120 120),Z453,Z453⟩,⟨Z1198,(R Z5046 u127 127),Z1198,Z1198⟩,⟨(R Z2239 u108 108),Z5444,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3568,Z6920,Z3568,Z3568⟩⟩,⟨⟨(R Z598 u108 108),(R Z4753 u84 84),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1553,(R Z5151 u84 84),Z1553,Z1553⟩,⟨(R u57 Z2521 57),(R Z5563 u120 120),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3837,(R (R Z7255 u28 28) u52 52),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z88,Z4199,(R Z7632 u52 52),Z88⟩,⟨(R u65 Z849 65),(R Z4880 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 Z1827 44),Z5273,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2863,(R Z5749 u127 127),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z325 71),Z4379,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1075,Z4967,Z1075,Z1075⟩,⟨(R u48 Z2038 48),(R Z5369 u90 90),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3378,(R (R Z5860 u120 120) u124 124),Z3378,Z3378⟩⟩,⟨⟨(R Z490 u90 90),Z4636,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u30 Z1305 30),(R Z5065 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u44 Z2258 44),(R Z5471 u124 124),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3645,(R (R Z6999 u28 28) u52 52),Z3645,Z3645⟩⟩,⟨⟨Z647,Z4775,Z647,Z647⟩,⟨(R u96 Z1640 96),(R (R Z5181 u84 84) u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R Z5585 u120 120) u127 127),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3884,(R Z7322 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z185,(R Z4248 u124 124),(R Z7730 u52 52),Z185⟩,⟨Z909,(R (R Z4903 u124 124) u127 127),Z909,Z909⟩,⟨Z1895,(R Z5301 u124 124),Z1895,Z1895⟩,⟨(R u57 Z2941 57),Z5779,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4414 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1114,(R Z4999 u120 120),Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R (R Z5387 u90 90) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3441,Z6749,Z3441,Z3441⟩⟩,⟨⟨Z535,(R Z4704 u124 124),Z535,Z535⟩,⟨Z1381,(R (R (R Z5085 u84 84) u90 90) u120 120),Z1381,Z1381⟩,⟨Z2336,(R (R Z5506 u120 120) u124 124),Z2336,Z2336⟩,⟨Z3737,(R Z7116 u52 52),Z3737,Z3737⟩⟩,⟨⟨(R Z699 u94 94),(R Z4795 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1700 65),(R Z5198 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2644,Z5674,Z2644,Z2644⟩,⟨Z4031,(R Z7446 u28 28),Z4031,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4098,(R Z7526 u28 28),(R u65 Z23 65)⟩,⟨(R u71 Z742 71),Z4839,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1759 98),Z5226,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z5702 u120 120),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨Z271,(R Z4294 u90 90),(R Z7825 u52 52),Z271⟩,⟨(R Z968 u84 84),Z4929,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R Z5325 u90 90) u124 124),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨(R u57 Z3033 57),(R Z5810 u127 127),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4536,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),(R Z5027 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2204,(R (R Z5414 u90 90) u127 127),Z2204,Z2204⟩,⟨Z3517,(R Z6847 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z577,Z4740,Z577,Z577⟩,⟨Z1487,(R Z5134 u84 84),Z1487,Z1487⟩,⟨(R (R Z2450 u112 112) u127 127),Z5546,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3808,(R Z7205 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4147 u84 84),(R Z7590 u28 28),(R u1 Z41 1)⟩,⟨(R u96 Z801 96),Z4863,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1796,(R Z5256 u124 124),Z1796,Z1796⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z5724 u127 127),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4323,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1051,(R Z4948 u90 90),Z1051,Z1051⟩,⟨(R u71 Z2007 71),(R Z5355 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3335,(R Z5832 u120 120),Z3335,Z3335⟩⟩,⟨⟨Z461,(R Z4586 u127 127),Z461,Z461⟩,⟨(R u96 Z1222 96),(R Z5051 u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u44 Z2244 44),Z5450,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3574,Z6931,Z3574,Z3574⟩⟩,⟨⟨Z625,(R Z4758 u84 84),Z625,Z625⟩,⟨(R Z1574 u32 32),(R (R Z5156 u84 84) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2541 121),Z5573,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3859,(R Z7276 u52 52),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4215,(R (R Z7650 u28 28) u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z856 65),(R Z4891 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1848 98),Z5277,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2874 u120 120),Z5757,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4387,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1079,Z4973,Z1079,Z1079⟩,⟨(R u48 Z2047 48),(R Z5373 u90 90),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3386,(R (R Z5866 u120 120) u124 124),Z3386,Z3386⟩⟩,⟨⟨Z497,(R Z4644 u124 124),Z497,Z497⟩,⟨(R Z1363 u28 28),(R (R Z5070 u84 84) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2262 44),(R Z5479 u124 124),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3663,(R Z7036 u52 52),Z3663,Z3663⟩⟩,⟨⟨Z652,Z4780,Z652,Z652⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5185 u84 84) u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u98 Z2602 98),Z5655,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨(R Z3967 u124 124),(R Z7401 u28 28),(R Z3967 u124 124),(R Z3967 u124 124)⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4259 u90 90),(R (R Z7739 u28 28) u52 52),(R Z191 u84 84)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4909 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1903,(R Z5305 u124 124),Z1903,Z1903⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5783 u120 120),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4420 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5004,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),(R Z5392 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3447,(R Z6783 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z544,(R Z4714 u124 124),Z544,Z544⟩,⟨Z1388,(R Z5094 u84 84),Z1388,Z1388⟩,⟨(R (R Z2345 u110 110) u125 125),Z5522,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3762,(R (R Z7135 u28 28) u52 52),Z3762,Z3762⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4803,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 Z1739 98),(R Z5203 u90 90),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2648,(R Z5678 u124 124),Z2648,Z2648⟩,⟨(R Z4041 u124 124),(R Z7452 u28 28),(R Z4041 u124 124),(R Z4041 u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36383 ok36383)
