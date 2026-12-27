import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s35581 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473791) (lf 792724800862027814) (lf 90117)) (node (lf 55528088969251) (lf 8265123222106065813544) (lf 55528088969251) (lf 55528088969251)) (node (lf 99739700883462732043010058) (lf 8265105231896812109908) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 630829) (lf 1130496976098770982) (lf 630829) (lf 630829))) (node (node (lf 94568470126724) (lf 7527082313574408159256) (lf 94568470126724) (lf 94568470126724)) (node (lf 26941055131685) (lf 1008900881645305900) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 123153356243040) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 134703462809670) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822230220957885309074) (lf 7527028272577902870556) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107989974220161190) (lf 981883681927544884) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1558297154224275530) (lf 134699569938444) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293453) (lf 7674728314962298044424) (lf 3293453) (lf 3293453))) (node (node (lf 12550643867) (lf 1080949679992946716) (lf 12550643867) (lf 12550643867)) (node (lf 13356277955) (lf 8855464076158700388406) (lf 13356277955) (lf 13356277955)) (node (lf 9445746396616225063072) (lf 1130534358420930582) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3211591) (lf 7453367392674450538516) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 102261695397899) (lf 8781532989073698357310) (lf 1597587)) (node (lf 127004935774371) (lf 92367030665256) (lf 127004935774371) (lf 127004935774371)) (node (lf 5436448837) (lf 9371972926716181774420) (lf 5436448837) (lf 5436448837)) (node (lf 17047617775) (lf 1130500274902138922) (lf 17047617775) (lf 17047617775))) (node (node (lf 5435957261) (lf 8855256894083166552088) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 6863008549512073887796) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406084) (lf 1144040757645885542) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056411) (lf 1130534362313244752) (lf 2056411) (lf 2056411))) (node (node (lf 12282159251) (lf 8412526031313100505116) (lf 12282159251) (lf 12282159251)) (node (lf 335897) (lf 1035926878395613236) (lf 335897) (lf 335897)) (node (lf 15101305045) (lf 1130525561656688652) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 8191020978444014092300) (lf 3162395) (lf 3162395))) (node (node (lf 1279039888305635340) (lf 6862999535715749363752) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14295802051) (lf 918836586618650682) (lf 14295802051) (lf 14295802051)) (node (lf 16376438980) (lf 1130525562596212762) (lf 16376438980) (lf 16376438980)) (node (lf 3539285) (lf 7453340372176197894166) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221568645) (lf 139646433312779) (lf 1071975465952804952) (lf 13221568645)) (node (lf 57727112241161) (lf 819749698234925100) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465227) (lf 1026938369899003990) (lf 5436465227) (lf 5436465227)) (node (lf 140753663541456) (lf 1130517867491098672) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12013723795) (lf 8486457120597125791768) (lf 12013723795) (lf 12013723795)) (node (lf 16107577512) (lf 8486340042399976734772) (lf 16107577512) (lf 16107577512)) (node (lf 122609976533143) (lf 134699301502984) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720444884563509310) (lf 5534689829625983565832) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1677893641) (lf 7822257242551085383708) (lf 1677893641) (lf 1677893641)) (node (lf 9224218816401005428890) (lf 8855274924974350483510) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12913153249393756520526) (lf 1130507970007253012) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3178789) (lf 7453205258689818394636) (lf 3178789) (lf 3178789))) (node (node (lf 1826977) (lf 8412535045109425029160) (lf 1826977) (lf 1826977)) (node (lf 56630687883331) (lf 1008908578226700346) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108012517094375590) (lf 1130512368859136032) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490145) (lf 7453250302382673575962) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11342520453) (lf 8412471985918548705304) (lf 11342520453) (lf 11342520453)) (node (lf 1400875) (lf 8412670155297269645356) (lf 1400875) (lf 1400875)) (node (lf 15101206733) (lf 1026940569861783642) (lf 15101206733) (lf 15101206733)) (node (lf 2023635) (lf 134702925938750) (lf 2023635) (lf 2023635))) (node (node (lf 117108257235091) (lf 1008889886529028120) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 8486457135990288580660) (lf 1482805) (lf 1482805)) (node (lf 66526426865689) (lf 1130517864806744072) (lf 66526426865689) (lf 66526426865689)) (node (lf 3252619) (lf 7231844327605877866504) (lf 3252619) (lf 3252619))) (node (node (lf 720660063086346376) (lf 8412697168098940895260) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823216672815) (lf 8486466144289054965814) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018337) (lf 137998775910422) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359035) (lf 720657306655916052) (lf 3359035) (lf 3359035))) (node (node (lf 15100813469) (lf 918826690074476584) (lf 15100813469) (lf 15100813469)) (node (lf 14564335813) (lf 8486466156383682871372) (lf 14564335813) (lf 14564335813)) (node (lf 13282196226605860044840) (lf 134702925594660) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3424627) (lf 855771897110446112) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548871) (lf 85769020735499) (lf 855777394668585002) (lf 548871)) (node (lf 88255274378863047984037892) (lf 8486511172588747358248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410282221763) (lf 8412697198885266473044) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856929871) (lf 1130511269750145062) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 918828892453707908) (lf 8264952076524132401176) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3020251173) (lf 1026915280154820652) (lf 3020251173) (lf 3020251173)) (node (lf 1744981) (lf 1035953265735155812) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 1103496271471706186) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 8486258964412544385052) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 8486511179185817124916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 1130500272888872972) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244303) (lf 5682263784414951669772) (lf 3244303) (lf 3244303))) (node (node (lf 120409073885339) (lf 9372026939125384740892) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624729795) (lf 8855473083357955145782) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 137999044345882) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 7969930269934786052116) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 1008923970718318603) (lf 936853183077679166) (lf 872488965)) (node (lf 126455112851618) (lf 6715425585324827770924) (lf 126455112851618) (lf 126455112851618)) (node (lf 114912724082829) (lf 116556286476372) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211049) (lf 1130514568553513002) (lf 7584211049) (lf 7584211049))) (node (node (lf 3288604689) (lf 8412553050711841521688) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 8043600170231632674868) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834291348) (lf 1144046255204073578) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056381) (lf 134705073422430) (lf 2056381) (lf 2056381))) (node (node (lf 1253401) (lf 810733702887145500) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 1144013269855191092) (lf 1531963) (lf 1531963)) (node (lf 14832803997) (lf 1130485979774369812) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 7231799293808627335180) (lf 3293467) (lf 3293467))) (node (node (lf 86322065875085) (lf 8043591156435308150824) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182403) (lf 954865382698156090) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 134700912115744) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277145) (lf 7674728322658879438870) (lf 3277145) (lf 3277145)))) (node (node (node (lf 882786900221427845) (lf 6862891440528599253016) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 2751766537) (lf 837764095804915756) (lf 2751766537) (lf 2751766537)) (node (lf 5302214727) (lf 1035945570093285462) (lf 5302214727) (lf 5302214727)) (node (lf 140753663295664) (lf 134701986414640) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 7748434236364146507923) (lf 8265105198911463276568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 9371783757939645825076) (lf 3959873587) (lf 3959873587)) (node (lf 9076770979996205891734) (lf 1103475376321282056) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099733975230) (lf 5903633718300100444168) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 5972959257) (lf 8855274910680699322396) (lf 5972959257) (lf 5972959257)) (node (lf 12685107357) (lf 8412634131997808754742) (lf 12685107357) (lf 12685107357)) (node (lf 12913288357382577635406) (lf 1130512368053829652) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3260711) (lf 765688909446594572) (lf 3260711) (lf 3260711))) (node (node (lf 1564823) (lf 9371765736944066543656) (lf 1564823) (lf 1564823)) (node (lf 12027736550504854511622) (lf 1026922976736215098) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 66527500755045) (lf 1103500666699710496) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309929) (lf 7674728324857902694426) (lf 3309929) (lf 3309929)))) (node (node (node (lf 221195) (lf 756688308335345688) (lf 221195) (lf 221195)) (node (lf 58827831894059) (lf 8043744281021662281772) (lf 58827831894059) (lf 58827831894059)) (node (lf 131956429430988) (lf 1080983764853407834) (lf 131956429430988) (lf 131956429430988)) (node (lf 2056371) (lf 1130514570298343492) (lf 2056371) (lf 2056371))) (node (node (lf 86321931657349) (lf 1026904285038542872) (lf 86321931657349) (lf 86321931657349)) (node (lf 134153036538034) (lf 9371900851529957670964) (lf 134153036538034) (lf 134153036538034)) (node (lf 14564384981) (lf 1130525561388253192) (lf 14564384981) (lf 14564384981)) (node (lf 3318163) (lf 972852292208590856) (lf 3318163) (lf 3318163))) (node (node (lf 972865490711134344) (lf 8412724189696705167388) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 17114325179) (lf 8265123229802647207990) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457315872) (lf 1130500273559961622) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3506491) (lf 7305631310497920057364) (lf 3506491) (lf 3506491))) (node (node (lf 1335331) (lf 8412670153098246389800) (lf 1335331) (lf 1335331)) (node (lf 118761216065732) (lf 1008918473831350348) (lf 118761216065732) (lf 118761216065732)) (node (lf 7181262891) (lf 138001997414436) (lf 7181262891) (lf 7181262891)) (node (lf 3375481) (lf 8191237162221244547104) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 98963160465415) (lf 7969849220534656024624) (lf 286739)) (node (lf 56628003282983) (lf 1026913081131565096) (lf 56628003282983) (lf 56628003282983)) (node (lf 119860459299010) (lf 8486511196778003169364) (lf 119860459299010) (lf 119860459299010)) (node (lf 69826438324303) (lf 1103496269055787046) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647185) (lf 8855247886883911794712) (lf 647185) (lf 647185)) (node (lf 103915460059277) (lf 1035922479409578028) (lf 103915460059277) (lf 103915460059277)) (node (lf 1531270608053633044) (lf 1080989262411546724) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114783959) (lf 134703731245130) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256777044238889312262) (lf 8486276978811053899804) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 450585) (lf 9371954894725486215220) (lf 450585) (lf 450585)) (node (lf 9224371956933029675162) (lf 1130511268005314572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178773) (lf 6272559594774731063308) (lf 3178773) (lf 3178773))) (node (node (lf 120409073868947) (lf 8043555127638289121320) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 100063612059702) (lf 15235375299) (lf 15235375299)) (node (lf 1035953273856082082) (lf 1130500273828397082) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178833) (lf 5903651740395191353366) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409392645) (lf 123152416636939) (lf 8191291225207982391364) (lf 1409392645)) (node (lf 26940786663461) (lf 8412526040109193527340) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 981902373625217110) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856716849) (lf 138000118644778) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675923) (lf 8412634115505134338072) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 819754095341912116) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1130480481410842632) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007261) (lf 138004682096744) (lf 2007261) (lf 2007261))) (node (node (lf 18143619768329) (lf 7822239228152575868956) (lf 18143619768329) (lf 18143619768329)) (node (lf 1414164371814563866) (lf 7527109351664846848054) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690034775) (lf 134700106809364) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440925) (lf 7010456379322219577356) (lf 3440925) (lf 3440925))) (node (node (lf 8117288054694580748428) (lf 810740299017388072) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15369674949) (lf 963872581952913466) (lf 15369674949) (lf 15369674949)) (node (lf 127008828350631) (lf 1103475377931894816) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440987) (lf 720660605190799386) (lf 3440987) (lf 3440987)))) (node (node (node (lf 581639) (lf 702645112806801432) (lf 581639) (lf 581639)) (node (lf 7046832169) (lf 8265060173910305767468) (lf 7046832169) (lf 7046832169)) (node (lf 7449731143) (lf 1080981566367072342) (lf 7449731143) (lf 7449731143)) (node (lf 1666396739890462770) (lf 1130511271360757822) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46731190542357) (lf 9371909843336049639448) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550840499) (lf 8486421107193269551156) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348821) (lf 1103486371437723656) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249067233) (lf 7453160220494521352200) (lf 17249067233) (lf 17249067233))) (node (node (lf 119307280507029) (lf 8043735265026314502172) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564735) (lf 9371864823832450269238) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 1103503964429336596) (lf 15101321431) (lf 15101321431)) (node (lf 3195179) (lf 855760901994168332) (lf 3195179) (lf 3195179))) (node (node (lf 1318945) (lf 8412553059507934543912) (lf 1318945) (lf 1318945)) (node (lf 15503909063) (lf 8855473085556978401338) (lf 15503909063) (lf 15503909063)) (node (lf 66527500754985) (lf 134700912672800) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506539) (lf 972865486348124192) (lf 3506539) (lf 3506539)))) (node (node (node (lf 42334217805837) (lf 7822194189957278826520) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 963864885371519020) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107619411) (lf 9372026973210245202010) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056518695862450) (lf 1130525565414785092) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108257235077) (lf 1035911484293300248) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 8486466143189543338036) (lf 1499191) (lf 1499191)) (node (lf 14564384921) (lf 1130534357481406472) (lf 14564384921) (lf 14564384921)) (node (lf 3227913) (lf 7969786148149640167432) (lf 3227913) (lf 3227913))) (node (node (lf 50029725442067) (lf 8486529180390187106332) (lf 50029725442067) (lf 50029725442067)) (node (lf 516129) (lf 981884782378696758) (lf 516129) (lf 516129)) (node (lf 123709890961569) (lf 1130512368188047382) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408193) (lf 8191075026037589147668) (lf 3408193) (lf 3408193))) (node (node (lf 6644080675) (lf 8043744278822639026216) (lf 6644080675) (lf 6644080675)) (node (lf 118761216049288) (lf 1026932873280389196) (lf 118761216049288) (lf 118761216049288)) (node (lf 876645) (lf 138002668584996) (lf 876645) (lf 876645)) (node (lf 3506553) (lf 93465468026916) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 981886979388424199) (lf 1071953475720249392) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 1035920280386322472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436448843) (lf 8486529211176512684116) (lf 5436448843) (lf 5436448843)) (node (lf 140203907735783) (lf 134701315325990) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9961593105863934033926) (lf 7527091320773662916632) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 103365704237196) (lf 94566053920812) (lf 103365704237196) (lf 103365704237196)) (node (lf 119311307530389) (lf 9372026978707803340900) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577650871) (lf 1103503968455868496) (lf 16577650871) (lf 16577650871))) (node (node (lf 118207768879251) (lf 7822230220953321111580) (lf 118207768879251) (lf 118207768879251)) (node (lf 434201) (lf 1026919679140855860) (lf 434201) (lf 434201)) (node (lf 15101305051) (lf 1103496267310956556) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 7305577262904345001996) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236557) (lf 8855211866882985787432) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953868503918561476612) (lf 1144014369366933558) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6778560549) (lf 1130512368456482842) (lf 6778560549) (lf 6778560549)) (node (lf 3375445) (lf 7231844335302459260950) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630683653) (lf 1144039658134208523) (lf 8191327260602071187536) (lf 4630683653)) (node (lf 3288670247) (lf 7527091331768779194412) (lf 3288670247) (lf 3288670247)) (node (lf 936861435992506508) (lf 1008923971389489238) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129454063665) (lf 1103490772168654896) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 7896161310237346398232) (lf 10403094675) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 7822257255745224917044) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441748167) (lf 1103466580228128776) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089087) (lf 5903588682303826657288) (lf 2089087) (lf 2089087))) (node (node (lf 48929945346057) (lf 819740901202378780) (lf 48929945346057) (lf 48929945346057)) (node (lf 102816351084699) (lf 8264979114614571089974) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701903) (lf 1103475377126588436) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211553) (lf 7969687071156861091852) (lf 3211553) (lf 3211553))) (node (node (lf 8117414157133615890572) (lf 6863008542915004121128) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125907840311429) (lf 981886980462428218) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805189808295) (lf 1103486373048336416) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342687) (lf 7969714100451206758426) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9740061023700435124228) (lf 6715371531134182948888) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11812544678) (lf 8855355984270085161004) (lf 11812544678) (lf 11812544678)) (node (lf 12396716473473078771788) (lf 9371954915616207143002) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2007251) (lf 1130517868430622782) (lf 2007251) (lf 2007251))) (node (node (lf 83417800140907063963435012) (lf 981868289704280088) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 7896161325630509187124) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348761) (lf 1103490769484300296) (lf 53332287348761) (lf 53332287348761)) (node (lf 3187075) (lf 7231817306008113594376) (lf 3187075) (lf 3187075))) (node (node (lf 88520954912905) (lf 8412679153700431380508) (lf 88520954912905) (lf 88520954912905)) (node (lf 8523341879) (lf 954863184614424630) (lf 8523341879) (lf 8523341879)) (node (lf 17114587351) (lf 1130488178931875862) (lf 17114587351) (lf 17114587351)) (node (lf 3178801) (lf 5903633724897170210836) (lf 3178801) (lf 3178801))) (node (node (lf 6509830169) (lf 9371783751342576058408) (lf 6509830169) (lf 6509830169)) (node (lf 13356277897) (lf 1144016568390074426) (lf 13356277897) (lf 13356277897)) (node (lf 66528037642281) (lf 137999849668644) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309935) (lf 7969759139746015428640) (lf 3309935) (lf 3309935)))) (node (node (node (lf 81000834017453136196747268) (lf 8855211858086892765208) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12483657899) (lf 8855419034664868462636) (lf 12483657899) (lf 12483657899)) (node (lf 14295916739) (lf 1026943868396666976) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 1130514570432561222) (lf 2023543) (lf 2023543))) (node (node (lf 117110136348821) (lf 83570937643032) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 9371909858729212428340) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272217) (lf 1130485979237498892) (lf 15101272217) (lf 15101272217)) (node (lf 3178765) (lf 7969849198544423469064) (lf 3178765) (lf 3178765))) (node (node (lf 10404368996933625331722) (lf 9371972895929856196636) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1597507) (lf 1008906380142968886) (lf 1597507) (lf 1597507)) (node (lf 8302034753247350751392) (lf 1130522263792844822) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178821) (lf 7010555462912068419604) (lf 3178821) (lf 3178821))) (node (node (lf 15235080355) (lf 963862686348263464) (lf 15235080355) (lf 15235080355)) (node (lf 58829040083011) (lf 1080976068272013388) (lf 58829040083011) (lf 58829040083011)) (node (lf 925773) (lf 16442523684) (lf 925773) (lf 925773)) (node (lf 3359103) (lf 104460584468516) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 8781505954281794551846) (lf 155653)) (node (lf 55528894308389) (lf 981877084857778216) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291179273090748661770) (lf 8412679184486756958292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 1130500274633703462) (lf 1957999) (lf 1957999))) (node (node (lf 112160656171140) (lf 7822230218754297856024) (lf 112160656171140) (lf 112160656171140)) (node (lf 26941055131661) (lf 8855446056262632734764) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 1144037459111002208) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 138001997692998) (lf 8523800679) (lf 8523800679))) (node (node (lf 7822230218758660702340) (lf 7895963154052764991516) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220161174) (lf 981883682867068980) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1558297154224275482) (lf 137998104821772) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326221) (lf 7674755336560062316552) (lf 3326221) (lf 3326221))) (node (node (lf 14698127515) (lf 85769960898588) (lf 14698127515) (lf 14698127515)) (node (lf 13624713411) (lf 1026920778652483638) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 1103469879971020826) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 7674728321559367811092) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597603) (lf 1035940071326973963) (lf 7969885257028256448574) (lf 1597603)) (node (lf 127005875314855) (lf 1144006672785424424) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388872717) (lf 1035944469642133588) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654084813030) (lf 1130507971483648042) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 2214731785) (lf 819738703118647320) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 7527091336166825705524) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406036) (lf 1080990362460094566) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056379) (lf 1103503968992739416) (lf 2056379) (lf 2056379))) (node (node (lf 118209782145171) (lf 8486313007608072929308) (lf 118209782145171) (lf 118209782145171)) (node (lf 991273) (lf 9371981916323250487348) (lf 991273) (lf 991273)) (node (lf 15101305037) (lf 134699570495500) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 666609717644263436) (lf 3195163) (lf 3195163))) (node (node (lf 1279038238836817932) (lf 7527082322370501181480) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15369543875) (lf 9371864826031473524794) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 134700510019610) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 7969849206241004863510) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000375941) (lf 6198808653873847435288) (lf 10000375941) (lf 10000375941)) (node (lf 3288670245) (lf 9371765739143089799212) (lf 3288670245) (lf 3288670245)) (node (lf 5436465223) (lf 8855464093750886432854) (lf 5436465223) (lf 5436465223)) (node (lf 140753663541424) (lf 1103500667773452336) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 14161207443) (lf 954846691000483864) (lf 14161207443) (lf 14161207443)) (node (lf 131953275011240) (lf 837768493851426868) (lf 131953275011240) (lf 131953275011240)) (node (lf 9076798002144061571270) (lf 137997836386312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304358953199) (lf 5903624711100845686792) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 5972893717) (lf 8043618171436002656284) (lf 5972893717) (lf 5972893717)) (node (lf 9224227823600260169882) (lf 837769594302578742) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12913288357932669026390) (lf 1103489670777962516) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3195173) (lf 7674566187574735667212) (lf 3195173) (lf 3195173))) (node (node (lf 1269911) (lf 819747498272145448) (lf 1269911) (lf 1269911)) (node (lf 12027664488512300269574) (lf 8855446063959214129210) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1108016365720617126) (lf 1130514567882424352) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3514795) (lf 7453340374375221149722) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11342651529) (lf 8486258962213521129496) (lf 11342651529) (lf 11342651529)) (node (lf 32438747504683) (lf 954857686116761644) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174948557) (lf 1035947768177016922) (lf 16174948557) (lf 16174948557)) (node (lf 2023603) (lf 138001460822078) (lf 2023603) (lf 2023603))) (node (node (lf 99516339626131) (lf 1008889887468552216) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187605) (lf 954862084163272756) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769369) (lf 1103500665089097736) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260675) (lf 7453205256490795139080) (lf 3260675) (lf 3260675))) (node (node (lf 7969714099905612644488) (lf 8486484144393913319452) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11732696719070832541742) (lf 963870382929657910) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 53332689952801) (lf 1130494776001740822) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391803) (lf 6125039689778361270292) (lf 3391803) (lf 3391803))) (node (node (lf 15100813465) (lf 918826691014000680) (lf 15100813465) (lf 15100813465)) (node (lf 14027366537) (lf 963882478497087564) (lf 14027366537) (lf 14027366537)) (node (lf 7449960547) (lf 138001460477988) (lf 7449960547) (lf 7449960547)) (node (lf 3506547) (lf 7453367399271520305184) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 155659) (lf 981879282806915079) (lf 8781505956480817807402) (lf 155659)) (node (lf 88255274414891845003001860) (lf 1008898682622050344) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 119860459299010) (lf 981901274113589332) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129856929839) (lf 1103490771497566246) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 139275) (lf 8412526029114077249560) (lf 139275) (lf 139275)) (node (lf 26941055082509) (lf 8855464070661142249516) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 8855473108646722584676) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 1130517869235929162) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256632912558071889926) (lf 756690507358601244) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 450613) (lf 1008905279691817012) (lf 450613) (lf 450613)) (node (lf 122610245001371) (lf 1103486371706159116) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 5903624713299868942348) (lf 3260687) (lf 3260687))) (node (node (lf 12550627475) (lf 6641602578033813061672) (lf 12550627475) (lf 12550627475)) (node (lf 14161600707) (lf 1035927977907241014) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 1130494776270176282) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 8191291198819703324692) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 119853881704455) (lf 8191327250706466537534) (lf 1409359877)) (node (lf 126456052383911) (lf 7527082324569524437036) (lf 126456052383911) (lf 126456052383911)) (node (lf 121509793849541) (lf 1144030862041235540) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584210993) (lf 1130517867088445482) (lf 7584210993) (lf 7584210993))) (node (node (lf 5436088337) (lf 837753101628162072) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 8264961099116549947444) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 139646433427562) (lf 1761367) (lf 1761367)) (node (lf 2105589) (lf 138003608305758) (lf 2105589) (lf 2105589))) (node (node (lf 18143619768341) (lf 9371756723147742019612) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576050203) (lf 1080962874669400116) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 1130488178797658132) (lf 14832738461) (lf 14832738461)) (node (lf 3326235) (lf 7453160222693544607756) (lf 3326235) (lf 3326235))) (node (node (lf 88521223348365) (lf 8264952085320225423400) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295867589) (lf 8043744288718243676218) (lf 14295867589) (lf 14295867589)) (node (lf 61029808136231) (lf 137999446999072) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342681) (lf 7674755344256643710998) (lf 3342681) (lf 3342681)))) (node (node (node (lf 73735) (lf 8264843990133075312664) (lf 73735) (lf 73735)) (node (lf 7046766629) (lf 8855274919476792344620) (lf 7046766629) (lf 7046766629)) (node (lf 6375989323) (lf 9371981935014948159574) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 138000521297968) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 8412679151501408124952) (lf 1220629) (lf 1220629)) (node (lf 3959840803) (lf 7822338320538517733428) (lf 3959840803) (lf 3959840803)) (node (lf 9076798002144061472918) (lf 1130496974085505032) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099197104318) (lf 675614713312362504) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 5972893705) (lf 9371783744745506291740) (lf 5972893705) (lf 5972893705)) (node (lf 12685058221) (lf 8486421108292781178934) (lf 12685058221) (lf 12685058221)) (node (lf 123710025195735) (lf 1130514567077117972) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309863) (lf 792710507210866700) (lf 3309863) (lf 3309863))) (node (node (lf 1826967) (lf 7896044225443127574568) (lf 1826967) (lf 1826967)) (node (lf 98531217821735768159698950) (lf 1026922977675739194) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273498665) (lf 1130522264463933472) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342697) (lf 8191327230915257237530) (lf 3342697) (lf 3342697)))) (node (node (node (lf 352267) (lf 6641602569237720039448) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 8265105209906579554348) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 119854821359706) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 1103496271069052996) (lf 1859795) (lf 1859795))) (node (node (lf 99516339658901) (lf 8855464059666025971736) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098981675319574676) (lf 8043744285419708792884) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 119311441764505) (lf 134699302060040) (lf 119311441764505) (lf 119311441764505)) (node (lf 3350935) (lf 6494001586253917896712) (lf 3350935) (lf 3350935))) (node (node (lf 972865490711117960) (lf 1008892085552283676) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 17114325175) (lf 8412697182392592056374) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401054597152) (lf 1130507970141470742) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522875) (lf 7453205263087864905748) (lf 3522875) (lf 3522875))) (node (node (lf 2617548835) (lf 8486457129393218813992) (lf 2617548835) (lf 2617548835)) (node (lf 114362498449544) (lf 8486529206778466173004) (lf 114362498449544) (lf 114362498449544)) (node (lf 61030076604459) (lf 134703730999332) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408249) (lf 972865487422292000) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548883) (lf 98963160465419) (lf 7969930285327948841008) (lf 548883)) (node (lf 56628540203047) (lf 8855464068462118993960) (lf 56628540203047) (lf 56628540203047)) (node (lf 14631395522) (lf 1008922871877861460) (lf 14631395522) (lf 14631395522)) (node (lf 69826438324271) (lf 1130517866820010022) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 385035) (lf 810731503863889944) (lf 385035) (lf 385035)) (node (lf 103365905588394) (lf 1035922480349102124) (lf 103365905588394) (lf 103365905588394)) (node (lf 1531272257522401300) (lf 125352379498596) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17114783927) (lf 138002266128458) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256777044238822162438) (lf 8855211860285916020764) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 991287) (lf 8486529193584326639668) (lf 991287) (lf 991287)) (node (lf 9224371956933029609626) (lf 1130512367516958732) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195157) (lf 6493920523659648335884) (lf 3195157) (lf 3195157))) (node (node (lf 981886983818403986) (lf 8412490009113151242280) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8338874188302428700867) (lf 1144014369366818870) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1130507970409906202) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 7453178242589612261398) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483134469) (lf 1035953265466703883) (lf 8191327254005001420868) (lf 2483134469)) (node (lf 2751782949) (lf 810742498040643628) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301325) (lf 981902374564741206) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584161873) (lf 1130534359763107882) (lf 7584161873) (lf 7584161873))) (node (node (lf 1812111379) (lf 918817893981454360) (lf 1812111379) (lf 1812111379)) (node (lf 3288703017) (lf 8855256909476329340980) (lf 3288703017) (lf 3288703017)) (node (lf 52232641372183) (lf 1103463281693196296) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007229) (lf 5460866824533992112136) (lf 2007229) (lf 2007229))) (node (node (lf 2214797335) (lf 8043600157037493141532) (lf 2214797335) (lf 2214797335)) (node (lf 1414162721943142426) (lf 7822257256844736544822) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690034767) (lf 137998641692692) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490077) (lf 7231817308207136849932) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615939732) (lf 8855247895680004816936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14295801989) (lf 9371909862027747311674) (lf 14295801989) (lf 14295801989)) (node (lf 135805726941383) (lf 1130496975696117792) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490139) (lf 7010483408616565243930) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122313) (lf 9371648634557661675544) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 8412634126500250615852) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449862223) (lf 1144031961552978006) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 1130512370872401982) (lf 2023669) (lf 2023669))) (node (node (lf 46732801155093) (lf 8265123213309972791320) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170915) (lf 918833287144243252) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 1130507969201946632) (lf 66526426882133) (lf 66526426882133)) (node (lf 17248952545) (lf 7969669054559328321544) (lf 17248952545) (lf 17248952545))) (node (node (lf 88520954929289) (lf 8412670146501176623132) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228341815) (lf 8412670160794827784246) (lf 4228341815) (lf 4228341815)) (node (lf 17114603743) (lf 1130525562193559572) (lf 17114603743) (lf 17114603743)) (node (lf 3244331) (lf 7453367388276404027404) (lf 3244331) (lf 3244331))) (node (node (lf 2214830105) (lf 8486340035802906968104) (lf 2214830105) (lf 2214830105)) (node (lf 126458200121538) (lf 9371981919621785370682) (lf 126458200121538) (lf 126458200121538)) (node (lf 66528037642341) (lf 137999447556128) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211631) (lf 999887084515000352) (lf 3211631) (lf 3211631)))) (node (node (node (lf 80999653353768227677749252) (lf 8264916047727113371672) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102815948431523) (lf 963864886311043116) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839151123) (lf 8486529217773582450784) (lf 5839151123) (lf 5839151123)) (node (lf 2007269) (lf 134703328591940) (lf 2007269) (lf 2007269))) (node (node (lf 117110136316053) (lf 8855473066865280729112) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228309031) (lf 963869283418030132) (lf 4228309031) (lf 4228309031)) (node (lf 15101272277) (lf 1103463281961631756) (lf 15101272277) (lf 15101272277)) (node (lf 3260681) (lf 792708308187611144) (lf 3260681) (lf 3260681))) (node (node (lf 50031738724379) (lf 1026906484061798428) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228259873) (lf 9371927874227233570870) (lf 4228259873) (lf 4228259873)) (node (lf 141302345441489) (lf 1130514567211335702) (lf 141302345441489) (lf 141302345441489)) (node (lf 3506497) (lf 720657311219318804) (lf 3506497) (lf 3506497))) (node (node (lf 2886000675) (lf 8265105207707556298792) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1035940071595622476) (lf 1663051) (lf 1663051)) (node (lf 876621) (lf 134704670638116) (lf 876621) (lf 876621)) (node (lf 3187075) (lf 972874282441244708) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 1008908577555300359) (lf 7453367415764194721854) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 8855473075661373751336) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921869) (lf 1026937270387376212) (lf 44535388921869) (lf 44535388921869)) (node (lf 139654084813030) (lf 137999850209318) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 1140957193) (lf 8412535036313332006936) (lf 1140957193) (lf 1140957193)) (node (lf 103365905588364) (lf 1144008871808679980) (lf 103365905588364) (lf 103365905588364)) (node (lf 117112149942421) (lf 1144039658134372452) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121032793) (lf 1130525566220091472) (lf 8121032793) (lf 8121032793))) (node (node (lf 12282175639) (lf 7896017197248293535772) (lf 12282175639) (lf 12282175639)) (node (lf 991285) (lf 9371972909123995729972) (lf 991285) (lf 991285)) (node (lf 14832853205) (lf 1130517865075179532) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 7453151215494289850380) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 774711502937882664) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940561512599404548) (lf 8043699252721969889338) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 134155788370116) (lf 1130514567479771162) (lf 134155788370116) (lf 134155788370116)) (node (lf 3391829) (lf 7453205264187376533526) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630814725) (lf 126450951569419) (lf 972891875701358672) (lf 4630814725)) (node (lf 26940786663433) (lf 8412535047308448284716) (lf 26940786663433) (lf 26940786663433)) (node (lf 990906280989769868) (lf 1008923972329013334) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 141303419363537) (lf 1130512369932877872) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12013707411) (lf 8043735262827291246616) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833321) (lf 8043618184630142189620) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110881991) (lf 1130488177992351752) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826438225983) (lf 7231754255613330292744) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5972893719) (lf 819740902141902876) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150620029098) (lf 8412553067204515938358) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909938767) (lf 1130496974890811412) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244321) (lf 8191048000041778364428) (lf 3244321) (lf 3244321))) (node (node (lf 1319067) (lf 7527091329569755938856) (lf 1319067) (lf 1319067)) (node (lf 125908377182341) (lf 981886981401952314) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846534) (lf 1130507970812559392) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3375457) (lf 8191075029336124031002) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740061028098481635332) (lf 6862945483724127797272) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 96768366002312) (lf 918828890037256236) (lf 96768366002312) (lf 96768366002312)) (node (lf 12396644407632502292496) (lf 8486529214475047567450) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007219) (lf 1130522266477199422) (lf 2007219) (lf 2007219))) (node (node (lf 83418980840614172431630340) (lf 9371927857734559154200) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282388627) (lf 8043735278220454035508) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882073) (lf 1130512367248523272) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195139) (lf 720650709586149384) (lf 3195139) (lf 3195139))) (node (node (lf 119307817394325) (lf 963856089278496796) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638576148527) (lf 8043744286519220420662) (lf 34638576148527) (lf 34638576148527)) (node (lf 1144037465621479638) (lf 1103469879702585366) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3244337) (lf 7969669061156398088212) (lf 3244337) (lf 3244337))) (node (node (lf 6509830161) (lf 8043699242826365239336) (lf 6509830161) (lf 6509830161)) (node (lf 14564335815) (lf 1080966173204283450) (lf 14564335815) (lf 14564335815)) (node (lf 13282196226605860044900) (lf 134701583253540) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3482023) (lf 7969786161343779700768) (lf 3482023) (lf 3482023)))) (node (node (node (lf 95118293049477) (lf 774702706844860440) (lf 95118293049477) (lf 95118293049477)) (node (lf 102266125508770) (lf 981879284820557868) (lf 102266125508770) (lf 102266125508770)) (node (lf 14295916691) (lf 9371972933313251541088) (lf 14295916691) (lf 14295916691)) (node (lf 8523817079) (lf 1103496271203270726) (lf 8523817079) (lf 8523817079))) (node (node (lf 117110136283269) (lf 1080947481506611224) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 8265123228703135580212) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008925627905638552) (lf 1130488178260787212) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3195149) (lf 855758702970912776) (lf 3195149) (lf 3195149))) (node (node (lf 10404369013426366930954) (lf 1035913683316555804) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4765294659) (lf 9371954895824997842998) (lf 4765294659) (lf 4765294659)) (node (lf 9445746397716005191840) (lf 1130525562327777302) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195205) (lf 7969849205141493235732) (lf 3195205) (lf 3195205))) (node (node (lf 12013887651) (lf 8855401018067335692328) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 112158239965260) (lf 58829979623499) (lf 58829979623499)) (node (lf 925741) (lf 16845176868) (lf 925741) (lf 925741)) (node (lf 3383707) (lf 1071961172301299748) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 792726999885283370) (lf 286725)) (node (lf 55528894341157) (lf 981877085797302312) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385855918090) (lf 963886875604074580) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929895) (lf 1130507971215212582) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112161729912964) (lf 7896017195049270280216) (lf 112161729912964) (lf 112161729912964)) (node (lf 3288703019) (lf 1008900882584829996) (lf 3288703019) (lf 3288703019)) (node (lf 14698569875) (lf 1080987063925211232) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 1103512763877933126) (lf 8523800663) (lf 8523800663))) (node (node (lf 7822230220957683957892) (lf 8264898035527627112476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107986125593821334) (lf 9371927873127721943092) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1558297154224209946) (lf 1130494775330652172) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162383) (lf 8191327221019652587528) (lf 3162383) (lf 3162383))) (node (node (lf 102814874558611) (lf 1144000075715657756) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161584323) (lf 9371972910223507357750) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 1130491477735243802) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 7674755343157132083220) (lf 3260743) (lf 3260743)))) (node (node (node (lf 106663500726404) (lf 1026937269984591883) (lf 7969903271426765963326) (lf 106663500726404)) (node (lf 127005875298467) (lf 1080956277599633448) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436448781) (lf 1035944470581657684) (lf 5436448781) (lf 5436448781)) (node (lf 17047609574) (lf 1130511270018580522) (lf 17047609574) (lf 17047609574))) (node (node (lf 3288473609) (lf 9371765728147973521432) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 7822239241346715402292) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 1144040757646000230) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2105595) (lf 134704670769240) (lf 2105595) (lf 2105595))) (node (node (lf 14429905047) (lf 810733701947621404) (lf 14429905047) (lf 14429905047)) (node (lf 991257) (lf 1080962874132480052) (lf 991257) (lf 991257)) (node (lf 15101304989) (lf 1130534357749841932) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 8781316788803793485836) (lf 3244315) (lf 3244315))) (node (node (lf 1279039888305586188) (lf 7822230227550390878248) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 117111747289283) (lf 8412670162993851039802) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 137999044902938) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424599) (lf 855766399552307222) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221601413) (lf 6641530511643681980440) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 8043618180232095678508) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376005711) (lf 1026938370838528086) (lf 6376005711) (lf 6376005711)) (node (lf 132507124760752) (lf 1103503966308384816) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12013756563) (lf 954846691940007960) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 8855274923874838855732) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 1103473177297993736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445881521099734106334) (lf 666607514057605128) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2214797321) (lf 8412553052910864777244) (lf 2214797321) (lf 2214797321)) (node (lf 12685107381) (lf 9371783759039157452854) (lf 12685107381) (lf 12685107381)) (node (lf 12913288357932669026382) (lf 1130511268542185492) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3162407) (lf 8191075021639542636556) (lf 3162407) (lf 3162407))) (node (node (lf 1564827) (lf 8855256902879259574312) (lf 1564827) (lf 1564827)) (node (lf 12027736546106338197510) (lf 9371954898024021098554) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 1103496268653133856) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457383) (lf 7969849208440028119066) (lf 3457383) (lf 3457383)))) (node (node (node (lf 92369178402948) (lf 756688307395821592) (lf 92369178402948) (lf 92369178402948)) (node (lf 58827026571307) (lf 8855392013067104190508) (lf 58827026571307) (lf 58827026571307)) (node (lf 132506252353741) (lf 8855473103149164445786) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056419) (lf 1130534361105285182) (lf 2056419) (lf 2056419))) (node (node (lf 117108525670547) (lf 9371954879332323426328) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557072917) (lf 8855392017465150701620) (lf 3557072917) (lf 3557072917)) (node (lf 12691900407449987498008) (lf 1130522262853320712) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3285391) (lf 7969714090555602108424) (lf 3285391) (lf 3285391))) (node (node (lf 972865490711134356) (lf 981870487788011548) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12819325111) (lf 963870383869182006) (lf 12819325111) (lf 12819325111)) (node (lf 53332287299617) (lf 1103475377260806166) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440955) (lf 6493974571253223391252) (lf 3440955) (lf 3440955))) (node (node (lf 123705863938201) (lf 7896161319033439420456) (lf 123705863938201) (lf 123705863938201)) (node (lf 14564237449) (lf 981896877006602316) (lf 14564237449) (lf 14564237449)) (node (lf 7449960523) (lf 134703328296996) (lf 7449960523) (lf 7449960523)) (node (lf 3539315) (lf 7674728328156437577760) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 286731) (lf 1008905279020367883) (lf 8191327239711350259754) (lf 286731)) (node (lf 1368103) (lf 1008898683561574440) (lf 1368103) (lf 1368103)) (node (lf 13691871426) (lf 981901275053113428) (lf 13691871426) (lf 13691871426)) (node (lf 69826572574823) (lf 1130512369261789222) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 139271) (lf 8486313005409049673752) (lf 139271) (lf 139271)) (node (lf 103915728511147) (lf 1026915281094344748) (lf 103915728511147) (lf 103915728511147)) (node (lf 1531272257522516036) (lf 1035953266674679908) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986667575) (lf 1130522267282505802) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777027746147745798) (lf 7895981168451274506268) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8120623157) (lf 8855446060660679245876) (lf 8120623157) (lf 8120623157)) (node (lf 120410684874907) (lf 1130507969470382092) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 666609713080860684) (lf 3293455) (lf 3293455))) (node (node (lf 14698111123) (lf 7527046293573482151976) (lf 14698111123) (lf 14698111123)) (node (lf 15235342531) (lf 9371981917422762115126) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 1103475377529241626) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 8191327227616722354196) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483101701) (lf 119853881704459) (lf 972881980096708670) (lf 2483101701)) (node (lf 126456052375714) (lf 7896017206044386557996) (lf 126456052375714) (lf 126456052375714)) (node (lf 112713566560397) (lf 1080980466855444564) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 1130522265135022122) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5436219409) (lf 9371783742546483036184) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 8412535051706494795828) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 1144046255204139120) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105565) (lf 1130534363252768862) (lf 2105565) (lf 2105565))) (node (node (lf 13745439023113) (lf 6863008536317934354460) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371814629418) (lf 9372026952319524274228) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8265136760400524181660) (lf 1103469879568367636) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3375389) (lf 7674521151578461880332) (lf 3375389) (lf 3375389))) (node (node (lf 121506572181645) (lf 8412526037910170271784) (lf 121506572181645) (lf 121506572181645)) (node (lf 15369609413) (lf 8265105217603160948794) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563847118798886) (lf 1103473178908606496) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359067) (lf 8191327228716233981974) (lf 3359067) (lf 3359067)))) (node (node (node (lf 188423) (lf 8412417942723020161048) (lf 188423) (lf 188423)) (node (lf 57727112224777) (lf 9371783753541599313964) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731147) (lf 1080981565830152278) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 1130534360165761072) (lf 974899) (lf 974899))) (node (node (lf 46732801122323) (lf 963853890255241240) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959840787) (lf 8265060178308352278580) (lf 3959840787) (lf 3959840787)) (node (lf 9076798001593970114710) (lf 1103478674856214536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9408965512754617893054) (lf 6272568599774962565128) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88520954929301) (lf 8412634117704157593628) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685058205) (lf 918834386655871030) (lf 12685058205) (lf 12685058205)) (node (lf 15101321435) (lf 1103496267847827476) (lf 15101321435) (lf 15101321435)) (node (lf 3326247) (lf 7674701295563557027852) (lf 3326247) (lf 3326247))) (node (node (lf 1827007) (lf 8043618178033072422952) (lf 1827007) (lf 1827007)) (node (lf 14430036163) (lf 9371972912422530613306) (lf 14430036163) (lf 14430036163)) (node (lf 66528037642343) (lf 1103503965234642976) (lf 66528037642343) (lf 66528037642343)) (node (lf 3441003) (lf 8781623041275036631066) (lf 3441003) (lf 3441003)))) (node (node (node (lf 614411) (lf 6715389545532692463640) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 8412679162496524402732) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 1144034160576118874) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 1103500669115629636) (lf 1859763) (lf 1859763))) (node (node (lf 117108525703317) (lf 1026904285978066968) (lf 117108525703317) (lf 117108525703317)) (node (lf 134152566751380) (lf 8265105214304626065460) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101272279) (lf 137997836943368) (lf 15101272279) (lf 15101272279)) (node (lf 3178761) (lf 7969741112153366380552) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 8855446047466539712540) (lf 1269787) (lf 1269787)) (node (lf 139650796044470) (lf 8486484158687564480566) (lf 139650796044470) (lf 139650796044470)) (node (lf 123710025179345) (lf 1103489670912180246) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277119) (lf 7674566191972782178324) (lf 3277119) (lf 3277119))) (node (node (lf 2885984291) (lf 954855487093506088) (lf 2885984291) (lf 2885984291)) (node (lf 118760544960648) (lf 1026932872340865100) (lf 118760544960648) (lf 118760544960648)) (node (lf 13355938164155175485482) (lf 138002265882660) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3424633) (lf 8781650066171335786528) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548899) (lf 1144014369366392843) (lf 972874283515314224) (lf 548899)) (node (lf 88858040197222780681601030) (lf 1026913082071089192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 8855446078252865290324) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 1103500667102363686) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647179) (lf 9371756720948718764056) (lf 647179) (lf 647179)) (node (lf 96768634470540) (lf 9371981911925203976236) (lf 96768634470540) (lf 96768634470540)) (node (lf 121510599237843) (lf 1144039658134257764) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577781975) (lf 1130534361910591562) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893331) (lf 6715425576528734748700) (lf 10268893331) (lf 10268893331)) (node (lf 8120623145) (lf 1026919678201331764) (lf 8120623145) (lf 8120623145)) (node (lf 9224362949183415074970) (lf 1103492968776024076) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162391) (lf 7010429357724455305228) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 8486276985408123666472) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1080963974181027894) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1103489671180615706) (lf 7047258181) (lf 7047258181)) (node (lf 3244369) (lf 7969687076654419230742) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 125351439925259) (lf 8191327257303536304202) (lf 4630618117)) (node (lf 22542605918217) (lf 810742498980167724) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793800333) (lf 9371927891819419615318) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584161841) (lf 1130507971886301232) (lf 7584161841) (lf 7584161841))) (node (node (lf 1812127763) (lf 8855355973274968883224) (lf 1812127763) (lf 1812127763)) (node (lf 7583703085) (lf 819754096281436212) (lf 7583703085) (lf 7583703085)) (node (lf 103367511432038939215151174) (lf 1103464381204840456) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1810621) (lf 5534653800828964536328) (lf 1810621) (lf 1810621))) (node (node (lf 48930482233367) (lf 8412535038512355262492) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911276715) (lf 7896044233139708969014) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701915) (lf 1103473178103300116) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522845) (lf 7305604284502109274124) (lf 3522845) (lf 3522845))) (node (node (lf 8117414157133615939724) (lf 810740299956912168) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15369543813) (lf 8265123232001670463546) (lf 15369543813) (lf 15369543813)) (node (lf 135805726941351) (lf 1103478676466827296) (lf 135805726941351) (lf 135805726941351)) (node (lf 3277151) (lf 7231844337501482516506) (lf 3277151) (lf 3277151)))) (node (node (node (lf 79790579942186610048679940) (lf 6346436649659320827928) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046766601) (lf 8486421102795223040044) (lf 7046766601) (lf 7046766601)) (node (lf 1712209) (lf 1008926170412744794) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 1130514569895690302) (lf 2056437) (lf 2056437))) (node (node (lf 46732801187861) (lf 8412697165899917639704) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 8855355988668131672116) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603545) (lf 1103489669972656136) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304291786976) (lf 675614717875765256) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 119307817394327) (lf 954848890023739420) (lf 119307817394327) (lf 119307817394327)) (node (lf 8523341883) (lf 954863183674900534) (lf 8523341883) (lf 8523341883)) (node (lf 140202699612375) (lf 1103512760522489876) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309867) (lf 8191327223218675843084) (lf 3309867) (lf 3309867))) (node (node (lf 53328528777241) (lf 837761896781660200) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027382981) (lf 1080966172667363386) (lf 14027382981) (lf 14027382981)) (node (lf 62129454227497) (lf 1130534359092019232) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244399) (lf 87967909838880) (lf 3244399) (lf 3244399)))) (node (node (node (lf 81000833945388945089052676) (lf 8412490000317058220056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102266125508770) (lf 9371909854331165917228) (lf 102266125508770) (lf 102266125508770)) (node (lf 14430150867) (lf 1026943867457142880) (lf 14430150867) (lf 14430150867)) (node (lf 2007253) (lf 1103512763743715396) (lf 2007253) (lf 2007253))) (node (node (lf 99516339626117) (lf 1035911485232824344) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309015) (lf 8855401024664405458996) (lf 4228309015) (lf 4228309015)) (node (lf 123709622493337) (lf 1130484879725854732) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293449) (lf 7231979435594699227144) (lf 3293449) (lf 3293449))) (node (node (lf 50031738707987) (lf 8855464061865049227292) (lf 50031738707987) (lf 50031738707987)) (node (lf 401441) (lf 8412724203990356328502) (lf 401441) (lf 401441)) (node (lf 123709622460577) (lf 1103496267982045206) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522881) (lf 792714901499183124) (lf 3522881) (lf 3522881))) (node (node (lf 11476983971) (lf 8412679160297501147176) (lf 11476983971) (lf 11476983971)) (node (lf 50033081294923) (lf 8855473095452583051340) (lf 50033081294923) (lf 50033081294923)) (node (lf 876589) (lf 134705073340452) (lf 876589) (lf 876589)) (node (lf 3219847) (lf 96764002959396) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 1026922976333217803) (lf 7969876249829001691198) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1035920281325846568) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5167996997) (lf 8855464092651374805076) (lf 5167996997) (lf 5167996997)) (node (lf 139654084813030) (lf 1103512761730449446) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 2214731789) (lf 8486322012608304431128) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 1080958476622889004) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237781) (lf 1080990361923174502) (lf 121510599237781) (lf 121510599237781)) (node (lf 1693419988264484952) (lf 134704133898320) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14429659287) (lf 8043591149838238384156) (lf 14429659287) (lf 14429659287)) (node (lf 8120606761) (lf 1035926877456089140) (lf 8120606761) (lf 8120606761)) (node (lf 14832853197) (lf 1103500665357533196) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 7674512144379207122956) (lf 3293463) (lf 3293463))) (node (node (lf 18143888187405) (lf 9371720700947792756776) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940565911115702276) (lf 8486421110491804434490) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16376439010) (lf 1130517866014703642) (lf 16376439010) (lf 16376439010)) (node (lf 3424597) (lf 7674566193072293806102) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 131948912394251) (lf 8781623070961850581072) (lf 9463472261)) (node (lf 2751782921) (lf 819749697295401004) (lf 2751782921) (lf 2751782921)) (node (lf 990904631520952460) (lf 9371954913417183887446) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507191877809) (lf 1130514568956166192) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161191059) (lf 8265096191712208519192) (lf 14161191059) (lf 14161191059)) (node (lf 11879678120) (lf 8264979113515059462196) (lf 11879678120) (lf 11879678120)) (node (lf 122610110881943) (lf 1103469878763061256) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884563640414) (lf 7453115184498247565320) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143619751945) (lf 9371765730346996776988) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227824150620029082) (lf 8486340043499488362550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451415) (lf 1103478675661520916) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277089) (lf 7010483400919983849484) (lf 3277089) (lf 3277089))) (node (node (lf 1319063) (lf 7896026211044618059816) (lf 1319063) (lf 1319063)) (node (lf 8412670172895966150788) (lf 9371927876426256826426) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720846502) (lf 1103489671583268896) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408225) (lf 882790193923653658) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740061028098951421958) (lf 7895963151853741735960) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11342758024) (lf 9371864818334892130348) (lf 11342758024) (lf 11342758024)) (node (lf 12396716465226540220432) (lf 1026940568922259546) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2056439) (lf 1103503967247908926) (lf 2056439) (lf 2056439))) (node (node (lf 86321931657363) (lf 8412724187497681911832) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550824099) (lf 8265096207105371308084) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 1130514566271811592) (lf 66526963769429) (lf 66526963769429)) (node (lf 3219847) (lf 6272613635771236352008) (lf 3219847) (lf 3219847))) (node (node (lf 119307280490633) (lf 8855401011470265925660) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823216705591) (lf 8265105215404137693238) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 1130491477466808342) (lf 1843297) (lf 1843297)) (node (lf 3326257) (lf 7010456383720266088468) (lf 3326257) (lf 3326257))) (node (node (lf 10625756950164750401552) (lf 8412634124301227360296) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14027382921) (lf 1144016568390189114) (lf 14027382921) (lf 14027382921)) (node (lf 13282160193960349040680) (lf 138000118136868) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359091) (lf 7969849211738563002400) (lf 3359091) (lf 3359091)))) (node (node (node (lf 112711552835717) (lf 6715425574329711493144) (lf 112711552835717) (lf 112711552835717)) (node (lf 12483649698) (lf 8412724198492798189612) (lf 12483649698) (lf 12483649698)) (node (lf 14698602707) (lf 1035951066711900256) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 1130517868967493702) (lf 8121147495) (lf 8121147495))) (node (node (lf 6641530511650192507012) (lf 1143997876692516888) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642742935) (lf 8412697181293080428596) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 1103469879031496716) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 8781505937789120135176) (lf 3244301) (lf 3244301))) (node (node (lf 10404369013426299748362) (lf 1035913684256079900) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 5033730115) (lf 8486529194683838267446) (lf 5033730115) (lf 5033730115)) (node (lf 9445746397716005126304) (lf 134700241584150) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227973) (lf 855765300040679444) (lf 3227973) (lf 3227973))) (node (node (lf 15235113123) (lf 963862687287787560) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 1144026463994724428) (lf 58829979639883) (lf 58829979639883)) (node (lf 827469) (lf 134706147213348) (lf 827469) (lf 827469)) (node (lf 3408255) (lf 909834881834975268) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 548869) (lf 1026906483658555403) (lf 7969849217236121141290) (lf 548869)) (node (lf 88253503491431971867082756) (lf 8412724196293774934056) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291233317385788735498) (lf 963886876543598676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574827) (lf 1103489671985922086) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112161730035853) (lf 8043591147639215128600) (lf 112161730035853) (lf 112161730035853)) (node (lf 24741897609229) (lf 8486529189186280128556) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043744303020015894674) (lf 9372026976508780085344) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800631) (lf 1130534361642156102) (lf 8523800631) (lf 8523800631))) (node (node (lf 7822230220957885309060) (lf 8412471988117571960860) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107989974220062870) (lf 8412724202890844700724) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1558295504352788506) (lf 1130496974353940492) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211535) (lf 5534689831825006821388) (lf 3211535) (lf 3211535))) (node (node (lf 120407060603027) (lf 1080949680529866780) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 1035927976967716918) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 134700509462554) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 7969903248337021779988) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 116555346771979) (lf 7969930293024530235454) (lf 1089541)) (node (lf 100066833784994) (lf 1144006672785539112) (lf 100066833784994) (lf 100066833784994)) (node (lf 114912724082885) (lf 1080980466318524500) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 1130512369530224682) (lf 1974385) (lf 1974385))) (node (node (lf 5435957257) (lf 7822257240352062128152) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 7896026217641687826484) (lf 4228243499) (lf 4228243499)) (node (lf 9003002017000365523092) (lf 131949449314410) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056413) (lf 1130534362850115672) (lf 2056413) (lf 2056413))) (node (node (lf 963870386017198226) (lf 8855247889082935050268) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8120508441) (lf 98964100431924) (lf 8120508441) (lf 8120508441)) (node (lf 14832804045) (lf 1103464382010146836) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 5682272791614206427148) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397517) (lf 7896017203845363302440) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311491) (lf 8486457139288823463994) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 1130534358689366042) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490135) (lf 7453367393773962166294) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221666949) (lf 6715317487938654404632) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128485) (lf 8412553061706957799468) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449747535) (lf 9371972927815693402198) (lf 7449747535) (lf 7449747535)) (node (lf 1153054011731607728) (lf 1130525564072607792) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14161240211) (lf 8043744270026546003992) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 837768494790950964) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 1130494775062216712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099734106302) (lf 7969660047360073564168) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 48930482233353) (lf 837755299711893532) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685107373) (lf 8043699250522946633782) (lf 12685107373) (lf 12685107373)) (node (lf 12913288357932668993614) (lf 1103490770289606676) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3227943) (lf 76972793561100) (lf 3227943) (lf 3227943))) (node (node (lf 1826971) (lf 819747499211669544) (lf 1826971) (lf 1826971)) (node (lf 12027736550504384708614) (lf 8486529196882861523002) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129454243941) (lf 1130517866417356832) (lf 62129454243941) (lf 62129454243941)) (node (lf 3228009) (lf 855768598575562778) (lf 3228009) (lf 3228009)))) (node (node (node (lf 106507) (lf 8855193843688383250456) (lf 106507) (lf 106507)) (node (lf 58827831877675) (lf 954857687056285740) (lf 58827831877675) (lf 58827831877675)) (node (lf 16175079633) (lf 9371981937213971415130) (lf 16175079633) (lf 16175079633)) (node (lf 2056403) (lf 1103490773510832196) (lf 2056403) (lf 2056403))) (node (node (lf 117110136283283) (lf 8486529178191163850776) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387137825643986964) (lf 954862085102796852) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709622509781) (lf 1103503963624030216) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293443) (lf 720650714149552136) (lf 3293443) (lf 3293443))) (node (node (lf 972861642219094152) (lf 9371927859933582409756) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200551866551) (lf 9371909859828724056118) (lf 140200551866551) (lf 140200551866551)) (node (lf 1585320401457315920) (lf 1130496975025029142) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473723) (lf 7010483405318030360596) (lf 3473723) (lf 3473723))) (node (node (lf 123156108116120) (lf 8265096200508301541416) (lf 123156108116120) (lf 123156108116120)) (node (lf 14564335753) (lf 9371927886321861476428) (lf 14564335753) (lf 14564335753)) (node (lf 7449960491) (lf 134703462531108) (lf 7449960491) (lf 7449960491)) (node (lf 3252619) (lf 7969876233336327274528) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 1026919677798285323) (lf 8781623050071129653290) (lf 548875)) (node (lf 30239321546787) (lf 8486529186987256873000) (lf 30239321546787) (lf 30239321546787)) (node (lf 14631403723) (lf 8412724220483030745172) (lf 14631403723) (lf 14631403723)) (node (lf 69826438324327) (lf 1130514568285077542) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385041) (lf 810731502924365848) (lf 385041) (lf 385041)) (node (lf 97318390292621) (lf 9371972904725949218860) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522515988) (lf 9371981942711529554020) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17114783975) (lf 1130525565817438282) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517546404981246148614) (lf 8043555121041219354652) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 450601) (lf 1008905280631341108) (lf 450601) (lf 450601)) (node (lf 9224371956933029675210) (lf 1103489670241091596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326223) (lf 6124985642184786214924) (lf 3326223) (lf 3326223))) (node (node (lf 14698373275) (lf 7895981175048344272936) (lf 14698373275) (lf 14698373275)) (node (lf 14161633475) (lf 1080963973644107830) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 1130496975293464602) (lf 15504007331) (lf 15504007331)) (node (lf 3260747) (lf 8781623037976501747732) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630585349) (lf 1026943867054456843) (lf 8781623061066245931070) (lf 4630585349)) (node (lf 1384489) (lf 8043591158634331406380) (lf 1384489) (lf 1384489)) (node (lf 121509793849485) (lf 8412697199984778100822) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856913457) (lf 1130525563669954602) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 8265060162915189489688) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 8486322028001467220020) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 1103458883646619656) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105533) (lf 134706147213416) (lf 2105533) (lf 2105533))) (node (node (lf 1677910037) (lf 7527091322972686172188) (lf 1677910037) (lf 1677910037)) (node (lf 1414164371814629402) (lf 1144013269855305780) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 1130491477332590612) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 5903651734897633214476) (lf 3391773) (lf 3391773))) (node (node (lf 6936696433977169445004) (lf 8486313014205142695976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13758931077) (lf 8412679170193105797178) (lf 13758931077) (lf 13758931077)) (node (lf 131407143526567) (lf 1130494776672829472) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391835) (lf 8781623039076013375510) (lf 3391835) (lf 3391835)))) (node (node (node (lf 319495) (lf 702645111867277336) (lf 319495) (lf 319495)) (node (lf 3288670217) (lf 7822338316140471222316) (lf 3288670217) (lf 3288670217)) (node (lf 6375989319) (lf 117655798104150) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 1103489673596534846) (lf 679987) (lf 679987))) (node (node (lf 29139004497941) (lf 963853891194765336) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 8412634130898297126964) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 1130500272620437512) (lf 1777753) (lf 1777753)) (node (lf 17249067249) (lf 7010438362724686807048) (lf 17249067249) (lf 17249067249))) (node (node (lf 84122774184073) (lf 918820093944234012) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684992669) (lf 918834387595395126) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862871) (lf 1130517865612050452) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162411) (lf 7969849200743446724620) (lf 3162411) (lf 3162411))) (node (node (lf 999903581619568790) (lf 8264979106917989695528) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 15503777987) (lf 1035930175990972474) (lf 15503777987) (lf 15503777987)) (node (lf 62129454243881) (lf 1130525562998865952) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457387) (lf 855771894291660832) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1155085) (lf 7527046284777389129752) (lf 1155085) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 8486466138791496826924) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107603027) (lf 1080983765390327898) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 1103503967650562116) (lf 1728691) (lf 1728691))) (node (node (lf 99516071190661) (lf 9371972893730832941080) (lf 99516071190661) (lf 99516071190661)) (node (lf 134153036538004) (lf 8412679166894570913844) (lf 134153036538004) (lf 134153036538004)) (node (lf 123709622509721) (lf 1103512759717183496) (lf 123709622509721) (lf 123709622509721)) (node (lf 3211529) (lf 747672311913824264) (lf 3211529) (lf 3211529))) (node (node (lf 32437539397651) (lf 9371954881531346681884) (lf 32437539397651) (lf 32437539397651)) (node (lf 516145) (lf 981884781439172662) (lf 516145) (lf 516145)) (node (lf 123710025179297) (lf 1130511268676403222) (lf 123710025179297) (lf 123710025179297)) (node (lf 3350935) (lf 7969714097152671875092) (lf 3350935) (lf 3350935))) (node (node (lf 3422855203) (lf 954855488033030184) (lf 3422855203) (lf 3422855203)) (node (lf 118761216065672) (lf 8855464088253328293964) (lf 118761216065672) (lf 118761216065672)) (node (lf 925803) (lf 134704133701668) (lf 925803) (lf 925803)) (node (lf 3449251) (lf 972868784883023908) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 918836583665713159) (lf 8781623053369664536624) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 9371972902526925963304) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 1008922872817385556) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361578709332299202606) (lf 1130525563401519142) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 647215) (lf 6863008534118911098904) (lf 647215) (lf 647215)) (node (lf 846773498580123788) (lf 1080958476085968940) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 119311307530437) (lf 1080989262948466788) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 1103500669920936016) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615582834835) (lf 6862999529118679597084) (lf 100615582834835) (lf 100615582834835)) (node (lf 434217) (lf 8855464075059188760628) (lf 434217) (lf 434217)) (node (lf 9224371956382669815962) (lf 1130514566540247052) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211543) (lf 7231790286609372577804) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236565) (lf 774711501998358568) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 9372026953419035902006) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 1130511268944838682) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342673) (lf 7010483406417541988374) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483200005) (lf 1080989262411497483) (lf 8781623067663315697738) (lf 2483200005)) (node (lf 57727112241189) (lf 6863008545114027376684) (lf 57727112241189) (lf 57727112241189)) (node (lf 990906280989769924) (lf 8412724221582542372950) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7583965233) (lf 1130511270421233712) (lf 7583965233) (lf 7583965233))) (node (node (lf 10134659219) (lf 918817894920978456) (lf 10134659219) (lf 10134659219)) (node (lf 7583703081) (lf 9371765743541136310324) (lf 7583703081) (lf 7583703081)) (node (lf 103367511432038939215151126) (lf 1130485978969063432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058959936684220) (lf 5682227753418909384712) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1677910025) (lf 8486322014807327686684) (lf 1677910025) (lf 1677910025)) (node (lf 105015911211163) (lf 8043618185729653817398) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 1130494775867523092) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178785) (lf 7674539165976971395084) (lf 3178785) (lf 3178785))) (node (node (lf 8117414155484147122316) (lf 9371756729744811786280) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377247941) (lf 8486484160886587736122) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 1130500274231050272) (lf 131407143297191) (lf 131407143297191)) (node (lf 3318163) (lf 7453205266386399789082) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9739988966106397196292) (lf 6641584554839210524696) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318121824393) (lf 918828889097732140) (lf 97318121824393) (lf 97318121824393)) (node (lf 62128917192781) (lf 1008926171352268890) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007267) (lf 1103496270666399806) (lf 2007267) (lf 2007267))) (node (node (lf 46732801122309) (lf 981868288764755992) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550856883) (lf 918833288083767348) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 1130511267736879112) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162371) (lf 5903651732698609958920) (lf 3162371) (lf 3162371))) (node (node (lf 119307280507017) (lf 954848890963263516) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309039) (lf 8855392018564662329398) (lf 4228309039) (lf 4228309039)) (node (lf 14967070935) (lf 1130534358286712852) (lf 14967070935) (lf 14967070935)) (node (lf 3326251) (lf 8781623033578455236620) (lf 3326251) (lf 3326251))) (node (node (lf 6509830173) (lf 837761897721184296) (lf 6509830173) (lf 6509830173)) (node (lf 14564253893) (lf 102262635315258) (lf 14564253893) (lf 14564253893)) (node (lf 66527500738601) (lf 134701314785316) (lf 66527500738601) (lf 66527500738601)) (node (lf 3285391) (lf 7010510433512864399392) (lf 3285391) (lf 3285391)))) (node (node (node (lf 81000834017446539126980612) (lf 8486276976612030644248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11544125602) (lf 981879283881033772) (lf 11544125602) (lf 11544125602)) (node (lf 14698586323) (lf 8855464099248444571744) (lf 14698586323) (lf 14698586323)) (node (lf 2007221) (lf 1130534361507938372) (lf 2007221) (lf 2007221))) (node (node (lf 117108525670533) (lf 1080947480969691160) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691307031) (lf 963869284357554228) (lf 3691307031) (lf 3691307031)) (node (lf 14564368537) (lf 1103464381473275916) (lf 14564368537) (lf 14564368537)) (node (lf 3326217) (lf 7453340364479616499720) (lf 3326217) (lf 3326217))) (node (node (lf 10404224881745549475850) (lf 1026906485001322524) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 175926021586976) (lf 1008906379203444790) (lf 175926021586976) (lf 175926021586976)) (node (lf 9445746397716005191888) (lf 1130517865746268182) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3547567) (lf 81370840072212) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 8486466136592473571368) (lf 12013854883) (lf 12013854883)) (node (lf 50032947060803) (lf 1035940072535146572) (lf 50032947060803) (lf 50032947060803)) (node (lf 925797) (lf 138003608223780) (lf 925797) (lf 925797)) (node (lf 3416479) (lf 972881979022753828) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335443) (lf 102261695397895) (lf 882809987549134910) (lf 1335443)) (node (lf 100616656707747) (lf 1080956277062713384) (lf 100616656707747) (lf 100616656707747)) (node (lf 42336231399437) (lf 1026937271326900308) (lf 42336231399437) (lf 42336231399437)) (node (lf 16108085478) (lf 1130534359494672422) (lf 16108085478) (lf 16108085478))) (node (node (lf 3288473613) (lf 819738702179123224) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 1144008871808794668) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 126451891126374) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089211) (lf 138002668781648) (lf 2089211) (lf 2089211))) (node (node (lf 118209782161559) (lf 8264952078723155656732) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120606745) (lf 8855473082258443518004) (lf 8120606745) (lf 8120606745)) (node (lf 14832853149) (lf 1103503963892465676) (lf 14832853149) (lf 14832853149)) (node (lf 3326231) (lf 7969660049559096819724) (lf 3326231) (lf 3326231))) (node (node (lf 1279039888305635348) (lf 6715425583125804515368) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13758931139) (lf 918836585679126586) (lf 13758931139) (lf 13758931139)) (node (lf 134155788370116) (lf 1130522264061280282) (lf 134155788370116) (lf 134155788370116)) (node (lf 3490133) (lf 7969714098252183502870) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000343173) (lf 8053932043) (lf 8781650096957661364312) (lf 10000343173)) (node (lf 7046766631) (lf 8855256905078282829868) (lf 7046766631) (lf 7046766631)) (node (lf 990906280989720716) (lf 8486529212276024311894) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 141303419117745) (lf 1103496269726875696) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10403111059) (lf 8412670144302153367576) (lf 10403111059) (lf 10403111059)) (node (lf 16107577516) (lf 8412553066105004310580) (lf 16107577516) (lf 16107577516)) (node (lf 135804250415303) (lf 1130491476527284232) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720444884563640382) (lf 7674476113383164837896) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214797333) (lf 7527109337371195686940) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150619963546) (lf 837769593363054646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364418639) (lf 1103486372243030036) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293473) (lf 7231844329804901122060) (lf 3293473) (lf 3293473))) (node (node (lf 1564833) (lf 8264961092519480180776) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 8412724206189379584058) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 1130511269347491872) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440993) (lf 7231889373497756303386) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10268778629) (lf 8264898033328603856920) (lf 10268778629) (lf 10268778629)) (node (lf 11812544648) (lf 8265096202707324796972) (lf 11812544648) (lf 11812544648)) (node (lf 12396716473473078771728) (lf 8855464095949909688410) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023651) (lf 1130525565012131902) (lf 2023651) (lf 2023651))) (node (node (lf 99516071190675) (lf 8486511163792654336024) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824083) (lf 8412670159695316156468) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332377) (lf 1103496267042521096) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227907) (lf 7010483398720960593928) (lf 3227907) (lf 3227907))) (node (node (lf 119307817394313) (lf 963856090218020892) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823216705583) (lf 8412679167994082541622) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018385) (lf 134700241027094) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424565) (lf 7969687075554907602964) (lf 3424565) (lf 3424565))) (node (node (lf 10805813401) (lf 8486421100596199784488) (lf 10805813401) (lf 10805813401)) (node (lf 14564253833) (lf 954875278302806092) (lf 14564253833) (lf 14564253833)) (node (lf 13282196222757368004648) (lf 138000520839204) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3391859) (lf 8191210140623480274976) (lf 3391859) (lf 3391859)))) (node (node (node (lf 112711552966797) (lf 6862999526919656341528) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 8486511174787770613804) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 1080987063388291168) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 1130525565549002822) (lf 8121147479) (lf 8121147479))) (node (node (lf 7822122132367603810436) (lf 6641584557038233780252) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 855784546461073558) (lf 8486484157588052852788) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232909840411) (lf 1130491476795719692) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 7453367386077380771848) (lf 3260685) (lf 3260685))) (node (node (lf 10537361555) (lf 9371981903129110954012) (lf 10537361555) (lf 10537361555)) (node (lf 5033746499) (lf 1026920777712959542) (lf 5033746499) (lf 5033746499)) (node (lf 9445746397715736690848) (lf 137998776467478) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3162439) (lf 8781505944386189901844) (lf 3162439) (lf 3162439))) (node (node (lf 1017911383730471075) (lf 9371909852132142661672) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 58829979607107) (lf 1080976068808933452) (lf 58829979607107) (lf 58829979607107)) (node (lf 827437) (lf 138004682096676) (lf 827437) (lf 827437)) (node (lf 3441023) (lf 7969786164642314584102) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p35581 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x73435482930d42199432a808d1b6e36446b48e4708a629dc667803d010a02040ca8133217202ac7208429086238f42cf8e370bd613fc62e85971c9542e602690d294ef013401680a30262287e02a89d38132265685c86ec811b202c4e7824303da06fc0e281c9039a1aa41498281011a1a8c34f836d05e22652046c6a1011a02a405686dd1b8e431c6e14995855201ac35083751b0a35746e780b5009a114c36e80991b861c245fb86e11b821c642598112848706fc0e281c9039a1a8c34f8e211b1e359c7178db3054601a405a804d08a602a404c87090dc21c6486f836c80131aa44e7829310161a8400d8023038a26540e681bf010a02042098415032a00240e489d28013071403582a9143e00241218d911c8e38f405a845309fe17ac20290d702f11b76154806b0d4211342f58a7704da1d4436e8707013202a46c284ff1b9d00266ef8d891b5637dc6f680b501520022871c2430492333a50fc6a9139e0a4c0e280230d4207340e48413143d2656351869f132a087c1b64a1f9ad235846ac8d731af60a042f584ff14ed274e8718d66932b006c35489cf0526202c85482fd044a265450f89d31ace021420a80230d42104c0e289cf003602040ca81cd037e438a50fc01b0d4a1a7c50c8a230c1a287c86a864693a71a8c34f826713b2183c4e949958d3e265c4ce860f1329438e6d98e211b1e38bc71480a9054601a405a800988a613fc00449cf8d464362405c6a90d46202c87189cf21cb0a4c86cc1f504f9273e351869f06da439487181bf1baa37fc17882fd1b02013409990e702161c5436c86ed139e095c678802d014601524e7c80b21b237fc1478e3303da438c17882fd1b0201340df8dd50266439c08587170dba1b6c03589cf1d4243ac876803b005a39dc1f18cf0a1db1a8400b837908223a541be837f1cee0f5474350eb83da01ac21884291cee3a5401d837d002d273e17890e305fa360402681bf1baa04cc873810b0e321b8438490e5101643641478e3300d61a9c35286a308aa02ac0e68ead0afa42cc2b18099141609a44e750e98b460f2a873c0b5038a369a872cdff04963ac2871c6a30d3e072485550e185e20db286fc2f10266042a487c90f0e8943763f98744a1b3202c35490d90531436e3fa8722a1b3349440581bf1baa0274033827f0d461a8413e8dff004600cc0e28da7033201cc37c86d90e4207340e484131d5a360474a80b509fe05e2868c6a90535202e0df880a8f1f1fcc3bf47278e461b963fa8706801305e439187270dba1b94383878f01320024200480b90164304719806b1baa07340e481c51d5a36046d390b3026642dc05a90d1013a028c0558d2519e23a8401e8085082a10a42188e951cee13fc1be81790802435e39387d70f1d434605a804d00d61a8c350869f21a20264131826517b205dc5dc87210a6a1b6439b81dca1a302d402690d0a1ab118c04250d3816a0264868c7050e0e1c2436c86dd0dc21cdc391871903ba05e4298810ca19f1b84866c6f100b9432e38d90c98fae1d2253ac10b00aa29a638a890f8fe61bb2486c7f50e25202e405890d14e9202e350880b218238cc333865d039a07240e281bf1d5a36046d380b5121e3a545fb8e87099a12cc53450aba1560db253ac6a10d3e199c32e81cd039207147568d811b4e13fc74a8bf71d0e13342598a74a18f10a420750c585ca00dc1034a6b8dd21d2a486c6a90d4e1a9435086670cba07340e481c5037e3ab46d38dd50a7a14d427f90b71d2a2fdc20784cd121a29ac0da84290af9430e3a580990dd21c32860c6a304f142fe192899aa17b07cc10a50bb81321d6485cc7f30e09243e6d38dd5216e42cc03486a90d4e1a8c35084ff14ee2914134890f02f206d40d987230e4e010c04286dd0dca1054383878f080202641be80ab1cee10c475050b7832a065c0cc8d571a4a42d60218080a1671a84227844b21633a1c5fb8e94a15f199432a80410b3d42b633d86bf2097412c34e50ab8cd2197418250a98d461a7c1b650a78d3e1892363c6cf0c321b1a852c6750756149c25050a383ee07e433850a1865e193c281509f823e0c1284ec173033d426e33d86c0a1330d3407590958cee425284bc32510e9425616782eaa12715a423687bf21231e74247508f8d0e1b02846c67508ea13ac29480ed0945422e33a82d101e60baa844c46f091d1f863f08650a10f1cc43cec7ef0f391eb63d687fb0e5942163d987c30ed1420e3cc90818ff61eb283fc7ad0ff61fa283ec5030ca21ec43f787e08f471fec3d1507b8d460cf419f82dd04ed1d7e3f7875ea0f3007c0108590a0ef1fb43f787bea0eb19cc2cd50738712102a5fbc38908252fae5f590730b8e174c5fb507397fe17245fa4beb97e22fbc2e68bea86831a8c1a38340a0e31a8c1a0506f8f0a41b63eb871aa0d70d1416882e8a0d302f424350678cbe19ac26350658a4610fa831c69f0d462f62265c7f30f21131626586610989418666e84ff19d1417e33b85a0a0bb0f542624f8187120e047c0505b8a560d3c35b50598a561ada82bc1f504e94156333865920a7148c35b50518cde19841118304a09f19bc33081c3209b0714181504b8fd2182e3fd87f888f711e423d80248c1318243058098a0930b241a9832ca08f07d411650458a6211c4280504386260c8c4df84d71379271618983231389) (ReplayFast.packedGroup 6 0x364c8b082bb22b20d546548301044636942ce8ca10b8e32528b0d0ed1b2614fc34f8355153545661a9869f06aa2e4a876c1c30cd2197418190ed0d52195433482e922af2ac418d8b90a1db1aa432a866906160c4c1748b268e7f18842de4205840a14fa389c359167d14fe35486550cd21a8c1748ac3059b0c6c5eb4263a1da364a102c205038a455c13f82052182363c1318c5d22b21c4c166876b0eee20146c48281050e364467d81bf1b0a07246ac804d02661cfc3db874b217a362c12b8cbb014600b453b80550dda1fcc0e687151b4214fc088473f837e36146ac8133009a19a432e869f0d461c7439f91410222010c040819522ba0774051836d1976095c182515d8d0a14dc3604205a2b21c4c6c981c30cd219741818204a2b738d41ba915a840b1aa432a86690cca378c174859d156208145bf51598e2645648ae81c503860bdc6b5515f9caa1134732515d838a38146f181c3038a35ac13f86a90caa19a435182e9037609e46dd8e2302660a041438e351a1a095c8a481611a820b9444751598e26364c17890a8859b0b34389c71306aa455e6c486a90caa19a4332869f05d22ca42ce8205192943b61b78d908e270d4c0e1835106aa19a432e869f06062e4a166c32f06620b3416482c704c609fc38990ed038a32ec8ac915719f60a1c6c45159837e36140e48d59009a042c38d87d70e9242f41ba8d8b04ae36428abd157039235628abc12f1a56090c0998d84a1db09fc6c98cd3038635ac8ac8d0d223245240d38d411b7604ac0e18d6b22923504026810b0e2a1fcc3889157006e378a389d0ed1b261c4c8adc1bb1b751c4e0e18d6b014604c48aa804b04fe015437787f50e26455c6869159850e378a8abc6a10d4645246a080d9032a064c00c8080a2931a843519148a2ab1a843518029005634346a09149817206a40c950ed809601ac0e281c9039a06fc6ac8da11b0a028c098810b0e2a1c6c3f987d70dda1c2c04c844f089611148a48d9aa1570b241ae832e933b10c404247f98ff61fe484d49998e261fd4377498f85621a7c87d898f101642ac4ce89970c0e43b44cc50f19b1e17ac6cd50ab8562263c004823904a2386a830c15300c926468308cba931f43ec350865d0d3e199c0e481cd037e189485585b7099a43c48aa899d132214f44c7515584a20dd46e950fb8d3e1a8c1b690fb22a719a432e915183920c128a7c6650cba1a7c8a6c5c10c4943ee15890fb214f1a7c351836d0446429a89dc44f089644ea67ad14d229e33d40cb8cfaa29f06740cc8d2aa29b34bc6c2819b19fd452e3248620a283042c05a80b11a551b9613680990dca1d423a7c7f30e9d44be8a0912f1a0d45263508bf7226a35c4014813100a9451e3508e2917ee389a8a2c6a1081e44d420a802900e9450e3f38746a2830a2c1418ddca27f1f9c378513d8d4233745fb8cdaa277383c5fb8e0ca273013404c90e702251d863fd8760a26f0bdc5c351358d422fdc2078d13085239f2899c0a9014a32fa898c4af186144be1408d02a25b1a7c5c98b8f0c1a2e1a87dc1c921f544ae70785ab1cf144a63fa86faa17742ec15c51278b56169c74151258d42362c6cd85ab17ee3662891ce0d0b4a386a890c7f50ea1438e8718746a23f013c882511d8332026403a911b8e0a1fcc37c5119807a0202720c6a30d3e2f4c3038bce8e8b1aa4353803d007e06da375c44d08a239e2374c78901321bac38746d98e8a1d2c36c86e90dda1e1c72051178e120262370c0990e0a1c2436c86e10dda1e0c720ce4100b1445604c83c50e12444e3f38782a22338c434d8e2ca21f1d2c3db8786a21b013c0288e0ca21707a413e510583e6085a87ec37f0789431e35090c6a1f70024855c6a30d3e42aa87bc37f09660f2a877c5ab0789437e350844d08a238f45fb8e3a8dbb17ac1bf84ff080d002640590fb21ee00240df90d10d461a7c1b682f105fa07340e286dd21fa342236ec2a900d608bc8828283013e43c486f8453009a026438287090db21b843ac871905721b7431790eea2132fdc73f50fb8012434486090fb101543de00490d12182202c87b90fb9a0e06fc87d51018e32042a87dce21013e019c15186a30d3e36cc1b682fd039a07146b38e2f21f6363a87bc80b00124344351869f00d60aa488081bf06da0bc417e81cd038a44148788453013e0a0c86f804d055201ac04c87090dc21c6487b810b0dba02d46d050f7825204bc0998d2f21fe43da36ec04d0d42042c0888011016a12cc36e91079b322fdc6cd510599fe33e46908cfb015201340998453016a435a881c0550006042a880c80b001234240df90fca1ff00fc03250fd855201ac351869f1b6e0db404e82fd039a07146b48e471b2243ee0998453033242e287cd0e7013143de0268d85197e02d4052813721af435c04c50f58fce1c62879c3751b8143c61ba8dcea1df35fc0998dd2a1db1a9432150e78e32438e3f38708a1bf0dd46ae50d78e1641b408550d3896630c2720c007078938de2f58d7298bb01a40358d8e848706ac85a408d8fe61c52004c0090d52273c149880b0d4e199432e81cd039207140df824300d60aa462e808d045e08a4871803d00ca02040d980dd004a0f3c2dd4c5d9bbe35846c48dab1bee02a4229859f026642e22cfc195032e02040218d32811b202c4e78243055201ac0df81c50392)) (q (ReplayFast.packedGroup 6 0x35746b58d7b01460aac8ca86092332026438487e70e8e466c35190bd042a442c6b34609838607141078d6b037635741b98d68841f06ec0298609041e30e605191331b6d083e304820f0e0308ec11a8dde841f024c0dd81c70386012c35086a3041e0aac53a8c39026234bc6e79149017233fc0c98067032a46943a587b70e01469635190bd042a442c6d94a758096440c3db874b042a00440028a748c13024c0dd81c700961a8c6fd820f055646943048dcf0262440c3db874b217a08548d3d10b1c5d440e02586f50e3a440a8d2cdfb041e0aac04981bb0096028c04d8cff2292461c6978db3025a02c485e90cb021518266fd820f0556024c025869f0c121f5c3858749042a086c00685a3013218945aec453216518266fd820f0556024c0e181c50cd21974106830902da14fc0dd804b0d3e46948ce8b5d139220548d382bb0c422e5c6ea86050c12438e871821aa34f1a7c3518b452182290c1338db296bb024c0e181c50cd2197410683090376071c35386650d3e1a9435d853d0a6a375431286210c7a17042be83d116b946966fd820f0126070c0e286690cba083418491a2841f024c0e181c50cd2197410683090376071c02586a10d3e1a8c8aa8dbb1cbe028c09880550dda1bc437987f30fce1f5c38a873b233a042c0888b73015e14dc1074dfb846a09046fd51a38d421a7c3518b7306aa2cda8d0cdc317ee37028cec73d0e36012c35086a30262042c08880af0a62083e0c9819503b9024e0e2820f05f2024c1fcc2411cc5083e0dd81c5038635746b5820f06e6464a107c1c3038e35ec8ca81c51ad60aac0dd8d5d014605b429f804b0d421a7c351919901321c143f986f9233a33e4014820f187234a405c8193032a01d4039841504fe103c8608d731ace106c2f58d7722b63602107c1c3233a33e401481c71af646540e28d6b055606ec6ae80a30096466404c87070fea1b6c38287f30dda1be40b6853f0d421a8c02a822f041e0fe40c9819500e6467e13f82bc87f3070c0dd8d5d0d42008405780b90826005c6948d7307f2067403a519d8386071c6bd9195038a35ac15581bb1aba028c025919901321c143f986ed229234a4015813d00aa466e11a8d60a33301ac0338d67232f461c67c51958d42112c2278d7317ee35c2049c1bb038a012c35086a305f245546dd80a30262015437686ef0fe61fd438287150df64654049829f054a38d471190c1230e09f413f8d0d003e01cc0ca8192a32b07140dd8dbb0262028c0e38e5f00961a848ca8d41016204342598e5317ee3954036844b013146560e281bb1b76028c0e38e5f00961a843519149017234340c98067032a02642258445089e451472a51939c6a0be46b45191816a01ac19582f902ee45c487a8724a31f0724180518d9b4e0cac719518b882638f23bec7e70ef9462638783c90f131dbc3c451878d460a3c13c511ba2360262393c32b01321c9c0bb44cb8132132c22d51858132117c265c4cb0e092666015804b0146065c02b899901b1460e05181bb1b5d372e710832b1c6930e60968c389af3372c6bc473f8cca197434f873ea3030cac0bb517f8d3e1a8c4bc8355128945f6025809b22f934ce0158d32a2fb01cc02b917ba27e1bf28b8c0b5021545be195826aa09b09f414c47018e1a1c0404c84450896113c8a28dc28ec71fdc3b14c39827a357229fc53f038627e4334865d209914fe8b78d2b13f214fc11786690cba45c401f806502ba053c61c8302a14f1a9c32e86a50cce429a8b8d171197545e638d87d70f0a0f228bbc7e70f060f128bac6690cba0c02381c7970ede1c0a61ccd9f0d4e19743528667037e36140e481cd1ab23684263857b187145c68b88da4a2e71edc380517184aa14fa8b7c53f062e032c33486a90caa0bac29f8323164d45b627c84f10ab545ae8b580cf01a625528b5c8c301aa213a3aac755002e1edc37351699af61aec6c049958132265402b5167803200f40dc81929b97372c6ae8147196d372e09c8135197d35e66bc8dcb0262339261cc4af0ac230e28adc63d0c4142a61e884cca14f1584257852f098e15ec61c4a0b8ffa1ebe3fb87ae93f314fc4eac323061e2e4229fc9f903761a7c29f8a230d4627541aa89f9037e364a3f6c7ef0fd9280e6c981c31ad527e6351853f13aa1a7c5118355214e27e40e28d8493f3429c29f916910ca282c8ad90a90ffa1fdc3d786a10a7e280c34f8a2322ce047c4fc84710a7a140a8b4ca0b214e14fc094813f028a459c0e18d2b21fe32ea8b3c1c51ab11e9e3d387c31005282e29f8a0b026621923cdc7f70f35282e85386a10a7e280c34f8a230d4e1a940e281cd141636828adc6a114061a7c51186a70d4a288484d852f141714d429e8a0b13f213bc2bd50fb858e0cba853cd93038614fc334865d0606270c1898a208a7f081429f90a721f6456a8b1d1631b7545962098e54a2c70dd471a516184fa388a87dc1c321f5456635086a320c62ee45eb8bc117922f3c29a85c91d5543ee334865d21db0c0c389c6a322b21c4c83150a7840a364429f836f1b25328602786a3217a08548858d8e8a7f08140e290fb1b210816102853f038a081429f869f0d460db4102853f0cd219740e48305039a36840e48d59037e361412b90a7139e362465d880b1b1e317422982a914ed14fe29f86550cd2199432e869f21da) (ReplayFast.packedGroup 6 0x197434f866700d202d427f8b3906aa05cc49e81e116f614c42998b672272131c26680a717ee0f6c7454b398a5e042432e869f0d46199c5a285350a7a2ce459a84ed098d46a637f810901261a84334865d0d3e1a8c3338d8b1b5e06fc0e083091c0a385c8ce84ff1c1e2fdc2098e0d099a008c259827d1c020cac59a835917654676350869f0d46468c1a983591779464613f90b4a207012c11a802d00a934de05a80690e7205da37fc69f0d4634dc178836d22060be437f916123221b5c0168de28daf024c6c980b500d2074408481cf0262028c02586a70d421a7c35280570dda1fcc36b8715002e04341bc84ab0826156c72a858106fa0dfc72883d71ca546460498d93016a01a40e88109039e04c4051804b0d421a7c8ce80570dda1fcc36b8715002e04341bc84ab0826156c72a855d232146760138029005e34348c18e50a323024c6c980690146012c02b86ed0de21fcc3f386d70e76005c0ee837d232239428b0c6a303d207cc8b05191832e06646a08d0d0086460e21880828dff04c405181952306077439d87e70de21bfa8c1c1d101261a8c34f82f106da0be46c980b50212073c098804b0d4215742ad84ab021a1c543f986ed0dff1aa435381d1012606d40ca86a30d3e0bc41b682f91b2604240e7852f0262028c025805700ba00b411d86ff23251ce6350869f0e4a1c8c3f387f50e321ce4086915583ba44ce255855d0ab5440e351869f1a6e0bc41b682f51c0934de09880a30126012c69b8d8b22e21c543f986ed1bb24406016824900a9265601489949a6f024c8808d890262028c049804b0d3e08d40f58a7522060ab43db8da70e9634da880c04b026245c438d87d70e921c543f986ed01461a7c6fd8a7500aa0ab4002802d1bfe34de10c8c3d8b4618924cac19900e520a63128e4c8dff461c6fb8ddd039a46446f14357812608d46c442658096015a049c6a10cd2197435181c3038a071c0dd809323520d5c13283092306381470b8daf1a6e265470090c104fa09fc00f80230326104c0ca8e0f00da0dcc8d18e03233a461c3eb8d050dfe01ca132d1a90376071c0e186a10d3e273c8e6882904ca112c2298445089e42cc31286210b6e39f461cd1b91cf120a635386a10cba1a94333806b00ce01b46d98d071c52451c5fb90c7096613342be8e2b0ac620a2132d1cd139e0d5c8d481bb038e07140e1804b04ca388c6d980a3026230f404c870918721f9c0019100987b273c6d986a70cba1a7c35286a30cce0abc1508e331c421894310863d0b6e15f471584cd1c4e158c2598c3d06be2eb261cd1a90376273c6d981310146071471191cd06ae012c35086a30e0a1c243f987e70df21bb438c8055021608bc0578373032638840ca82bd239e09fc0394265a35204dc61c83572352071402582650006455408582a721f1099661c91cd06ae46a40e2804b0d421a8c1328193003e0084057841302161c5438d87f30fae1bb4385878500aa026411782a7055208a472a8e650b4616dc87b8e52987306ec02980a32266026c8df8db684cb06ec02982651872071413291d1032a47341ab91a902da14fc0dd804b01321c14384870b239e1fcc3f387d722fa1cdc38c876d0506099c0888db71c6a077429b8362a3a30a9c14e8e3484cb06548e691a902da14fc0dd81c7038a070c02586a70cba1a7c35286a30cce09948df91cf01320a9c15482691b76399431286210c7a16dc2be8e59099a394c2b184b31759473e1ab91a9037607140e1804b0d4219a432e869f0e0a1c2438587f30fce1f5c39b87190216044405891cf233a077429b830316e5473e67f91491a5d46fe0b6853f03761a7c05180a71b8e33fc86391bf1b8509960ca816d0a7e012c04d917d04fe099404c87050fe61bb402a822f057947360dd81c7038a397c8e5c3711b9d0d5e8d481c7038a0d5c17a8e5ea3931a7c224844d1cfe3ab48e3c5b70c4946b675686fb8bd63a3a1abc0930376071402586a10d4646b48c18e051b5e44ec69b89951c02430413e827f003e008c0c98413032a383c03683570fea1bec0398d05230e47161b98e0286af1c1c1ab8098932b024c69b913b235206ec6d78131038a38148c1804b00d60a9c4ca4d37805200ac68291491a6d470602591bd805e015a89dc6a1227546b68d481bb0d421a7c35189cf235a02542258453088a113c85991470c4a18842db8e791b8239f42099135026218f401080291c76064c141819522f946b68d481bb038a012c8d6877f0fe61bb48de802d238236ec051813100aa093473151c3855e38ca8e0c2f5235146fe2f5915b1ba946f68d481c505ea378a8ddc2f51ca946e6231840ea35b0bc48d481c5009646b417a90e8a36f012c3508ded17ee104c6f48379236b12cc1e150e98d4239545fb84131ca6008c1bc84b321d208b28d8c4b3176546b64e791a902da14fc0e291ad0bd646be17a8e22a35b0bc48d481c5009646b48d791b10b4643dc8d985b705ea394a8d9c2f51cc946c634f86251bfd46be03689cf235206ec0e2869f2362189403689cf0096168c87b85b71ca637048d78e26a36339946ea8e33235f0a9c53b51ad809608bc11585a321ee46ac6ff824d1d6146ae2db8de9049a3a0a8d4c1c3038a35ac0dd919986e23572885c5a3045118262b1845e841f1aec30b86270581024e0dd81c7038a070c0258093041e))) (q (q (ReplayFast.packedGroup 6 0x28040e481bd01263282704ca01039206f44ca80931c1232866c98d8506e636424cac45322e6024c02586a1132a14fc6c5919718ba363c87880990bd62fdc2098709224a32846cc51978126012c8c38cfb1b12019c0148235228b026438287f30dda01624cac45322e628040de81c900961a8c03480990e0a1c2438587f30fce1f5c37687830e8e1ed470490a9132a36bc6dd8dc31b6636ac35d84ff04fa08d48818549003e469409484ab05e2049a4cac45322e6012c03480990e121f9c3c18e0921521c2c3eb87b50e0a1fcc37686f9140206f40e480930d4645148cb91a90d76466c27f8e2904f2461c13f89951a2d46a603486a31c4609e48c3827f132a34328cdd173140206f42a285610ac6466c71391a39c5a0f6c715519b81261aa435386a10d3e461c0da896703aa06648818d02a32f1aa435386a10d3e38147078e010d7613fc8c381b51a0a06644b3514588a645cc025806901321c243f387831c1242a438387f50f1628040e486650cba0efc2e291451c1e13fc1bf91958bca101a8a2c453009601a404c87090fce1d1c38287f30df21a8c2d5914504fa09e48c381e904fe085c11a89951a054516350869f1c4638a435d84ff18cd42a602586a10d460fcc209802306f209f470090ef228d38262299173009601a404c87090fce1e0c38387f50f161d4438287f30df228040de81c90d42199432e90a917ee103c20985c5082a0de48ca838308aa431c8cb8e092336344c0cc91449c1301a47048d05005e066403a519b809643ba8cbc04b232d46563508a01039206f4229804b00d2026438387f50ea21e2c854841306f22fdc38487e70f0646548cbcdaf21de37028cacb7b140206f435286a70afa1a840e48453009601a404c87070fea1d443c590a9081e105438287f30f221be434f86a3232a1aec1958bd3178a075c2b191450b56384a8cace590ac6116a854c06908a6465470291611caa13fc2f590a8a32b1a7c35186bb0656179c5ec4d798d421a8c6bc8dbaa2ef17ac5dc5173940206f40e48b7b01261a8435180a3014a026c0538d851b76373c6ea8db719fe371c8c390c71b6635e66e18b35865617ac27f8bb894032dec1ab8093009635646b18d7b00d22cd48ca8d791ace358411a8a011b020ab48b990c3014a026c8cb8d68a2e7169c6bf4a0186ae024c6ac8b7b1af61a843518d791ace09f401184131ae613fc6b18d61046a09e48ca8b3500d2012c353869f0d4a189431085a32192430c155829f1ad635a40df863d057635746bb857d0ac62802861d0c3042d35e61ab8b7b1af646546b18b3501263564034804b0d3e0a946bc8d810c4a18842d1919b042e1d2c3db870d0132432605280a71ad218f46bb4d7986ae358c1528b7b1af6465459a80931ab201a402586a10d3e35e46b984ff0bd631b435d8d6b037e357405180990e0e1fd43a8878b215309b430084049af32cd402586a117ee104c6b883790b560f143c387b70e9608f410b4ca186f245da5bdc357039607346b581c123312ce62208098966b1a8c0f481f304fa359a4dcc6a1089a11448d046ff84fa36ca1abc6ff01260d5c4ed89b91b2606fc6c249db838207346dd49b9a35208f408486ff06ae132c8d486690cba26e41848dbb05ee276a3efc7f70fbe19424edd161016a01a402586a10d3e276c10a874b0f6e1c3438e9171022604e42598e5b1ca62fdc72a844b09fe02645b980a70a6e39642ba8b6893b71a9c350869f0d460a7c15282ad1c6a388c732827d04f2461c31080231a1a18f415d84131cb210ec72a841b137526e605a91a90dfe012c35386a10d3e1a8c0df836d05e226e46e184ff166a0a7c15282ad1b6e36cc6ea90c1230e188467f863d0576371c21d841b13b52cd602580b51372370c22580690212014c8d2874b0f6e1c3438e809922e2044c0538d790966371c1ed8dc093731a843518bf70826370401184b304fa044c6d9871b054a432485e44cb9cbe06fc6e74357a3521bfc084809300961aa4334865d0d3e1a8c1a882ab05f20c248d1871306ae14cc03484cb039e15b44dc8e47014a29d40968d53166a2d1419581731c5e24f413c81ab05352cd63508b3504361d2c3db870d01320ff43088e8f1d5a2fdc8a74b358d3e2ce24dcc56d05f20aac025869f0d4626e45a28b350f6e1d2c10d8b398b46183c3128eac966b012c38e813722e126e603482ab00961a8c19581731c5e09f413c918703d209fc6908215013600a403991730e95205634f86a313921d261aa89b88adb090475544cb85f20aac084804b00a607042658d790e9245c229dc27f04d5132e0e080b500d2012c350869f0996370429d8dc70ada156c25581130e931c6c3eb8749234a09046e9453b8382012c350869f014e110c04c91390e0a1c2425587f30fce156c3c887470aba469422f822f0476189c1608db689970704034804b0d421a7c5fb84bb1b86156c1fe83fb0aba15b46e380a7099514ce6d081c11b090d5e17c91a305560424049865d0d3e1a8c333852f0a660d5c35d83550a7a369c59a90a90c490d5e049804b0d3e20545bd84af096614ec6cf8d991672026438487e70e8e0d5c6504b7b8d3e205429781090126012c350865d0cce2d9c26384cd17ee366c2258b39013244e438480110fce1d1c1ab82149673024c05383db1b3914ce1a88109012614bc0e791a30d42) (ReplayFast.packedGroup 6 0x6fc0e481cd1b0a15f42668d591b4209542b184b30dc209a45d6405d8d3e18942d1805d1cc606fc0e481cd1ba635fc1428eaa80bb1a7c31285a300961b5c265805d1b7606f46b580b509660f243c287d70e3635a609b810c80bb012c0df81c91aba04dc12a80b509660174534810c8997276c26546d780121a7c310863d0c4e18942d1804b0d4235a429781cd132a396409880b50dae0f143bf87850fe61f5c3c8871b08be44cc08646d7800e005436b4d698d3e18942d1804b1ad2051412a805d0dda1fcc3bf83c506fe43a26b4c0090d3e188431e86270c4a168c02590df039235a4142c0b50509437e3508e590ac6117c3ca87e70f060f141bc837f22c935a6004869f0c4218f4313804b1aee158c0a2825508be0174414d13f0f290a16025813121bd00261ab809300961a7c1428d91105238d40df81c9039a00246db8d691c8e18948828131016a168c71d844f21bf12cc8bc810c90530d5c14286a10d3e1a9441490df1c9a188488286491c7611248dc8e3c90530d5c4e782851c420a9c0498d910656317402586a101321c1c3fa87230ea21e2c4148e3b17ee38f472591051c9a44262f5910784de180420151058d3e471a725c2a70656004c00a817d07fe09c2414c09306ae273c62e82851c420a9c02580990e121f9c3c186a11c9620a41e2837906fe462a414c69f0b461694414510386e236da877c131187302d417a810a8dd312cc35d8bb2850b024c1ab89cf18ba012c350869f0d4a0a1431286210b4616dc313864908aa1ba415090ef037a070461c80990e121f9c3c19103220a3aac6bf90f709663a4c1e583790825441612986e0a207024c1ab89cf18ba0a8402580990e0e1fd43918d991cfe389c6b88e83065602d4129817d217613fc14191351cf130e635286490d42440c73f844b1871440e35286490d42113c22491b91d1d43be37482a10d4a1a7c142862106ae192431285b70b460dd404989cf18ba1a846e98dc104a61b8422491b91b851b8602586e08dd30a141ab869f0c4a16dc2d183750126273c62e804b13b61ba46d98dbb1b82373c14e81c9089e357404c84b323111ba61ba89db050a0d5c34f86250b6e168c04989cf18ba012c0de81bf1ad60fe47298e5f0966113c37483c8937311344dc42858096024c1ab83750012273c1fc836f050943a602586a11d1e2fdc2098e7f06f20f124dcc6a11372114c22881c1194138265fb8e8e850b273c62e89db1b76364c7328e231cbe06f47048d6b013202d438387f50ea21e2c5bd85eb09fe101c00a828504d92dee70480990e121f9c3c186a11caa43a45fb82f11ca612cc89c4a0186ae273c711809318ba012c350802d03da005c13683790bd64592375c6eb1d0e112474a49959cbe072c6b547018e0a026237fd0c71ca915b6025805c87f347441508e2286af28040e481bd06ae36bc70291c5140206f41ab8daf0146024c6c58069132a012c5bd8e172276026438287f30f221a7c38086210c4e18f43048e1286af265434f87010c4a168c50081bd16f6024c025835707f236846e78069014615b437f8dfb06e6391a6fdc69f0c42189435086650cba18f42e08e9b17ee1104747456d87f22dec2b646ff81321c243f387470d46430c88291a687f3265434f87010c4a168c50081bd0126012c35086a31bf60fe46c280a30dfe42cc13e802303d2104c861806d1b3542ce62e8d8f03e6430a37fc6a10896113c88343f99bf6265434f87010c4a168c3108a01037a012c350806907f21bfc85490c30896113c8d050a9814a029c6db863d1b8d1bfe35181e903e61bfa1fcc0691bf60d5c4ca869f0e0218942d1862100961a84332865d0d46028c2e083bf17ee0fe40f48011000a07cc13e9147089613fc04c87050e0e1c2438587f30fea1f9c3eb86ed0e461d1c3da805502fa05e410d835d03aa15121fcd0c3088a112c745863d06e638f21abc9950d3e1c0431285a3140206f40e48b7b06ae012c5018dbb22c2397c03480a31c120fe48614e098d42112c2278e5517ee394a4cac69f0e02188450081bd03922dec1ab80930d521a9c35286a31c120aac14f82a5140636ec72f8e231c6a09e48c3863d0576398c0da8d0d0afa396412089949c131a7c3808621140206f40e48b7b01261aa435386a50d46362c6d78e051c2e0a9c1508e011c0609e48c3863d0576386c0da8d051bb215f4709824d132b06642b189048e0328040e487010eb31d6415682af1c091d6670f82ab1cc91c068b98a01037a2dec049804b0e02387c6d38dd51d5a42cc03480990e0a1fcc3768dff028a440a380d173140207245bd80930d421c0470b8e5f1b421d64717832b132a11342288ca1a2123a3a4cac7591c5e07cc0498da100d2012c35080990e0e1c243fa87e70ea21e0c13885eb1d1e2fdc2098e7f06f243ba3acc0931b4201a402586a10d4609f401184131bee3a3c11a802d089a4512380d173140206f40e4804b08a626547048ca100d2026438487e70f0642a43808daf238a3812380d19b0e021d628cdc1c9037a1a8c0f481eb22c209f46ef919786e636ca3acc453009601a404c870b0fae1ed438487e70e8e1c143f98759039206f486182150b560bc48cd91971b86469627f919ca337168c22986a31caa394c7118e3509fe09f413c802304fe0f4c15c84ab0c1a15228cbc373233a449627f8e3c9943)) (q (ReplayFast.packedGroup 6 0x3774021802d2306020c712841508020e6c02c81710402005a013c05d00ea26740498357139e3174370804b1b42026438387f50ea20cac73b826b04fe009a73bc05d01260d5c4e78c5d0dc2012c6d080990e0a1fcc37683bf03d2001473b90ef845e016273bc6650cba16ec1144027804e017403a899d0656167e0498357139e3174370804b00ba368404c87070fea1c8c38287f30dda002415e822f00b2000c014802d02ee36ac2cf8d029297012c04c87090fce1e0c38387f50ea21c143f986ed005e0dec1e280590b4608bc11481e9233e09aa013c05d00ea2674195809306ae273c62e86e10096368404c87090fce1e0c38387f50f161d4439181bd0382009c4a58e711af63ab4747837d016a17ac0bb826f0806065413f841500e2021c690494b809643a435d8e771d2a36041be91b4804f07040de805d00ea2674195809306ae273c62e86e10096368404c87070fea1c8c36d894b004e011c02290df21d21aec74a8d811bfe0dfc05a81ed002d437e6bd8d531a4202d40cd8176929707040de805d00ea2674195809306ae273c62e86e10096368404c87070fea1e2c3a8872321be07a413891ad0656252c874837f21e1437e0e081bd00ba01d44ce832b21be024c1ab89cf18ba1b840258da101321c1c3fa8723004a02bc0be90ef21d213fc878c6bb1d2943be02e8075133a0cac0498357139e3174370804b1b42026438387f50e46437c01280af02ee06548c187090fce1c643c5875121e23a3c690837f2215437e02e8075133a024c1ab89cf18ba1b840258da101321c243f387190e0e1fd43c587510e460efc3328667003a0de41c990df0656252c87890ef03824422877c32b01260d5c4e78c5d0096026438387f50f161d4487781cb2213442474750ef8656024c1ab89cf18ba012c04c87070fea1e2c3a890ef221235ca877c32b01260d5c4e78c5d0096026438487e70e321c1c3fa878b0ea21c8c05a8177032a460c8778cff1b86442e2f5826f00e2100a877c04b21dd43c60258ead0382072c6ea90ef1b01252e19583bf0d42197435186670a5e252c0de84cd21d21aec6c08e95096613fc5d550e98cce14bc32e83bf099a1a8434f86a3177a2ecc27f84b31ae526761ab89cf012614fe29f90f11b4d252e1a8894b032a460c4ce81991af237524cecd171a4a13fc203c5eb080d252e19586a90d4e1a7c351817b02ee13fc0088e9504d61aec13f894b133a06d286fc665077e01d43338393003a024c1ab89cf18ba1b84025805d1b42026438587d70f6a1c243f387190d421a7c7198d8f1c52374c6d98e9f0862020c0ca8d371c5e1aec27f8c6d0be62f9a69bc09306ae273c6c7804b1a6d3a7e1ab89cf1b66024c6c7804b0d521a9c68381b50332259c7178d378396359c098917106a634da4b3c6a10d3e1aec27f89669ba706f40e08d671c5e12cc35d84ff0a91368615391c280eb1b8402e809306ae273c62e804b0d420fcc2078413084e431c20a80751c6638941578bad013101d61bc801d0042008c370805d01260d5c4e78c5d00960a9c04c8075175a39dc6cb8d110d760cac0148da1223a06f46df4da18a5e0efc32e869f0d46199c26691b11add2eb638487e70f061c143f986ed06f2008c025802f00b20f14117910a80eb024c1ab89cf18ba1b8402582a701321c243f387830e0a1fcc3768075038239c4874802f0b460164117822880eb024c1ab89cf18ba1b8402582a701321c143f987790dda1be435486a7036a2eb46df8cff005e0e6403a8057091233d409480fe975b0a9c370809306ae273c62e804b175a072c6d08e711ba634825d6c2a70dc2024c1ab89cf18ba012c5d68d6f19f235646e9c02f22392eb60498357139e3174370804b054e026438487e70e321c143f986ed026230e48de8d968dc301741df8357139e024c0258451089e110c3758da71c66202c7568ea1218e39940e081cb1a4a0cac6ea8d8103320d860988d3680bb0efc00480530d421a7c310863d00ba11242218e8b08260e0c1f5405d80121a7c310863d0c4e18942d183570126273c62e804b0d4201741b08e311d3e0a9c04c86d70e1211743f384150f06103c1e2837f1d250d8602e80090d3e188431e86270c4a168c0498357139e317402586a10dae1b845d6836107920f14259837906fe104c6b981bd1b850d8662e86a10d3e1a8c3c187850fce1f5c384871b01320a9c6d98d8f1c5606f422e8d67082a02d4259840f022638a41b0835b09fe2ef25d6c04b06ae273c0498c5d0d3e18942d1805d0dae0024310863d0c4e374c0e08e2f175a3a6a6e9c6e100960d5c4e7809318ba1a7c31285a300ba1b5c00486210c7a189c6d98dc7175b0a9c22f80990aba1c3c3c48dd28dc3012c1ab89cf0126317434f86250b46017436b86210c4e1a845d686e108be15746e987830f0a1f9c3eb87090e3602641538d8f1c5e072c2ad8d67095604c405a810c9ba7012c350869f07920f14255837f0ab643a2370c05d00121a7c310863d0c4a168c0498357139e31743704bad80960d5c4e7809318ba1a7c31285a300ba1b5c00486210c7a189c30486e19c560a9c12a86e08daf1a843ca87970fce1dbc3c1870f078a02641bc837f054e104c71442858ac6461202ec0090d3e188431e86250b460d5c1df8093139e3174353865d0d4a1a8c333805d0a7e364c6c78da51b3a) (q (ReplayFast.packedGroup 6 0x199c0e881bf0382132c7118e6516f635ac26684b31caa17ac27f8c3082df05bc36e80270dc201740498357139e31740258d6f1ba602646b483bf0d42197434f8667099a073c309880a9ba71b740498357139e317402587050e0e1fcc3fa86ed0e4605e400180b51aba051402b4d6f82de1b7401386e100ba024c1ab89cf18ba012c0ba854901321c6c6b4c1cd1aaf388c1548e648e370d5c4e7809300961a840e7880b055236cc6b38e2f096613fc8788e290e36104c3eb83790f0a0f0a2a4c0270d421a7c38287090fe61f9c39b87190a9214bc0e689db1a8b2654098915521e1152638487e70e321b74013809300961a7c35181cf0a922eb4699c1311a2343848b84bad8dba1b841ab86a11af613fc6b98413175a0e0c6b746dd804e1b8402e809306ae273c62e804b021207244ca8e231cca0aa404c87070fea1e2c5bd86dd1ca92dee0498357139e3174370804b004e01747328e23055202643508413175a0e0c728416f804e01741df809306ae273c62e804b0d421974333817302de34440e881bd037e07042658d6b099a388c73284b3055230c42f58b7a9a2308040e6805d0402202c0e483bf06ae273c350865d0d3e199c2668a010c270aa46b38e2f096630c43098c34940308040e48357004e1b8404989cf18ba012c04c87050e121fcc3f386ed0e3215243bc90f1096637dc4a5c24914ed1de60258145220235822a4c04b099635742598d688403065401386e100ba024c1ab89cf18ba012c7118e651b760aa40cb8199013235046868707216a1fd46f1827f0db61d4450040278dc201740498357139e31740258da101321c1c384870b0fea1f9c3eb87230ea21e0c3da859f040206f40e08549004e1de40bb8d33002202cc05a826b1a5209fc1218d61050e33e23bcc1c1037a0d5c4e7809300961a848c6832b1ba6359c7178e290966104c1bc83c28a933174350869f0d4615245de817d016a45a22a4d18d0656359c71786bb09661522013c19501260d5c4e78c5d0dc2012c02e8da10132167c10081c1037a009c38487e70f061c1c3fa87510e4605cc6998779129634446a2827f04d644240f68d609a8b1a9c3508081010e00740228413086d3446333865d077e133434f86a321be34943748cf89297199c32e83bf099a1a7c351806f0336437c6ab86e91a511de61ab8093139e317400486e100ba368402580990b3e08040de81c11a66252c01387090fce1e0c38387f50ea21a9c3508d450ef2442c73b910904fe42d46888075087544260498357139e3174135826f03da37fc6fb85eb236d35161ab800900ba273c01386a90d4a01bc14c8641057d34ce333865d077e133434f86a31c66359c3748e2e8b3f1b8402e835701261a844ce8413175a0e0c6cb4201804e024c1ab89cf18ba1b84025805d1b42026438587d70f6a1c243f387190402167c7198e2b1b6634cc69b8e2f0d76158c2a2459f8402024c1ab89cf18ba1b84025805d1b42026438387f50ea21c8c195859f02ed34ce100802701260d5c4e78c5d0dc2012c02e8da101321c243f387190e0a1fcc3c886a11c5636cc69b8e2f09fe158c714845b1a071054207420181260d5c4e78c5d0dc2012c02e8da101321c1c3fa87510e4600240ca82011a0633d4699832b129605f400880b304d6351413f8e9f808a0202699cdb3032e34ea681c20101260d5c4e78c5d0dc2012c02e8da101321c1c3fa87510e46340c195817d0b3f0044135827f0b3d340e0ca802701260d5c4e78c5d0dc2012c02e8da101321c143f987910dda38ac6d981991a0e010c0418ddd082a00b422d81d500ad08060ca809306ae273c62e86e1009601746d080990e0e1fd43a881731d3e0804002802d1a663774681919104d50806013809306ae273c62e86e1009601746d080990e0a1fcc37686a70d4a08042be81cb227644246ae8d2f025a015a884c197221234a289dc0270d4a1a9c100857d039615741ab89cf0126317402e8da10dc2012c04c87070fea1d440b98e9f032a1c143f987910ef2442c8848dc719fe020c20a845aa213024c1ab89cf18ba1b84025805d1b42026438287f30dda04c402b420186ae273c0498c5d00ba3684370804b01321c1c3fa875102e61c243f38e9f02e2065438c86a10d3e08040e5855b0956442489d8d5d1a5e04b4086513b832e43c4694510981260d5c4e78c5d221643c467f8db3221236aa885cd6719f23584884d0b50a7707b429d50f1809604c40864e9f833236cc6d581ed050e09aa100c05d0dc2024c1ab89cf18ba012c6d08099004e05cc0b881950e0e1fd43a886db06a21a9c32a86a10cce073c1008197033243c405b87791d3e39dc88484a1074a104c012843b03d242d400b827f06fe09ac7145109816e1aa432a866905d20412878c69f0d46353c6ab8d530ac61aec5e24e9f8d52195433480b702a21de417480fc9cef1a8420780831a2e13fc690477986ae273c02e8da10dc200240498c5d008e010c683894b1a2108061ab89cf00ba36841a886e10012024c62e86a11baa36cc6e7894b1af236fc03ac3830825009e0498357139e3174370804b00ba368404c870b0fae1ed438487e70e321c1c3fa878b00ea26740138e331c520dfc6e98db31d3e080469b8e2f09fe4652100c37f0e0e1fd43c586db0e0a1fcc3bc86ed0dc2024c1ab89cf18ba012c0ca81971a76) (ReplayFast.packedGroup 6 0x4c0ba80270e6e202c1548db30392359c098804b0d3e1a8c6ee802d0492015437687f30e2a3442009c17506ae0024013871b02e2024c4e78c5d0096026400981c910161a842a28bf70402024c1ab89cf18ba012c04c87070fea1e2c38287f30dda05c437d8d5d1b8604dc02b84068df71a845fb809306ae273c62e804b01321c1c3fa878b0e0a1fcc37681710ef204c402b8407129637b202bc04b000f001c02b4545804e024c1ab89cf18ba37046b8894b1bd108060498357139e31746d98d6712963772009c70b0fae1ed438387f50f161d443918c5d0d4208040bd8179002615141958e531cca2fdc2038e548a8b1c2c3eb87b51c46389c6d98e2f1c661aec2a285630ac2468a1b1c3db1c5908063508195040209ac1b18e531b762fdc0cb81991caa350468685eb0086101420a808286c71a8434f86a3065614ec5de8bb917ee1aec37d426b9baa399485b832b04fe05f4008826a8403388c6d98e2f1c661aec0eb854482eb0d5c00480270e36024c4e78c5d00960804500879703921dbc39b870f013105c6013800901260d5c4e78c5d00961a840b881bd037e07040b7873700ba1c6c04c87070e161fd43eb87230ea21e2c3b6817506c62fdc1fa832b13723a3c35d85e720c526e6195859f8bd6392c88345499af613fc6b943f59d5a13fc2a44363939e01741958e871cfe35c435d82f506c505d60498357139e31740138171037e1cdc025800903821c6c04c87050fe61e44350869f0c424414313863d1cfe39f427f845d1a0639e20b8c02706ae1a842cf81cd039605c439b81751372184c5fb910522be0cac39c836107e91ce66c0844d1ae50d8602583608c27072c0e6802701260d5c4e78c5d009637046b88613016a04c439c49b9939e389c8828bac8e6f1cdc15382a91ca644147324737939e388c71391051b4105d60b8859f03960734013809306ae273c62e804b0d42026438387f50e461d443098bf7220a1bc40ba8177002202d41388e371b0105d62cf81710de21c243f387190e0a1fcc39b81cd0a5e1a8434f8175065635146dd46f18e121f9c38c81cd06ae273c7118d371b65184e6b88e271ca602d48c041718b3e072c0b98613012e276c0b883f5937237520b8c357139e009c5d6809702e606540498c5d0096065c0cc8171088e113489a8d731a96345c09890b51bda09fc01681ed04d61d4c3f386f100ad05c60cc809702e205cc3518549216e349422083fd07ea09fc7508b9f04de37fc87587530dbf1f9c36f4bada28e113471949db804e024c1ab89cf18ba012c34f8625220a37046b88e27026214ec3a987e723564332309c59f039607341ab89cf0c26276c5bdcda11aad276e2cf81cd0396184c0b98195004e024c1ab89cf18ba012c35080990e0a1c1c38487f30fea1f9c37687230ea21e2c38c8b5d0a762fdc5bd8dd513b6370c72585eb080609bc20a807104fe021c67f4b7b82e606540e581cd004e024c1ab89cf18ba012c0cb819916f604c48b88bad0bce04c40498357139e31740258271000a015a5d6c2f11cca15242f4871296f7442c694453b832a37040cb81991a92344c85a853b1bd12d760498357139e317402580990e121f9c38c8db31ace04c48d791708c27009c0498357139e317434f8625220a37046b88e271ca60a9c8d58a771bd1167e013800901260d5c4e78c5d00961a7c351805d0e36167c0e78a0110160aa404c87090fce1c643098d7b1a66373a309c61306ae273c013805d0126167c0e78a0110160aa4004871b18ba1a8427f8b7b17ee370c5ae8d7296f7009c0498357139e31746e08d7116bb04c485c461381260d5c4e78c5d0012009c38d804b00ba167c0e78a0110160aa404c87070fea1d44350819502e62d743098e7e96bb05cc0ca809306ae273c62e8009004e1c6c025805d0b3e073c500880b0552026438487e70e321e0c38387f50ea21a8427f8b5d17ee370c6b981970332352c68b90b504fe44225aec4ff02e205cc353869f0d4a1a8c6e08d711cf243c40cc91350a6214f422a857d178928060048357004e1c6c0259105040237046b88e830f2a04c412a90ce8b3f0d5c00480270e36273c02e809318ba012c0e4816f06560a9c04c859f0e0e1fd4391875102ee000c008826b04fe024c1ab89cf18ba012c04c87050fe61bb400490ef05791c6e35086e116ba39fc8e48e088dc31a7c31091050c7a39fc2228e7c8b3f06541ab89cf004e01740e4816f054e0cac0498c5d00961a8404c87050e0e1fcc3fa87910ea208042cf8e7f1d5a184e6e78bf7032e06647478d531a4217ac85a827f04dd167e0b786a109fe15241b88dc117ee35e22a4c6a121610806013800906ae1a7c31091050c4e18f473f8dc10c1239f20b7c6a11ca6397c5fb84ff1ca901768a384ff1c5d009e0498357139e3174025805d0dc2009c6d38d8f0b3e0aa404c4027804e01741ab89cf0d421a8c309816f04022ee42a481cd1c4639945bd86dd8bd639522a4c6a10c2605bc351820117721a7c5de86dd00ba0efc04986650cba073c405860f0b762eda100c61302de1b74013804b040215240e689db06c235aa2a4c6130dba1b8402e809306ae273c62e804b039e202c2a4809905521c6c05a8d668a9308043098549016a2eb2100c6130dba1b8402e81710402073438d8a008c271b74013805d077e0d5c4e786a10cba))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8434f8c310792183c61a426988aa1a9c35281d10ac615f4134435f9b760a9c6d942698d421a7c3518bb518b23154134835f1c452d76871809894030a9485e49db8d3e456a4b3c19912cd26e63fa878a933b1a8422284411941261602580990e0a1fcc3768059000a430a4a5c0450105235e70091871a091de668691871c451db68798e3a8eab0264873810c8e731a8420947378c4e1a7c3518bd90c1a1a8c7208bd08e371a9c037841b08761a7c3518b9f1746183c5ce470f85f21bfe2f58b3e8df707046db46f19c66461c692459f8e461d443c5859e8dd338ec0e083731b811b7623286488a8b01a42a2459f86560a9c034859e8c270be453a46118c2200247134611877e11240048e288a8b02d417c91388a7716945e744058b562f3a1fbc80b1cc90d8634f836086c700a403b436193122614302897e86af0dbc71e426b9d2a199432e869f0d4617148958bd284030bcc70740938882012c87e402781321c143f9879108b9004e1b98dc28013199432e869f139e4532003c69f0126001c052809b014e00246c88cfb1b3a431c8ad899c8013001c053809b014a0d5c35086a3001206fc0e08013226a009c02b826b0402397c7478ead065645da100c26b004e001c04d80a7002644d400481bf0d421a7c351836117722ef410086bb0db9080634f80270d461a841b08bbd06ae001c05280a70026015c00481bd1b023a841008bab095e14dc7538575176908061ab8009037a001c05280a70026015c7508e87038208021b0c26b06ae001c05280a70026015c013809b226a00240e081bf037a1a8432e8667065635ac7328e550bd60d8426391311cb50d8600481bf000e029c009826b065639641ed8e5284d70d5c00380a5014e004c02b8027001207040df81bd139e1a8434f8e231c4e359c7178e331c561aec1358c35095e0d8a135c357000e029c00989cf001207040de8e2b1c4e080632e866702eb0f6c26340578d3e18848828e3b0c7a39f2013c0070136029c0099135001207040df81bd014a0d5c4e7865d0d3e1a8c333816f00ba05d4195802707ea015c74786bb0402131c74684af1765080600980070136029c89a80571d160f6c73c4057802600240e08357000e029404d80a7004e0fd44e7805d037e05bc0de86690cba17ac87640278d3e188488281711cf9004e00481c1037e06f400380a701360d5c4e786a10cba1a7c3518667077e1334013801300ae05ec1958bb917562ef413885eb0d7608041358d7a84e33ab42598d8082f7199c32e83bf099a1a8472f8d6b1cca396468684b3218e1b7461840578cce19741df84cd0d421a7c7118d671c5e38cc25986bb1869004e01386670012070432e81bd077e13340df8007014e026c1ab89cf00ae05d40bd832b04d6004c100426b84d609c469090c71d3509c634f86a30dd109ae69290c71d41080674a8e8f0d7643a2009c357139e001c04d80a70012070402b81bf02f60cac0de8175016a009c047809318ba0dfc27f8ead0bd6004c6fb417b9cbe396468684ff0dfd05d62a48cf9218e35da02bce2f1a0e38ac27f90c71c51009e3338009038219740de83bf099a06fc00380a7014a0d5c4e786a10d3e1a8c31090c9004e015c0bd863d1b9605d4723417b8d421a8c72c8e9b065605d62598baa80af001c052869f0c4200240e0809b00ae05c631e8d091c8e431c89240578012001c0e083bf014e026c02986a11d36346c27f8e8b081e10b41f540279c4218f47154009800e029c04d80a306ae273c02986a11b6633fc6e390c71b8600246ea85eb00ae370401383510392132c6ae84ff026e235c1ed8168804f001c051809b19fe029c6e390c71b860d5c4e78db3001237542f586a10d4636ec013832b06fa2ee46df83f708622e7a02bc0070146026c67f80a71b8e431c6e18357139e36cc0048dd50bd61a8432e8667077e0dfc0138351039207342658d5d099a13fc8694027800e028c04d8cff014e371c8638dc306ae273c6d980091baa17ac047809318ba36ec6bc832b1b9e072c6ae80b51b56004e025802d03da1d541384009800e028c34f90a90c41001e1ab80930d42009c0038d9917ee44144ce4007804e00240498357139e31740258171000e06f40df81c10e6e1c6c04c87070fea1c8c3a8878b00ae4414350805717ee05d4009853b016a05f41958e550bd6101c20280150c0209b2009cd81002639920bac6a10d3e388c8a38e2f1c661aec2f28c6c80af35c47138e53002702d4195817c800f05c4013809306ae273c62e804b0d421a7c3518013039a072c39b8057000e184c5fb817502f61c8c3fa870701321ce48af832b177a2ee41b086111ba905ee0bc817b016a0cac6b5417586ae009c0e687370126273c62e804b175a1bc404c400780ae004c0e581cd02e2009c0498357139e317402586a10d3e1a8c0ba800704022fdc39c915f016a0cac5de8bb902fa18443928dd50fce04c438c91b322e108067438dc10dd6111c0cc9134800f05d402b8357004e004c0e68737039605c404989cf18ba012c35080990e0a1c1c3f987f50dda1c8c3a8878b04d608045fb853b016a05f41958dbb1caa04c400384068a7735ac6b98e4b080d0806729832b0a7505d602b8357004e004c0e687370396273c5d68b5c80af0d5c0138013039a1cdc0e589cf220a389c3098e530656276a009c357139e) (ReplayFast.packedGroup 6 0x38046b382f91ad1171602e826b037a072c2e283dd0e510fd635086a3167e2cdc2f583f48e53001c35486a719e226446748cbf1756332c8c381b512ce32c22e2c1cb037a01743ac826b077e1aa435391750b8a461c21d81b50e7e2d2a2e2c0690d46171419585e51d5a373c74d844d0bd6167c05587f50e0e207c04c45e589fe2eac699405d84d601a4334865d0d3e276c31286210b46189c02e8e0f1d26013c15585e5061235cc05a82f9102a0cac0f98963043a3a3c3a581c10f6e370c38e87290216074c0bb48158d4638a46f68279046e0aec40a496385f202d4155804f0d421a7c351832b03e62cdc5a2821d0a7a34dc3a545e59d160efc0de81cb1b86344c747899d050901764ed86a90d4e19a432e85e5061201748c3843b233a258c0e081b5169635e417c8353126d2d2e8ce827102e624f24b1c4ff0d3e18942d189db00d237dc5cd8d211b2237ec70b8e9b1d5608dc02682ab01422d7202ec6690cba1794184869f0c4a168c4ed826b00d2001c3538bcf00ba0704265892f0656258c6b18cc71c2636bc02680b5007a110405580990e0e1fd43918177032a25fe6b7808292c7070417981f3009e1a7c31285a313b61a9c35086a304e22cfc59b821d086e0ff43a587b70e1a02641ec8d02925f070403480070d4e1a8434f86a5199638ac6d98e011ace00f422080ab009e0be42a28b5d095608bc2ad806509f21602265c6a90d4e1a8c21d81b5125e0cac138893705f2384c6d784cb1a0924de3518d5d1aee132c67c492f9c5636cc7008d071ace106c0cc82f9125d0176334865d0bca0c244ed826b077e001c353919d132201746c8832b0dbf35bc13845e58d3e18844ed826b0d521a9c32a86690cca197435181bd039617948c3827904fa16740da82bb00361b7c0328301029e0f648ce8cf509fe45fc7558df70b2e39c236fc069000e331c6588ce919c232fc6818cc3009e0aac225841b169517960e589db037a09ac1df8069179e45d42e291a51c2e07cc02781cb037a1a7c31285a313b637ec6e78e9b1a523aaa2e2c6a50d4e15f4350869f0d4638ac6d9805d1c5e158c5b48c5906ba2ed2265c199083624fa202c6a50d4e15f400386a10d4626446748ce1197e158c5da42718d421a8c59f8b3707f62cc2135c069221a453c375875904d6395470283f71ca645841bf85ab04e235ac05a84050bd61de46f18033002e1b6c3fa87070f02026487b809d099510161388d6b0cd219741848e05229e0fdc72985ab0cca171489b42719c0a453c1fb8e530b56197433285c50d521a9c3508109037a26546dd84ff177a17ac7118779230e06640da896284d719748a786650b8a19a434f86a304e2383c74a912b171a453c74a912b0cba19942e286a90d4e1a8434f81bd03963a3c35d826b18ce0cac0b98e2912fe461c0da4271a29e1d6432e86650b8a1bac88680690d521a9c33486a30bca0c2413881c1172e1014130918704f209f40da827f03d224dc5ad8e0d1ac636bc46b8dd906fe02d40cc8033013a005c36f807296b70be46b88d5d1ac233e42d5809d1afe08dc86149378a76448c893853b8d421a8c59e8b6d02e624da202c65d0cca17143518b5b080a38347008e1b065617ac29d4b978cba19942e286a90d4e1a843518e1f1b023a1c17c8eb10b522cf45b6918d02e6461c0da893684e319a432e85e50612453c13845e58cba453c33285c50cd2072c180919d09fe385c17985e4971b0c246b982f9167a0d545c6440585f210141958d6696b71a8c5e986ff86561bfa387c00719960cac3874b4b80664472378c6a50c821a9c21d8b9b0de22d1c6c882f9175a384c3168e1a968f1a7c5a5912d0c1e18145cb46f19c3e0be43508ea10de20fd420d8b4696971a845b68b8707f62d2a138c2711b224672138c65d0cca171435082711c3e383470b8e1b09fe16945b642718cce197426686a10bca2db45ad912704e23a1a2f2c4ff1d5a449c2f2493d8d3e1a8c49e835512591b7e36f86fc97371a9c21d86a10d3e1a8c2a48d7719f2106c5cd8be706ba2d1a6d0d11b00ed354e0038cd3077e05bc6a94d378f6e1c740894ba39b222e8c5d58d369b2313fc2a482f91c2d35e617a8d62880b1a8c17c8d711b0230d4202470f800e1a8c6638cb70e1e33c26b7c3d9086d35a6350869f1c5e01746abc6bb16e52f4e71986650cba389c2e28bd30bcb17945c34d5387ba352e72f8dbb0d4e1a84352857d1cb2158c62a4d339d5a1a9c3528d329a93119c2c04d338afa34cc7504d458bd61cdc5ea4d3785e6387a699c6a10d460cac5d58bb50ac63752694c23f0156430a689ce8b0156370a688ce59015636ea681c007197e02ac6704ca189fe2ee25c4c62d171131c60a78064979f2f3c15382a51c092f3e5e78e228e7f0bc48ce820109fe0bcc70b461d8e7e1872636c449220a394a634c63108b930d661a8d8098cb38f471085eb1c99318e233864887f347441fc8e2097a3197433283bf0b8a38bc5e98bd0986b17ac6b34bd39c6616ac7004bd18d3e38cc7008d670d760be45c64bcf855638025e2c78f0dd92ef670283f70d42199432e85c51ca616ac6314bb9a2ea46725dbc3731ba92ece34f86a522952eb6350869f18e231a43078c6497571a8434f86a306561aec5de4ba38d421a8c73f8e2f1d5a2fdc19591771d1d2e7e29782690509101e1bf8406973b)) (q (ReplayFast.packedGroup 6 0x1c2c13780571b820dfc1e287811b561fd40f6875122dd015e153827f13b64414200869f0c4a168c15880ab00ae37c41bf81ed22de1d5c3c483c484df0cac153827f0802189c04c87050e0e1fcc3fa87910e461d44137916f002207b40be83fb08ba37c2385d105009a01440e58d708dff10044e78db31c56389c055805106fe0f143bf87f30f22117c22e8565082e38b41f28e24880f101c6e380a119fd101e055809d1a35100622484411cf909e60038ccb1a06338466d82a7088209a6028837f222905ee02e89cf18ba001c350865d0cce09e46698e551c4636ec72f8257089613fc13483f716f617ac4158d4b1aa6115472984070f1a1e2c3f387f50f061c1c04c809d1a1a05ec01e806502ae396c26184ad173909a672f844b000e334c12b8dbb139e276c8828e591a22394c134856300a20dfc04c87070e161fd43eb878b0f6a10042a08417096612b47288d6b1cb601040ab806484f309e4370c3711b8509e602e89cf04f214ee8e584ff06be2eac202c3711ba90d7e1b88db284f301744e78c5d0d421a8c4ed8279220a101429d835f04ae0af4160827f0c4e1bfc37080ab1b66373c19584ff17760c8c4e646ff86e2371a370c0990e0e1fd43a887230e0a1fcc3c891cb09fe1b843048db28dc30cac8b7801102f90d7e153835f1c5e38ac27f82688a77112437044058d4a1a9c2be86a300a2389c73f8e7d1b820cac2b1881a84f3001c665832b0809017613c805d04c509e602e82791caa14ec0e08e351c0a397c37f86690cba0c0427f8e05000e334c35083e71cb6398c34d8b7105ee0c446b5815311b11bfe11c8e5f053e013c0348e590e1e1c243f38747037a35ac17b9161042914ee13c805d22c50fd62ad81cb099109e613c81c107e909c634f827106aa2d421fac05d06ae01741fa4533800e332c4c88bab19d109e602e801300ba1c6c351853303961bfc13c88d70a760dbc6db453b86e619a432e83090d3e1a8c7018e4d23261c4c2f9893316622d1403f86070c1e2d0439f853a9267467434f817306aa24f403f8b508dff19a432e83090d4624bc1b98daf1b6637546ae82f90dfd24be6328712920308c485d48d78d521a8c14d82788e5317ac5db471b80ba1ca433486650cba1a7c35281bd0c4a1884184871b0382001c4c8919c87eb0dbc1fa473f800e199432e86a50e36333a009c0131c791ca634f86210c4a0174332865d0d4a05bc38dc64907ba1702387c0ad088a02622e2c70b013114ce02e83f50a662ee21facca11c8d0d8635486a7052e06d4135832b06c20fd4299c4ff09970dcc6e743f58d421a8c5228373050633fa1b0c6a10d4636dc6848e47033213fc4a1416f800e05bc667426ba32e38820b7c373197d017600386690cba1a7c351866700ba364c6cd8cbb1b1601b402782ab02de14fc6d3918704f211346c48cfb04fe00cc1358da1014202746ce85331b0a14bc35d81bd07ce0c246ac8d9f098e0be42578b6684d7001c65d841f0836365c1f18d9c82df362c155804f1b3601b434f86a313b618946d28d9d0b4611040b7918704fa362467d81e9046e0fd20b7cd9b13b63674220869f0c4a168c6d2914f1b16001c65d86690cca199c0b780a1015633ec6c2803d099606f42e2416f8556013c11f90b280bb001c034826b00ba334c702804f22c205bc3ac83f722be0d843bc8de31cc60f742d382371cb20fd605090c286c301740b783f71c0a395413586690cca19742f58361061235ac2de8e630b4e44da1b0c1bd0396354a0b7c05d1c0a39540038cd304d61a9c32a86650d3e1a8c4ed86211cb2398c0b78261230e09e43bc8de30b3a10ec15d841b046e27741ec85971ca105be02e8e5513b63964220869f0c4a168c7318e0522c2013c0348bcf02de0704688836082df2f3c02e816f0d3e18942d18e6313b639647028e55000e334c13586690cca199c0e783f51a1a00f426585c5835603241e781ff0049132e01e89db0d4e25fa1fac44122c2013c03480a106c308fc861416f80ba39544ed8e5908821a7c31086271cc6381413583bf00d21aa435386a3021206f40e589951b7634440b7836104c2461c13c87791bc610ec0da82bb0836066411b890086c338140278b9e80bb09ac00386690cca197402e836119ba383c74a83f5061235cc17c84cb0b7a3a4c1ee85a7102a2e2474544cb9d2a199432e869f0d460cac5a28b3f0c1e16f459e43f580ba0d8474a86a90d4e06f40e591751b863a3c35d83f5065638a48c38d17036a0664100893c87eb1a7c351820116890d8602e875904d61aa435386690cba171418483f50382132c8c381b506c20f7403480070d42331c65b8cf1197e330c658804f05f211340198199013a24e488e83fb12650d8626586a90d4e0fd40e09187036a0984334865d0b8a0c2402e86550cca1a9421d86410b7a16743788b4706c224dc17c8e130e36235a1b0c6a90d4e06d41ae836102e64672378c6a50c823a846928eb108362faa265c3f50cd219742e2830900ba1d64135870f07ba132a36fc5eb0e25132e38781c10cca197435286a3099619042de86f1065635143538e1f1b020be436f46f19c66380449785a71c610fd6334865d0b8a0c2402e826b077e0fd413091870de20f7400386a10d3e331c65b8cf1132233a417c8d568de30efc332865d0b7a1bc21fac72906562e8c1fa47299c66) (q (ReplayFast.packedGroup 6 0x337465f8cb7009e0aac03682f900ae33c422685eb199643048c3827f198632c404e80331b420fec0e38b730d7633a202bc06d009e001c35189db19c2340c22080990e121f9c3a38057043a07a40f9827d1995015e34f8c3c8027004c13180131b3601744e7853f220a36641bf84491b26363c15380071976317435486550cd2095c4ed8d9d1b4a015c6c2817b1b1200f4032815f02b2367c1748d2b0d36092c17289b480af014434f80ab0132053c384401380ba273c35486550d4219a400980571caa388c04f8e351bc60a4c174828102de13fc0e08e5e82df28bc18d8a7a813f001c66989cf0d521954334825707ea378c14c803d00ca057c0ac8e5b05d235041728e6304961a6c4da40578026074402b809f06ae05bc1b786fa82df19a4354865505d20cac1b78e4709fe05ba04fc05d139e015c1b78e2080af004c02e89cf18ba1aa4334865d00ae2dec04f826b04ae0fd413f8299007a418403281290606089c0f4916f0ea61f9c38c83f90dbe35cc8dd8401809a45c21fccd81009a30e21fac257057909ae4e7800719e20704299409f802601744e780070d52195435086690cba1a8c66582571bba027c01e906100ca359c0948159009a02d48d7917105d20c0c69d8715006e0b943f98aa115521c440b980d8813f017400389cf1996095c354826a80af004c02e89cf000e19a432e86a300ae3a4c66e8e2904ae05ec195803d20c201946b9815f1d1a46ec181869b1685015e02e8013139e3174334865d00ae0a9c04f825702f600f4830806502520564181822703d20af48ce827f22de1d4c0e087e70a920fd438c804d22810fd617a854882f7276c353843b02f509ae14c82bc82f7095c334865d02f6006c1138269837a0c0a0bdc6650caa167412b910513b61a9c334865d0cce4184032830302be056411384a307d205c601183bc813f0cac00386a90caa19a4174809f02df1a843518bbb06362aea0a7c7e70f0630f41e2409f8382264202bc9db00ba004c4e780070d4e332c7158057007e00f43a290af008234ec6ee843b1a0e389420d819b1c62165c4a64057800e273c6658257220a389c334865d0cce41840328d6702be46bc71684c9060612c48888b648027004c02b91628027015c009805702de05ec1ee805d00ae1aa40b7817102f609a41958401139e0fe435386550d4219a432e869f0cce1bac04f814f0a760ba41498085223210c40d983e700c61184250859f0205053e0b7832b0802273c35486a70caa1a84332865d0d3e199c03283e307ce16ec2cd826b0526021488c84610366156c0a784c886c3045c064426b8d4a0cac353857b22b21ca4632409f8656273c62e86650cba0d841fa822f0b76184404f826a87eb0cac332865d0d460fd42dd8d4504d72edc7264269939e09aa0bdc17100ba015c354816f139e0fe40bd826b0656100413482930bca1bc437484ca8de311042268ea08dd31a9c6b78084899701744e7805704d60cac35386a10d4610ec2658819103e0fec40b44cb80ba273c02b8269045e05c4135832b07f23174265822306de24ba2f2c6690d52195417482930cba08bc2008c5d0cca1bac2dd861109961aa435386a10cba1a7c3528667010a446421b81b300c60f941d581030b02167e05b87068997199432a859d0d4e10ec378809f813e17ac39b426980ba015c352816f139e05c4135832b080205ec35386a10cd2197434f8065099609a42c0855b03960f44181822a8997273c352826b02f61a9c350865d0d3e199c03282690b02156c264811f125e1b7c1ba8dd484d31a8434f916c82f709ac2f284cb1c8d05c602e80570d5205bc4e783f918ba1a7c882817b0c42189431385a302e209a4195840107ea08bc14986110dd2435404fc59f0df236dc04f8cfe8df302a404e8d088dd31124374461180a21db22cfc0990e0a1fcc37c859f1b6e377c684819900660a1c039459fa25e42ea200c6a70d421a8c01f803d0e8a010467a843d1286251c1fd893e87eb1a8432e869f0cce01941f384670ab609be08e84c884d338846d986111c4e02a413441718d3e188431289cf06c201bc01e81cf04de467427f84cb02e109be111811b00c905ee5d9805780ba273c00386550cca197402b817b19a6395471183f70bd609bc1ee8e530b76398c2d283e31bc616747288597191109be0bd805d00ae001c2cf8cd282f7015c02e89cf000e1954332865d0d4605ec66e8e291d2a0cac13783dd1cf216ec74985a507c637b42ce8e690b2e2f1a137c17b000e337402e80570b3d05ee02b817b00ba273c62e86a10cba1a7c333826f0b3e0f7420083e708ce0fd2383c4c90ab51bfe1e884c88b3f1a94320840184ae0b02137c9cf16f6001c32a86650d4633c4665844d0bd60cac40f859f0fea1c1c3c087d30132340c1378cdb19da0f5466b859b1986165c5e4426f889a001c1bf826f0c4e18542d28cec84df1a8c40f869f17b22f5430683c480af0174003869f13b6441431086250c4e168c02b8cd31caa36ec6368e591a22394c028837f078a1dfc3f9879108be11742b284171cb60f94728405780ba1a7c0bd86250b461884313910513b6273c62e86a100ae38a47458d131cf20a9c028844301321c1438487f30fce1e443c1845f22660f2202bc05d0d3e05ec31285a30c42189c88289db139e317413c825708020af413f86ff054e) (ReplayFast.packedGroup 6 0x1db627e817c8ed7149c35b463f8c7e1ada3acc0ff020e02ec174475789d211d485240d986f60f0a01bc03705ca03623a8c46f0e7d1d2e17b84008e8f0b1c19647458aca0772219c1ad0866020a3a1c4b302251cfe37585a08e7b105422e473787020f4a39ac5a906f60f12399c3ad20e91cbe23186488e53223c18d88f88e470e1c1c286708e4301545348400860f04c420042ff85fe198c183471b84361c6688783c48e2b44fc02c420f88a6083a389c0671b411c4602790c28e1f133c85346d980a21b62386c06b22dd182622286088a8b0aac2a2470b81662662384c06722f90d8e033836280b3012c02c40558096015202dc04b00b505de0348176842b013c10a407780ce01da03cc06700f109b6035826c82f301a40bc417d80d205f21e3c051078d0f1602883c480e7019c039440380da100a1e1c05107850f2e02883ca879301441e44219809e086210ec04f0439085e02782168437013c10d4113809a044a086c04d0219043e026810e8223013408847078fde1f82382c7ef0f491c063fb872e8df71f9c3e346f98fe61c02378c7770ee91bae3bb876a8dd31ddc39a46e78f861f02371c7c30f651b863e1879e8dbf1f0c39946db8fb61f3a36bc7db0f8916763fd859c8d9b1dbc3e546cb8ede1ee2364c76f0f551b1e3b787968d8b1edc3ec46678f6e1f2232ac7d70f6919463eb87a88c3b1f5c39e459b8fea166a308c7f50ef517963fa87428b431f94328459f8fc619422cec7dd0ca1005e37180168b371b6c00b4549809e2802085c04d021514fe01e80648a771a7c3634533868a422a28bc6730b390bb633b82ec8a2b1a7c36645138d3e1b2a19ec6a30679144634f86c48a1f1a7c36444a38cea128a265c6a10a2112a63508512894f1a8428a44a58d42143a250c6730b41101e33a84a8880b19d425243ff8cea12821fec675094d0bae33b82ea85df19dc17742e98cee0ba21a1c6a306850cfe351833e86771a8c19d43f98d42145a0a7c3f3029d001e003913c87ef19dc83543f5800e33a21afc00719c90d5e0038cdc84f3001c6674271800e332a135c007197d098e0038cb6840b001c6584201800e33b20d8c0690166065c0bb41af83621ad40d741f386960a4a0bdc17b0332065c78d417b9e82066c7b5416f809e0be48b84159826e0bdc53a414f80261a7c351836d22a6004a04fc03f18e10176231843680671fcc3904013802606ec019916300660dbc8814057816204ac0854033802605b4003803300ae08bc102825719a606ec02e4057802606ec01989cf0026070c0b680070d521954334865d00ae280c6698e551c4609c40328303057a27e414c85eb1bc60ba48a48e6307ee05946a0824b220a071c27882e51ca6397c25989a680af00cc4e78013038605b435486a10cd219743518303057a27e4113822b0532017400d801f0b464524032819302ca0b040e3807f07ce0f7c31386e102da27e48ce806d07fa015c17a81c31aee35746bd8d710156182402886d680bb00cc4e7800719ba332c02e85eb19e1026601083bc80bb01b44e7869f220a276c61e82788067004c0dd803280af053c8ce40338026070c04f816d0cd2197418489f90066280c72a8e051b7601b402b822f1bc6398c17b81eb00ba0984860877905760274100875907ee457c2d390c280bb01b47028bcf1c4642f42f5874b07ee1edc4ed870d1cb2344459c4057800e334c1388dbb1c0a05b450181c30cd2197418486a90d4e1a8435286a30cce019402b918704fa007c0c981c70372397c0ae8e5b0af6131c17b90430ac22de202bc00719a609c4032812900da05b45018e050386027c334865d061227e45e78e230bd60fdc4ed8e591a22110404c87090fce1c643a382f700ae042a019c01302da070c334865d061227e435486a70caa1a84351803304e201741748159230e09f400f81930372098c353843b0dc205ec8ce41598026070c334865d061200cc02e8159045e05bc0f9426380c61a9c32a866707c6040c1f384a082df05b44fc81c30cba199c1ee83e709921b84350869f04c611842ad826b0bd6101202ec013038619a432e8309006609c40ac875902da27e4032812906ae0984860918704fe4674160805d08c605ba02ec62700ba1b821abc013038619a432e830902b205b44fc81c305820d7c231835684e300fc138435f8d4a1904160435784c61b82138c6a90d4e1a84351916684d72f447134263a33a30d41fd827105f238042f58e1e82b3004c0e186690cba0c2401989db02b208bc10082bb218207ce00981c30cd219741848bcf0dc2199433481ff233a070c04f816d13f21a9c03683fd07fe0fec1af919905ea09c421d8437229200f413581f3217a1d2c3db86e704c60e7c01280af002e04cc69780371b5509ae1b88dae84c71c3438e8099021602c469780ab1a9d080634f861c82b3276c00981c30cd21974184816d13f21a9c34f815904c2461c21d8621233a05be0b7817b87f6466417a827082df383c10088151d250176036805c82b3004c0e186690cba0c2401986a9057a0a648a4803d00ca05941ef914e829f0fec138405d880e467404f83fd07f6466404c805d0e0a000c3f98da10f22117468d409f809a013c6b1405d81321c1438487f30fce1e4438c845d02160be47094057809e1a7c0088c3d043900ce0b689f90386001c350869f198e)))) (q (q (ReplayFast.packedGroup 6 0x99236cc2d1068a0cf21e3c37b078d08ce3e486d8842b07ac11982149bdb15540834de9864a0c6c43f4ced99da3f126f1cd7b1da604bc7634ddf8a42128a6eec6890cfe1a146524dd99af604ec0a18ec09bab03545cf4dd38d3213041824dcf8aca117a6e5c4770995371e2f88ca69b8719c43918dc18b1e00926dfc67b20961af26ddc1f504ed305e0fd827c96b705140518054873700ec2cb839a89b30d2c5ad44d589aa136426d8c169acf16ac6b34db79f9e07147d84db3890e19c26d7c6cf0d6d36ae259810c9b4f41d46d2c66b07f91b2e365871e9b43198c2664357854a447a0a7c14f06ad367e781841f1d7d36760c482d70679366e3cd84929b331e14889906d222e002c0864d978b0e145a6c9c66b0cbe13226bcc6771af11f5e3eb86ec8b870aac30945bf8b86197c2df4d918cf61af26c7c07f087d362e6c58eb903363b5a6c5c19d032e3ada3e4c015000a1f226c4c1d102c11f16236848c846b0dec3e24231846208d47784d8582763b226c0c1331d8135fe764812f1d8535ee0a28141026e3d62089c21d2196044a378c6f110092ee61a78bb89af30d3482c42539eea3ddc1298ec496b72d6c1744d778b0e17026b9c6b30531082e0f587810f0e179453586670416086418685de9ae3095c032801b044d1b6636c82169adf09f413b82d71ad70d1c19e4d6983d6359e15682169ac7040c07e852907fd1c5638a87949ac30074011847b08093576428831b108935661c1840a9aaf428c1134d5389fe05f26a7c0b50225352e058812f0afd35261c886709a8b0c8418c89b491430c944504d41872210323f9c54f0da2139c2bb84750fe6130a69dc16d065d34de69b8d3b109a034c4a94d3b819e035445f4d37911624840688ade913b22742e4889a9a670b240b9907c8343140c3d681a09a5f186434785109a5719f434e4d2988ea349634c86709a430f4c1f64d1b8a4a15f268bc67b0d39344e2c390749a231a6426145738d5a41942b983fe9a1b0b5407382ea8a0314d42804d09869e01fc14b4d0787460ed4012409980320262682c0290e251e7e3cf80589a07018c12f453b8d1e14ea67fccff1e5a105c7944cff8836107c7d4459f8b3e1b842464cfb80c6059a67cc4f7094533d630186be99e3018c0b44cd78a42139c4ce47679ea20a1c7fc46db8db61d9a3e5c4490f95334e6698cd699db3dec0cd8f4e99a7334c7b3819b1e79335e66b8fb299d3153c2bd4ce58a6a140a670cfc51fba06647a74cdd88fa129a1b1c02904ca45ec1b14cdb8e0e1ffa66bcf5d033a3cc2669c19703323c52667c1f50451332e534810a998f1d841964cc38d561a940fdc1fb03fa19c265fd04509ae14c465dc7af0f7a15a265bc085069e020a658c5ab07911d5605a8754994310342098c898a3a041a638c2ab222d31b611a81eb040d319e07782ee827304e40884c658abe151a62ecc5d0abe15947f44c5da066158c7f34c598d061afa127c02117a611ec07f423984723bcc11e90008473094411c824f1ddd1fe63fc87e8987b0f3401248d788fa235a61cc41b082e3c5a61ac5830b0a2dfa5f5cf1f02723c1a505ca0b0a051f1e22187c707912f9e2db822c97b302c405a8f088eab01343aa4bd38b1a2f4634b8670979f11442d283c4977b43e40884bbb859e0d341754bb98a5601fc0dc4bb788da13442474bb58b0616725cfc46d173d2ece29b8bada2ba2eae2b48ba38dce200a5cfc4d122ba123c3ce87fe973b0d648474b9b8bae1a725cbc5210d6d2e3629083fe820f11f42654101820e00640804b8986a245725bdc7010f792dce83a839509192db6335907496d311dc8524b6788ee0ffa5aec65f0a2d2d6e336907496a313cc5a5c6d3168f119c4fc89da968b14d42b44b418a3611dc2514b3f8a6e45743f7c3710ad11f963f787e4967b0eac1fe4b3988ee0ff240bc07f102d2cde16882ea96631a642664a7b859e259a53ac699060529161d88a2f88ea1012501c1bd02cd28061d884068fdf26543f749f9838215da4edc6d31a912736031816a933b11d42514999859e0bb24cac3ad0941264627983fe92ff0edc83a49678d32047c181496386aa0cc24a6c51f11ad250e278893f80c60fc249ec58920e924de16787a492671a6408f892f89e2131a487c699023e13ac26348d78312132a41dc3b120e920ce2c5802490571abc32048238086020a282c5350a09207e84887b09037162c2c4802490331374247848d01960e5440bc1b9087e074422a856a902b11dc25247fb868e1ada3fbc0f905d51fd606a81a28fe70f541ff47ef904617cc41d433386661f9e3b0872c8fcb20cc2f8883a8fc70b1c19947e181f20bba3eec1d703411f6e23785068fb3013c3c3911314d6445c00682168faf01b422686f88fa7147425347cf881e104c1c190648f970dfc3e4c3c50f8f2f1402c47c5805e0f145e28264813b0274771809b1e810276051809d1d791f0e01e80828f8318f430f457f85ea042a2bcc57f0d5a15e23dcc2f9021501de0508035084601da3dbc69b0bc11ed625781128f6714a435b47ab87a60faa3d4c38d071619c2393c06b054e1c9a3d2c34d05d11e7e487821682df0be40b790cb04291e5e39f832c8f1b00b402d478b839205923c1c3e702c91dfe47f831b12151dee16782e88ef30dc47db477786e23e6a3bacef706e23b8a3b7c02904c9) (ReplayFast.packedGroup 6 0x147421f8175075a3904357829b03760aec71d8981198717c418b89e89303255460d89ed1852075c10185d71fa905d60ba851d087e0eb44ae892b03860e54286816d0d4206ec6618d431a321b5434889811a8e00d469e4d47806a38d268cc3950d5e0a6c15d8d470be23464693803519d221326a3c3951a32349c01a8ce9109d350e3558c16998706ec0e2850d1986198c709826121b2070c357816d0d9e0a6c15d8d430be22afc4908b19163626b426e835503ae38846db82371fad350e561892516522c544d88b2703ae0d542eb8fe09987330c13e4d2782ca0f940b04d19899e137426f816511da17c447c46e981aa124c843819e82eb09cc0c8851d087e10241d78024806b03543744031831e2574018803502e925265a98313183d05d621381c50a1a118c289862102ea197c83a8e4082eb144c86c81c302ea06ec68c8e4120ea19b418489489a332b94574891915c62b64303853703ae3fb201ac18f12ba00c4495818d006924c606a893096f724a44c4c313122922e60ec8844806b109c0e2850d0a3a1024350841508c606ec01a86530cbe1adc14690751c26346445c493183ae15ac5bd819e91730c6c6e38c96806b0714289827f0942070c0ba862121b207147098981006a2d5c4988c4d131100d60e18175038a0f4c60b8035131203540eb8d2c806b436432d8309208e22e449883e7006a035469e417582ea1332289c5130a1e1a3c30f4d199312341606a81d71eca0dbc7b349319262313606a81d71edd2d5e1ed85be931334f42fb8972930313742688c450be2313a01accf31a4e013401a495d803609f2018c18d0a3a10fc1d6803092932d5c2f78c29061a2d52498c989129225741aa8537205524ae05c8104917326046268b8f19522f5406a835d173d1c4e593863786262ac203ccab306262caa018c18d0a3a10fc0c786a1082a00c414680790e5e3902129c4d7117101e620481bb00f21cbc1298d3d1c69094e129801f04f9094e06a8395038605b4082802503ea1c4c31b84dd09be134412984c50f4331442fb8c4484a70f6412d816310d223b410182528e27133c374c4930f421ba4066c1d7033d01e63978e12806307140e1827f0d6e196c329892b00f209f400f81f5020a0c240dd8d051a3200c4389819d12ae0c344984079838a070c13f827d003e07d408281bb1a0a346401880d301aa033438480790dfa43d46a186c307ae0f9466c8ce71b5632d26a1ce111cae1ee46ba492b838a1adc329850f04fe194c32d81c5038609f400f81f5020a0c240dd8d191a0a00c4389819d1256245c48a835d1cae158c72e47139b8a37346dc8d5b1b5a0284222804d05561c4a69ec5ef0be225d268ccd511a9a158c6964d059a32347c2b18cfc9967374475485631d3900d66a88d3f1a8634d46a38cb3006a0aac227809b0e250dce6a88d4d1a7e34d4659844501420aac682418d8a1a05b428e84090d420984037828f085a10a4148807d031a0dcc355818f034641d432f8c168db71b6c2f641a3866638dc0d18d3d0fea1cb42f887610fc62efa63bc5ef0be231da1b9c6a10d6e19cc0c7833306e638de60785f118250dce0b6867304c2068c1b980d51a7b17c44b44373838a09f400f81bb020a34b469f83731a79068e4b581a317810cce58385f116150636037818d1c6e12841994b5796ae0c34616433382da098471d8e470be2254c1998ba49c83307472046c38d86157c2b28dcc9c8f2ea44aa8333858e0ccc3ee4c1d8bde17c460e4e41984e38f62fb8c1a9c772b7c2f88ae29c6f0644718c27300490636250818c8c6f3dbc7c485631f1916ce449831310f9063614785b3031a09fc0e281051c62070c0dd802503ea38dc2f785f10c6e25d271bce350c6f03540eb89011eda18dc7b24e3592e617dc4c04e31838a09fc31381c3037600940fa8e310be22404719c31b12ed38c64808e2f8636260a480c0d503ae3db47b88f591eca3d8c7b08f67088a013415080ad1201068e06a82c70666068a712c31b1c37329c2fb8c928b67143435085b3003e064413e4c5d899e386c2af856518ba122c7b84e1b9c3640c42b08fe49c4338a4717867b0d0219e41848ab68b670a3c2d98e251c42191436a4e2f9c521a743f587631c5a17c455f8963163538b65618963165138ae5619049156138a658c85f1164d389e26e84d115ed38963238e129c3f0c4c55b46c39b92158c75145b385220a3c0e28e1f0d56388431285b30d85351619189b08b6700940fd85b30d2a1a5c27d83eb00c635142f88e23964e26c418a8ab09c431b3c7094e1f8d6e194c287914a9c37122c7c585611ed9385e26e84df1125384e7098b150bde2c5a709c5f70be22c926a2caad135a0c5458c46c38d5600940fd86c30c4a16cc1f4423d814e373a0acc23d02b134a623e893298e3013c6384c65888a31923e3c0a70f8d05be155816e8e1f04243874ce9864a3512658c6751a5131b60168c6c98c71144658470d8da233a2385c6d318c50a9e153870c8c1302ac304413d827a1c2a384c0290e11264629089909b1f14ac6c747f38d221fca46bc51f11ad015e02680569bef0b446fb4d2f8d9e34ba219c0430865383e1c183fc9c1b16ac1194e0983123816265866f20e1380e034806b0fc5380616b83009bff13a41ff4dfb89e213126fbc345067537c633685c08b8704c42e147c994d2)) (q (ReplayFast.packedGroup 6 0xb1e5718ba9180a308c16387470d121d9438385830a2e306a173c0310a1a1474265866b0cc21964235810705ce0cb419987cd0a2e1cfe3e886d30be2351c4a2819f21b20984268853712e625ec06a85bd0e7d25ee18d8b9f12eb0d545e549738d0a180c31286bd0b821ffc1df87050969251618d8c448e7f25e44a283550e7d0cce19989749293345c34e867f15f10cce3e886d30a2e0cca3e8c51d0d421adc2f6c28d0e5d0cce2f88b1b06662afc4908aef0a6e13441aa81d717590cb6286851d099619ac330865908d6041c35083f30bda0cb43e6c73316c51d7e18d8bca865b09843678d2f0d6e143c288828d06a2180c36e87330be21b6c39f80d50ebe0c6c5db832d17951d7e5df862b18e51cfe4a2862b12e11b6e5d78c3f0e8e161436d462b858e1d1c2c286890e7d17b61f986a10a3a041c265846b0cb2198433589750d9e34bc35b8511051a0a4430186dd0e66098419985f112422bbc58981d709a216142f687cd0fa21e74373848d0ad60e5422a843e85cf00c4286851d099619ac08382610c560b9c3f182cd0ebd251e37087f11a2d0b3636986e912920b341aa87470dd620148ae818c8fc718ac335851d0d421ccc32c86b7051a1cbc7124797821212da173c62b0cd6198423582e70da2415414686dd0ebd0b9e17386cf0ebd0b9e130850f0a220d44173875f8e663892173c6190e660b9a196c799058e331a173c2e7065a1d7c06a831b176e2f5c6498c9f0f320b1c3448bb48ebf251c4b9879712f50cb65e08c7d0f2e31d2173cc4112b62ec406a82c7065a1d943af879d05ce16642484797858e1a242c187968c5719ac56189250fc618ac5858b930da625d25c9c66b172518ae57984d116522bcc29b835503ae2eac31547e38cd6198423587e29727415414686dd12e91f8e57987e30d9e25d63998e128fc7143c28887e30a2e384a3f1c619163a1a243998261162a160c1b58ac31c562ac43b282c90e0d143628e84cb090a19bc3358659020e1a841a382731ad61adc28687e30da610244ba80250bc62d8e18d89818be226024bac0250bc638924a4c31b189d1f8e1398949081225d45b187e318392d8e61380250bc638f24bac949182a0d442048b630fc617c463b8b93193203542f7897499332e7c64c4b938be217bc6214b63804a178c5b1836506162dda5b1c3511c6a03541b28b63173e0c2c5c94c1586ce102460a87e30be2321e18d8c7f86162e0a60ac31b17ab0c2c5c849498d9e10241a880250bc60d9459685f112922f0e0cf8d47063625dc6ea8c44965b2c7c614831316a92c7e374818d158b0c6c5624b0d862624e2562c9831baa313a374c31b1955143628e84cb04e61214335850d08121ba23f1c5e300491ba601285e31c2518ae594915d15e51436350851d099619641a386b70cde35ac13984850cd6041c20486d30d9e143420485f1004a0d942f1862996320c4c55645e3877241d2286c351161624945718b2915e600940df81d7173e14dc03e8fbb03363d12018c16d006205d435586d30da218840c781c312ba0714495862b0c5217bc0b68621038607144ae892b0c52143435086e9182e178c18d8c2c8bc7098418d867917b6261c16387e306aa03543b28f7f0bc6183c3838ca3061611b434b869516c91ba618d8cac8c53436459686e912620c6c4c18bd701aa0d547bf86291ef91ba618d8ca68c570984709862b0bde098456245138636325a0cfc31b193505d6586818f12ba24ac350851d038643640cf81c50a26188458f86b7052214343748c170cbe0bfc0ba85ef0be22ef61858b808dd314740e190d9033e07145de865f05fe05b40ba86e8977b1a8428e81c321b2067c0e285130c422c7c2868c1696c70c2c5b146e9977a38d471e84610aee15f421f84cf03a20e543744bbd86162e3a0bad075084e05d2596c30b05fe2e4a58fc65b0ca60c243398b1f0be234f464c8bbd01aa307258fc6731c6a2c7c5968bbd01aa38f25decd511a7e1aec6aa4b2d97aa2e3c613835d01aa34fa58fcc950bee32a2586c51d033e2c32562cb2d16562b141aa867b06621bac40286bf0c1e365c58f4b0d9c262ef40ba462b95862ca47168b2506aa1bac402862b12db365c58e462b8c1a3162289c51d0a26067e2328175837615f2018c16d006205d40c781c321b207140cf831b06160bfc5bc419f833e2c2c31585ef161918ae5858abd04c21b3c5888b0f06aa19ec19886eb100a1afc3078d971611067e199818d0be2351a0c6c31b190105d6018818d02da1474350818f12ba071449581750ce61adc1468dad1b6e1cbc13086210c562f0c3f187690dbe17bc4b68c15190e03541aa819f06ea3de25e1c5ef178518ae609896b19062f0463f80d506aa3de43158f7e9b6f143c32f87329b5b2c2c2f78b0d0c922ef621384a082eb071428e86a102ea118c5de4d47863631e20bac33302ea2ef663b8bbc82eb10fc4ae892b21b2070c20a827f0e5e06ec14682bb0d6e349c032817522d617c469b4bbd98ea17dc63f4373809a2ef2186c0d301aa212a0baccf31a6a013c1b94031831a00c418681c502ea109c2318d130c3e1b5428a865f20e90c360c781c5061a05d26a1c5f11a330c6c60f4931863630a2186c4631c821154709893121b2070c2f885ef192e0c3417f8b80993317bc64c493182da38d470d84dd126126062f78c9682eb) (q (ReplayFast.packedGroup 6 0x383e01280fd1c1d38ce18c88ec9c5b36e4716464b8c961b02716c5270756118c21f807d1c5736dc711c0210825213e0eb884e9c4315a483b869c967b09cc6dc8dd508f636e46ea8b3c9c2314dc6174dfb8636324a6eac01d0825371e0dd857a967b149c59e4db988ee149c26581830a4e11dc265818f12ba2cf66db80b9167936de29383ab214a0ff427b80fc9b5b0c5c512403186462692013c031004e3172513c317144d009e01380310c8d36861898b8098bf17c462f4d55863223f26a3c31316fd191e295834f00fe191a69ec1e51a0b0c6447c4cc788fe0092615c11f1bf5140618d846f07e6320465585350a021ec437187af0f3a200c3de8b9d172230ac2b4848f03a2032c5dc4c2b899e137c26888f91856313a323c413004200740c0864699870c4c5524ca986262aa2323c1b70c8e06d2562c46515890b9e351807f069e14ac20983831b1e18ec35b81810cb60b9c0da4c839906326683a83910825205e580881715c5320e1d38412963f0c94445481988de14ac58f87b10f5e1e743de881893570794192888e902f2c9c594834f0a562c2c4d584dd163e207c1ca87af01961ef440b40278062009c62e4c7d882631ee1c8838320e907f613e81fd0a2d31ae34b830098bb09f462ac023082530c624080249857047c2624c278b9a34aa611c6950b75009e4ca8026983b0eb46894c158c1a17348564c1383860c0a605c359156130261858b94975f0d9c5ea4027804e2ed25b1c5ef16c62eba5dfc4610aed207e58f846f09ba207a5dace1316c638925d7c5f1162d2eb6116825c97370d941814159855605625bdc31714292c7e2378500961b12043384ac58da619024d5cb0116162c9c594846f09ba1404841848c92f726ac1918b0e920312040918b308cf30c6c63540278062104c1c883830cf2009c15d907512022b141b2897a958b09cc6b7897b976217c41858317138125962098383051e2562013c03108260e0c1c89075004d256e0df81bd1b4235aa4acc463087d251635183690ec9009e1a382730062104c33c838f17ee0fcc14d806f085210bc288802703a206fc0de8d6b1ade198c266891b0dd217c46a3862b8be225646048c1f197e18aa374c931031a06960d2895a804f0fcc0188bf708260e3c1c883830042007408286790d460d1c14d8429085e144420a895506a20cd41b483650392166401385f11a8e34643138bb5177e411c2da8644804f06344988627082a2ebc37480270e8f2c344c1402781aa075c0138b9f1ee2411c29a8695186116662cc8bad0ce21d1c5bd894503ae17c434a8afd1636189458985350c1e3fb22cccb01124a2c2c58a8b290a6a075c7e985991fd1255613983470d4635bc3b281cf12c225542f88965181e31ec63c8b7506b20c945e1811d11b925965cd8953181230844bd8b5292ab25546098c8119062ddc1ac8325163e04744704955958a30ac5aa8c0b12f625524b0c9610c5317c43144961960224945858ab112f62ca2288c3470d461b4c3e686b7037e14424acc5f1034a25844bb8cbf12b1069606a81a50e621e745db831b06162d924adc965130632fc4ad491b9782246c4a2891e92372f044a2891d125232fc48d4bc196022c2c5938cbf15e52efe719802781aa075c7b88f691eca3d8c7b6844500a20a7c0568026976b13345e14bb1862e0c6c5104baf8ce22eb6355872e973734147194ac59a0a38ba480c7330be22c643e8c32313591eb619188fe8cf300c4209838307221a8c1f9816d06720cdc0dd87ad051e0aec4809075062a118c01ad0750cf2330c33c8021003a04142f88035140e0c7463c4035806a38ca33cc021003a04144988e2f031a00d662e80d503ae00d40668f611ee6165c3e8431580420074082838307220e3c1f98463087e1ac43388679062a2eb4562891d1232247c4948921173623fa5d6cae316022c2c4d88b15164e2e6e3ed8c5d20fe2e6a18ac6930d22388c4a2892911fe0c5448a4ba98c4a19023d6c0310f5a25ca5c9d0810f7525ce209838308c625ca562c9450be21a6457e8b1b160e2ab44bdc53503ae0d647ef49458be22bf45838b19128a2bba4b9c43f0d5a19224a2c1d7197d24e619189aa920311943e747ad8062104c01081bb03860cdc19c816d003a04141c18391071e0d1c35183f304fe01bc214842f20ea06843b287cd0f5a14162f887dd1842303c4a9850518111f763e887f51c651f4639690810fb60c6c63047cd8da615f23d6c7650e5e1aac33887cd181625546098c2b0a0b1f743d685048f9b189c322862517a616d434a86e90f9a25ac49c835915891f363fa89010e5a315484087da8ecb1b3c28786530d6d068639786cf0da61d9471d85f115fa2c6c49081a1160d1d965718b01124a2c2c59481a188de075c29a81a08e8f17c458345118cb635aa018c51d0a2200c236dc5f11795144603f851103060d3c36d47339a8a2c9a383c1830a2201fc1a7851d0db706dc0da84cb017a2574323c1df0205144603f834f0a3a06240da84cb0cde0b9e0df8d6a806300c417383338a3a132c335833312621ccc6a142c787e60b1c19985110a2e350a315c5f118051446350851d04c22ea46158c0506aa1d1c34286eb100a457435f8c130c061b4c2328647051a1ada163c2610d9e34bc287851106a2180c16383330be2145c5d286db0c563062199c7331c75) (ReplayFast.packedGroup 6 0x2252420c2bb0e150b9e01386d30116103c232803505ce1902013c08b18fa009a3f7c7bd0fde426a3eec60f0d061af2315c08b190507f611187dc804f009c412831b1081009e0fe862b063600d40138d09057617c45bd481980c60fba0fecc0b03fa20642f88b1890330d1c04583f3006a009c03f8d090576317440c893898bb0c8c4d44c0b981618ac01a80270636342415d8a26981717c458d4bed864626da4b9c08b18fa25ca5dac465081d25ce4b98bb5106b255441a4bc38bfe28ca5dac08b032a00d42074b6389ba2dd24b9c08b18fa25cc0ca8b2d006a21024b9c31b12e52cb6045840e9063148c418497b8cc619b42dd4973832a022c207803512cb31f4412496189663c824aec6670f0d256e29b86bc90670c6c49d43b98942145c1dc8832867717c4531408b86762654045483d8d2e0c12045c08b106e20f44aac31b192624c62ff8a9892371a6408f84c6907b022c41e8840901b17d440648418be220fe2fa8a8c907b022c41cc31b106f209441aca330bfe2c52418c4650aed20be0eb81d3111120b6301882788c61902412c5f10bea28c2410c5f115bd207e1858b7e901b0c2c51d47658e7e1d9219dc33b011620343b2481d871e3522409c6b5020d203619d880c901f17cc2fa8a5a901b022c39f480989a6137461b48078bea17cc51547f599ea19023f1c4670c811f7634b8e008ecb1d942ff85fd14ad1d96544860117d91d1e54c860117f51cfe2f985f10bea294a383ca330c022b4a0d0c70703422b9a383c31b19851ba62e48d2a8c8f088c2e0462b863617b20c6c97b06360632314c2bb052517b62f985f117e1166618d86368a230c2c5a7450d8be60c4c55145058be62b2a217c2bb04be10ae3e1829a87330c5c4f1433f87061032163c3231345022e163808b067731ec20643399a0e41d219ac3670d26143a199cacf0be62c52196c2bb0c910c5629b9092858f0b1c04583150be20c6c2fe8bfa862b0b1c0458dfb063617cc5f842c781160b1a186c3970f890b366058b28858f07f458a82978bfa2b4a146c3890819098626b8c0e83fb17cc2f88ace834b0fa402083ee81170d1c28e80271c1200d601a808b18f906861858b58831b0c5c506417586162dc2037c9b5061e2ad201ac027068e00d42178298806b009c1a3803508ca07f43e64035806a05d471d4035804e0d1c0458413070600d421f806f071e25145fb83f3034206940c641fd837606fc19f4035885235cc01a41a5834a0d440e281c920e2198c26685f1178506961a3833f02da17c43ee418d804e0d1c0d1808b0319068e16b836506750636209838f068e25145fb818d06a207140e490710cc61334596418d868e104c1c1838f17ee0fcc19d833f0cb6198c0e18035099a10fc0c6806f034a075c3a341a18116009c0d083650c521c4a0d0c347128a0cec19f82d7037625820bacd43126102560e2833a806b0d1c35180348117009c1a3851d031e381201ac4290c7e0a5a013c03518ba00d43238026806b1c1c013c027006a3172013c027006a07f2013c08b004e00d404a84630341025603480671026202441388210fea1f9c701408b804e022c04a851d0da605d426585ed20a9022e013808b012b02540d0c5f10bde20da04ac83d0bee20d2045c027006a147404580950996041c23586590cc219ac16381a10e7e0a320d0c46b0cb219ac33082c7004e098440982cd0fc50256130806900ce068c4ae892b037607140d0828d012a17c441240958be2201c41c809510390a362f8880e834321044098809104e208404ac1d701aa0d547b3408b8a3a00d4367808b099637b4199832d0fc5022e350851d0d9e07143b2828d0c9100d601380350116025423281a0812b009c04a81a1006a148c2884095804e02540d0cb63062a204a04ac0350a4606ec3e64035806a022e2868c7c806b00d42318bb4806b2ed401a850d17ee009c31381a10116003c000809500d2019c20a842f08563cd479b8f3b1e6611743ca9113227e1df41e18399095a12cc79c8f27066a04040f38f091e5e158c186880c866b022c000806900ce04a40ab82651d6d068601a850d068e1a8c013806900ce0fcc4b28413071e0e441c1894503420cd40df83650a0a166218ac31b107d06862098021003a04144aa82731ade104c1c78bf700ce0fcc0e8895b12361ba42f8862b105d00d65da850d1c460684217850d0376375419b833904e61a8c0138069004a25cc15d8391085610bc1f98035062906862868337068e1a8c013806900ce0fcc3b28413070610fc14781a10a0b1414418882d10822024413883f01aa207a286c18f0a191fee35187fa9783075c0e988dc967b36e462e85739b723754293834704e62cf403f8e0f175e104c1c890751b722cf42938dd5068e09cc03f8e0f175e363c23d86750d461adc2b983f30eae118c0c081b503a22f044c085f10bde31dc62f8cbf18852f067128bc09c1f11ec1ff84a3070636de0728024975f0e0c24f8025030a06da59ecdb904e62cf41db8dd508f6149c1ff84f71c46383a59ecb3d04e636e46ea847b1c5a2d8a59ec2731b722cf42798e3c967b38dc3ab8b3d04e636e46ea847b0a4e19d435183470d6e0fcc72086d509ee36dc72382df1ad60c6c5d74e479616249444781d5178139061398db91c7b375423d90a49c6f09cc6dc8dd508f638b271ac32511d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x263c102464d8c9a1b02734c1c7039a0cf2732c6af0c8528de1ac8355146d398e1aa832e956f0d4c55b4d2588fa34924c7d0c1131e0a0c1384e5f8706009272ec0b102191ce639c80129cb719bc1754e239bba388a606c2291ae52e665ee83531731298e204843690b70cac42d41878a3e12140c3840d094d1cce5318733181939660728185175d395e34b8e4d0ce11d261ac87489cab0c5c4fe4031863600c2586c6991619262e18d898a9ca7145c33682e881c7038c0124e5185a60b540124e4d85b20b6c0124e4b86362082723d18f060930ce29b8c3293430c6c19189a09c83060c2ad4d0d9a1a0bac169802497db069c05f81608307060c0ef81b2944f2fb418d8a269c7b341c71dc69909020b6c3384e1f8236058a075c0eb05dd35566aa8939863624e2469c36f06e23f6a464c3531159231e46388d30a7a2322468c8db0a62234262ece1f19d2317242bcce90646215a71bce37061e0c444344e3791460c844e34859864a0c4c19188589c5f27bc18b8ae69c5b0d641aa8b429c570494598423984720954128823f1dd5312e05d80bd0ce12fb65f68b2e952f19f4625406f933e2a5c0374c05869e01fc14c499f8636267a466c31b1459230e46184d309c22332461cc0509b6230a714c3cd07dd389626481cb098516ce19285b29c471a0c6244e1f99d2224a6aacd55165d38460f285809c1f07842c0450d86361432704c31b14551fd633d87fd0fe93816192886e98ab0c4c51c4a0b8d2e16f235ec4f913b50da6342853d08e2282c35e418186920da40c0833c94c711bc2388c06904b209462a8a6319260fdc173483f86362c6a412ce05107e315453185f5064a21d418d9099104923be19288ee9c0b298c62a883f07ee3462701c8091c03135c601483f98aa298c41f4dff8812009267cc0ed19f137ee18c88e29b8316346e0405d875601726ecc95900491e9e3d384b698ab31546ec4de3a11a2b8a6ecc3f7178717c45e1486b864a21aa6dbc06304b9315618d8db6965b2cb462a4dd589d226726e1c31b1c3d36e618d8ae89b6f298c6d7ccc319e9369e597830b173135ce34c909e9adf11fc5e94d4986362c1a6a1c32511b934f61898a3a9a330c4c18d8aac9a130c6c56f4cf5951a17d46494ca9863632a2604cc09165533960e68d2e8a23144456b417582ea2c0a51fc313147d330e2ff85f1153128262e485d7141132fe18d8adc867717fc19d4c9989c2134c4644bab97561b020d1c1a30bde17d42f88a8a8de31bc41bb48c78a6a14dc4634bf986922fe252bc3ab14ad2cf640e84128f531ea41e94a63967a298a641c5f317fd2cf61a482d119062cf428b4c9188fe19c25f4c53508de0b4426e8c7f0f621ffc5f4909b02da0d4436c4c7f8f3a31fc2474c8381ea0baa63fc0cb05d506de02281b698fb199c2ef4bdf875a10da531c9950e0e265418d8746949f1a5c1e885c0900f201c30085f314c5201e5ef85f5149d1c1e403870698f711bc2814bd18ce6161c5e84be988de3392528cbe90be617d45284be997d218045404b3d8b16162459e4c77874e41d24cfc3130646267a62fc16b0b6637646f14c5d862e21a22d9cb2d0b65315644983111569302e192888497fb18842dd4bf985a21fda575caeb160a14c457c4aeb8a6e14d45754bd5864a22225d8cbb11112136c5764bb189c6135c4424baf86920cf40df81b297130b7c19e4b3d86920b7c012818504ed0b7e16e82df00492cb618d830b0632228a54bc30b062e271a544c6731b5d297654485f30bea2972544ca9b0c022ff24b2c4751bfd141628285f30bea17bc52c480f8a52369c07b89648a0314042fa85ef15391d1e407874692cb259483a4a578a5203b427b840693571a5c11185870b792596294866b0b1616246db83fc862b134418a4955887e15ce88c83ea8a0b14142fc85fb14ad14165fc8601152d140665385fb1531068e0d185fb0bee2a220d1cc910bfe2a5a013c501081e1414013896503462c9c58a85ff14660d1c2b941a38a0a009c4aa834706362cf40d18bd492ab2594282895492e7182c5c445738ae6068c31b49658a0231f241ac5351c2118ae29b8c3e8a0b14043158505082231ec2f6462b8a0a140441a80270c5638a24acc697128b163c33848358be214042828027106a15cc1a381a318fa31fa498c53d0a6a30ea41ac5050a0231f441f45058a0214142074817864a2232282c50118aa009c2808527102e375441a807f0a0a256241ac0270a02375423d8e2a90430c8c4d3427784ee41c240bc31b0a022592406c06307d518ae1db8c988a0b0d245d78e0e8a03009c23b851b031e132a045c58b0a2d00d634b8dc2804f009c01a8c29006a009c18d8ae2806b022c01a862b18f6104201ac5f100690cd615d829a806b009c68c8027006a18ac28240359042009e0458c7d004e1b3c19a8501165a00d43898dfb1262009c28086cf066a1662399c46d18651406280808b18f9140601386cf066a2cb401a88250be2203201ac347006a2512013c973004e14040458bb50da61ccc59389831a7a346a399c08b176a1b4c18d89251356346a280c0270116140463e88348cf32ec439945018116103c04583f3004e25cc605881717ee140433c4c0b9c5e24925bdcc9305cf0c6c58a40358a5600d2013c2e7004e022c596852308ca1f3420987cf003a07840404939864a) (ReplayFast.packedGroup 6 0x2302504c21f13f719dc596497d899e2c84329865b0cb208b409284c7039a29d24abc6750cee2b9c46280cf12ad237e26e84e111bd24264ab80d3125123d633988f501a623ec2e388ec920717f45a7426f90ba060c26786530cb209bc434c11d098d09be1378063019613040b3426f8ca61964137485d8306133c06586750cee1a6c57b8c0701a60354467895f00c617560ef816a8b971ac43558b468307133c35886730cee21a4468885d0306269c4fe89f501aa13742e9890313e625f44fd4183899e032c35886730d6619dc4848af7188a03542e585d512be31246288ea118a6282461d8be303be3904361818312623a625f1c46317c619cc2fe8c4494131ac44bec4671c1d242626786b10ce61aac26e85d90bae30dc5a38c4290bb2344484885c91a319d44688c06921319cc33b890915ee034c46749098bae239627088ca90bb19d442e89e509c227f2434c4cf0ce623944be886909ba13844848a0910c217245908862921323943398677121203544d68b210b9226ba484c673120e1724590890894131ac43558f751c2219cc5038f7f14113dd63398f7f0b9e119c5048a0690d325f426788e5019619dc4da80d301aa21a47ba890a984b17f44f1497d899e239461285cb0bae25f459088f49f13034c47d4b218ca60f4432c8e2491eb19dc47a80d316413de633986530cb23de24bec8e50b96175c4be4f799ef2173a4bec0cb0cee3dfc59080d512fa3dd63298659023a077c7ba84c69eff194c32c8f7987a209ba612cc250ce619dc7bbc31716313dd60e38f44984b17447ba8c250ba219cc33a83d10aa225ba612c4cf0d6219cc355867507a225bc61285769eeb196432984cf1c493096339867512de119c2e748e58ce6194c33a86591eee309460f85d111ca3892612c6530cea19642e585d71eea30927bbc6730ca619d432c89e913de17244f58f7587a23892472c6730cea0f4460c48d18ce619d460185d713c9231e46388d111c93dce34b8308915f13a4263487390e601c445747b38cea0d3c3d94f71989600923e9c7d31edb071c2524f6b808602227b4c527076e0ffa586cb0d00493d9e34885590a1d3d9623a8699023e13223d3c6850f4e1b027b1c46d0d0a457429b84d10f4d3d8627a84069ebb00f404247398e720e0c009490f88ea243a7acccd70a42139c02383fe9e7f14a41fe42f385e63cfa7a2c6b30d6206ca423c8510626211a7a0c67705d61aa43384f3f8556086a38dc5a905561c6a706c4511c193236143841f14a9322e29384069437286c0cd81971e7d286e799819d1f691c6678b8f0f1e3211440f5837b0e31173e50d85cf142a28942e38a1c9437322c50d8a130b9a283a50dc5c90ba6286a645c5d10bae176464545cf9e82325c2e78c8c9e83172c2ea8ca29da704cc0a281491da53cf605a810c83f707ec13a4f3ba1ea15fa6efc4f31bbd3ce6164832e9b0304fc0e88d7b1b013cde44488850a6e22523a2c0ab0e893cd60fa82269e630b9409f819d10893cbe01f810292df31cc60c84dd19191f661c483d28e23169c6b4874d0d9a1772105c5a904160f1200ac7d9078a003c00a871090a7214c4b781d311c9214e0ec81d710a518562fd85f50c2935066a084a7067e41d2796c0b7024d3ca6189831b15453c9e065816a9e07047c0b44e099c9a35ca52aca5b14aa382262ac44108b9295652d8a5518a93bde72880251c0b037c1754a5594b6295477b8e0494ab263452d85d11e0629524a3c46d09a6251c2474f038bae365c5294ef794b60b3c1c38a530b9229546dbc2231b6d0e1e045905f0a2e0bb41c3804701be0092779c0f9177535063358d41094d297e3378663098d21c652f887309ba21c262cca67150a137c43d4a5f89c6138452f42798cee09e2400c60321591b5e62c86d7100131ae1678c6a9de3411c12c4eefa10a140a634c0ad18d13bae1be803b002d3b5e02591449c4700ac0598197014605e471182649d93105c1cd40d9889e0362763c44309620362224c44906fe0f0a762c429010600742054dcb8a36372a3e5c09b0f953b0e04d80290e4134ee1648d3a88e702c423984b69d830d2419e4cf98a5233e275fc08305353ade3f58eb18f361f125dac697186619b418447cf976a1f3a756c5b704513a1e1a590948e1f0744387412b82563972075c34d01d50176293805c95131a7c5444b37868a2cda5b3c51b16cd1fce29087f290171a84743880b17ee004a127c023049d083e157820e8417092c1054d99809a435a6b3c04d1b311c662d587191acd1d5603487549747159c5d186c09d570aec12f4ea786960ba2750cce50a753a6e1a586b6913f0c9444f4e958da21a7c35b4e9388de0344247908721393a3e0eb85689907018c08f84f102cd2fee6418ca70bf22fea641c5ef19051fe63fc8d169d1b14d48474e0f8da6383a745c1231b252c367268b0c9d071a645964e7f822e0c1273ec11f123619bc53a4e798e4a43d46a743a98b120ea483a48d391a640441ba8fdc965b16cc5964e77837e004a738c5171cb319b432f83029c47436c3774ddd8cf6388a2dac5b50ce1315e297857a912f0d5444b4c338d2e170216fc2df0a5239640124931926230cc62b4c91881e004a5c4c025030a2e2262ec69919212f4e0c28a9781ba0d824c7cddd152d215e62e831b10ad0e661cc8ad684f30b3c5e9420584f2)) (q (ReplayFast.packedGroup 6 0x15f4673856313b719dc0c649cd89a62c3a4d3c4450042006433986750c12117420a8083077a33f42118dbc92af196c32c81cb1641251632d8659037a06ec0644905a27e05060a082648e071c0c22e48f5999e0a62446c45314ed10a6214828c90bf0bc40374843860a01ba013ce69004d063e0c786d8812b02541a0482183c615e23f1c1e30af51f4e3e981d903a624123e9c85f03ae210a3e3c47109691ec66bd8d811afd1e860eb909c8c8f0ec4250463588da134c247463389e6276a2e3c3b112c9139e03283f089831b4c3f144bd8cc637c222bcf0d0b2e3c5a1dbc47509ce1322196c2230b8219b4180426f88fa0fe2134c6af06590956070811909d6059a0cbc527076e36944bf41838d3e1a3c4a2412b89061f4a06bc18306360954065812b03060c5c0cb80d704de03541348f4505ca36a41b881c51bc109be33a8677180e115c71742698196130422b890a81af04ac12a80d70ce609bc2788c45104217dc628419783060c2c0958255019619dc5b2826900dd060e09582550cee065c0c18af688af194c32d909f023e095c0b0426f9c860dd46e44183819619dc0c1826989e227320cbc12b04aa032c0cb816b09e204ac12a80cb032e0584189867702362a9a0cbc32300c6032c33b89a7030701bc08f84f102c904ae134832504d20c6c33b825510ae09a431a812b0a5e115a095c255025619dc137826910ae18d40c180d7032e1fe444388950aaa37341ba8e4484df0dc41b78db4832f09a412a86b30cee215c31a86751106035c06586b108de09bc3d8850302da06cc42281971ba109be33b8a0310ae1fb4374826e88af1aac33b86b10b8d04ae33b885708ae09a411786330c6a00ac33b888504aa035c35886ab1ba23a945ad86ed011a04ac25e8d7c8c6b19cc33b8635111518ce339867708ae222c442826904aa035c59686330c6b1724137c26f111918ce35886530cb61aac33b8ceb1d4a095c18284bd897a171e2be8cb31111115e18d826884df19dc5968647030509a633b845711260b946f7825508ae19dc44982e50b8e215c46780d7019619dc44982690ce623b42ff887b05762ee45598df309da09ba2e3c2550cee115c4498675118a233c33b8b2d10ae208455985c706ea191c47a8e488b8f37146da86391ba1115e12a812f027e356c18c80cb0cea19dc57380d11252070c7a2426f91c6115c45b426992ae034c06a885084ab28b413786730d5619243d086ab04de192451680d7019619dc319826904aa13c474b8e4302ce18e408f8c0884ab09a4516826f0ce619d433b8ab30c6a38fc666802b04aa050444988ed118a171c47a87c707a238e2134c26909e2018c7bc4ab38cea19dc5958f89185918ce06b86331d4906e60dc88ec945b0c6c516826f01961aac33b832306262d1c3248af51366320c5594b47863628b413780d7168e13c474b8e430c723a925a3c6730cee17dc5774a2d863609bc33b882114060c946294183864a060a501c6730cee268e192831b1115191e32b865307a2191a410c6ab0c9109a6329865b0cee2cb40df826884df09bc5a3826f0c67196c33b84f1037a2cb40df8a7489170e5c4d1426f8cee09bc57b88210cee09bc57b8c0b045e19dc1378af70252122c0aa815f0c663a746be8ceb016200ac05380550dda0234189810e8c6719dc57b867315de174c57a82bb0bfe28b2245c0cb00c6280a137c2b103a2035c339867505ca09bc18d8c07188a130406988cf03ca30ec1858b6509160d441bb87730dce15ac6fc85ff0c6629cc15d8c508917194c32d830302aa37ca137c31b1ca9060e33b88850636233a06bc4cf03062d1c13780d7063b19dc18e848b031a137472a448b8cea19dc2458ad890bb02c4087426f84de035c267865b0cee30dc037885d12cd310e60f820313dd30de0c1826f03ca035c33b8e4b0981304633b806e830709bc26780cb030605aa245ce2715d9060e13780d7099e032c33b816503060c7408f806e863b19d433b89e5180e0c7456c41838916060c60883e31ce530460c18dd101ae133c35886ab0cee160474e8bc58aca06324fdc6730cea19dc4f28c0304062b62224c6730cea19dc60789e704062b72137c0d7036f19dc42b40d79822032c0c1826f186e122c62180d301ae0c6c46781b71c2106e62fb88fa836f08bc26786b10d6639cc5a381b91ba215942b08e9d1d5227ec1f181b71d0233ac748805b178a1122708c4cf11c6172c47d86730bee23b2621c4cf0ce619dc70b8c4316322c3c2e585f71655310e33b8e17099e19cc2708c431115314e2fb8890982309bc33a867718a63042707c2bb0e5d314e137867502860c6c4624c37828609bc33a86770ce634dc2678c371106385c621c8890bee172c4484c3784de30dc06a831b12ad30de33b8d5c9823050c4414be3899e1b0c6e285610aca3a62216c42d07792826218894a93f70f5473941b7885a1ac433986b30cea0e0c6ac83bd0a1606da4bec31b15d9130633b84c092bf078c504485d8d621aac0f181cd0af5130657b8675180e03544af426f830604a4117806319d600ac02d86ed011a09bc0de8e5d1af909be03184cf1e4d060e42e818304de25f426786530cb2389432d8be30982073418489fa97c7133c3298659098e04944fd4b478ca619640e081bd098d28262a8857a92fb28244be4b21838e0322460cc1109c6) (ReplayFast.packedGroup 6 0x70468f40299cd6107c74440038056000c02582bb1a02019c04d8029036e04a413286ed009237bc31e81c11bfa37d422986f9055e01da024c02b1a02026c15d81b7025209fc3848363082a000c33986750836108c6f58de507060ef40238d31033606ec6c3402b812a01241478ddb00d6000c0498195034e06ac6c38d31005602cc02581c1028206f40df8df50dda357c6f08445011a00cc37c8177025a0d6c085409381260254024828f1bb601ac001804b002e19d433b82bb0c4e08f4698802b046a006c03e80451bca06c40e08ead1bea375c0a08445054a274a0d8cddb1bfa0a342238deb06fa06c211ac083012a012400180170c4e08d422281c11be9024e04a84550092000c02980170c4e379c04983ea847b010c0824093888601140498deb046a252c0ca81a7035607046c38d311bea02cc01584ff120a1c940bc42358cea19dc20a807f08ba04143ca8d31227e00ac0a04093808a19cc33a80928363105c22685eb0f2626e4201409580920a3c6ed80031bde18f411a8dfd055202546f38451036102561478ddb0d62196c3598659012901261478ddb00061ac432d86b30cb20aec0478091014e37bc31e8dfd009206c404ac429038206fc0dd80951bd612946fa8de1166a361a0d8cde50c7a37f46fc86271bce0dec5e785a50f0e1b140e086171bea1aec03bc1bf1bc1012602284310106077c0db40038006028c6d44003809237bc03b801704fe000c33a86771b52379468081450e1206540ce8d3102e3011c082400380ee19cc33a8de5008a000c049c3830859000e03b8de5008a0a3c6ed82bb1b52051402580170cea19dc3138deb0882024c1328003005634c408281a9032a361c3938de102e21cac0bc84ff020505c63638609020707346fa409388821bb437b878f0d8e08f422e8df3082a0f5c0b88de7012637e42d185a90452375a03bc0490c4e0e540178da900ee37bc0a28265227e1bdc3ca8103089a37aa081c14504ca1bb40198def051e376c00b86750cee189c36386091bea040c2078d8f00fa04140e38d311b0e06c40e6832b1bc1040e27e850b1b0e19d433b82651c461bb43798d31006618740218105020606543a281791be602d40a88d5e80ef01246d480771a01113620b8c5480ef09fc0178def00ee1bf489f814504c901266d482350c7a005c32b8653057611342de85bb079e0f6c6f2804b005e01241478ddb1bfa37cc1548429028e37ac3eb8264809300bc02986b30cea19dc13f8df3053234040a381f51e6a0994384802505e21bb40ca8199009202340808d870236071c6af8df5095e0442226c04b057611641148ccf004607a46ed863d1bfa0aa4035827f08c610346f585eb089a1b9222cc63d057608d422c45e1863626ba22cc6730cea37e46fe8dd71bca169c1208a0f13d6118c1cb89de846b18f432b86530576118c1ea85bb02e208a46fc8dfd1bce375c15682411c1905c63398675003605c208ac2ad0482261200bc115016e19dc15d86530cb601bc18181bf0d86007c15d86530cb6045405b867700de0c1411485a306060bc442b81290172032c00b80530d56189c0b487e508b208d4016824900aa1bd43338249099e168c1a8867710ae014c35586750c4e13e41f5818d19ca0e540e68a27196617840188d9b0fe908d633986751abe361c6f78de70802110c11a871f1bca1b1c39e80988fcb007c15d86530cb6045405b867700de0c1411486570c7a0f6c2dd46c38576194c32d8115016e19dc037830305e2215c09480b9002e028c0df8d5b1b0636a4200802d0492176e83685cb8de6016a08ac6770576215c00b80530cb6196408a80c90b3706ec0b044599d5a1902224c0a708be20a413242038cea19dc101844909a2135c5734449840619dc4e68448840719cc22c844909a631e41018a0c88b319cc33a84d109ae310a130c6530cb619dc4214017857609840db8677002e04542cd845900dd166e08a801f0ca6196c113859b0b960c0c33b81cd037e16ae2d58be3031916ae33b8e970d8606322cdc1150ca6196c32c815d0606071406444598ca6196c18240178252007c32b86530cb218f41ee83e308ce118c1f385bb0452045426480171ce635b47338de51cda381c2cd84b1046e27da00bc6530cb2132432b85bb0ce602bc33a80171bf2357c6f98de70b3612c44b788d1072e2f8200bc6570ca616ec01d845918223abc6be8e811c320bc4026810b06f607ac2d5906d0fca005a22cc59708b2166e2cd85a70b523a122cdce1d0b4a382a22cc6730cea283c4b782371c29098615d8019036e04a433980af0042007c33a8627198230441788117196a116466f863d19d633bc085871d14d6199c2338463077a33542cb8261045233142d382371ad1098667586730cae194c33a85a30b76176c1ed83d119c6202413089fa8afb06fc18144598cea19cc2cd8099082a15f415d81b71822045c65a82f1025202bc31381c119ce1114085871f0d8e11642af8ce302b625122cdc455057606dc6088117196a01341788cc1025202bc00f86ab04fe335401d8ceb0c82165c08587172252179403b8caf051e332403581ed0b3608241bd823719b23ab4662457d997a02ac15d8c1105e206dc09480af0c4e15f405b80dd196a042c38f86c7134e339c05b86530cb619dc0e68957860601ba2bec2bb12ae32f422a86b10d56))) (q (q (ReplayFast.packedGroup 6 0x1804458419f833e2c6a0aac029039a07248e3869102aa11d445741558052471c36785b704562f9c0fc81f7003e006c0e481bf220a069c33b817702aa095c0b487a501fe0bb20aac6490b6e05520d5c4e109c6303a0d4c2bb03e5069e01485b7045607240df8b2d033313c4678415587ba05520cac355174905ee5c28353179905e61ac8355167505de25f84b90ce1057651b8a4306a629320adc8c90281055612f822a805316dc01487d9029b00ac3124141912e2292096c12d1dca04dc7cf412d82963612081c14b1dbd036e7168b9881af21c462c409b94be29d2049ce4d14e901ce08e816680a71a64263402b8d9e3d9a014c5b70c4a1b3c01580950b6e0f4c011822d0e6e0e3483a801d0c4a1a4c28781cb038200a4031816907b6192415d807308721d92014c02b0b6e18941e98023045a1a4c28781c10aa6072c04a838b003a008439b9105005201cc397808503e6014a039c63d0576021404080678a5610da029c6490e5e0f6c1ee80850106358c3d9805300e6234a029c7b10be60272014c02b0b6e18941e98023045a1a4c2878095012616dc01583d3004608b40e386250382072c349809505e21cdc1c69075003a008411786270c7a0aec12b843906060b3c03380fd032a00a404d80d7005e051409b8f9d00a63e6a06bc1c10396035c0998ee31db63ae476e8c8d1dcd035e7668ed11daa3b2c6468eb48137026c77083711de9026e0a281371f3100a621c81c70382072c04d80d70052406c1b88fe2805300a467f80b508021c5c86d817907f61ca206bc8b30be222c2014cfbf1f7a3b647e48f33005a0a1c014409b8872071c0e081cb0136027420b841f1e860dc47a6409d916e0c6c440409b813602743ba802f0e421ddc7d0409b8ef23f0a033c439035e1ec46ae8cd30136019c50d8d8b0072016c376808d1a9633fc0bd8f9280cf02840338c391f0502860508f85083e3c72050c423082e3c6a04dc8b30bea21ba049c64907ba097a039c8c311f2320426f8c2880cf008400e80fd1ea63ff47c08f311fc500ae2db802b0d9e1892029c0a70e2a1132015c5b71ece1892014c0a1083611043818072800719dc15d885f0005005e1bd8bce8007074415d8067005606dc0b086530cb6019c15d8003005630440db8303025232d40498cdf002e014c01482bb18221acc47a822501ae0a62029c0ab0cea19dc11e81a9032a32e420090f50e7607740e6856319cd00ae01580170cea19dc02982bb0cee01bc15d802b00ce024c329865b01360c0a06bc36504f9026e0e886b1036e1af41ef83e50136073408189db01ae036a081c6771966063206bc5631a9a35d473d84b301ad036e12586730cee354473782e50b2e26b204dc6771bde06342b1810280cf00ac01480030576019c04d8c10812700ac01480030cae194c15d863d01260f6c2dd822b07ce026e17e837119a1024e01583db0c7a00ac01480030cae194c32d82bb0b7608ac0db83030ce6194c32c81cd125e0f9c1f08ceb196a33646608ce719aa092c2cb8077896627d2015c02903a21ac433986570ca6196c33b86590576026c0db80770c7a0f8c04983dd0d7a118c26485bb045208ac0118303081a07341b584a5031a289c0158ea51cda37cc7518597106900ae33b818d005615846fa407781b60aec03b40db8ca6196c33b82bb12ae074435586b10b0219dc0e685aa8137074415d81b7012605a204acead0b6e008c1e940298052024e15d81b700ef19dc08d806e80cf19dc0ab885680a7057479740498962044201bc4431b9d00a615d82608007000c15d81bd00ed000e0148053002e19d433b82bb10ae01bc001823d02360582001c2bb0cee01bc17888570252000c1248029051e00b4029827f032a01fc024803702c206a403381ed0126360c6ad85db0801024e124802d16b61bbc2f28209040e0c6c61240679b1a35946d880a30e4100de0948249005a054402d86ed0dde437448685e500ce34e48628011006d019e178824903da15248628d351a5a0bf41b88d3e80930aec33b885700de014c08d81688057080c18e402980061ac43558677057600a422a804900ce06dc0498249012a347404d802b19fa16045e2402b836e0794015409b8cee1dfa015c677031a157c0154095814e00b413286f70d8e1bbc486809519fa056c0aa8cf319ee02c401b40958c4e18241b88d1f039a342a049c1950576019c01480a7000600b402482650dee1b1c37785e5121a115400b86b10cea19dc13f86270492024c1ca844d087e345404a8cf3020a007420640958ce619dc86282e5002226b424580da8127065433a86771a1e05c467990c505ca035c00881f103de036c4da846d0cfe134c2cf40678052029c024827f084a0d8a024c677057633a2014c677057633a433b82bb10ae000c00b86750cee0aec13f804901260254082801d008e050404d83630e121dbc3768029038a019c0cc8dd1025a36f2033cd95025a368a014c41500ce103401440678136019c025863d029a04b46e88eaf1cc206641578da30df2071c2298ea8825b19cc33b812c829b019c7278e751b7a0abc0cc86f91b2a114c0e38e6e828319cc33b8d0f1a4604b61268597142a02ce18d89ac812b1ac43598195036a1c2467e81c506e2342a049c14d00ef06fc329865b0cee255a024c2bb00a6194c32d867700de046c2be81608057) (ReplayFast.packedGroup 6 0xae4025821d014605543908a1f1e120abc0e28f1480b33c7c25782f48083074408484ab043a036478f81650962019478c804107ba02547868f1d00b23c9206cc3df1e3212cc79081cd01b23c5208ec05102c901de10e822b044e3cd400d81f70412019478c811d1e0e0144693816501b213c478a8f231a26073422b80771e41047678881c90386072c08e81571e2a3c241a18f211e3e0cac25689ca822308a47568f19044e0bc42d182e51e42113c1058f0709660442105c1c9037a082a17acf2105cb07341724265842a0992172c1c104170a8478542039d663c34016820304163c540df81c9038a07347858f0717b23c8405184af00aa29a4086420b9d66080c0fa8f1103ee0d441058f0b03763c241a1885a84170d44150411182221c7c3c4820a828f3c7c5f58147037a3c2a15cc1451e1606f4152c1371e0d0a3e2288447054a3c62107c20f1e25082e25983c8811f08bc10581bf011e3c2a11bc2571d65082e78a820b1d6604dc7598f1505423c2c11b8261805a3c3211bc1bb17b208bc2ed857e811f0714784806904ae3acc04782371e19095e12b8264811f023c79141558c060bc41138f3504563c44786806b0552098411b81551d65098617a8f14801f359c1b9806b001e3c441e585a3199d09461838f08849b02d403482f51b31023e759808f05520abc7888f1503ea06fc0e481c5039a3c2c7838f0917b23c840988f0d005a093402a87210dda1bd4178808d0cce08b48788dab0b4612bc78c8f1f07ae115c2ee83db0c5a3c72125c3d71e2d08de0df81cd1e16223479041558442006c028806502aa3c641ef878a82ab006c110806503ea3c4479282a90b4611440aa83c9046e072478342378252014478581091ace02ac3c18f1c82ab07240aa8f06846b08dc2db8234846f12ac01183d3046b055478c42159e0e014412b82f10452168c10a80650252059469383e707be3c5c78e8f1906f6110c1e2878520da10040888f090966071c79042159e460104689804108ae3c3478380511e16095c099824b00be2182101c2491e19016609a85651e2e00ec02c8f19088e080c75984490c5a3c8a101c0ab088e099412b82c10c4e117c3ca86fb041208a479185a308ae177202cc4b11d8e1e143c4906d0ca21bdc02c8eb300a23c2c2b2813502220c4c272411380a218b408980411a4e0192089cf1706f6080a06cc29900a33c8c0898f19043a3c340288f1d01b208520a9c2f51e0d03660a98f1702263c640df8f15051e0bd406c421587ce3c7a06cc4b1042a1c7c3c480d904a1044e089821d9e46092c7864113837a094408980ad043a0824756421d815a06fc1058f14822702b40df8f150226082e12b821c82273c940df8f150d7614bc78382351e3e12bc11a80ad037e082411482270b72145404d89fe815b044c78f80ad02bf0f7c78c40ad851e3c3c056822f1e4616a40898f1f07ca3c5c1bd81c11e42113c1e2878714d61e1483682f7043200443a14113815a08bc7878f2302a63c5c0898f1906f606fc78a81c1037a3c84783844f05f21c6a089c15f1e1e3c8c130811282a70f9478f8f2307c60f6478e82611e3102b67878f23015a3c940a980651e1a010411b84570e2218b438c815f87ba3c720a9cf230b4e0ab40af81531e3e3c1c11f869b05ee086c3a686cd04160f8c15c8f1c8417169c22b85de815b082c0568f12846b3c8c1f38f1d07be3c340288f1884173c3c79182c10c7a3c74105811382263c62028c05104c208d215cc62d0f6d0a961ed8f1c842b12c409d8110815b06fc0564113837e3c540de82ab038206ec7838f2105f22f64089871d14d60854786421d86de3c4a089c7b507be3c7a006c04d05f2003488b91392286004410e400d801600340894285888a0a12150c3711e290a661b88f0a848f16a479142099e1a07d479181f907b241d422b8f1700760f741ef8f1103d2091c13f82090e821d3c14c81bf03763c541538f0885333c7478f81f703ea008c7858565140e15e42a88553038e07341e98a1706823c541128178848f07d479181f907b241d422b82bd1e223c3478982950502091c4c9426586ea3c4a0aac1cd12c102b61b78f1480a30dec2218051078606f478381c112c101462cb803b06f61e04308839b082a1e2437b87870cce0164759820b1e2618e402885dc80b3029c02c4051a226110c02880ad02aa06fc88b82a11e29082e1308f1f07ca3c5c1bd815f08863c3422b803b0496082c78782571ae201944cc801b0452168c68983c5135a21843c3831f18f90986152826505320f040de8f0703823c842af82610e3e1a6c09d86c909c90a66221829907910a96221826507860a66258828f837a3c1a132c78520da09860e081bf037a3c8478a81bb1e0e2f6417a874284a3070479042359e3e0f9478b41558b4601a4784806d1e3601ac7888cf302aa16a47928f0f0c4a187c86c840f1b761b3c28487fa8407169422b8bcf12ba17720f8c11b060507be213833e83bb0f7478c41158b4e0454000800d0f3d06de7838beb0c2505561288631054602b40aa82b90b4a110c0db87d50c2906de31882a3015a055415c85a50df617fc2ee415588861d6c3ae91130d8e2f3c634837906fe10542068f1a805316dc014815507a6008c0db822c82ab00a42db8155036f0dac31241b180c20fc204ec09d06320c9456b41a790ea)) (q (ReplayFast.packedGroup 6 0x3cfa024ce691299010607d82ea806f19b432f8300806705041ac815a805f00bc80282871fe900be14582831fe1005631e82be8023428c114400f83ee0bec116400d85b602fc17e8004801716bc2da40059ad636ec1a14001800a3c74000844505e900060028f1d002a00bc785800b1e2a07240e281cd1e0e2f6479085630266000478f84af021a1c7c36386090bf2116a000c0011d6600340af400b805e0a62000c02f1e16001478e8015001e3c3c00880690002002c78481c3038a3c1c78a81310f921ee2008c0051e3a0054008800f1e1e3c8c120898505563c540e481c5014a3c1c784856d0dda02343a5402f800a3c7400a800f1e1e02b40de81bf1d663c1c0ac8f14802b029c055808e8023168c0068f19000a3c740078f0f002a3acc0288f0b07b20f7c7918f171e3e169c2b28f250022003478c80051e3a003c787804f005e1f6425580330b8a1be432a879108b6105483984fd0aae15047904033801a3c641c4800f1e1e0aac78a81c5039a3282017c0051e3a3c6c050837d08b61e543be8ec91e19005600a800f1e1e0aac10982111e2a02940888054802b168c0078f0f002a3c7c0a38f230482012c0008040802b003478c800f1e1e0f5c7918f170482025c0178f251dae004603680691e363c243ec861f038a0532006c0051e3a003c7878443001a3c1c0e481bd1e2a3c2c15580ab00223acc123823304823c8a008c0051e3a110c0068f0703863c24034800f1e1e013c0de8f0b0156072478a82ab0b8a195488b911303963c84142862700663c7c2568c650792318c35c85a30c463c92006c0051e3a110c0078f0f009e004478f80151e1602ac00684b31e4207340e38f151e122f6415582f900d2445c6cc911302623acc019c3e51e461cd478b400d800a3c7400a8f0b0156110c0068f15038a3c2401981330ea900ce01980051e3a0054785800d1e2a07347908563088602ac0078f0f055a3c941e48785222619543ca854708be1ae431386208067003c1238f0e801b001478e80151e16110c055800f1e1e0aac123800c802b001478e8443001e3c3c05681bb038206fc7598f091e423c5405384b30a8900460028f1d0886003c78784b100223c2c05681bb037e3acc7848f15014e1512008c0051e3a110c055856500221c7c363845b0bf200da002c00f1e1e3c8c11f8004802304d40078f0f009201dc019400580223c8c0028eb3001e3c3c02c8f0703923c5400a82f280b3001475980111e46003c78782f71e1a07ac00a821880231d343c48f23000a3acc0078f0f07ce0f741f18f1f1e323c5c2d483c7095a12c40088f20802b16a40ee401183963c1a002cf23001e3c3c120801101463c2c0de81bb037e3c1c7848f1505f20ae402c816f20da00142e540118022003c787824101223c642d4801505563c54052811100ed024615c8090814b06fc0e48f0b02623c1a048c0911e3601b4008804b1e3e02948e0824a814b01b40078f0f0dda44fc0468c711e2a07240e28f070e963c22025c00f1e1e09040258f210ada1bb489f808d18e23c540e481c51e0e12bc0ab4091801e3c3c120801107b60f540a38f170ada00bc37786f50c22199c04b8f2500820a7c78980910f8101060a3800f1e1e013c50f80691e12070c0e28040812f0904156811481230f442d183d51e2e0f6c78f828d082a118460e84570bbe20241ce4011801e3c3c120809100963c842278f1900221bb42b683db028d012e0078f0f039607340e08f07014a3c52020c1b71e2900ce17c8f1480234374019808d012e003c78780410b460d5c10b821b1e2207a4008804b1e0e0be478a81bf039a3c2c79090f1095e0f6c78f404b8386072c7848f2108963c6c1c4827d08260ca43b64041811a02440078f0f00963c540208f210396070478380a58b863c2a025c1bf039207140e68f0b1e0e2f6479090f1089612ac3ec8f1a8083024404b800f1e1e14bc2258f1b07121f641ed81b703863282007c041001e3c2c02881bd054a3aca007c00f046e0514020c041011a012c78a8299037a054c02c408f9e160144759404b80820234025800f0392071403b8f0717b23c64047810d1e4a08d45f34077839207140e68f0717b236ac7904041801e1bb403b80411d6501de10e878d1e19012e0258eb305e20874786802d00b61bb404680551e2a0bc4046829900b306f40dd8f0708023c2202ac1bf0392071478582511e0d012e007804180a2095c785400f8416087478380a51e4a003c0aa804a801f010478c80d9001d010603b80511e1608741048264801f3c8c03b82f100a23c2c0528f251e0e114402a82151e2602a41518041001d01560528f25043a006c032811d07ce044c78e404b9e0e087475982b900aa028c0258f1f00b204e4088d06d0de615b2052cf07014a044406c81371d650366783805102663c2a052cf07043a006c0fc80a500ca047427883e501b23c8c83a845713e902967838eb3014a3acc78381d10262012c78f81630405029609b80559e1606fc78a81c11e4206ec78480550452089c08885a305e23c942008453055e1c7412686c5014a083a02acf0b037e3c540dd8bd91e1207a40fa8f0d1e220a241538f3b0ea5012e759821d014604c40258f2502223c3401680550dda023415081c5046a055e5ec810c80973acc1478261026208740aa80a3009601540058cca8097) (q (ReplayFast.packedGroup 6 0x2ca4580851f15120d3c4ca8706814b0294145828f1616076444781d7124a423457182ad0f360bcc2ac84f10d2221a2052c28b055e2c740d987e90c160a3c58581d9111e075c492908d15c60ab43cd8763164e2ca401e84f105e6246c55882cd1d1a2c0428f88d7014a132a179c46b0cd62dca157c28f1616076444781d7124a423457182ad0f360a2c0d78b25164e3a846898695007a0e541e884f1091a11ac26142ad85161fac0d9896c85170a3c58581d7124a07644478b2709ae13746f18af2836706cc593831315620a3c58581d7124a076444781d10ba226c4031814701ba045c0b041b3835e2c945938d171a562ca47508b1c835f189c1564191819603320c4c2f3111d04c61aa8236814b34ec5614057811608a2027cae315e611b433f828f1616137419286790626223c55880570ad21ef43df879b0fda1c1431a87c50d3a12dc25a80cb072a04241df806302c20fac052846315a6013c0df8b151cb241d2052cb25014a174c34b82231aee2c5202bc2ad051e2c2c0eb892506e20c4c5588325111e2bcc571811b0262189c558828f1616015c594869f0d9e1a4c1b583031cb2196c35b852b15a617f428b8b1482630c4c5588325111e046c313837115e60a3c5858ae3069e28cc02b85ff16522c541b58e7080af19fc26e909b00ae2e8c3fe84211d6101261b8815e807b14bc594867b051e2c2c145803d09ae2c9a01ec713051e0a2c255855b16162ca40c886c110061b9c7478925007a08dc5718b27064a0c1c447403d85160a3c5858b290956156c0c886c10ffe1c1440186e7009207340538ac31d1e249428f87fd0ec607440ec888f03120b1416c82db1cc605b425381cb007a032c0768b9f15c500f628f8161035e04c47ae803d1bfd06261478b0b03b2223c1458b290956156c0c886c10ffe1c1440186e7039a029c74789250fda071c54b81cb06061a5c5938b1d0dd20aba053c46b0f2e029a024c28f16163a3c492851f05ae0c340248825069206240e88483090a06cc718907083232ca41a8837106aa0b34561830d0f7e1fb4002c2d7164e19e419281fd111e2c743748b15028e045c0c8800505fd0c36147856916150c1e23b8cf885172c9c31b82a3111e2bcc593828b099e0a3c58584dd15c611d417b8f65079a39340e6896685ef03c415cc3b308090a2e151888f15e62ca414582b9146617fc3838b1505ee0be617982cc85ef0a3c5858b29174611541d6894285732bcc15c82a3111e0a2c1478b0b16520aec1898ab10d32047c179909b0ff22e8c3fe87ff100611543cd87ed0dce1914747892504a6423458a8ae30b2a1ba42468b1d08d605ba179c35106aa259c16b8ac285732bcc15c8b15164e2c94594828f16160bcc58e80a50c1a36fc26784dd09c62b8c4478a4505eb0ec407080f102ad0bce34a83d10b0e2ff2172c1d909be15a215cc5f716490abe0a38b14851f0a3c156cb250bf2384c4ca8ad28557148c74a42a787a21a5423a84c2854b0a9415382ab15a613e45df41ef96ce07bc40a42ab851e17e459242a7851e2c9429185f915a50a3e14784f9054b223c151c325164d0a3e233828f164e0c94410888e82a719d40a9428f88ce1b4c3208b270a5e1b4c30182a50546133c2b78553165219ec6c887ff0e0a2ea42a68551039a2c045798471096a0efc14789b106262ac434b832c851f0c9c14742a58c061b4c35a85250a3224942a8855315e62c0459481c7039a0da40b986490cf22b0c15d907a85471b4c150c1c10b010a7e369829988ce2ea2147c6bd111d058e2c083e302c50a2e18d8d4480f301e4185831b17290a261448ca30c1e329a144c6070c1a327a143cdc31b4d0a166528cad0c0a32aa141c6950991099677b80ef212909862c2860f0b59095e349836b0601095614d8295068e09f2129cd970c4909462198076849b0d2c177424b8a4e0ffa035c06b0dc900460088304848f05cc0e98353213a1f9c79c424182e63ce211fc3171335015e23684d10d0a14dc8ae8f63046e2e7c5d187ff00ae076c382871f096a1b1c221845c846f13445d94235806e16f2119caf3158608ae1aa915c844f19b416d82d9067108762c186890b41086e0298d11024630f210cd09b042f1ff43b187af214108567b6819284273c0420d8efe842333fc7d3420f8036007c07f420b887e14742098438836706d402181b2841302f466342038cde0bb20fbc2cf04f237620f5c3cd0d3211d433a83b307b2393410082551ae6428c01241dd9eda33720dbc34b1a1905be27886fe82bf14d465d850282b3169425a4157903641d20aac6d320a5054e3698b96829b03d459b41478116341c250414182360b5c5cd4139869639441754135859e03bc1764131869e06ca096c6af0d6a257a08ec2cf1ae504561678ea68227008400e80fc82230344069891e821b04344a880cf15b5043606880d3123902ae26a80ab09c2138c60040d991be230205fd16b111d00be0178f4b1e8e0a047a440ab89aa02ac61d40ad88c24192055c4d509be301a054c0a911c6231426888ce815302a464c88bc8153137412940a78cc219bc18140a5963a173459240a39da604b2050c4751ed1025e275899c81231a84047c51d00ef19dc74d404985ae0122036c3ab191501661d88b6d080901561a687f680930d2402440518bae27ca027c4d30619012e29484a307c2) (ReplayFast.packedGroup 6 0x3ebc0cd80b110ba3d5c38b8ec50522436c81b900f0656354a1acca5f098a1ae47e58fc50d7600cc7e68699061205f62db84670c4504be35a86af0af606f4080817d1f2a04bc7af417d8d6a1abc2bd81bd098a06fc2bb8101095605f40b9810d06aa3dea0bec0cf1ef63d6c1b980b502fa0d6473c40cf819e034455c43739f1a13fc7c3846120e5056e1c184ed0aba014c255834f06960d1c35a86af06e615441bc85770af606f40df8f6714be056c067837f02023d7c7bd8f5b1f1a0e2c18d8bdc87170d4c0b98d4f0d96150a0adc8db115a05cc7e28a7502b50e2623a8b8c86e715441c184ed00a60d2c1a386b50d521abc1bc857b03a206f40df8f6714be419c582889515923a4c0b98ae91f8a32c41b94383869e0d2c151437f88ea41745c6437d83a2315a1bdc32516050de635a86af1b8d0dd61ba890901a2033c5734375918a214406a889286e72adc564436f958e0c6445543699bf62c3a19fc0c91b810cb63268e6286530d4c79c42ff8bee2b52029c55700a50bd618d87d0858f36b4595405983ce040416380590be20bd44458c4d10990166080800300b245ac7b742f5820234dc0ec8f6e858f079c16381111ede074c19f42c791ba17c447042a39aba0a8c192892885470c646ae41dd9eee2852083c31b058d014e02982a303ba11f435a810703861a6472c82f480a70a8c23e86b5094a07741a7810703862cc41c4805306520d2c04982ff003606ec1ed83d109e20f7c11481010f6209a41964363960e075c490435786362b3a1a1c5f70bde2dea151c6b5038a041a0eec34b165a13c40ee40d38546250406988488547035406788a683bb0d2c0ee82a3132a0c32151c34b05460d0c2f8915686872ab418d8b8285470d8c1ab834b069e0ca41a1836f0be20a8c297854b173a200c373830b160e248456f8e8f09ba2c62151c6b5068e0d2c083836905450dbe1a5830b00050da6343816d0d5e0d7485586eb100a20b435f43638d6a0d2c143835b88fa15546f686910386131a1abc34b03ba0c321a1c0790bee17bc40f8e1286832e042f88b8e865b0cb447585f111ed0ca63ab8328867f25a42f8896a865b17dc2f788e88653077423e834b0d6a1acc35484e912ca0e8404e8307061a1a64135891b05b2428c6e9431d916217dc45a430d9e521442183c0f1012d0be602c896b03a6238217bc3e107aa364a0eec1dd06360bda0eec1dd0bf217cc20a808b05f2128465383b5057632dc12a42f98be6288418b82f78be60d2c00142f5899a131c1eb9074855f0c9444841dd83ba0d2c27882ae82f7144c58b417982f205ea0eec55703b90b363f382ac83bb07742fc85fd08fa1ad41a581070386014c16682f5177a2c5a17ac1c3037613141a582f507ba317a17ac34b04d201ba166c34f0d6a041c0e1834b1256040401f81bb02d107761a581dd09d60abe2fe82a993460aa2156c35521f5077620a847d0d6a0ffc19f81dc855323b418c8b1885471d7c55f42978cc619a43378c16842b085425340c5818a064a078c0e101e200920f7c51b03dd0986341826082df1a540b7428f87223282145c68512b504ae204812a84e313dc17b404186960102102d0d1040909ae2758f6484c71ae46ee423388ea3d62003c6650cba16ec352864107ba16f434f86a1104e103c00981c908ce0f442ad83f51cee09ac1df80071016273c13885eb07b60d7c387826283fb0d245c441db81722fb20d9c51d14c506be3508d24831319ec4c7417585b2256208ccca902e9029607b80e51b8101fe291846117bd01ae369883080b30764427404f81e6025a01ec9ed0bae306a001c1af164a000c01e86910546223c0358b271d422c742e48b15028e120408c8559125d00f6593803d0a5e013c151888f000601ac0d78b25164e3a8458e85c909ee2c5417a8058807b2c9c0d78b2500061b3c0d9400586d6143a001cb27051e2c2c594803d000614dc29a80a515e5000e593806b0d362ca4001828f161600145798569164e19ec3dd860b06261b045588325031100165948003051e2c2c2b4800512e61eea002c4ab164e2ca433d806b00060a3c58585690f7e1eec33c83130fda1c143058ab10466256c0fe8005163a2c042d287c680d72c9c1478b0b00fe2bcc26b81db165214dc03541db835e2c943678b2700fe2bcc33f828f1616135c0018e210a5e06ce1898ab10d26143c0ed8b2680ff2c9c0d9807f1652076e189836b156106ce03f8b29035e00ac592407f851e2c2c59386b900fe00f40358535014b2c041898ab108fa0c94499888e80ff2c9c01e828f161613742718ae3111e243c31b406b964e000c1478b0b1a2e1fc4373856880072c9c1478b0b03b2223c1458003165206cc03f806b05f21fe2035c00316522c9c14581b300fe345c3f58763007a0a3c58580a5162a075c49281db102214e429a8b0108fa147c46b84cb0bfe2b0c0b683551cc6258c85682cb055201aa0d9c003165206cc593828f16162bcc29b804e80ff0a3c58581d9111e029458a8b270b922c74001803d07a230ac31b4003835e2c94367869f014a2c541478b0b03ae24942fe85ff15a628cc03f905b069e000c14d41b3851e2c2c0ec888f03ae24940528b1514ae0a5a052c28f1616075c49281d9111e0294571852901da13dc50040a5814a2bcc0d78b25051e2c2c0eb8925164e122402785370a62))))) (q (q (q (ReplayFast.packedGroup 6 0x119c4fc86bc81633da4335897e815f0b6c1b0409789ee01b2034c9031705013615d804c80a7075426f8e92809b0d3c35784a10c92022c05f40058636001200fc4f1023e0594781817d00c6007c24080bb02de3032002c325019e0134029834b069e01a425583470d6a09fc00281e710fe2cb444388890d3205cc0eb80cd0e621cb436f879d21021d843b980c5110602bc04b804712c902be35a8dd4812f0bc408980fd1c9a02bc05b80b906063e441a8810f06ee0cbc1988717053a193c16591210a0e17a41364005819e0134029834b069e01a41a386b50d661aa435780b1157a2aec18981d715421a6404b8ab909ba42243cd87bd168a3a3c0028ac88163033c0268053069601a435a831301622aac55481d7213a1cc43ce80c503421d5c2e38aa30bfa2ab2062c4dd211102c619184f1019e0134029834b069e01a435a86b30d521abc04b80c5025e02c4380879b213a2b6c4d480d100c6123c781846b038224ca058c34b069e1aa435986b5012e041408f84f10ee2034c05884a1076a05c47268093003e38ec7458351181a0f641bb82b104bd034e35486b30d6a0d2c1a78097019e013402986af021a057c08889a515be034c2fe8e0f1595057e3f587bd023e2bec4d480d115fa3a3c374852f15fe4144499412f89e207440eb8f0300c60632088c46f019e05cc026834b069e01a435a909d0e621cb43ce9081211212443ed850309ba10741f9852f159a10f449984810479031608f832309e2320c0b280c5134a26a40e884dd02e60a1a086c097023e13c4082804702e2024c00f8481039a086a069cadf0bee2b9204bc475012e259413883a1025e03c472681f91ae5033e026834b069e1ad448f80d309c61374422891912ca0c4c067869b03d609aa069c34b069e1eb41a7834b13120d2c1a782a301a6014c1a7834b123a013448f8069023e13c40318f03021a246484486e10f361fc43de85690ad614bc22a893304d241444938c27124504360e0890e81a70d2c1a7804d123e07440ec884500e7047c0cc4069809a0d3c1a580cb0636034c039810d00d20a8c1918c8311fd04360658143018a1374086888280d301cc026834b0636032c034813f03ae0316088888880d301cc069805306960d3c18d806901960c8c062823302e6057a062c323064a01cc029834b0636032c062888702bf320c4d4411199060632062c32500e61a64069834b009a0c6c1a786af018a0444441846f02be24e40ad80058a5e00120adcc7b17263a3a062c07301a60134029834b069e0c6c06583470d5e03140ad8c83050f0c8c0c6803108de057c4db81bf1ecd056e2788fb88233179410340c5818a07144b3411195ba044444440d195f6137456d407381a60d2c1a7831b0626032c552891501a221f4278834b00de018c039410d990600c2069c6b50196375205ac6af0c9102c635986a90116344c2c38e3c80d31ad40658069012e0d1c1a58de880d30d2c1a3831b069e245c034831301a6032c64189a0813714d4086404d869e0d2c04d804d0626032c66b80b506e9013604d815b0d5e1ad402684cf0542014c1a7834b02320c2c5978b03125205cc85587690dd61b7c40280b106fa2e7208cc313013502fe504825481370d2c04d8347069e014c02680bf0d5e1ad426782a1050e0d5408c852f054a0c6c49d8b7102e60a4415642a5955224540868ab482331abc35a84cf0af6074408c80cb19ae0a9406780d503410a960658cd7156a2a9427080b510f904661aa81191552245455a8173213a19ec396860b0ec21afc4b185e70549046608c80cf02e60b3484e42a18d22153c28781bf0e190a463b486eb0dc62014325850284330d4c096409b8136119c02684cf0d6a1abc0e9c2a10aed026e05a809a837317bc2f98ad481632c0c84e8928814317bc001409b809a133c1a586b50d5e028404d854f1aa902861a5834f00a601340ad80a106aa06e41ba81d30a5e0a8c0588219046705cc05841d3809a133c35a86af013506e60ad834b069e014c02680a1099e1ad435781b90a5e026e2bd8125037e026a0dcc3550372074c1b784e1065a24620e9cb031252224c0e9832a83730c6c18c88c510a223640b9846f1dde0ab2050c699099e11d41198cd7019603f405b84c70a5e0a441ac831b063223ec2fc81b9014222da1acc35506b2224c1b7c845021a221a1acc2a3065b074c1bd832b86aa05cc84e872d0c161d8419642918fe63552082c021003a04120cdc1230191056e1a58347016a056a0bec11f02ca3c0c01f810482b737a41b7412f9c7632c407e8e4d070209aa096c17308de3bbc79c410d82e60862026c0b50099034e550892d01aa2cca067c833122902fe550831b168502d6277812c809b0d3c1a584ed009a335c05a86af0d6a08cc07e80b7017e15442bb40bf83820dfa05ac3890d6a1abc2c083d519ae08cc07e80b71d060eda026c551009902c608688bb01aa221a034c0cf01a621fa026c34b069e04040ad838309da014c25583470d6a1abc1bc85770af606f40df812f06b201a40588fa319da013405a8f3d1d8a0a44504906d204a401c7fb901d03da3baa058c34709da056c1bc86af0d6a15dc1a7857b037a06fc1a58053070604bc1ac8a5f098a040435c803305e21a64184817d016240fc7c6819b1eaa3b141489035201a17ac05f40b180a612ac1a786bb1f1e) (ReplayFast.packedGroup 6 0xfa40d283a11cad05c61d08392814b19ac15c8248809719ac052804a82df2d5c1ea8404829b19d423d8e56824b0ecc1f8803f080d042e1e8847509d20492005c00b02de073434b81cb0541026634b823480170f242128d2f05f61a5c005816f06020f24212809902e2099414883511a5e110c30186bf0ffa1e6c2d78225059e19dc0a68999019603bc14e810b0c6a00f42f8832313d1042e085832321122792180c3d302dd0bee1918a230be2285a148c11b0541099611286970b7616341324171844a0f3c04a826482df109417a842502bf17c433c4017802e0a2a085cc2f0bae27c200bc63508da1f1423984b5096e042c8378016829b0414028c0510222175c7008c0e8223279426b89e680a3202426984dd00a1041623384f9104102661e8811f09e230ac0b78d93090230cc0e6822514f60704148805f1c3e0fb407481708017109404c800b0d2e0734071c1cb0605026616788568017002c17d84fb084a02642188447044a030c07180950875038e16786770d2e0f2400385bb10560f3c1758c4b0222009402383f0818f163c16782bd02420c046e040c38b6210ea04cc431059e0f24231800b05f613ec05484250d2e05342238225018e030c04a8099020a07141af80e3081a057c243435f8cee19c47a090ff06bd04161678677020a0c0c14e81c3003a10340afc2e90d6a12a2082c40f002619c424380e3803a1112061c225059e19dc17d83c9084a1a5c00385bb0ce20f3c14680c3038a057c743830101c60414834415f857a057c21482eb095241a2061c6970b760a341e78677059e0f240038671044a0bec212904f0606030c243802509520c0419ec2bd0851031e16786770d2e1a8c1a283650ce20cf40c780c7090e00741e78445870a1112223c3d30861053621882cf0792118c00582fb09f6109434b858f029a111c2d885af01323704180815f05d1111e1679151006d026600c8099088b01941f6430186960bac021904c829b16342c786650cee1a5c1a283651bee053436c839b1b76062c0c78dc10a5a18fc59b804305350bee1e4842507a21a5c18082fb0862111417486af06960af4324444586020f2434b83d105f610c423182e908830d2c3b242fb8cde0bec266430187a230cc3358e2a801711242a683c90d2e1094220844508620b3c2248301012a073422986770016119c2234301889210c41678697039a0c02224c431059e0f24233844d07921094220844508620b3c224844b012a1b4c23386770d2e15c40df8453001601dc15e86dd08a2111e223830288a7119c350873900260fac29f87ce88a3120c20681bb0951113e00e824e88970f2421882cf08ce1a5c225844d8f9a1ad4174444b859e06fc0de830887370b3c1cd83088893119c2bc8449037a06fc04a8f728893119c21d44438cf6110a223c0c3090e00741c2806507d5111626083c8888719fc62385d713fd110623383d109da10ee1f781a500c910de335858d0826128a0a6c14d03f9104e07d8412886b163c335858d01e2128a132c11502be0992219c1c5049110c62128856885b038c5dd4125824a0a0a035c06b03820e72214c6ad0c85109e213888309b62b62213c4d309c22212212cdb706360c941eb80030be2222a210c4e900c6243c0e08f02832702e40c9441f8fb20faa20ec3670db2070c150441589da018c0f18f0283cb13b403181e51e050f2e03183c1026a0f2c20a8024882f078c0b4441581be33ea209c0e700491026192884c8807136c26988be88030c9446543ff8d2e046c18243f585b639fa1f9c22518650f1616783c487bf0c6c57743c987920f7a1e5c063026a0f2a1efc31b1c250f5e11183d38d2e0efa1e5c3c1022e00921e4c11503450f1e34b83c58446391a1e1c223149d0f0610f825c82b705cc0ad43bf859e391a1dbc31b16250d7605c80fe842f0d74746853502e6085a087c54b021d0e7636984650a4616021cdc1c30db10e461a687e0871f14c42388d3287171ecc412433f81e62662109c34b067d084610881370426367c20b84231d790e26726830487070b041494381841e0baa1bfc46d09a631fa1bec28d07f10dee16282ec82b714c40ad4379838a12a21bbc31b00050dce2aa84c684970e9412540e381ea038a1b7c2251415084e1098eba86c304dc782433f867e0baa1acc51b16710d261a48d9c867f19bc1fe43318da601da197c0f9069a396c79f432d89a61f12122c2451dd90cae2908632859b19b433186690cde355c2e0402b86d600aa165c931056f0c6c09742b58c5a18e480b412f95d604bc57d42b185660adc54e40ab98ba2c32054c0ab01510ab61568313061e27f2156c9bd06462d92152c0f108090a861678302853b1a843388289890a0a22148c16f08fe30c2144c48300490a1e1438b8306462702143c313050b0c3c50a4279972a0d4c5ed426d871e09e2124c66b067d084667f82111e56108c7d5423d89a613744f94233972a07e61878a2483d7289415a899a83ab09245ad41a1893641a20ccc4351295063618d82ae82fb23ec18c8b2a82bf1abc15e8642825f2c4429e8aec822719d43b54111807e3dc2087c47d098d043654685f71539041623b848501fd03f681e862f2025034e144828481a3198c33685bc819f10ec74f8436818b03145f88601151903162ff85fd14b502fe2ff85fd14a902ee35a86af09f2)) (q (ReplayFast.packedGroup 6 0x14dc09787990f36182c3f740c78b92001c18d80c681a31a640a040a7814e1724003831b164604542ff8a94814f1a6c18d867b014a018c06185c9000e034484c8b0915822bc411585370ffa1ffc3cd8705025e2b8427b80ed19f205ac0df80a6825f16543e240d18b92001c068810b961204542ff8a7e81a319ec2e480a5000e03440708ac115e2248c1aa853701f3075c5d540e189ee03cc1e583a11ac103462e48007018e034449181150bfe2442068c5370cf617240eb8e8f17561ef42ca83550f360cb45d340c795e204542ff8a6e8187018c2788f03016706fc0e08e7c814b030c1918a11000e02942fa8993069602ca061c007016b17242eb85f1143102ce003877b014b02941db85d1016502962e485d70bc10266411829a812b17cc33c406d88ee146c02fc2150172129a01ac47b0ce1004e35a87cc8017231c18f812e800f002c02f833f00be0b3c00586970792001c00980fb01ce37040b8806d006a0f4423a84e903960a0a036c0fb01ce370407c82cf0cea1a7c30c824f06de104a009c013039a001a009c00700be0b3c0058697079214ec0098171006a11d427480e0806b156c0e0832a80270f2429d8007001619ac01a83ab002500d66ef840507fa13a428d855a8027002c3358ddf0cca0f2429d800700be0b3c33a83b3006a004c2ad83d109d23a2a009c05f059e002c335858d081a1a5c28d8c13094d001e02f82cf0016109434b83c90026001c231806d01f6039c07c882300ca370404c80b5054e0fb4052809522a102d633a83db093216ec338863d0409026607d80e71b820e841ea83f3082501b61e4800708c6002c02f82cf00da01043b2406d8016017c00980070d2e0b3c03680d1059e042a036c2cf0d2e0f841ea83b300da0384619822508f5001e1e484250016017c04c80b50d2e0b3c07d80e71b8205c403283eb17ee19d403283f107d612643388007220a053a05ac697059e03ec0738dc102e219d41d083ab0936104c6ac8671044a01940a740998132002c02f82cf0792109405a80c709cd02d6085849504260af405a82ea81330264005805f059e1a5c1d980c301a2038633a86710d4e128a061c2cf0d2e125c7a040998016017c167866b0216004c02f82cf001601b61d981c503920922009c05f059e002c33a84250d2e026403680c302e2038424c849f093a19c40098bf704ca103a070c6970016017c16780c302e2026421283c901c2149c02e83ab087e14fc092cbf707d5038634b800b00be0b3c061817100da0f2404c8675081e004c3388495092e084c07080b505dd038621282bc8187017c005858f0b1a104c1e48099059e030c2d7882b05d5030e635805e80db026400580c300be0b3c212869700da03ec070849b08f60fc4112809f061103860b88675214a3244338406d8d2e002c02f82cf0132030c0b8867500da103c0098671018e03460a6847a818f049435a82ee8187017c167800b084a1a5c1e4858f018610dc1cd83090d5a031c32440998792017c167800b0d2e118c04c863b01a203840b781718cea1a8423b867082df19d420780130ce2125403b876481c302642d7803681a30f2404c846300be0b3c00586750d2e07bc207801301c219c423c80d102cb053420940d18d2e017c16780d1029b089472340d180161a5c33a805f059e0f24231809903de103c00980e10ce211ec1d980d1080d038616786750d2e19ac2c7858d0b5e104c184840502420ecc01a409980be0b3c00586970132089407083db07c216ec335858d0826042e06883fc81c30f2434b800b00be026411282cf084a02942dd858d086e104c068c6b505d5029634b8099044a001c16783cf07aa16c4209814d080e010419e40998b7a16fc335858f0b1a104c0b7405f8132073404c800b086213dc1e4842502160344052805f044a025417e83e9037e0e84078816480bf002c218809900be0a7461984bd1b82045c070843280bf002c218809909ee19d41e781bf038a372c5fb805f07b2387c078849b029e05d202fc00b0862046c1e780a509ee1a5c1f8805f071102961e484250016042c218809901a213dc23181bf03de103c0e480a5044a16bc04a829d02d2059423d83e3072603c2052c099001610c40e281c909ee05c414e8c33097a370407080a482e3002c2188099039213dc0df83dd02d1034627b8697000e046c0df80d10c821ab421a812506de0662068c4f70d2e05a40b283dd00be03846e085ba8133002c21884f707921094085853b01a202640e581c103160cac5da829d0ab608942d7847b0d42069411a40998a7613dc04c8225034a07040e3832b0c82156c3568477094e2d9c5a0812502e1069627b84670ab6071c23b851b094e2d9c5a0827102e3038472f40d1801610c427b83c9084a042c06881710236062c0d283e9176a0e8439c82250b5e05320b8c4f708c607bc207811b0026062c5da82250b5e0a7423d817102990a7627b805f07660fb20c5c3cf012a3dcc33782711c990346005843109ee1a5c1e4800701a208940c586410d5a10d409281998b760f3c0a6418b88620f24212800b0236034411284f70d2e0a744bd85bb0cd6163421a804b04e20a9407886b5085206646e08249057a062c826429d8862002c08d80d1044a13dc1e783dd01e2059a068c6970b7a0344335830904e2045c6e0426587d614fc21f42358cea) (q (ReplayFast.packedGroup 6 0x1912042c007028e0484003808b028e008402b842d02c2001c07081470042265402b81870ab6104405c84fb094202a400c822f05e2002c04e9035010a05fc0984085a072106c0428f5482633eb404283e306c204c20b0c057000e265441282270d32051c091830514ea0064240808b037e059c13a81cd1c5600a4042821b07b620ac32086ad036902e602b800701c2051c031811701ba077c0b0405781c2001c4ca80570113128415d804d12960a6a02bc69b000e03840a38019132a022402b81e7029a08bc11382f102d213ec0b6905f0a2e1dec1768b5d0cd61abc35a80b701720c0c6a081cd17520f8c0c7c0a3118e04c20b6c057000e265404e831b0c0221aa0b4c007028e022c1138699024605a482f8a75060a145c3bd83f704ea073417b882b005224020b4c007028e048c02b8101044e12040648167838a29d202bc0e100c63aac02b41319eaa3c147d68ec31f95015e00380e1028e045c0848063029a26540c8816700ae05840b484cf019600847388131072a1eaa0b3c00701c2051c0a681090322018c4ca8117004211540c78d2102ce05a41ca80cb03a21a6c0b687bd0ad629420c7c007028e00844ca840d08aa05340c481170212133c1f090750cd639641a881cd038a0fe452e818f10061b9c52882cb0acd064608b8699003e12040e0892e826306241a8816d175210343fe86ad026229740c7c2b70d81062e11383c681c3001c0a684a1076a145c0708016829f145c09a814e82e30c6c383416d8f36124c40340378b1608a401b41598c4a191204ac095020d053e00b8117103505366cb8006826307341bc4109859e0e1a00bc66d002d0386090881a802f197c00b40c789420e9c1dc4057837e39c200bc0570609001e1e480170da6026c00340a5a0f2312a04dc69306d6154c287400781360f2400b80a51082001c06380d10092038207cc40311ca300a070c325034d031e192801707920294420809b082a13b403581a681370f2400b80a51082001c04d80c701a3119c27c80bf90321cdc49f409b814a0f2400b884109da01ac05f40498c4a2b1200bc049126e0ddc04d80d10792005c36780a51c1e20e2068c31b01f101663ec89548093005c04d8049014a016471a831b01c2000a02cc3c90d261b3c052831b01f217d47078a31059e0342024c09b00920f2400b809b014a0424701831b026213ec0b88e3500b217d408a909682631a4c0a681310005053634986cf01f217d47078a3102630dac1484109879200ac00b40f98be61cfc08a8ace81a319d434f84630a4e01741d5843f167a42d41ac40c78b92031a04dc017000e0f2418d85c9014a026c08a80a78bfe17c4548409b8d9e17f45688e0f106d005e053809b1a86029c04d8017014a03846a4409b814e026c47780a70136005c05280e1107d026e04d80a706362c7c08a832510ea17d4474409b814a026c00b80a7079214cc18d84f7029a0cca066c5f30005026e00b814f0cfa029c04d80d10d3603b484c80a5019a14dc18d8abf09ee018c1aa816b03a22eaa068c69b0136029400b814f0cfa029c0668537063603841b18abf06aa2eaa066c0a506360384577409b802e10840524017814e005c024c31b160e045453e85f518e9005e053801711de005c0538171014e053c04d8e03002e012420089a305ae03e2024c4010a6e11b4024840913460b3c1a68c7f0f7e1ffc172822b115101260eb8325046e0d544544017814e026c06880171842012484c883e809302940538063188e0b5c4bc831b16362cdc1a2811507820dfc0658731019a05b413b401781a2029c04d8e03029e19f400b8c030092426468440498a6e254c0eb8e8f17561ef418d83510e022b7c36c8b3702da064200bc2d7014a053c33e80a7002e426418d8aef00c611b408483511d820d240b6804915f9005e16b8129029e19f405382f1063604c429b80f912423a3c3de87bf0f761e6c382860b002d04c60538aef068a2fa46178365031d03e623685370cfa2cdc1a280cb06fe2edc3ff879905161e8c0ac40d1814e026c70180d106362c6c08a8a8f0bea3252068c0a7029e026c18d867d01a2065456f8c03213214dc07c895281a302940a7867d014e034484c8abf15de0d5403181098a6e11b43d38b9f02122eaa068c0a701a2029408a80a702620d540318175173e3d8c11b8109819604246c4417594da17d46204131822a029c52385f51791034655f8aef06c604c204dc0d10136029c1fb89a282e30c9445f40d181a2026e05380a5013606ac061816f91ba137445f409b814e029404d80c31a85026e0a780a702de23bc33e831b01360c9449b888a81370c9418d88a9111621341aa81d701362eac46a852f0cee0b3c0d7817114ea0714147826e82e30b3c0e1881305d105be06180a4829f029c003814f178e0c6c1fb8b12829f029c0038c8f0cf631cc192835511ce053c34d83b7059e4264079897105d6075c35a8bab009e18aa0a7c0a7000e323c639832511ce0d5433d8c1912de0c6c589909912e2075c04d8bab046e316c2978d29187d042e18d8816814f029c2e480070636205c08a80c7864a17fc43b40a7814e031c2e4800706360fdc59140c78d36001c2e480c70215053623183ab127d042e18d810a818f029c06880c70a66050618d85f1000504be18d8af0818f172400380c7025e0c6c1fb8ae0825f) (ReplayFast.packedGroup 6 0x22c25083bb010906861c281a083ab00b40ea412b8a3a04aa0ffc58918ed07de33b81f683e30b3c6064099868217dc04c41ef85f217c40eccbc1109a07644b441cf9172247a0acc0470eb1038e0ac811501c6365c028c0510bee17bc6a340e38696038a03ec34b049a3a9c16981ab0eb201f482641ab84fa30120d4c40d00d9065602383bc806b1a3c34f8034830f214c7f041698cd23a9a0accd9707ae081202ec05d132100d66e0803481fb03d41d2832e81db104c17740b59ca20ba202ec3b30742104c23d8dde80ab0ad407e4005800a01542e6805d016903362f98b48816b0c4c02a80070ba602662f78b7e80bb365c4ca80cc80ab0014003831306820014003805500f1012e27c8461009501561098005000e069a028c3130681012e1d6893e804f13742698aec80172d4c2698b5e8013408c77c902f1fee3d3c812802d0b4a1f2a002c00500160e440038009000a009c0d5800b06961a7c3678113013202d2013c0070356002400580b50576026423181588017002c0d58009000e009c134823500b9009e23181ab0576002400381f104b2411c14a822d003632da004c1ab000a0024013834b0cea001c0f782e880830db40f381ce804f002c004c005035619d400481a9004e0a5c753402787ee00260048005000e05a427b85b2801306ac004826905760654002804117f2012a004c1ab004e012c1a580088097001400380ed008306ac15d8259044209543e1825e804f06ac1a382bb000a009c168804105360154041402783560d1c351800500a20704025838b0c76009c139822105ba07fa013c2df08f60f3c1d0839312f6009a028c1ab068e10ba002c00504a2061c05a81aa800b061c002825300a209460d58253030e01ee15d81a921b20962028c67703560d3c00382e905a60b3482683cf00f63942004c2bb053606a433b805121b20a5c1ee85bf05d6002431d825084a70fdc0c341ada09a06b4335866d0cbe03240e5824f8392143a11ac2bb1b2e07c612c9047052507061a7807b066902d60dc80b4820b0aec77881a881330aec1a58105035101ae4ca8088800b06ac002806b0132383c35781870352077c1fb827c832b439412c418780d6061a082d047032902660d582bb020a061c33b834b03520a5c04c410583560aec1a3818705a2026604c82ea80d700140318eab03550146872825a800b06ac00281b9001500160028ea10169001611a8007035600144cf803d828e0d2c1294005800e002c00284f900d60fdc082854d03e20db4207806b08ce001c34d8287204a409c2eb84190be22782002c00500160fdc0e0803d000e0a1c2eb8313137d00f60f88051000e0a1c156915d0ffa16542f8879b0f8a00f2002c235001606ac002824f028e094e0b78e04849f06ac0038005001602d41e88677059a0ba2105c0df028d04962318439024a082a0dbc67d036d02d600380b482df19b416982d50671036606c85c902dd06ce2788e28824b06cc0924249800e0c4c192889c80bb001c124405988c61d5c29383ab00b20172125c7d90ae5092668c85c906260c6c55740b5816a0a1a109c249028d06ae0d582130626051c003817105aa0c941c388990c0221b2124c2d5070d06ae4ca821282df06ac0b7423d87660e8472840ed8b66018c07684f70ba908de1cb859e846b001c42c42158cde389207ac34d0f4a0bbc07a8e508427001c102c31302f305e451d85f1147905e62fa85ff16fd05760bc85ff02b907c60038179040a175c0f883531391081600387490bae05e20e0c007062607020f8c9d90bae2f320f7c2ef05a60b341e7841283bf0b4c1c041d1867629842fa8c1a838f0c6c514416988c60eac02e8b6902d107064e485d7170906e61a58e52836f19fc3408b60836b013415d8ef10c51069e18988a0834b13ac23a852704960c1a0c3c0070b6505b628c821481c719dc1fb81a9052e0ba2005c99f000f002c32380068017002c07180070d260b3c17681090f4a417c023816781fe02dc0b3414d932a1412071c16d029a061c005836b00161b3c349850f000e089c071419982420c0a0cac42b04b50646026862881371b4404d416d8016064416d869302d906460a3800682db045c0b3c36b0605044618d811082c30dac0f84131989603fa088c1b9000503360b08c9d0be62fd2050c3b100c613dc088400b864a04c400585cd014217bc47840a1800e042418d80a10017002c18d80cd11ee224408a8166819b0644005800706360ed41d6816d01990646250800682db266428b80df103504c6098800b000e18844d5410f8d3205b40a38123021d061e18d82af0b9a205a0b3c5f510f105862f785f917e503360668ad4829f161c1e14131829e002c0a6816700160534098814f829a05840a7800682db0eb4230807f02d32fdc1f441618646002c0a6816082cf17642e8832711e5058618d89af0b9a26ca098c325026100de2c4858b0825004632f866d0cca19ac3398011039200da098c8630b9a219a088c93d1a41038611e81108017002c0a6829e80af1a5c111805681730af43854085882606da02bc1210609002e0038647000e03840a38021011626541138057085a021425082bb009a0a4c0c3825f07c61924356827d030a2ebc05b8021082202e415d8d03015213ec2ad84a1013a002c12f903507c6106481c40b98576128428b82f704a6)))) (q (q (ReplayFast.packedGroup 6 0x2eb405b814504ea079c01981330152035c01680d9008100b63b390088013003c1a68155008e0d2c0768081002a0d141b686b5093e0eac5a881e7006600241f180c51fc23d44816902902921594439884a8013003c1a2834d069600540aa83ab0d6a03b45a8803303ce0e8424f804701020db4170822f04ba2eb412f904703d200b408c83d50c7a10341348103001104661f78029105500b677d8fe11ff240240ea802d0ece046437741038292040a00ac00f0696365c00a4155801e417c0a5c34b002905161f283e303a503b6007834b01d904ee1f28bac80bf103402f413783ce02a4099c25b19c20952094c01b1759049e0ce8846821b080c1fe40f597060c4447640a39796099c54640838b2205da028c3111721003e1fb800f01ea020c03d80510746417a028c00f036e0142041c083001e008c0d581ff0345020e00781b717f501767a890290846407a028ccc300a1010e77d81451fc100ce0938032807732142fd8a84801f0fdc021800f020a003c633804300ba02d4753827f06da04a4170822f00c60e7c005862101b609140698ffb20423bf401d805b0dde17941038c6d03da400c823900a80bb003c0218ea705a6319c0414051801633d2021c2e90cda145c00ac00b1b5d004e25d837c801f0fdc00a805d002609340dc884100a2056402180ad0296005402e801300a209340ac8043015a018400e80cb1d4e19bc1b6800b01b6003c7968137026615d42b785710376132c205813a801f198c2768215026e0f44007825c8027394c009800b0145004e086801500ba119c33b82ef05d201440ac80cb0cde19a416a804300c205541f583f109da004c005828d02da04ea086c05d05d219b4028907502b20bbc0218015015a08ea051c87b0bfe23b2020c0410aae14bc2ff812c811f0c445ca4077840a043200ac05d05de0ba40ef805102b219a4336804300c2005419a825d045a0fdc1b686d5014600cc03b83ed07e20f4423480a9011e094a03bc0330daa41d41b684cf09f60f4461183eb0c0611a403b851d0492211c0c388ab114623f4471821711b1028e0f381a707da028c1e88f2c834f1b5483a83f7099e13ec1e883eb08d201dc28e8325046217dc0e34187834e079c8568186834f174c0d341d98bf217dc5f841c783b2071a00ac0610cda41d41fb836d03ce097c12e822d002a3cb427d80a3006602a47fb901d1fba40b42cb81d8802b0f44611801507d5049e19280da81db002c280405d85d20b4c337805d07ee0ba407682ef01f6049c11e8f2d16ce064c2ad80408423429411d40ed85d219b41fb82ef09e6127c24e907501da01ec33486d500ed03b6177849d05d219a433b80ed07ce099410840ed85de127424f80ed223210fc3b240ed85de127c17482d307d6097411683cf01d9084615f825e82970c742fc85fd11d504ee1088247129d04de09d8fa3026e3be209dc13b02963b3a134c00b10f617d447c424797422d3c1238be484cb18fc12f413384ca05140998ece84cb3e5c09b8ede84b73384423424991da0c4c44d40c58492031212ac325062224ea129c55b118e40aa096c12d183d014e43c891314962994541805314f109161e7897a847708ec2fd85f90bee294a11dc23b151618045f7423b8bfa17fc52c4231930e30b46378bdb11f6014c64242058bf617fc64b41c792ee31845e58e93183d05e62c3801082d7149c21e416982d208c4774823b1fe505a67ff82451fdd04c60238130803b008400e80fe82b31d64177405580aa410480a8631207504b64bb8bcb170604b463040cd8a0204e45fd409989b201460ac82ee801705ac132800b062605ac06681b700a20c8c4e1817902d20262066c0cd132a0c4c0bc831300162ddc02880cd02d6025c5aa84dd000a0c8c4e1824d01c63a9c0778b87058a394433e8d2b186a04ac3f4859d08de2dba066c051019a084c0b540cd80160c4c06641b780a203ac0b5c00b0b3103365bf85fd1699002e0e382650015020e041904c801709541898051001603341298098801709bc0b58313000a06dc2f88b5f050e2d4c00580e30d3a2df43f58585040905ae12a805104de03cc0b580630be20a1a12ac051038e084c12a4139869604e212ac31302f20c4c12a85f116e90956028831304d2071c12a85f104b6093407583f71d4e1fac06580ef126a2cec38087a11ca204ac5b54255838e095413441c7862609bc2fa85ef00f201bc0e3426f8be234620b7c16f05d909a6066850d04cb084c02841b78cfe0ab407181b6819b0c4c066425b86260014143825b01c634ac5be425b96c62d4a066c5f101990956028809781e6025a0abc47d0d220dca09cc13901de037c0ab83a7016904e617581390cda31da09cc2eb027219b42f1425389de078c1ce41b58a4e013a037c06f1b2e06d2128c4ef0a9e119c410423582e60ca20b4c1690469009e0138ad909ae2b7211ac6770696093415d815501de3afa102c79b08da18d43ef80cb06f505ae27a81e302d504160318eaa81ef17d42f9886e81cb1a8428c833080a3014442c40c181ee039440d40518626227c18980510182265410280518b6606e402885b301c60412052c0a501fd0886367869f1af1073e34f86cf00ed06f627481278cc608541e68e50818317d42f98a388027049c0e58f2d018206f400982ea832f20bc0e7403792fe00dc0cb40858752) (ReplayFast.packedGroup 6 0x543678013002a3a8401e800f0016002401c81b5006600fc4ea899500f500fe0058a1d138e2814345846f00a100e600a803d001e094400580390a5a073c3a34039807a003c27580f3145e013c35a847504e20e8468640138aaa143c0e281c91912004a00ac009010208cc0408015007e00dc0428038807f020403981d8807b00f4750800b006e365c01ec049008e002c04186cf00c200fc5ac8b6516862de449d805b007a0244036403d801600f4034403f808e012404186cf00c200fc00580410122275403e85f100b101f60238049010601840208039827200e2020c00b001200f402086db17ad00fe0058009144200fc04885f313c50186005806100120394399805113aa00f403dc5f100f500f601e803880a3002c5108a1d138e275c4858a050b0a0b240b985a10dd60ca2024c04700a2073c28d834b0d3e054c367811300160214004804900fa17b44ea407d93ae01f450a40518016011c0428036808301841648287061e28744fe89ef00a201044f140838102011c0dc8083170617dc5ca408380120a142fb81f88103002402381b90101016e02d8b6481030a1c2fb89c480fb01844e38a05143a27f44858583071d01260248a0c80f728541878b8280c301845b2868917150186345868d1891011e00480610016011a03ac3130bfa26ea030c99500c1005600a8073801e002c0664047808e33d418785ff1481005600a807680db056c5b8406180161d1a02dc4d116f101460708a0d13fa13444f74049861e2de2023c00b144217d44cd403f940a28344fe8531140a27bc48589c70432275a019cb59061e27ba00ec03314b617e454e400f801238dc42c8009803a00fc0078009059e088c1ff400f803a3a840078d97006d00fe00e803f07ae002201fc01d0d1e0f14007801d1d4200fc2f7805111f100de4c08e1a803b0fdc00e834d00c200dc00e8047009203ac03e4049801e011c00e82210a0100de02380fd003b00740048115006d007600e807b006d010e3498160806f011c00789951b5d0076023800f0cee012408a834b1d4e093416280cb055600dc02d801d0272319c05a812b008617dc6518c2d172a31bc03985830d161d42021cbcb12ee318463c806d0fce1e8200ec0490cee0d2c02382ab006e016c75382d3049a045400e4037808e0d2c08a800f006e04e404b8c67016a04ac02c85f7008501666308c4500b214c463c4037822a011c007803f006e17dc07a4037869600dc04c4043994631445ed8c2d192e2e54039846d008501ce4c38bdb04f22e541208c6e80b30164096406d97962e0c11a8c608093003c03b8995008f0fdc023807b009101863bd800880bf25d464d405b849a3a9c07d81bc80b32f2c1a98b8280ab028c6494053835220740364049801e2fea023c00f0e8d00e61a5809880271a442aa847d0072143c26681c50025010e16486eb043901062c1846d046d00fe04788fa806718042fd8bfe801f003c08a800a803b056401f8bac801f038c0078995001e417c0078213001e002c4cc804700660b3c3d28f6b0ef61ad435783f7000e0bc41178043003a0d7410780ff04f602f405b805f16ba145c18181bf0c4a01245d484c107c20f8c17b80a90081012615f825f005e05141f183e501ae015402940438762003a019c00f20be003c109800b059e003c3498999008e1e941d8816680371c8c6d9400f81c60fdc00581a30eca010c00582cf0f4a01240d187650016001c02c8699059e19dc231800f006619dc041400f88c6006c1d78061001e0fac100805a8067033c1678677010210fc4cc820f006601d202cc0490016047410f89990ef6037c354805880bb06fc039404983461d94005804303461d94024808d01a20172046c4cf0152118c05f404983461d94005808d01360122046c08d0016001c27d893703ce07bc7f5408d834603440059099026a1d9400381a3011a062434e80810fd61fa43cd860b03a2029405383950f8a05d2053c063024902962f885ff15022a6c538822b1491023600580070346018c10083c10eca118c16786770d261ea44068395073e1644338846b03a2123437087f10d3a34ac33f80a7187d020e35386b5014a425202ec8c30be203e202dc3cd0105016634c82cf0cee04d453d811f039a02ac1048025071a1332021cef300b101062ad818e806704ac2c881ae805b1aa401283a5103a02040b54015805a00cc00a40398aaa1a441ad81570d5a093a019c5f7005b34f42fd8da0802b17fc51f400f875e06c2004c00900c6003c6cb8014801f052c007401581162eb2004c009002a05bc01683af073e3944176402d8882003a00ac01501da003c1a5834d0d6a00b4231843f223204a4040402d81da417c0048015001e0d2c1a683450d6a021c0168b4b06da05740f380c5205a3df47a88fe10286049a016c00f069a0d141a58015001203b482f80330d5e021c354822f053205741b6867705c2079c01c83e705da19bc33181fb018a3df47f0805d005a04fc437403989f612ac0ae80c503ce0db480f8f7d1fc23bec0218039027a016c7e386ed0386023472e8fa48067002400786b50219002600a800f068a0db41a5834d0d6a1abc0aa804701020024323851701160d7407f800b02762eb405b80db07b205146c981368013003c1a68155008e0d2c3578081002a0d141b686b50012083c1ae80ff0276)) (q (ReplayFast.packedGroup 6 0x133c058801d00b5008618d886a8003006400080b90041009e16d806c8003000400c8031082a023c039801d89da043a000c031031600c400e80190da600ec06884670002078468d81cd039639c2000c0270001007605980190062012c00e4001813a0234151810106ea000201dc6470063006401b8b1900fa38ca013cc1d004d000603880870001009e230807f075a092c8324019806e006401882f5004e02aa018c019006e02640ee8027932a00f2010c0990bf60b1a00cc0370076006401080311a92047c113805d14e9008600c803b006e00c46a48227008600ec00c80371a9200c43238cbf004e25f400380670fd61e6c0a3811700c6015c31a401980321a4c03288390075006601d800700b2013c34c814f044e051c00c80210246024c182835100ba08346aa810b06ee098430786d6809f016401d800700d2051c0278af91aaa135c0318647022e019c6dc87eb08da1e6c247805785e6032c2cd80ae809f00ec02c8069044e051c02b8007009e009c03387e90fe2182c3738b3f0151013e192818901420ec441d80611e6e013c0cb8e2080d30c6c01d4059807600dc4d18059009201a40414059806e20fc33d800706362bbc028c4d70a6e014201dc037012e31e401d822700860da201dc037012e31e4113814700761a64091830300ba0da201dc037012e31e401d8147044e2c3c542836900c6191c08b807b00b100ee01d8097812e028c0a380190042048c049805d016d028e04b80371632030c7194097812e28d42fa8002812f025c3498daf00cb089c0328146812f14046d78227028e02dc0318647022e01ec05180598bea1d1c0528463075a016404b40a3953e028c5398a931532299c13182e30a6e16143ee846d19b502de04685f5011d02d6300809c816705f42fd808c81570c8c4c540a986ee17d446640a78d062eaa04cc23f146902160bc9074806f00dc08a80848067173c01982c3013102966558c29189e025464040a3950a2a7c539809514cd026630d80d3203100f6300803c806f00dc0af4097930603546144095973e0dc418a4041841e0102048c08f00e717cc04e4037806e002403985f1011f3414001408d90f60c6451a407d89f201f201bc037020a02160398cc2810701d400f403780e6164c01b408180c624fc0d9819480fb018c08d841680f7088c41e4075823e1a6464184f101ba03a40128209079a1322024c2d9009101ce03a80730be217fc0048323132d01d618d8bc300e704540a0402b8d4200aa036c4810335007e27880b3003d01a63ab802c80cf0c6c4a440278636009a032c36b0331018618d8bb080b3107c03340538d9e383a028ce2106e21fe201cc94713d100b60168039000a0c6c1994011864a0042016c0390012001419182870ef60d2c0164049843e35ca01cc03900921dec1a580050ec900e62fe809d020e001401c8d0305760c6c2ff8a2a80730c6c01c4049864601d400485fd061900e601c8b170bf22b3a01fc00903e1005e2c38016807b041c1cc40398bfa0bfa016c03d007100166cb800500c200b4407403186362f52016c3b1000b1284005802d000a133c01883a3076a051c28b808b0cd6016c091821b039a024a018c00500c2014c1a7800b005a0e8c1da806900da00fc7048050800b014c030802d00620444016885701160ed40028065057606446aa825f04b2436402483e306a220043224031876a0e8c0308053069e0e54005802d000a01a40368031007e39346b980591c963adc34e406d869e018c28b808b0cd619b4036904d028e076c54b406d8cda19ac5e9814680d3145c045866b0cda197c6838a9707ea061486c81910451019628b866d028e0d3c3678a89030205fc0d64061805a044401680530112025202dc31b084d016633f867d025d014e016817080a300c42698e4a809f19ac0608f3e809309cc0fe893d076a0e8c0fe403f999e0e0a016c1b90646002c08484a1075a0024016403d8bfa17fc4c64039932618044ee403583c61f8c0e5816280230c8c430400f801e24dc0084033856207aa015c28903ed008e88c82431e0500460078011059e010a008c011001e00ac011402d864a03dc4324023801e04540a681a28023003c349841d002200e40048023041e00f47508228804700e400782cf0d3e19dc01680390cee1a7c007869301f6002401e82290046428c24c80348023002401f90d9006600e400786770d3e1a4c0088049009e068a01fc00f022a00fa027c587026241d201fc00f009200e4008820f059e00241618275013613ec01f809f1079012601c8011041e0024024403d801e1a4c1df4011801e045433b869f001e0b3c01c8011005b113c3498164802300440168039042203ec23c8035893600f2008c0390d3e003c167802d016200445e8849b1a25004601c800f0d260b3c34f867700a600e433b869f001e0b3c34980110ce2068483a40118022003a016c00f007203ec07382cf0cee12640168183006900b600780390932013c11d869f0d2603ec07382cf0cee0ba412b90a30059013e00786770d3e0b3c3498039093219c4008c009002101260078693008f0b3c020c2291c8d00fe05481e702d21f4c01f8fd11fb20a047ed403fa17e215201ecd210012019201cc999001d00ce16081f2802b2fc463083fb1925004e06f80ef0049003e1fb801301d6003a009c03d0d22) (q (ReplayFast.packedGroup 5 0xbb2006c001001a001434c80090116011a006c005000200240068011007e29ec08e81f50ef6045415e81cd185600a4732400d800a1a640008009006e004484c803f023a07d44cc81150586005c2e78019004600ba002c0151b2e0012003c6a90ef50016000803700120014006800f0042032c079801d004900160028d9700290016000800f000204540008011004203cc0658015059e002401b82c3000e0094002801f1079001600080df002a03bc6e080f321321a5c1678677006e08943bd801300561aa41a28193003609b482b90b5015a00b400240118022000200ac001126e005200fc09f047100560108001002a082c00f82cf00122d74020401f80120ec40424015803e000400780150012008406580250022007605d877a800f2854003801c804b00dc01283231936311460f809518f100964fa8a07142e02544f440219332000200fc001001e004416780090a6603cc1758e870d5e1ad400f84f5006a3d8200fc0370032007c19189771936311402f8c79056645740eb86f0803f27d45038907142e28544e88a0f0a6e075c26b8355014d005600a8115000100560008037001200541918076803b27d450b8039142900664c983231519005e4cc80090586173c00782cf006e133c0a882a1060a0d4466790b5005e00cc5478a87182a2a2a00ac9930bf6284a008c009006e00360088a15064223b2002c9771796318400a805502e63f02000c001000a215c0a38117002e145a002c001006e0bd4000803703b9000600080050576003400c81c10062145c250881b04be0f941ec8e8a80330004002806b0061001600c80050039006600c8021001a079400f80908043003400c8415003a003432384a1028e04041d183b50246009c0e28092803f265400ec00d003200dc20a82a8803300740028018803b2fec4ca8019801a00dc00c82a9009213c46418469010209ac1e680f08033003401b82a9009201d401b800d055201240d2801e801b000400c8841001a00140068037003a0d5c01b800d0be60b9a00ec00d006e00640108007003a000401d867f00a1003600c8001108200c400c80010a2e162c25082bb009a0a6c0228589004a19b412c819121b200343358e59066e03240658367132a02243238a9700e6029201dc053033d00c600c8037000204141544005932a001200cc019006e0d0c0bd402187be311200ecd4918f100664ca800517f5000600c8001003a02ac3008106803b00dc0008019132a0bd200cc01d00fa006200ec0190136000401080b50002355401b89a3000e006400e8031031a031c5628603215a04841a88e70806300042fd8020803b000401b89a30032) (ReplayFast.packedGroup 3 0xe000400780190016004400285fd000500064ca80050be20002003c5ef0001000e0098009002900060008017001e0c2c00380090005002e005800c8033002c3a3401780162e4200ac00b13c5001e0058a20800b001c0048004802306e4000806e801f0c3c18b8323001d002e000800a800b001458c8001190d003600682e100120044512401380020c32008c30f001f000455a800f170600040dc8a410bea2e42007c0010be22e42006c00100f1001e0008286800b3464000c001000e00346cb800500020b3c33b800d1ade004408e82250026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35581 : (runProg 6 (evenMask 217) (s35581,get4 s35581 0) p35581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h79 h82 h96 h100 h116 h117 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s35581 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R Z7586 u116 116),(R u1 Z4 1)⟩,⟨Z868,Z5165,Z868,Z868⟩,⟨Z1893,Z5754,Z1893,Z1893⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6404,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4788,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1077,(R Z5294 u117 117),Z1077,Z1077⟩,⟨(R u121 Z2125 121),(R (R Z5848 u117 117) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3022 57),(R Z6646 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z489,Z4910,Z489,Z489⟩,⟨(R Z1389 u92 92),(R Z5393 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6046 u82 82),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3378,Z6858,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z628 79),(R Z5051 u117 117),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u65 Z1689 65),Z5496,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2506,Z6232,Z2506,Z2506⟩,⟨Z3644,Z7146,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4407 u117 117),Z7775,(R u65 Z32 65)⟩,⟨Z947,(R (R Z5188 u117 117) u124 124),Z947,Z947⟩,⟨(R u54 Z1936 54),Z5778,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u117 117),Z6452,(R (R (R Z2875 u87 87) u103 103) u117 117),(R (R (R Z2875 u87 87) u103 103) u117 117)⟩⟩,⟨⟨(R u7 Z338 7),Z4810,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),Z5313,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2183,(R Z5865 u117 117),Z2183,Z2183⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6688,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u79 Z531 79),Z4946,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5410 u124 124),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u126 Z2386 126),Z6092,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,Z6898,Z3441,Z3441⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5074,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u100 Z1740 100),(R Z5540 u124 124),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R (R Z2612 u82 82) u116 116) u118 118),Z6284,(R (R (R Z2612 u82 82) u116 116) u118 118),(R (R (R Z2612 u82 82) u116 116) u118 118)⟩,⟨Z3715,Z7259,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4719 u117 117),(R Z7851 u116 116),(R u65 Z65 65)⟩,⟨Z980,(R Z5220 u124 124),Z980,Z980⟩,⟨(R u7 Z1981 7),(R Z5803 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2925 u116 116) u118 118),Z6516,(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z427 65),Z4863,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),Z5335,(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨Z2233,(R Z5974 u82 82),Z2233,Z2233⟩,⟨(R (R Z3234 u61 61) u64 64),Z6731,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u28 Z560 28),Z4969,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1498,Z5428,Z1498,Z1498⟩,⟨(R Z2423 u15 15),Z6136,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3488,Z6940,Z3488,Z3488⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5096,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1779,(R Z5568 u117 117),Z1779,Z1779⟩,⟨(R Z2663 u116 116),Z6324,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3762,Z7337,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4762,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1023,Z5271,Z1023,Z1023⟩,⟨(R u100 Z2067 100),(R Z5826 u124 124),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2956 121),(R Z6594 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z470,(R Z4885 u117 117),Z470,Z470⟩,⟨Z1288,Z5377,Z1288,Z1288⟩,⟨Z2258,Z6012,Z2258,Z2258⟩,⟨Z3322,Z6785,Z3322,Z3322⟩⟩,⟨⟨(R Z593 u92 92),Z5030,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1571,Z5476,Z1571,Z1571⟩,⟨Z2461,(R Z6180 u82 82),Z2461,Z2461⟩,⟨Z3589,(R Z7068 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z788 79),(R Z5144 u117 117),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1855 100),Z5720,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2691 u36 36),(R Z6366 u82 82),(R Z2691 u36 36),(R Z2691 u36 36)⟩,⟨Z3837,(R Z7459 u116 116),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4107 u117 117),(R Z7658 u116 116),(R u1 Z11 1)⟩,⟨Z887,Z5173,Z887,Z887⟩,⟨Z1902,Z5762,Z1902,Z1902⟩,⟨Z2828,Z6420,Z2828,Z2828⟩⟩,⟨⟨(R Z298 u69 69),Z4792,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u54 Z1083 54),(R Z5299 u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2136,(R Z5853 u117 117),Z2136,Z2136⟩,⟨(R u57 Z3032 57),Z6654,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,Z4916,Z493,Z493⟩,⟨Z1393,Z5398,Z1393,Z1393⟩,⟨Z2330,Z6060,Z2330,Z2330⟩,⟨Z3385,Z6885,Z3385,Z3385⟩⟩,⟨⟨Z635,Z5055,Z635,Z635⟩,⟨(R u65 Z1698 65),Z5500,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),(R Z6240 u82 82),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,Z7163,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4595,(R Z7789 u116 116),(R u1 Z36 1)⟩,⟨(R (R Z966 u67 67) u87 87),Z5193,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1954,(R (R Z5784 u117 117) u124 124),Z1954,Z1954⟩,⟨(R u54 Z2879 54),Z6472,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u7 Z342 7),Z4820,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),Z5319,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2188,(R Z5870 u117 117),Z2188,Z2188⟩,⟨(R u126 Z3199 126),(R Z6702 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z546,(R Z4950 u124 124),Z546,Z546⟩,⟨Z1447,(R Z5414 u117 117),Z1447,Z1447⟩,⟨(R u126 Z2393 126),Z6104,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3447,Z6909,Z3447,Z3447⟩⟩,⟨⟨Z683,Z5080,Z683,Z683⟩,⟨Z1746,(R Z5547 u117 117),Z1746,Z1746⟩,⟨Z2623,(R Z6294 u82 82),Z2623,Z2623⟩,⟨Z3729,Z7267,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4737,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u28 Z984 28),(R Z5231 u117 117),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1990 7),(R Z5809 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2930 u116 116) u118 118),(R Z6526 u116 116),(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨Z436,Z4869,Z436,Z436⟩,⟨(R u57 Z1248 57),Z5339,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2239,Z5982,Z2239,Z2239⟩,⟨Z3260,Z6749,Z3260,Z3260⟩⟩,⟨⟨(R u28 Z565 28),Z4976,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u126 Z1536 126),Z5458,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2427 u15 15),Z6144,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3503,(R Z6980 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5101,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R Z1790 u36 36),(R Z5573 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2668,Z6334,Z2668,Z2668⟩,⟨Z3799,Z7372,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4766 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1038,Z5277,Z1038,Z1038⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5832 u117 117),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u121 Z2960 121),Z6608,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z477,(R Z4890 u117 117),Z477,Z477⟩,⟨(R (R Z1336 u82 82) u92 92),Z5381,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u100 Z2270 100),Z6020,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3326,(R Z6802 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R Z597 u92 92),Z5036,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u79 Z1595 79),Z5481,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6192,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3595,Z7075,Z3595,Z3595⟩⟩,⟨⟨Z811,Z5151,Z811,Z811⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z5734 u117 117),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u54 Z2729 54),(R Z6376 u82 82),(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3858,Z7465,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4297 u117 117),Z7701,(R u1 Z15 1)⟩,⟨Z924,(R Z5179 u117 117),Z924,Z924⟩,⟨(R (R Z1922 u69 69) u117 117),Z5769,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2839,Z6430,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z306 7),Z4796,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1110,(R Z5303 u117 117),Z1110,Z1110⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5857 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3056 121),(R Z6666 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4932,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5402,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2344,Z6072,Z2344,Z2344⟩,⟨Z3412,Z6889,Z3412,Z3412⟩⟩,⟨⟨Z644,Z5065,Z644,Z644⟩,⟨(R u65 Z1704 65),(R (R Z5504 u117 117) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2556 u117 117),Z6252,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3689,Z7173,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4659 u117 117),Z7809,(R u1 Z40 1)⟩,⟨Z971,Z5202,Z971,Z971⟩,⟨Z1963,(R Z5792 u117 117),Z1963,Z1963⟩,⟨Z2888,(R Z6488 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z389 1),Z4853,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R Z5323 u117 117),Z1182,Z1182⟩,⟨Z2198,Z5956,Z2198,Z2198⟩,⟨(R u126 Z3205 126),(R Z6712 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z551,Z4956,Z551,Z551⟩,⟨(R (R Z1471 u30 30) u61 61),Z5420,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2402,(R Z6114 u82 82),Z2402,Z2402⟩,⟨Z3454,Z6923,Z3454,Z3454⟩⟩,⟨⟨Z700,(R Z5084 u117 117),Z700,Z700⟩,⟨(R u100 Z1752 100),(R Z5555 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2655,Z6302,Z2655,Z2655⟩,⟨Z3737,(R Z7293 u82 82),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4749 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z988 28),Z5261,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1996 7),(R Z5814 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6572,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z453,Z4875,Z453,Z453⟩,⟨(R u121 Z1268 121),Z5368,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2243,Z5994,Z2243,Z2243⟩,⟨(R u126 Z3293 126),Z6758,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z576,Z5013,Z576,Z576⟩,⟨Z1553,Z5463,Z1553,Z1553⟩,⟨(R u79 Z2434 79),Z6158,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3519,(R Z7007 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z758,Z5109,Z758,Z758⟩,⟨(R u100 Z1799 100),Z5578,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2675,(R Z6342 u116 116),Z2675,Z2675⟩,⟨Z3808,(R Z7407 u82 82),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z267,Z4774,Z267,Z267⟩,⟨Z1049,(R Z5281 u117 117),Z1049,Z1049⟩,⟨(R u57 Z2095 57),Z5836,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2964 121),Z6620,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z481,(R Z4894 u117 117),Z481,Z481⟩,⟨Z1341,Z5385,Z1341,Z1341⟩,⟨(R u100 Z2277 100),Z6028,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3353,Z6835,Z3353,Z3353⟩⟩,⟨⟨Z606,Z5042,Z606,Z606⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5486 u124 124),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2493,Z6208,Z2493,Z2493⟩,⟨Z3615,Z7079,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z821 1),Z5157,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z5741 u124 124),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6384 u82 82),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3863,(R (R Z7510 u82 82) u116 116),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4389,(R Z7732 u116 116),(R u65 Z21 65)⟩,⟨Z941,(R Z5183 u117 117),Z941,Z941⟩,⟨(R u54 Z1927 54),Z5774,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2856,(R Z6442 u116 116),Z2856,Z2856⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4802,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R Z1127 u82 82) u118 118),(R (R Z5308 u117 117) u124 124),(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2166,Z5861,Z2166,Z2166⟩,⟨(R u121 Z3060 121),Z6678,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z523,Z4942,Z523,Z523⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5406 u124 124),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u126 Z2377 126),Z6082,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,Z6894,Z3425,Z3425⟩⟩,⟨⟨Z654,Z5070,Z654,Z654⟩,⟨(R Z1734 u36 36),(R Z5508 u124 124),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u54 Z2579 54),Z6268,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3707,Z7194,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4691,Z7843,(R u1 Z44 1)⟩,⟨(R u28 Z975 28),Z5211,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1973 u118 118),(R Z5798 u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2897,Z6506,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z418 65),Z4859,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1205,Z5330,Z1205,Z1205⟩,⟨Z2217,Z5966,Z2217,Z2217⟩,⟨Z3211,Z6716,Z3211,Z3211⟩⟩,⟨⟨Z555,(R Z4962 u117 117),Z555,Z555⟩,⟨Z1490,Z5424,Z1490,Z1490⟩,⟨Z2409,Z6122,Z2409,Z2409⟩,⟨Z3470,Z6928,Z3470,Z3470⟩⟩,⟨⟨Z704,Z5088,Z704,Z704⟩,⟨Z1757,(R Z5562 u117 117),Z1757,Z1757⟩,⟨Z2659,Z6314,Z2659,Z2659⟩,⟨Z3757,Z7303,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4753,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),Z5265,(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,⟨(R Z2051 u36 36),Z5822,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u121 Z2952 121),Z6584,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z461,(R Z4881 u124 124),Z461,Z461⟩,⟨(R u121 Z1276 121),Z5373,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2249,Z6002,Z2249,Z2249⟩,⟨Z3318,Z6771,Z3318,Z3318⟩⟩,⟨⟨Z583,Z5023,Z583,Z583⟩,⟨(R u32 Z1560 32),(R Z5471 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u79 Z2446 79),Z6172,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3545,Z7038,Z3545,Z3545⟩⟩,⟨⟨(R u32 Z777 32),Z5114,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u100 Z1848 100),(R Z5583 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2684,(R Z6352 u82 82),Z2684,Z2684⟩,⟨Z3824,Z7430,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z272,Z4781,Z272,Z272⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5289,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2117 121),(R Z5841 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,Z6632,Z3018,Z3018⟩⟩,⟨⟨Z485,(R (R Z4899 u117 117) u124 124),Z485,Z485⟩,⟨Z1358,Z5389,Z1358,Z1358⟩,⟨(R u100 Z2286 100),Z6036,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3372,Z6852,Z3372,Z3372⟩⟩,⟨⟨(R Z621 u15 15),Z5046,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1659,(R Z5492 u124 124),Z1659,Z1659⟩,⟨Z2502,Z6220,Z2502,Z2502⟩,⟨Z3632,Z7119,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z853 65),(R Z5161 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1877,(R Z5747 u117 117),Z1877,Z1877⟩,⟨(R u62 (R u54 Z2786 54) 62),(R (R Z6394 u82 82) u116 116),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,⟨Z3880,(R (R Z7537 u82 82) u116 116),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,Z7604,(R u1 Z5 1)⟩,⟨Z879,(R Z5168 u117 117),Z879,Z879⟩,⟨Z1894,Z5755,Z1894,Z1894⟩,⟨Z2825,Z6408,Z2825,Z2825⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4789,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1079,Z5295,Z1079,Z1079⟩,⟨(R u121 Z2126 121),(R Z5849 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3029 57),(R Z6648 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z490,Z4912,Z490,Z490⟩,⟨(R Z1390 u92 92),(R Z5395 u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6048 u82 82),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3380,Z6869,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z629 79),(R (R Z5052 u117 117) u124 124),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u65 Z1692 65),(R Z5497 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z6234,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,Z7147,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4535,Z7778,(R u65 Z33 65)⟩,⟨Z952,(R Z5189 u117 117),Z952,Z952⟩,⟨Z1937,(R Z5779 u117 117),Z1937,Z1937⟩,⟨(R (R Z2876 u87 87) u103 103),Z6460,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4811 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z5316,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2185,(R Z5866 u124 124),Z2185,Z2185⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6690,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z535,Z4947,Z535,Z535⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5411,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u126 Z2388 126),(R Z6094 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,(R Z6899 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5077,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u100 Z1741 100),Z5541,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2613,(R Z6286 u116 116),Z2613,Z2613⟩,⟨Z3716,Z7261,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z981 28),Z5221,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1984 7),Z5804,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2926 u116 116) u118 118),Z6518,(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4864 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1234 u72 72) u96 96),(R Z5336 u117 117),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z2236,(R Z5976 u82 82),Z2236,Z2236⟩,⟨Z3242,Z6733,Z3242,Z3242⟩⟩,⟨⟨(R u28 Z562 28),Z4971,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1499,(R Z5429 u124 124),Z1499,Z1499⟩,⟨(R Z2424 u15 15),Z6138,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3489,Z6941,Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5098 u117 117),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R Z1787 u36 36),Z5569,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2664 u116 116),Z6328,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3763,Z7364,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4763,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1025,(R Z5273 u117 117),Z1025,Z1025⟩,⟨(R u100 Z2068 100),(R Z5828 u117 117),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2957 121),(R Z6596 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z472,(R Z4887 u124 124),Z472,Z472⟩,⟨(R u28 Z1291 28),(R Z5378 u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2261,Z6014,Z2261,Z2261⟩,⟨Z3323,Z6787,Z3323,Z3323⟩⟩,⟨⟨Z594,Z5031,Z594,Z594⟩,⟨(R Z1579 u15 15),(R Z5477 u117 117),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2463,Z6184,Z2463,Z2463⟩,⟨Z3591,Z7069,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z791 79),(R Z5146 u124 124),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u100 Z1857 100),(R Z5723 u124 124),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u54 Z2720 54),(R Z6368 u82 82),(R u54 Z2720 54),(R u54 Z2720 54)⟩,⟨Z3840,Z7462,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4221,Z7659,(R u1 Z12 1)⟩,⟨Z888,(R Z5174 u117 117),Z888,Z888⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5764 u117 117),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2829,Z6422,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z302 7),Z4793,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1088,Z5300,Z1088,Z1088⟩,⟨Z2151,Z5854,Z2151,Z2151⟩,⟨(R u57 Z3033 57),Z6656,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4919 u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5399 u117 117),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2336,Z6066,Z2336,Z2336⟩,⟨Z3386,Z6886,Z3386,Z3386⟩⟩,⟨⟨(R u79 Z637 79),Z5057,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1700 65),(R Z5501 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z6244,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,Z7164,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4633 u117 117),Z7791,(R u1 Z37 1)⟩,⟨(R (R Z968 u67 67) u87 87),Z5197,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨Z1955,(R Z5785 u117 117),Z1955,Z1955⟩,⟨(R u54 Z2882 54),Z6476,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4824 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),Z5320,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,(R (R Z5871 u117 117) u124 124),Z2189,Z2189⟩,⟨(R u126 Z3200 126),(R Z6704 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z547,Z4951,Z547,Z547⟩,⟨Z1461,(R Z5415 u124 124),Z1461,Z1461⟩,⟨(R u126 Z2394 126),Z6108,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3449,Z6911,Z3449,Z3449⟩⟩,⟨⟨Z689,Z5081,Z689,Z689⟩,⟨(R u100 Z1749 100),Z5551,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2632,(R Z6296 u82 82),Z2632,Z2632⟩,⟨Z3732,Z7278,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4744,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z985 28),Z5232,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1992 7),Z5810,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R Z6528 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,Z4870,Z440,Z440⟩,⟨(R u57 Z1253 57),Z5363,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2240,Z5984,Z2240,Z2240⟩,⟨Z3261,(R Z6750 u82 82),Z3261,Z3261⟩⟩,⟨⟨(R u28 Z566 28),Z4978,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u126 Z1544 126),Z5459,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2428,Z6148,Z2428,Z2428⟩,⟨Z3505,(R Z6990 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5106,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1791,(R Z5575 u124 124),Z1791,Z1791⟩,⟨Z2670,Z6336,Z2670,Z2670⟩,⟨Z3800,Z7392,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4768,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z5278,Z1044,Z1044⟩,⟨Z2083,(R (R Z5833 u117 117) u124 124),Z2083,Z2083⟩,⟨(R u121 Z2961 121),Z6610,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z478,Z4891,Z478,Z478⟩,⟨(R Z1337 u92 92),Z5382,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2272,(R Z6022 u116 116),Z2272,Z2272⟩,⟨Z3328,Z6807,Z3328,Z3328⟩⟩,⟨⟨(R Z598 u92 92),(R Z5038 u117 117),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u79 Z1598 79),Z5482,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6200,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3596,Z7076,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z814 1),Z5152,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5738,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2735,(R Z6378 u82 82),Z2735,Z2735⟩,⟨Z3859,(R Z7484 u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4299 u117 117),Z7723,(R u1 Z16 1)⟩,⟨Z935,Z5180,Z935,Z935⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5770 u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z2840,Z6432,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z309 7),(R Z4797 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1124 u82 82) u118 118),(R Z5305 u124 124),(R (R Z1124 u82 82) u118 118),(R (R Z1124 u82 82) u118 118)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5858 u117 117) u124 124),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3057 121),(R Z6668 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z519 u15 15),Z4934,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5403,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2345,Z6076,Z2345,Z2345⟩,⟨Z3413,Z6890,Z3413,Z3413⟩⟩,⟨⟨(R Z650 u69 69),Z5067,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1706,(R Z5505 u117 117),Z1706,Z1706⟩,⟨Z2560,Z6260,Z2560,Z2560⟩,⟨Z3690,Z7182,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4675,Z7812,(R u1 Z41 1)⟩,⟨(R u28 Z972 28),(R Z5204 u117 117),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1965,(R Z5794 u124 124),Z1965,Z1965⟩,⟨(R u54 Z2890 54),Z6492,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4855 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1193 32),Z5324,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2207,Z5958,Z2207,Z2207⟩,⟨(R u126 Z3206 126),Z6713,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u28 Z552 28),Z4958,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5421,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2403,(R Z6116 u82 82),Z2403,Z2403⟩,⟨Z3456,Z6924,Z3456,Z3456⟩⟩,⟨⟨Z701,Z5085,Z701,Z701⟩,⟨(R u100 Z1753 100),Z5558,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2656,Z6304,Z2656,Z2656⟩,⟨Z3739,Z7298,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z141,Z4750,Z141,Z141⟩,⟨Z989,Z5262,Z989,Z989⟩,⟨(R u7 Z1997 7),(R Z5816 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),Z6576,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z456,Z4876,Z456,Z456⟩,⟨(R u121 Z1270 121),(R Z5369 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,Z5996,Z2245,Z2245⟩,⟨(R u126 Z3304 126),Z6760,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z577,Z5015,Z577,Z577⟩,⟨(R u32 Z1554 32),Z5467,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u79 Z2437 79),Z6160,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3521,Z7010,Z3521,Z3521⟩⟩,⟨⟨(R u32 Z770 32),Z5110,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5580,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2677,(R Z6344 u116 116),Z2677,Z2677⟩,⟨Z3820,(R Z7408 u82 82),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z268,Z4777,Z268,Z268⟩,⟨Z1054,(R Z5283 u124 124),Z1054,Z1054⟩,⟨(R u57 Z2099 57),Z5838,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6622 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z482,Z4895,Z482,Z482⟩,⟨(R u28 Z1346 28),(R Z5386 u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 Z2279 100),Z6030,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3355,(R Z6837 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z609,(R Z5043 u117 117),Z609,Z609⟩,⟨(R u32 Z1614 32),Z5487,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2497,Z6212,Z2497,Z2497⟩,⟨Z3618,(R Z7080 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z823 1),Z5158,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z5743 u117 117),Z1871,Z1871⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6386 u82 82),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z3866,(R Z7518 u82 82),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4393,Z7770,(R u65 Z22 65)⟩,⟨Z942,Z5184,Z942,Z942⟩,⟨Z1928,(R Z5775 u117 117),Z1928,Z1928⟩,⟨(R (R Z2872 u103 103) u117 117),(R Z6444 u116 116),(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩⟩,⟨⟨(R u7 Z335 7),Z4807,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1128 u82 82) u118 118),(R Z5309 u117 117),(R (R Z1128 u82 82) u118 118),(R (R Z1128 u82 82) u118 118)⟩,⟨Z2171,(R Z5862 u124 124),Z2171,Z2171⟩,⟨(R u28 Z3091 28),Z6680,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u79 Z525 79),Z4943,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5407,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u126 Z2380 126),Z6084,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,Z6895,Z3427,Z3427⟩⟩,⟨⟨Z657,(R Z5071 u124 124),Z657,Z657⟩,⟨(R Z1735 u36 36),Z5534,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6272,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3708,Z7196,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4695 u117 117),(R Z7844 u116 116),(R u1 Z45 1)⟩,⟨Z976,Z5216,Z976,Z976⟩,⟨(R Z1974 u118 118),(R Z5800 u124 124),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2912,Z6508,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z421 65),Z4860,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1221,Z5332,Z1221,Z1221⟩,⟨Z2220,Z5968,Z2220,Z2220⟩,⟨Z3231,Z6723,Z3231,Z3231⟩⟩,⟨⟨(R u28 Z556 28),(R Z4964 u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1495,Z5425,Z1495,Z1495⟩,⟨Z2412,Z6124,Z2412,Z2412⟩,⟨Z3471,Z6929,Z3471,Z3471⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5091,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1758,(R Z5564 u124 124),Z1758,Z1758⟩,⟨(R Z2660 u116 116),Z6316,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3758,Z7304,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4754,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1019 u82 82) u116 116),(R Z5266 u124 124),(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,⟨(R Z2052 u36 36),Z5823,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2953 121),Z6588,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z464,Z4882,Z464,Z464⟩,⟨(R u121 Z1277 121),Z5374,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2252,Z6004,Z2252,Z2252⟩,⟨Z3319,(R Z6779 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z585,(R Z5025 u117 117),Z585,Z585⟩,⟨Z1564,Z5473,Z1564,Z1564⟩,⟨(R Z2448 u103 103),Z6174,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3547,Z7049,Z3547,Z3547⟩⟩,⟨⟨(R u32 Z778 32),Z5140,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u100 Z1849 100),(R Z5584 u124 124),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2687 u36 36),(R Z6354 u82 82),(R Z2687 u36 36),(R Z2687 u36 36)⟩,⟨Z3830,Z7440,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z290,(R Z4782 u124 124),Z290,Z290⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5290 u124 124),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u121 Z2119 121),Z5842,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3019 57),Z6634,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z486,(R Z4901 u124 124),Z486,Z486⟩,⟨Z1381,Z5390,Z1381,Z1381⟩,⟨(R Z2291 u124 124),Z6040,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3373,(R Z6854 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z623 u15 15),(R Z5047 u117 117),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u1 Z1663 1),Z5493,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2503,Z6224,Z2503,Z2503⟩,⟨Z3633,Z7141,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z854 65),Z5162,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,(R (R Z5748 u117 117) u124 124),Z1879,Z1879⟩,⟨(R u62 (R u54 Z2787 54) 62),(R (R Z6396 u82 82) u116 116),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,⟨Z3881,(R Z7538 u82 82),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R Z7641 u116 116),(R u1 Z6 1)⟩,⟨Z882,(R Z5170 u124 124),Z882,Z882⟩,⟨Z1895,(R Z5757 u117 117),Z1895,Z1895⟩,⟨Z2826,Z6416,Z2826,Z2826⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4790,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u54 Z1080 54),(R Z5296 u124 124),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u121 Z2128 121),(R Z5850 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3030 57),Z6650,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z491,Z4914,Z491,Z491⟩,⟨(R Z1391 u92 92),Z5396,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6052,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3382,Z6878,Z3382,Z3382⟩⟩,⟨⟨Z631,(R Z5053 u117 117),Z631,Z631⟩,⟨(R u65 Z1694 65),Z5498,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6236,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,Z7158,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4567,Z7783,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z958,(R Z5190 u124 124),Z958,Z958⟩,⟨(R u54 Z1940 54),(R Z5781 u124 124),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6464,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4812,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z5317,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2186,(R Z5868 u124 124),Z2186,Z2186⟩,⟨(R u126 Z3195 126),(R Z6694 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4948 u117 117),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5412 u117 117),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u126 Z2390 126),Z6100,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,Z6900,Z3445,Z3445⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5078,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1743,Z5545,Z1743,Z1743⟩,⟨Z2619,(R Z6288 u116 116),Z2619,Z2619⟩,⟨Z3719,(R Z7263 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4735,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,Z5227,Z982,Z982⟩,⟨(R u7 Z1986 7),(R Z5805 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2927 u116 116) u118 118),Z6522,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4866 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,Z5337,Z1235,Z1235⟩,⟨Z2237,Z5978,Z2237,Z2237⟩,⟨Z3258,(R Z6734 u82 82),Z3258,Z3258⟩⟩,⟨⟨(R u28 Z563 28),Z4973,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u126 Z1533 126),Z5430,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2425 u15 15),Z6140,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3498,Z6943,Z3498,Z3498⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5099,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R Z1788 u36 36),Z5571,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2665,Z6330,Z2665,Z2665⟩,⟨Z3789,Z7366,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),(R Z4764 u117 117),(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨Z1027,Z5274,Z1027,Z1027⟩,⟨Z2070,Z5829,Z2070,Z2070⟩,⟨(R u121 Z2958 121),Z6600,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z473,Z4888,Z473,Z473⟩,⟨(R u28 Z1302 28),Z5379,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2267 u36 36),Z6016,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3324,Z6789,Z3324,Z3324⟩⟩,⟨⟨(R Z595 u92 92),(R Z5032 u117 117),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u79 Z1591 79),(R Z5479 u124 124),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2472,Z6186,Z2472,Z2472⟩,⟨Z3593,Z7071,Z3593,Z3593⟩⟩,⟨⟨Z797,Z5148,Z797,Z797⟩,⟨(R u100 Z1859 100),(R Z5730 u124 124),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u54 Z2722 54),(R Z6370 u82 82),(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3841,Z7463,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4287,Z7682,(R u1 Z13 1)⟩,⟨Z917,(R Z5176 u124 124),Z917,Z917⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5766 u124 124),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨Z2830,Z6424,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z303 7),Z4794,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1104,(R Z5301 u124 124),Z1104,Z1104⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5855 u124 124),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z6660,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4928,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u28 Z1398 28),Z5400,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2339,Z6068,Z2339,Z2339⟩,⟨Z3388,(R Z6887 u82 82),Z3388,Z3388⟩⟩,⟨⟨(R u79 Z638 79),Z5062,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1701 65),Z5502,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),Z6246,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,Z7167,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4635 u117 117),(R Z7792 u116 116),(R u1 Z38 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z5199,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1957,(R Z5786 u124 124),Z1957,Z1957⟩,⟨Z2884,Z6480,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z344 7),Z4825,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),Z5321,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,(R Z5872 u124 124),Z2194,Z2194⟩,⟨(R u126 Z3202 126),Z6708,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z548,Z4952,Z548,Z548⟩,⟨(R (R Z1469 u30 30) u61 61),Z5416,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2396,Z6110,Z2396,Z2396⟩,⟨Z3451,Z6912,Z3451,Z3451⟩⟩,⟨⟨Z696,Z5082,Z696,Z696⟩,⟨(R u100 Z1750 100),Z5552,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2635,Z6298,Z2635,Z2635⟩,⟨Z3733,Z7287,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4745,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z986,Z5234,Z986,Z986⟩,⟨(R u7 Z1993 7),(R Z5811 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),Z6532,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z450,(R Z4872 u117 117),Z450,Z450⟩,⟨(R u57 Z1254 57),Z5366,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2241,Z5986,Z2241,Z2241⟩,⟨Z3263,Z6752,Z3263,Z3263⟩⟩,⟨⟨Z573,Z5006,Z573,Z573⟩,⟨(R u126 Z1545 126),(R Z5460 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u79 Z2431 79),Z6150,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3506,Z7004,Z3506,Z3506⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5107,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u100 Z1793 100),Z5576,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2671,Z6338,Z2671,Z2671⟩,⟨Z3805,Z7394,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4769,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z5279,Z1046,Z1046⟩,⟨(R u57 Z2086 57),(R Z5834 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),Z6614,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z479,(R Z4892 u124 124),Z479,Z479⟩,⟨(R (R Z1338 u82 82) u92 92),Z5383,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u100 Z2273 100),(R Z6024 u116 116),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3351,Z6814,Z3351,Z3351⟩⟩,⟨⟨Z599,Z5039,Z599,Z599⟩,⟨(R (R Z1601 u87 87) u96 96),Z5483,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2485,Z6202,Z2485,Z2485⟩,⟨Z3610,Z7077,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z817 1),(R Z5153 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5739 u117 117),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2745 u61 61),(R Z6380 u82 82),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3860,Z7487,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4367,(R Z7728 u116 116),(R u1 Z17 1)⟩,⟨Z938,(R Z5181 u124 124),Z938,Z938⟩,⟨Z1924,Z5771,Z1924,Z1924⟩,⟨Z2848,Z6434,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z310 7),Z4798,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1125 u82 82) u118 118),Z5306,(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨Z2163,(R Z5859 u117 117),Z2163,Z2163⟩,⟨(R u121 Z3058 121),Z6672,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u79 Z520 79),Z4937,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u28 Z1403 28),(R Z5404 u117 117),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2346,Z6078,Z2346,Z2346⟩,⟨Z3422,Z6892,Z3422,Z3422⟩⟩,⟨⟨Z652,Z5068,Z652,Z652⟩,⟨Z1712,(R Z5506 u124 124),Z1712,Z1712⟩,⟨(R u54 Z2572 54),Z6262,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3691,Z7184,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4679 u117 117),Z7837,(R u1 Z42 1)⟩,⟨Z973,(R Z5206 u124 124),Z973,Z973⟩,⟨Z1968,Z5795,Z1968,Z1968⟩,⟨(R u54 Z2891 54),Z6500,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R u1 Z398 1),Z4856,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1197 32),(R Z5325 u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2210,Z5962,Z2210,Z2210⟩,⟨(R u126 Z3209 126),Z6714,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z553,Z4960,Z553,Z553⟩,⟨Z1484,Z5422,Z1484,Z1484⟩,⟨Z2404,Z6118,Z2404,Z2404⟩,⟨Z3458,Z6925,Z3458,Z3458⟩⟩,⟨⟨Z702,(R Z5086 u124 124),Z702,Z702⟩,⟨(R u100 Z1754 100),Z5559,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2657,Z6306,Z2657,Z2657⟩,⟨Z3754,Z7299,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z162,Z4751,Z162,Z162⟩,⟨(R u28 Z990 28),Z5263,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2030,(R Z5819 u117 117),Z2030,Z2030⟩,⟨(R u121 Z2950 121),Z6580,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z459,Z4877,Z459,Z459⟩,⟨(R u121 Z1271 121),Z5370,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2246,Z5998,Z2246,Z2246⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z6762 u116 116),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨Z579,(R Z5017 u117 117),Z579,Z579⟩,⟨(R u32 Z1557 32),(R Z5469 u117 117),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2439,Z6166,Z2439,Z2439⟩,⟨Z3524,Z7031,Z3524,Z3524⟩⟩,⟨⟨Z771,(R Z5111 u117 117),Z771,Z771⟩,⟨(R u100 Z1845 100),(R Z5581 u117 117),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2679,Z6348,Z2679,Z2679⟩,⟨Z3821,(R (R Z7409 u82 82) u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z269,Z4778,Z269,Z269⟩,⟨(R (R Z1070 u69 69) u87 87),Z5284,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u121 Z2112 121),(R Z5839 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6626,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z483,(R Z4896 u124 124),Z483,Z483⟩,⟨(R u28 Z1347 28),Z5387,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2281,Z6032,Z2281,Z2281⟩,⟨Z3357,Z6848,Z3357,Z3357⟩⟩,⟨⟨Z618,Z5044,Z618,Z618⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5488,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2498,Z6214,Z2498,Z2498⟩,⟨Z3619,(R Z7084 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z849 65),Z5159,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1873,Z5744,Z1873,Z1873⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6390 u82 82),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z3868,(R (R Z7520 u82 82) u116 116),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4399,Z7772,(R u65 Z23 65)⟩,⟨Z943,(R Z5185 u124 124),Z943,Z943⟩,⟨(R u54 Z1930 54),Z5776,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R Z2873 u87 87) u117 117),Z6446,(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩⟩,⟨⟨(R u7 Z336 7),Z4808,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R Z5310 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2175,(R Z5863 u117 117),Z2175,Z2175⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6682 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z526 79),Z4944,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u28 Z1409 28),(R Z5408 u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 Z2382 126),Z6086,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,Z6896,Z3428,Z3428⟩⟩,⟨⟨Z663,Z5072,Z663,Z663⟩,⟨(R Z1738 u36 36),Z5537,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R (R Z2608 u82 82) u116 116) u118 118),Z6276,(R (R (R Z2608 u82 82) u116 116) u118 118),(R (R (R Z2608 u82 82) u116 116) u118 118)⟩,⟨Z3710,Z7197,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4711 u117 117),Z7845,(R u65 Z62 65)⟩,⟨(R u28 Z978 28),(R Z5218 u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1975 u118 118),Z5801,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2914,Z6512,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z422 65),Z4861,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z5333,(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨Z2222,Z5970,Z2222,Z2222⟩,⟨(R (R Z3232 u61 61) u64 64),Z6725,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z557,Z4965,Z557,Z557⟩,⟨Z1496,Z5426,Z1496,Z1496⟩,⟨Z2413,Z6126,Z2413,Z2413⟩,⟨Z3472,Z6937,Z3472,Z3472⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5093,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1763,Z5565,Z1763,Z1763⟩,⟨(R Z2661 u116 116),Z6318,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3759,(R Z7312 u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4759,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),Z5267,(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,⟨(R Z2053 u36 36),(R Z5824 u117 117),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2954 121),Z6590,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z467,Z4883,Z467,Z467⟩,⟨(R u121 Z1279 121),Z5375,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,Z6008,Z2254,Z2254⟩,⟨Z3320,Z6781,Z3320,Z3320⟩⟩,⟨⟨Z587,Z5026,Z587,Z587⟩,⟨Z1566,Z5474,Z1566,Z1566⟩,⟨Z2454,Z6176,Z2454,Z2454⟩,⟨Z3551,Z7059,Z3551,Z3551⟩⟩,⟨⟨(R Z780 u15 15),Z5142,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u100 Z1851 100),(R Z5586 u124 124),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2689 u36 36),(R Z6356 u82 82),(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨Z3833,Z7457,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z292,Z4784,Z292,Z292⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5292,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2121 121),(R Z5843 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3020 57),Z6636,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z487,(R Z4903 u124 124),Z487,Z487⟩,⟨Z1384,Z5391,Z1384,Z1384⟩,⟨Z2295,Z6042,Z2295,Z2295⟩,⟨Z3375,Z6855,Z3375,Z3375⟩⟩,⟨⟨(R Z625 u15 15),(R Z5049 u124 124),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u1 Z1666 1),Z5494,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2504,(R Z6226 u116 116),Z2504,Z2504⟩,⟨Z3635,(R Z7143 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z856 65),(R Z5163 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,(R Z5749 u117 117),Z1885,Z1885⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6398 u82 82),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z3882,(R Z7540 u82 82),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4099,Z7656,(R u1 Z7 1)⟩,⟨Z885,Z5172,Z885,Z885⟩,⟨Z1897,(R Z5759 u124 124),Z1897,Z1897⟩,⟨Z2827,Z6418,Z2827,Z2827⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4791,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1082,Z5298,Z1082,Z1082⟩,⟨Z2131,Z5851,Z2131,Z2131⟩,⟨(R u57 Z3031 57),Z6652,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z492,Z4915,Z492,Z492⟩,⟨(R Z1392 u92 92),Z5397,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6056,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3384,Z6884,Z3384,Z3384⟩⟩,⟨⟨Z632,(R Z5054 u124 124),Z632,Z632⟩,⟨(R u65 Z1695 65),(R Z5499 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),(R Z6238 u82 82),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,Z7159,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,(R Z4575 u117 117),Z7787,Z35⟩,⟨(R (R Z964 u67 67) u87 87),(R Z5192 u124 124),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z1951,(R Z5783 u117 117),Z1951,Z1951⟩,⟨Z2878,Z6468,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z341 7),Z4816,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),Z5318,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2187,(R (R Z5869 u117 117) u124 124),Z2187,Z2187⟩,⟨(R u126 Z3198 126),Z6700,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z543 u67 67),Z4949,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u28 Z1414 28),(R (R Z5413 u117 117) u124 124),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u126 Z2391 126),Z6102,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,Z6901,Z3446,Z3446⟩⟩,⟨⟨Z680,Z5079,Z680,Z680⟩,⟨Z1744,Z5546,Z1744,Z1744⟩,⟨Z2620,Z6292,Z2620,Z2620⟩,⟨Z3722,Z7266,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4736,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z983,Z5229,Z983,Z983⟩,⟨(R u7 Z1987 7),Z5806,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2928 u118 118),Z6524,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R u65 Z431 65),Z4868,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R Z5338 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,Z5980,Z2238,Z2238⟩,⟨Z3259,Z6744,Z3259,Z3259⟩⟩,⟨⟨Z564,(R Z4975 u117 117),Z564,Z564⟩,⟨(R u126 Z1535 126),Z5456,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2426 u15 15),Z6142,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3501,(R (R Z6957 u82 82) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5100 u124 124),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R Z1789 u36 36),Z5572,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2667,Z6332,Z2667,Z2667⟩,⟨Z3795,(R Z7368 u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4765,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,(R Z5275 u124 124),Z1032,Z1032⟩,⟨(R u100 Z2073 100),Z5831,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2959 121),Z6602,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z476,Z4889,Z476,Z476⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5380 u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2269,Z6018,Z2269,Z2269⟩,⟨Z3325,(R Z6791 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z596 u92 92),Z5035,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1592,Z5480,Z1592,Z1592⟩,⟨(R (R Z2475 u46 46) u64 64),Z6188,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3594,Z7073,Z3594,Z3594⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5150,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u100 Z1862 100),Z5731,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u54 Z2723 54),(R Z6374 u82 82),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3854,Z7464,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4291,Z7684,(R u1 Z14 1)⟩,⟨Z919,Z5178,Z919,Z919⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5768,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨Z2836,Z6428,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z305 7),(R Z4795 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1105,Z5302,Z1105,Z1105⟩,⟨(R (R Z2159 u46 46) u58 58),Z5856,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3055 121),Z6664,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z517,Z4929,Z517,Z517⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5401 u124 124),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2342,Z6070,Z2342,Z2342⟩,⟨Z3390,Z6888,Z3390,Z3390⟩⟩,⟨⟨(R u79 Z641 79),Z5064,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1703 65),(R Z5503 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z6248,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3666,Z7169,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4651,Z7793,(R u1 Z39 1)⟩,⟨Z970,Z5200,Z970,Z970⟩,⟨Z1959,Z5790,Z1959,Z1959⟩,⟨Z2885,Z6484,Z2885,Z2885⟩⟩,⟨⟨Z387,Z4852,Z387,Z387⟩,⟨(R u7 Z1149 7),Z5322,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,Z5954,Z2196,Z2196⟩,⟨(R u126 Z3203 126),(R Z6710 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u28 Z549 28),Z4955,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5417 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,Z6112,Z2401,Z2401⟩,⟨Z3452,Z6917,Z3452,Z3452⟩⟩,⟨⟨Z699,Z5083,Z699,Z699⟩,⟨(R u100 Z1751 100),Z5553,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2652,Z6300,Z2652,Z2652⟩,⟨Z3735,Z7289,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4747 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z987 28),Z5258,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1995 7),(R (R Z5812 u117 117) u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z6570,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z452,(R Z4874 u124 124),Z452,Z452⟩,⟨(R u121 Z1265 121),Z5367,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2242,Z5988,Z2242,Z2242⟩,⟨(R u126 Z3292 126),Z6755,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z574,(R Z5010 u124 124),Z574,Z574⟩,⟨(R u126 Z1546 126),(R Z5462 u124 124),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2433,Z6152,Z2433,Z2433⟩,⟨Z3517,Z7005,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z754 79),Z5108,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1794 100),(R Z5577 u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2673,Z6340,Z2673,Z2673⟩,⟨Z3806,(R Z7402 u82 82),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z247,Z4773,Z247,Z247⟩,⟨Z1047,Z5280,Z1047,Z1047⟩,⟨(R u57 Z2089 57),(R Z5835 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),Z6618,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z480,Z4893,Z480,Z480⟩,⟨(R (R Z1340 u82 82) u92 92),Z5384,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2275,Z6026,Z2275,Z2275⟩,⟨Z3352,(R Z6816 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z605,Z5041,Z605,Z605⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5484 u117 117),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2487,Z6204,Z2487,Z2487⟩,⟨Z3613,Z7078,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z819 1),(R Z5155 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5740,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z6382 u82 82),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨Z3861,(R Z7497 u82 82),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4377,Z7729,(R u1 Z18 1)⟩,⟨Z940,Z5182,Z940,Z940⟩,⟨Z1925,(R Z5772 u124 124),Z1925,Z1925⟩,⟨Z2850,Z6440,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z316 7),Z4799,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1126 u118 118),(R Z5307 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2164,(R Z5860 u124 124),Z2164,Z2164⟩,⟨(R u121 Z3059 121),Z6674,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z522,Z4938,Z522,Z522⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5405,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2347,Z6080,Z2347,Z2347⟩,⟨Z3424,Z6893,Z3424,Z3424⟩⟩,⟨⟨Z653,(R Z5069 u117 117),Z653,Z653⟩,⟨Z1729,Z5507,Z1729,Z1729⟩,⟨Z2576,Z6264,Z2576,Z2576⟩,⟨Z3696,Z7193,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4683,Z7839,(R u1 Z43 1)⟩,⟨Z974,Z5208,Z974,Z974⟩,⟨(R Z1971 u118 118),Z5796,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u54 Z2894 54),Z6504,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4857 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1200 32),Z5326,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2212,Z5964,Z2212,Z2212⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6715,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u28 Z554 28),Z4961,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1487,Z5423,Z1487,Z1487⟩,⟨Z2407,Z6120,Z2407,Z2407⟩,⟨Z3469,Z6927,Z3469,Z3469⟩⟩,⟨⟨Z703,Z5087,Z703,Z703⟩,⟨Z1755,Z5561,Z1755,Z1755⟩,⟨Z2658,Z6308,Z2658,Z2658⟩,⟨Z3756,Z7301,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4752,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1002,(R Z5264 u117 117),Z1002,Z1002⟩,⟨Z2044,(R Z5821 u124 124),Z2044,Z2044⟩,⟨(R u121 Z2951 121),Z6582,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z460,(R Z4879 u117 117),Z460,Z460⟩,⟨(R u121 Z1274 121),(R Z5371 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2248,Z6000,Z2248,Z2248⟩,⟨Z3317,Z6764,Z3317,Z3317⟩⟩,⟨⟨Z581,(R Z5019 u124 124),Z581,Z581⟩,⟨(R u32 Z1558 32),Z5470,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u79 Z2440 79),Z6168,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3525,Z7033,Z3525,Z3525⟩⟩,⟨⟨(R u32 Z774 32),(R Z5113 u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1846 100),(R (R Z5582 u117 117) u124 124),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2681,(R Z6350 u82 82),Z2681,Z2681⟩,⟨Z3823,Z7414,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z270,Z4779,Z270,Z270⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5288 u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2115 121),Z5840,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6628,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z484,(R Z4898 u117 117),Z484,Z484⟩,⟨(R u28 Z1349 28),(R Z5388 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 Z2283 100),Z6034,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3359,Z6850,Z3359,Z3359⟩⟩,⟨⟨(R Z620 u15 15),(R Z5045 u124 124),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5490 u117 117),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2501,Z6216,Z2501,Z2501⟩,⟨Z3620,(R (R Z7093 u82 82) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z851 65),Z5160,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1876,(R Z5745 u124 124),Z1876,Z1876⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z6392 u82 82),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,⟨Z3875,(R Z7535 u82 82),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4405 u117 117),(R Z7774 u116 116),(R u65 Z31 65)⟩,⟨Z945,(R Z5187 u117 117),Z945,Z945⟩,⟨Z1931,(R Z5777 u124 124),Z1931,Z1931⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6448,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4809 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R Z5312 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,(R (R Z5864 u117 117) u124 124),Z2177,Z2177⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6684 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z529,Z4945,Z529,Z529⟩,⟨(R u28 Z1410 28),Z5409,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u126 Z2384 126),Z6090,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3430,Z6897,Z3430,Z3430⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5073,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u100 Z1739 100),(R Z5538 u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2611 u82 82) u118 118),Z6280,(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩,⟨Z3713,Z7198,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4715 u117 117) u124 124),Z7850,(R u65 Z63 65)⟩,⟨(R u28 Z979 28),Z5219,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1976 u118 118),Z5802,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2924,Z6514,Z2924,Z2924⟩⟩,⟨⟨(R u65 Z424 65),Z4862,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5334,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2223,Z5972,Z2223,Z2223⟩,⟨(R (R Z3233 u61 61) u64 64),Z6726,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u28 Z558 28),Z4968,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1497,(R Z5427 u117 117),Z1497,Z1497⟩,⟨Z2418,Z6134,Z2418,Z2418⟩,⟨Z3473,Z6938,Z3473,Z3473⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5095,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1765,Z5566,Z1765,Z1765⟩,⟨(R Z2662 u116 116),Z6320,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3760,Z7335,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4761,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),Z5270,(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,⟨(R Z2055 u36 36),Z5825,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2955 121),Z6592,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z469,Z4884,Z469,Z469⟩,⟨(R u121 Z1280 121),Z5376,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2255,Z6010,Z2255,Z2255⟩,⟨Z3321,Z6784,Z3321,Z3321⟩⟩,⟨⟨Z590,(R Z5027 u124 124),Z590,Z590⟩,⟨Z1568,Z5475,Z1568,Z1568⟩,⟨Z2459,(R Z6178 u82 82),Z2459,Z2459⟩,⟨Z3566,Z7064,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z785 79),Z5143,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1853 100),(R Z5713 u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2690 u36 36),(R Z6360 u82 82),(R Z2690 u36 36),(R Z2690 u36 36)⟩,⟨Z3835,Z7458,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z293,Z4785,Z293,Z293⟩,⟨Z1076,Z5293,Z1076,Z1076⟩,⟨(R u121 Z2123 121),(R Z5847 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),Z6644,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z488,Z4905,Z488,Z488⟩,⟨(R Z1388 u92 92),Z5392,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2310,Z6044,Z2310,Z2310⟩,⟨Z3376,Z6857,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z626 79),Z5050,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u1 Z1672 1),(R Z5495 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2505,(R Z6228 u116 116),Z2505,Z2505⟩,⟨Z3642,Z7144,Z3642,Z3642⟩⟩,⟨⟨(R Z859 u82 82),Z5164,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1888,(R Z5750 u124 124),Z1888,Z1888⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6400 u82 82),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z3883,Z7584,Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35581 ok35581)
